import PrecedentLean.PrecedentGames

namespace PrecedentLean.BoundedWidthGames
open PrecedentGames
variable {α : Type}

deriving instance DecidableEq for Filing

def LegalReplyBounded (k : Nat) (Γ : CaseBase α) (f : Filing α) (r : Case α) : Prop :=
  LegalReply Γ f r ∧ r.ratio.length ≤ k

/-- Fixed reusable pool, with early victory and an explicit playability requirement. -/
def Win (k : Nat) (n : Nat) (pool : List (Filing α)) (Γ : CaseBase α)
    (q : Scenario α) (s : Side) : Prop :=
  match n with
  | 0 => ParaForced Γ q s
  | n + 1 => ParaForced Γ q s ∨ ∃ f ∈ pool, AdmissibleFiling f ∧
      (∃ r, LegalReplyBounded k Γ f r) ∧ ∀ r, LegalReplyBounded k Γ f r →
        Win k n pool (r :: Γ) q s

variable [DecidableEq α]

private theorem consistent_transfer {A B : CaseBase α} (mem : ∀ c ∈ B, c ∈ A)
    (ha : Consistent A) : Consistent B := by
  intro bad
  obtain ⟨a, h, b, j, conflict⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
  exact ha ((inconsistent_iff_pairwise_conflict _).mpr ⟨a, mem a h, b, mem b j, conflict⟩)

private theorem win_transfer {A B : CaseBase α} (mem : ∀ c, c ∈ A ↔ c ∈ B)
    {k n pool q s} (win : Win k n pool A q s) : Win k n pool B q s := by
  induction n generalizing A B with
  | zero => simpa only [Win, ParaForced, Undercuts, mem] using win
  | succ n ih =>
    have legal (f : Filing α) (r : Case α) :
        LegalReplyBounded k A f r ↔ LegalReplyBounded k B f r := by
      simp only [LegalReplyBounded, LegalReply, Permissible, Consistent,
        inconsistent_iff_pairwise_conflict, List.mem_cons, mem]
    rcases win with forced | ⟨f, hf, adm, ⟨r, hr⟩, all⟩
    · exact Or.inl (by simpa only [ParaForced, Undercuts, mem] using forced)
    · refine Or.inr ⟨f, hf, adm, ⟨r, (legal f r).mp hr⟩, fun t ht => ?_⟩
      exact ih (A := t :: A) (fun c => by simp only [List.mem_cons, mem]) (all t ((legal f t).mpr ht))

/-- A strategy certificate in which a chosen filing is consumed on every branch. -/
inductive FreshWin (k : Nat) (q : Scenario α) (s : Side) :
    List (Filing α) → CaseBase α → Prop where
  | done {P Γ} : ParaForced Γ q s → FreshWin k q s P Γ
  | move {P Γ f} : f ∈ P → AdmissibleFiling f → (∃ r, LegalReplyBounded k Γ f r) →
      (∀ r, LegalReplyBounded k Γ f r → FreshWin k q s (P.erase f) (r :: Γ)) →
      FreshWin k q s P Γ

private theorem erase_keep {β : Type} [DecidableEq β] {x y : β} (ne : x ≠ y)
    {l : List β} (hx : x ∈ l) : x ∈ l.erase y := by
  induction l with
  | nil => contradiction
  | cons z zs ih =>
    by_cases eq : z = y
    · subst z; simpa [List.erase_cons, ne] using hx
    · rw [List.erase_cons, ite_eq_right (by simpa using eq)]
      exact (List.mem_cons.mp hx).elim (fun e => List.mem_cons.mpr (.inl e))
        (fun h => List.mem_cons_of_mem _ (ih h))

private theorem erase_count {β : Type} [DecidableEq β] {x : β} {l : List β} (hx : x ∈ l) :
    l.length = (l.erase x).length + 1 := by
  induction l with
  | nil => contradiction
  | cons z zs ih =>
    by_cases eq : z = x
    · subst z; simp
    · rw [List.erase_cons, ite_eq_right (by simpa using eq)]
      have h := ih ((List.mem_cons.mp hx).resolve_left (Ne.symm eq))
      simp only [List.length_cons]; omega

/-- Any ruling still on the docket can answer its filing again, even after
    intervening rulings. Playability supplies consistency of the current docket. -/
theorem replay_visited {k : Nat} {Γ : CaseBase α} {f : Filing α} {r : Case α}
    (old : r ∈ Γ) (hm : MatchesFiling f r) (width : r.ratio.length ≤ k)
    (play : ∃ t, LegalReplyBounded k Γ f t) : LegalReplyBounded k Γ f r := by
  obtain ⟨t,ht⟩ := play
  refine ⟨⟨hm,consistent_transfer (A := t :: Γ) ?_ ht.1.2⟩,width⟩
  intro x hx
  rcases List.mem_cons.mp hx with eq | mem
  · subst x; exact List.mem_cons_of_mem _ old
  · exact List.mem_cons_of_mem _ mem

private theorem normalize {k n} {P : List (Filing α)} {Γ q s} (win : Win k n P Γ q s) (remaining : List (Filing α))
    (visited : ∀ f ∈ P, f ∉ remaining →
      ∃ r ∈ Γ, MatchesFiling f r ∧ r.ratio.length ≤ k) : FreshWin k q s remaining Γ := by
  induction n generalizing Γ remaining with
  | zero => exact .done win
  | succ n ih =>
    rcases win with done | ⟨f, hf, adm, ⟨t, ht⟩, all⟩
    · exact .done done
    · by_cases fresh : f ∈ remaining
      · refine .move fresh adm ⟨t, ht⟩ (fun r hr => ih (all r hr) _ ?_)
        intro g hg missing
        by_cases eq : g = f
        · subst g; exact ⟨r, List.mem_cons_self, hr.1.1, hr.2⟩
        · obtain ⟨u, hu, hm⟩ := visited g hg (fun h => missing (erase_keep eq h))
          exact ⟨u, List.mem_cons_of_mem _ hu, hm⟩
      · obtain ⟨r, hr, hm, width⟩ := visited f hf fresh
        have child := all r (replay_visited hr hm width ⟨t,ht⟩)
        apply ih (win_transfer (A := r :: Γ) (B := Γ) (fun c => by
          rw [List.mem_cons]; exact ⟨fun h => h.elim (fun e => e ▸ hr) id, Or.inr⟩) child) remaining visited

theorem no_refiling {k n} {P : List (Filing α)} {Γ q s} (win : Win k n P Γ q s) :
    FreshWin k q s P.eraseDups Γ :=
  normalize win _ (fun _ h hn => False.elim (hn (List.mem_eraseDups.mpr h)))

private theorem fresh_bound {k q s remaining Γ} (win : FreshWin k q s remaining Γ)
    (pool : List (Filing α)) (sub : remaining ⊆ pool) : Win k remaining.length pool Γ q s := by
  induction win with
  | @done P B h => cases P.length <;> first | exact h | exact Or.inl h
  | @move P B f hf adm play all ih =>
    have len : P.length = (P.erase f).length + 1 := erase_count hf
    rw [len]
    exact Or.inr ⟨f, sub hf, adm, play, fun r hr => ih r hr (fun _ hx => sub (List.mem_of_mem_erase hx))⟩

/-- Uniform bound for the reusable pool. Duplicate entries use filing equality
    on both identifier and ordered scenario. No initial consistency premise is needed. -/
theorem pool_horizon_bound {k n} {P : List (Filing α)} {Γ q s} (win : Win k n P Γ q s) :
    Win k P.eraseDups.length P Γ q s :=
  fresh_bound (no_refiling win) P (fun _ hx => List.mem_eraseDups.mp hx)

end PrecedentLean.BoundedWidthGames
