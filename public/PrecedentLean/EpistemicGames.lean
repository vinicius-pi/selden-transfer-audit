import PrecedentLean.BoundedSearch
import PrecedentLean.PostRulingWidth

namespace PrecedentLean.EpistemicGames
open PrecedentGames BoundedWidthGames

variable {ι : Type u} {α : Type}

/-- Worlds consistent with the complete, publicly observed reply. -/
def After (k : Nat) (A : ι → Prop) (D : ι → CaseBase α) (f : Filing α)
    (r : Case α) (i : ι) : Prop := A i ∧ LegalReplyBounded k (D i) f r

/-- Early capture must hold in every live world. One public filing must be playable
in each world. Each possible public ruling filters the belief and extends its dockets. -/
def UniformWinsWithin (k : Nat) (h : Nat) (A : ι → Prop) (D : ι → CaseBase α)
    (P : List (Filing α)) (q : Scenario α) (s : Side) : Prop :=
  match h with
  | 0 => ∀ i, A i → ParaForced (D i) q s
  | n+1 => (∀ i, A i → ParaForced (D i) q s) ∨ ∃ f ∈ P, AdmissibleFiling f ∧
      (∀ i, A i → ∃ r, LegalReplyBounded k (D i) f r) ∧
      ∀ r, (∃ i, After k A D f r i) →
        UniformWinsWithin k n (After k A D f r) (fun i ↦ r :: D i) P q s

private theorem singleton_game {k n P q s} {i : ι} {A : ι → Prop} {D : ι → CaseBase α}
    (one : ∀ j, A j ↔ j = i) : UniformWinsWithin k n A D P q s ↔ Win k n P (D i) q s := by
  induction n generalizing A D with
  | zero => exact ⟨fun h ↦ h i ((one i).mpr rfl), fun h j hj ↦ (one j).mp hj ▸ h⟩
  | succ n ih =>
    have branch {f r} (hr : LegalReplyBounded k (D i) f r) :
        ∀ j, After k A D f r j ↔ j = i := fun j ↦
      ⟨fun h ↦ (one j).mp h.1, fun e ↦ e ▸ ⟨(one i).mpr rfl, hr⟩⟩
    constructor
    · rintro (done | ⟨f, hf, adm, play, next⟩)
      · exact Or.inl (done i ((one i).mpr rfl))
      · refine Or.inr ⟨f, hf, adm, play i ((one i).mpr rfl), fun r hr ↦ ?_⟩
        exact (ih (D := fun j ↦ r :: D j) (branch hr)).mp
          (next r ⟨i, (one i).mpr rfl, hr⟩)
    · rintro (done | ⟨f, hf, adm, play, next⟩)
      · exact Or.inl (fun j hj ↦ (one j).mp hj ▸ done)
      · refine Or.inr ⟨f, hf, adm, fun j hj ↦ (one j).mp hj ▸ play, ?_⟩
        rintro r ⟨j, ha, hr⟩
        obtain rfl := (one j).mp ha
        exact (ih (D := fun j ↦ r :: D j) (branch hr)).mpr (next r hr)

/-- A known reading recovers the ordinary bounded-width reusable-pool game. -/
theorem uniformWins_singleton_iff (k h : Nat) (i : ι) (D : ι → CaseBase α)
    (P : List (Filing α)) (q : Scenario α) (s : Side) :
    UniformWinsWithin k h (fun j ↦ j = i) D P q s ↔ Win k h P (D i) q s :=
  singleton_game (fun _ ↦ Iff.rfl)

private theorem terminal_at {k P q s} {A : ι → Prop} {D : ι → CaseBase α}
    (done : ∀ i, A i → ParaForced (D i) q s) (n : Nat) : UniformWinsWithin k n A D P q s := by
  cases n with
  | zero => exact done
  | succ => exact Or.inl done

variable [DecidableEq α]

private theorem transfer {k n P q s} {A B : ι → Prop} {D E : ι → CaseBase α}
    (live : ∀ i, A i ↔ B i) (mem : ∀ i, A i → ∀ x, x ∈ D i ↔ x ∈ E i)
    (win : UniformWinsWithin k n A D P q s) : UniformWinsWithin k n B E P q s := by
  induction n generalizing A B D E with
  | zero =>
    intro i hi
    have ha := (live i).mpr hi
    simpa only [ParaForced, Undercuts, mem i ha] using win i ha
  | succ n ih =>
    rcases win with done | ⟨f,hf,adm,play,next⟩
    · refine Or.inl (fun i hi ↦ ?_)
      have ha := (live i).mpr hi
      simpa only [ParaForced, Undercuts, mem i ha] using done i ha
    · have leg i (ha : A i) r : LegalReplyBounded k (D i) f r ↔ LegalReplyBounded k (E i) f r := by
        simp only [LegalReplyBounded, LegalReply, Permissible, Consistent,
          inconsistent_iff_pairwise_conflict, List.mem_cons, mem i ha]
      have branch r i : After k A D f r i ↔ After k B E f r i :=
        ⟨fun h ↦ ⟨(live i).mp h.1, (leg i h.1 r).mp h.2⟩, fun h ↦
          ⟨(live i).mpr h.1, (leg i ((live i).mpr h.1) r).mpr h.2⟩⟩
      refine Or.inr ⟨f,hf,adm,?_,?_⟩
      · intro i hi
        have ha := (live i).mpr hi
        obtain ⟨r,hr⟩ := play i ha
        exact ⟨r,(leg i ha r).mp hr⟩
      · rintro r ⟨i,hi⟩
        apply ih (branch r) _ (next r ⟨i,(branch r i).mpr hi⟩)
        intro j hj x
        simp only [List.mem_cons, mem j hj.1]

private theorem erase_keep {β : Type} [DecidableEq β] {x y : β} (ne : x ≠ y)
    {l : List β} (hx : x ∈ l) : x ∈ l.erase y := by
  induction l with
  | nil => contradiction
  | cons z zs ih =>
    by_cases eq : z = y
    · subst z; simpa [List.erase_cons, ne] using hx
    · rw [List.erase_cons, ite_eq_right (by simpa using eq)]
      exact (List.mem_cons.mp hx).elim (fun e ↦ List.mem_cons.mpr (.inl e))
        (fun h ↦ List.mem_cons_of_mem _ (ih h))

private theorem erase_length {β : Type} [DecidableEq β] {x : β} {l : List β} (hx : x ∈ l) :
    l.length = (l.erase x).length + 1 := by
  induction l with
  | nil => contradiction
  | cons z zs ih =>
    by_cases eq : z = x
    · subst z; simp
    · rw [List.erase_cons, ite_eq_right (by simpa using eq)]
      have h := ih ((List.mem_cons.mp hx).resolve_left (Ne.symm eq))
      simp only [List.length_cons]; omega

private theorem normalize {k n P q s} {A : ι → Prop} {D : ι → CaseBase α}
    (win : UniformWinsWithin k n A D P q s) (remaining : List (Filing α))
    (sub : remaining ⊆ P)
    (visited : ∀ f ∈ P, f ∉ remaining → ∃ r : Case α, MatchesFiling f r ∧ r.ratio.length ≤ k ∧
      (∃ i, A i) ∧ ∀ i, A i → r ∈ D i) :
    UniformWinsWithin k remaining.length A D P q s := by
  induction n generalizing A D remaining with
  | zero => exact terminal_at win _
  | succ n ih =>
    rcases win with done | ⟨f,hf,adm,play,next⟩
    · exact terminal_at done _
    · by_cases fresh : f ∈ remaining
      · rw [erase_length fresh]
        refine Or.inr ⟨f,sub fresh,adm,play,?_⟩
        intro r possible
        apply ih (next r possible) (remaining.erase f) (fun _ hx ↦ sub (List.mem_of_mem_erase hx))
        intro g hg gone
        obtain ⟨i,hi⟩ := possible
        by_cases same : g = f
        · subst g
          exact ⟨r,hi.2.1.1,hi.2.2,⟨i,hi⟩,fun _ _ ↦ List.mem_cons_self⟩
        · obtain ⟨t,hm,cap,_,all⟩ := visited g hg (fun h ↦ gone (erase_keep same h))
          exact ⟨t,hm,cap,⟨i,hi⟩,fun j hj ↦ List.mem_cons_of_mem _ (all j hj.1)⟩
      · obtain ⟨r,hm,cap,⟨i,hi⟩,old⟩ := visited f hf fresh
        have replay j (hj : A j) := replay_visited (old j hj) hm cap (play j hj)
        have child := next r ⟨i,hi,replay i hi⟩
        apply ih (A := A) (D := D) _ remaining sub visited
        apply transfer (B := A) (fun j ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h,replay j h⟩⟩) _ child
        intro j hj x
        exact ⟨fun h ↦ (List.mem_cons.mp h).elim (fun eq ↦ eq ▸ old j hj.1) id,
          List.mem_cons_of_mem _⟩

/-- Each branch needs at most as many filings as the pool has distinct entries. -/
theorem epistemic_no_refiling {k h q s} {alive : ι → Prop} {docket : ι → CaseBase α}
    {pool : List (Filing α)} (win : UniformWinsWithin k h alive docket pool q s) :
    UniformWinsWithin k pool.eraseDups.length alive docket pool q s :=
  normalize win _ (fun _ hx ↦ List.mem_eraseDups.mp hx)
    (fun _ hx hn ↦ False.elim (hn (List.mem_eraseDups.mpr hx)))

omit [DecidableEq α] in
/-- A court invariant need preserve just one possible public branch for each playable move. -/
theorem epistemic_all_horizon_defense {k P q s}
    {I : (ι → Prop) → (ι → CaseBase α) → Prop}
    (blocks : ∀ A D, I A D → ¬ ∀ i, A i → ParaForced (D i) q s)
    (step : ∀ A D, I A D → ∀ f ∈ P, AdmissibleFiling f →
      (∀ i, A i → ∃ r, LegalReplyBounded k (D i) f r) →
      ∃ r, (∃ i, After k A D f r i) ∧ I (After k A D f r) (fun i ↦ r :: D i))
    {A D} (initial : I A D) (n : Nat) : ¬ UniformWinsWithin k n A D P q s := by
  induction n generalizing A D with
  | zero => exact blocks A D initial
  | succ n ih =>
    rintro (done | ⟨f,hf,adm,play,next⟩)
    · exact blocks A D initial done
    · obtain ⟨r,possible,safe⟩ := step A D initial f hf adm play
      exact ih safe (next r possible)


private def legalBit (k : Nat) (B : CaseBase α) (f : Filing α) (r : Case α) : Bool :=
  decide (r.name = f.id ∧ r.facts = f.scenario ∧ r.ratio.length ≤ k) && isConsistent (r :: B)

private theorem legalBit_iff {k B f} {r : Case α} : legalBit k B f r ↔ LegalReplyBounded k B f r := by
  simp only [legalBit, Bool.and_eq_true, decide_eq_true_eq, isConsistent, Consistent,
    inconsistent_iff_pairwise_conflict, LegalReplyBounded, LegalReply, Permissible, MatchesFiling]
  simp [and_assoc, and_left_comm, and_comm]

private def finiteGame (k : Nat) (P : List (Filing α)) (q : Scenario α) (s : Side) :
    Nat → List ι → (ι → CaseBase α) → Bool
  | n,W,D => W.all (fun i ↦ decide (ParaForced (D i) q s)) || match n with
    | 0 => false
    | n+1 => P.any fun f ↦
      !((f.scenario.forSide .plaintiff).isEmpty || (f.scenario.forSide .defendant).isEmpty) &&
      W.all (fun i ↦ !(BoundedSearch.replies k (D i) f).isEmpty) &&
      (W.flatMap (fun i ↦ BoundedSearch.replies k (D i) f)).all (fun r ↦
        finiteGame k P q s n (W.filter fun i ↦ legalBit k (D i) f r) (fun i ↦ r :: D i))

private theorem finite_correct {k P q s n} {W : List ι} {A : ι → Prop}
    {D : ι → CaseBase α} (live : ∀ i, i ∈ W ↔ A i) :
    finiteGame k P q s n W D ↔ UniformWinsWithin k n A D P q s := by
  induction n generalizing W A D with
  | zero => simp [finiteGame, UniformWinsWithin, live]
  | succ n ih =>
    simp only [finiteGame, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, live,
      UniformWinsWithin]
    apply or_congr_right
    simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      List.isEmpty_eq_false_iff, List.all_eq_true, List.mem_flatMap, BoundedSearch.replies_exact, live]
    have branch (f : Filing α) (r : Case α) i :
        i ∈ W.filter (fun j ↦ legalBit k (D j) f r) ↔ After k A D f r i := by
      simp only [List.mem_filter, live, legalBit_iff, After]
    constructor
    · rintro ⟨f,hf,⟨⟨p,d⟩,play⟩,next⟩
      refine ⟨f,hf,(fun t ↦ by cases t <;> assumption),?_,?_⟩
      · intro i hi
        obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ (play i hi)
        exact ⟨r,BoundedSearch.replies_exact.mp hr⟩
      · intro r possible
        exact (ih (branch f r)).mp (next r possible)
    · rintro ⟨f,hf,adm,play,next⟩
      refine ⟨f,hf,⟨⟨adm _,adm _⟩,?_⟩,?_⟩
      · intro i hi empty
        obtain ⟨r,hr⟩ := play i hi
        exact List.not_mem_nil (empty ▸ BoundedSearch.replies_exact.mpr hr)
      · intro r possible
        exact (ih (branch f r)).mpr (next r possible)

section
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Capture

private abbrev atom (i : Nat) (s : Side) : Factor Nat := ⟨i,s⟩

private def single (facts : Scenario Nat) (x : Factor Nat) (hx : x ∈ facts) : Case Nat where
  name := String.ofList []
  facts := facts
  ratio := [x]
  outcome := x.side
  ratio_nonempty := by simp
  ratio_in_facts := by simpa [SubFactors] using hx
  ratio_polarity := by simp

/-- The target factors are shared by the two capture filings. The probe uses disjoint factors. -/
def target : Scenario Nat := [atom 0 .plaintiff, atom 0 .defendant]

private def filing (i : Nat) : Filing Nat :=
  let j := if i = 2 then 1 else 0
  ⟨String.ofList [], [atom j .plaintiff, atom j .defendant,
    atom (10+2*i) .plaintiff, atom (11+2*i) .plaintiff,
    atom (10+2*i) .defendant, atom (11+2*i) .defendant]⟩

def pool := [filing 0, filing 1]
def probe := filing 2
def opposing := single target (atom 0 .defendant) (by decide)

private def guard (w : Bool) (i : Nat) (s : Side) (b : Bool) : Case Nat :=
  let j := if i = 2 then 1 else 0
  let side := if i = (if w then 1 else 0) ∨ (i = 2 ∧ w = false) then Side.plaintiff else .defendant
  let pin := atom (10+2*i+b.toNat) s
  let cross := atom (10+2*i+(if s = .plaintiff then b else !b).toNat) s.flip
  single (pin :: cross :: (if s.flip = side then [] else [atom j s.flip])) pin List.mem_cons_self

/-- All authored guard ratios have width one. -/
def docket (w : Bool) : CaseBase Nat :=
  [0,1,2].flatMap fun i ↦
    [guard w i .plaintiff false, guard w i .plaintiff true,
     guard w i .defendant false, guard w i .defendant true]

private theorem both (w : Bool) : w ∈ [false,true] ↔ True := by cases w <;> decide

private theorem finite_check {n P} :
    finiteGame 1 P target .plaintiff n [false,true] docket ↔
      UniformWinsWithin 1 n (fun _ ↦ True) docket P target .plaintiff :=
  finite_correct both

end Capture

end

open Capture in
/-- Two individually winning readings have a jointly consistent union even with the
opposing target witness. Both filings are playable everywhere; no uniform horizon suffices. -/
theorem epistemic_capture_impossibility_separation :
    opposing.facts = target ∧ opposing.outcome = .defendant ∧ opposing.ratio.length = 1 ∧
    Consistent (opposing :: (docket false ++ docket true)) ∧
    (∀ w, ∀ c ∈ docket w, c.ratio.length = 1) ∧
    pool.length = 2 ∧ pool.Nodup ∧
    (∀ w, ∀ f ∈ pool, AdmissibleFiling f ∧ ∃ r, LegalReplyBounded 1 (docket w) f r) ∧
    (∀ w, Win 1 1 pool (docket w) target .plaintiff) ∧
    ∀ n, ¬ UniformWinsWithin 1 n (fun _ ↦ True) docket pool target .plaintiff := by
  refine ⟨rfl,rfl,rfl,?_,?_,rfl,by decide,?_,?_,?_⟩
  · intro bad
    exact (by decide : ¬ ∃ a ∈ opposing :: (docket false ++ docket true),
      ∃ b ∈ opposing :: (docket false ++ docket true), PairwiseConflict a b)
      ((inconsistent_iff_pairwise_conflict _).mp bad)
  · intro w
    cases w <;> decide
  · intro w f hf
    have h : ∀ f ∈ pool, (f.scenario.forSide .plaintiff ≠ [] ∧ f.scenario.forSide .defendant ≠ []) ∧
        BoundedSearch.replies 1 (docket w) f ≠ [] := by cases w <;> decide
    obtain ⟨⟨a,b⟩,play⟩ := h f hf
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ play
    exact ⟨fun s ↦ by cases s <;> assumption, r, BoundedSearch.replies_exact.mp hr⟩
  · intro w
    apply (BoundedSearch.search_correct ..).mp
    cases w <;> decide
  · intro n win
    have short := Capture.finite_check.mpr (epistemic_no_refiling win)
    exact (by decide : ¬ finiteGame 1 pool target .plaintiff pool.eraseDups.length
      [false,true] docket) short

open Capture in
/-- Adding the public, disjoint probe leaves individual capture at one round and
makes the uniform deadline exactly two. -/
theorem epistemic_horizon_penalty :
    probe ∉ pool ∧ AdmissibleFiling probe ∧
    (∀ w, ¬ Win 1 0 (probe :: pool) (docket w) target .plaintiff) ∧
    (∀ w, Win 1 1 (probe :: pool) (docket w) target .plaintiff) ∧
    (¬ UniformWinsWithin 1 1 (fun _ ↦ True) docket (probe :: pool) target .plaintiff) ∧
    (UniformWinsWithin 1 2 (fun _ ↦ True) docket (probe :: pool) target .plaintiff) ∧
    (∀ w, ∃ r, LegalReplyBounded 1 (docket w) probe r) ∧
    (∀ r, (∃ w, LegalReplyBounded 1 (docket w) probe r) →
      UniformWinsWithin 1 1 (After 1 (fun _ ↦ True) docket probe r)
        (fun w ↦ r :: docket w) pool target .plaintiff) := by
  refine ⟨by decide, (fun s ↦ by cases s <;> decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    change ¬ ParaForced _ _ _
    cases w <;> decide
  · intro w
    apply (BoundedSearch.search_correct ..).mp
    cases w <;> decide
  · exact fun h ↦ (by decide : ¬ finiteGame 1 (probe :: pool) target .plaintiff 1
      [false,true] docket) (Capture.finite_check.mpr h)
  · apply Capture.finite_check.mp
    decide
  · intro w
    have ne : BoundedSearch.replies 1 (docket w) probe ≠ [] := by cases w <;> decide
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ ne
    exact ⟨r,BoundedSearch.replies_exact.mp hr⟩
  · rintro r ⟨w,hw⟩
    let W := [false,true].filter fun j ↦ legalBit 1 (docket j) probe r
    apply (finite_correct (W := W) (fun i ↦ by
      simp only [W, List.mem_filter, legalBit_iff, Capture.both, After])).mp
    have ok : ∀ x ∈ ([false,true].flatMap fun j ↦ BoundedSearch.replies 1 (docket j) probe),
        finiteGame 1 pool target .plaintiff 1
          ([false,true].filter fun j ↦ legalBit 1 (docket j) probe x) (fun j ↦ x :: docket j) :=
      by decide
    exact ok r (List.mem_flatMap.mpr ⟨w,(Capture.both w).mpr trivial,BoundedSearch.replies_exact.mpr hw⟩)


open PostRulingWidth

/-- Each fixed follow-up introduces its own previously unseen defendant factor. -/
def followup (i : Nat) : Filing Nat :=
  ⟨Overlap.followup.id, ⟨i+3,.defendant⟩ :: Overlap.followup.scenario⟩

private abbrev marker (i : Nat) : Factor Nat := ⟨i+3,.defendant⟩

private theorem marker_absent {c : Case Nat} (small : ∀ x ∈ c.ratio, x.id ≤ 2) (i : Nat) :
    marker i ∉ c.ratio := by
  intro hm
  have h : i+3 ≤ 2 := small _ hm
  omega

private theorem old_small (a : Bool) :
    ∀ c ∈ Overlap.family.docket a, ∀ x ∈ c.ratio, x.id ≤ 2 := by cases a <;> decide

private theorem probe_small {r a} (h : Survives Overlap.family Overlap.probe 1 r a) :
    ∀ x ∈ r.ratio, x.id ≤ 2 := by
  intro x hx
  have mem := r.ratio_in_facts x hx
  rw [h.2.1.1.2] at mem
  exact (by decide : ∀ y ∈ Overlap.probe.scenario, y.id ≤ 2) x mem

private def refact (r : Case Nat) (S : Scenario Nat) (sub : SubFactors r.ratio S) : Case Nat :=
  { r with facts := S, ratio_in_facts := sub }

private theorem clear_marker {r c : Case Nat} {i} (small : ∀ x ∈ c.ratio, x.id ≤ 2)
    (sub : SubFactors r.ratio (marker i :: r.facts)) :
    PairwiseConflict (refact r (marker i :: r.facts) sub) c ↔ PairwiseConflict r c := by
  refine ⟨fun h ↦ ⟨h.1,h.2.1,?_⟩, fun h ↦ ⟨h.1,h.2.1,fun x hx ↦ List.mem_cons_of_mem _ (h.2.2 x hx)⟩⟩
  intro x hx
  exact (List.mem_cons.mp (h.2.2 x hx)).resolve_left (fun eq ↦ marker_absent small i (eq ▸ hx))

private def extendReply (i : Nat) (r : Case Nat) : Case Nat :=
  refact r (marker i :: r.facts) (fun x hx ↦ List.mem_cons_of_mem _ (r.ratio_in_facts x hx))

private theorem extended_legal {B k r} (i : Nat) (small : ∀ c ∈ B, ∀ x ∈ c.ratio, x.id ≤ 2)
    (hc : Consistent B) : LegalReplyBounded k B (followup i) (extendReply i r) ↔
      LegalReplyBounded k B Overlap.followup r := by
  simp only [LegalReplyBounded, LegalReply, MatchesFiling, Permissible, WidthOne.cons_iff hc,
    extendReply, refact, followup, List.cons.injEq, true_and]
  constructor <;> rintro ⟨⟨hm,safe⟩,cap⟩
  · exact ⟨⟨hm,fun c h bad ↦ safe c h ((clear_marker (small c h) _).mpr bad)⟩,cap⟩
  · exact ⟨⟨hm,fun c h bad ↦ safe c h ((clear_marker (small c h) _).mp bad)⟩,cap⟩

private theorem shorten {i} {x : Case Nat} (sx : x.outcome = .plaintiff)
    (hm : MatchesFiling (followup i) x) :
    ∃ y, y.outcome = .plaintiff ∧ extendReply i y = x := by
  have sub : SubFactors x.ratio Overlap.followup.scenario := by
    intro t ht
    have mem := x.ratio_in_facts t ht
    rw [hm.2] at mem
    apply (List.mem_cons.mp mem).resolve_left
    rintro rfl
    exact Side.noConfusion ((x.ratio_polarity _ ht).trans sx)
  refine ⟨refact x Overlap.followup.scenario sub,sx,?_⟩
  cases x with
  | mk name facts ratio side ne incl pol =>
    obtain ⟨_,eq⟩ := hm
    cases eq
    rfl

/-- Minimum common width for a prescribed plaintiff ruling across the live dockets. -/
def CommonPlaintiff (k : Nat) (A : ι → Prop) (D : ι → CaseBase Nat) (f : Filing Nat) : Prop :=
  ∃ x : Case Nat, x.outcome = .plaintiff ∧ ∀ i, A i → LegalReplyBounded k (D i) f x

private theorem before_marked (i k : Nat) :
    CommonPlaintiff k (fun a ↦ a ∈ Overlap.family.readings) Overlap.family.docket (followup i) ↔
    2 ≤ k := by
  rw [← Overlap.before_iff]
  constructor
  · rintro ⟨x,sx,ok⟩
    have seen := ok false (by decide)
    obtain ⟨y,sy,rfl⟩ := shorten sx seen.1.1
    exact ⟨y,sy,fun a ha ↦ (extended_legal i (old_small a) (Overlap.family.consistent a ha)).mp (ok a ha)⟩
  · rintro ⟨x,sx,ok⟩
    exact ⟨extendReply i x,sx,fun a ha ↦
      (extended_legal i (old_small a) (Overlap.family.consistent a ha)).mpr (ok a ha)⟩

private theorem after_marked {r} (possible : ∃ a, Survives Overlap.family Overlap.probe 1 r a)
    (i k : Nat) :
    CommonPlaintiff k (Survives Overlap.family Overlap.probe 1 r)
      (fun a ↦ r :: Overlap.family.docket a) (followup i) ↔ 1 ≤ k := by
  constructor
  · rintro ⟨x,_,all⟩
    obtain ⟨a,ha⟩ := possible
    have cap := (all a ha).2
    cases e : x.ratio with
    | nil => exact False.elim (x.ratio_nonempty e)
    | cons t ts => rw [e,List.length_cons] at cap; omega
  · intro cap
    obtain ⟨x,sx,all⟩ := (Overlap.every_branch_iff k r possible).mpr cap
    refine ⟨extendReply i x,sx,fun a ha ↦ (extended_legal i ?_ ha.2.1.2).mpr (all a ha).2⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | h
    · exact probe_small ha
    · exact old_small a c h

private theorem serial_legal {B H : CaseBase Nat} {f x} (hx : LegalReplyBounded 1 B f x)
    (sx : x.outcome = .plaintiff) (ok : Consistent (H ++ B))
    (prior : ∀ t ∈ H, t.outcome = .plaintiff) : LegalReplyBounded 1 (H ++ B) f x := by
  refine ⟨⟨hx.1.1,(WidthOne.cons_iff ok x).mpr ?_⟩,hx.2⟩
  intro c hc conf
  rcases List.mem_append.mp hc with hist | old
  · have opp := conf.1
    rw [sx,prior c hist] at opp
    contradiction
  · exact hx.1.2 ((inconsistent_iff_pairwise_conflict _).mpr
      ⟨x,List.mem_cons_self,c,List.mem_cons_of_mem _ old,conf⟩)

/-- Compare with pricing each prescribed filing at its initial common width.
The width-one witnesses can also follow any legal plaintiff-only prefix. -/
theorem amortized_probe_savings (N : Nat) :
    let fs := (List.range N).map followup
    fs.length = N ∧ fs.Nodup ∧
    (∀ f ∈ fs, AdmissibleFiling f ∧ f ≠ Overlap.probe ∧
      ∀ k, CommonPlaintiff k (fun a ↦ a ∈ Overlap.family.readings) Overlap.family.docket f ↔ 2 ≤ k) ∧
    (∀ a s, Survives Overlap.family Overlap.probe 1 (Overlap.unitRuling 1 s a) a) ∧
    (∀ r, (∃ a, Survives Overlap.family Overlap.probe 1 r a) → ∀ f ∈ fs,
      (∀ k, CommonPlaintiff k (Survives Overlap.family Overlap.probe 1 r)
        (fun a ↦ r :: Overlap.family.docket a) f ↔ 1 ≤ k) ∧
      ∃ x : Case Nat, x.outcome = .plaintiff ∧ ∀ a, Survives Overlap.family Overlap.probe 1 r a →
        ∀ H : CaseBase Nat, Consistent (H ++ r :: Overlap.family.docket a) →
          (∀ t ∈ H, t.outcome = .plaintiff) →
          LegalReplyBounded 1 (H ++ r :: Overlap.family.docket a) f x) ∧
    (2 ≤ N → 1 + N < 2 * N) := by
  dsimp only
  refine ⟨by simp,?_,?_,Overlap.four_probe_replies,?_,by omega⟩
  · apply List.Pairwise.map _ _ (FiniteCapacity.distinct_range N)
    intro a b ne eq
    have h := congrArg (fun f : Filing Nat ↦ (f.scenario.head?).map Factor.id) eq
    change some (a+3) = some (b+3) at h
    exact ne (by simpa using h)
  · intro f hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    refine ⟨?_,?_,before_marked i⟩
    · intro s
      cases s <;> intro empty <;> cases empty
    · intro eq
      have h := congrArg (fun f : Filing Nat ↦ f.scenario.length) eq
      exact (by decide : 5 ≠ 4) h
  · intro r possible f hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    obtain ⟨x,sx,hx⟩ := (after_marked possible i 1).mpr (Nat.le_refl 1)
    exact ⟨after_marked possible i, x,sx,fun a ha _ ↦ serial_legal (hx a ha) sx⟩


namespace Defense

def filing : Filing Nat := ⟨String.ofList [], Capture.target⟩

private def extra : Case Nat := Capture.single [⟨5,.plaintiff⟩] ⟨5,.plaintiff⟩ (by decide)
def docket (w : Bool) : CaseBase Nat := if w then [extra] else []

private def plaintiff : Case Nat := Capture.single Capture.target ⟨0,.plaintiff⟩ (by decide)

private theorem both_legal (w : Bool) :
    LegalReplyBounded 1 (docket w) filing plaintiff ∧
      LegalReplyBounded 1 (docket w) filing Capture.opposing := by
  rw [← legalBit_iff, ← legalBit_iff]
  cases w <;> decide

private theorem ghost_again {B : CaseBase Nat} (safe : Consistent (Capture.opposing :: B)) :
    Consistent (Capture.opposing :: Capture.opposing :: B) := by
  apply (WidthOne.cons_iff safe _).mpr
  intro c hc
  rcases List.mem_cons.mp hc with rfl | mem
  · exact fun conflict ↦ Side.noConfusion conflict.1
  · exact (fun conflict ↦ safe ((inconsistent_iff_pairwise_conflict _).mpr
      ⟨_,List.mem_cons_self,_,List.mem_cons_of_mem _ mem,conflict⟩))

private def invariant (A : Bool → Prop) (D : Bool → CaseBase Nat) : Prop :=
  A false ∧ A true ∧ ∀ w, Consistent (Capture.opposing :: D w)

/-- Both readings remain possible under the same defensive ruling at every step.
Initially the other side can also answer in both dockets. -/
theorem two_reading_ghost_defense :
    docket false ≠ docket true ∧ AdmissibleFiling filing ∧
    Capture.opposing.facts = filing.scenario ∧ Capture.opposing.outcome = .defendant ∧
    (∀ w s, ∃ r : Case Nat, r.outcome = s ∧ LegalReplyBounded 1 (docket w) filing r) ∧
    ∀ n, ¬ UniformWinsWithin 1 n (fun _ ↦ True) docket [filing] filing.scenario .plaintiff := by
  refine ⟨by intro h; have := congrArg List.length h; contradiction,
    (fun s ↦ by cases s <;> decide), rfl, rfl, ?_, ?_⟩
  · intro w s
    cases s with
    | plaintiff => exact ⟨plaintiff,rfl,(both_legal w).1⟩
    | defendant => exact ⟨Capture.opposing,rfl,(both_legal w).2⟩
  · intro n
    apply epistemic_all_horizon_defense (I := invariant) _ _ _ n
    · intro A D inv win
      exact all_horizon_court_defense (d := Capture.opposing) (s := .plaintiff) rfl rfl
        (inv.2.2 false) [] 0 (win false inv.1)
    · intro A D inv f hf _ _
      obtain rfl := List.mem_singleton.mp hf
      have legal w : LegalReplyBounded 1 (D w) filing Capture.opposing :=
        ⟨⟨⟨rfl,rfl⟩,inv.2.2 w⟩,Nat.le_refl 1⟩
      exact ⟨Capture.opposing, ⟨false,inv.1,legal false⟩, ⟨inv.1,legal false⟩,
        ⟨inv.2.1,legal true⟩,fun w ↦ ghost_again (inv.2.2 w)⟩
    · exact ⟨trivial,trivial,fun w ↦ (both_legal w).2.1.2⟩

end Defense

end PrecedentLean.EpistemicGames
