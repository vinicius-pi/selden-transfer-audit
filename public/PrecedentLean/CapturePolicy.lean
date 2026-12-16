import PrecedentLean.ComplexityBounds

namespace PrecedentLean.CapturePolicy
deriving instance DecidableEq for Case

open PrecedentGames BoundedWidthGames BoundedSearch EpistemicGames

variable {α ι : Type} [DecidableEq α]

def reachable (k : Nat) (W : List ι) (D : ι → CaseBase α) (f : Filing α) :=
  W.flatMap fun i => replies k (D i) f

def survivors (k : Nat) (W : List ι) (D : ι → CaseBase α) (f : Filing α) (r : Case α) :=
  W.filter fun i => (replies k (D i) f).contains r

theorem reachable_exact {k W D f} {r : Case α} :
    r ∈ reachable k (ι := ι) W D f ↔ ∃ i, After k (· ∈ W) D f r i := by
  simp [reachable, After, List.mem_flatMap, replies_exact]

theorem survivors_exact {k W D f r} {i : ι} :
    i ∈ survivors k W D f (r : Case α) ↔ After k (· ∈ W) D f r i := by
  simp [survivors, After, replies_exact]

def admissible (f : Filing α) : Bool :=
  !((f.scenario.forSide .plaintiff).isEmpty || (f.scenario.forSide .defendant).isEmpty)

omit [DecidableEq α] in
theorem admissible_exact (f : Filing α) : admissible f = true ↔ AdmissibleFiling f := by
  simp only [admissible, Bool.not_eq_true', Bool.or_eq_false_iff, List.isEmpty_eq_false_iff]
  exact ⟨fun ⟨p,d⟩ s => by cases s <;> assumption, fun h => ⟨h _,h _⟩⟩

def playable (k : Nat) (W : List ι) (D : ι → CaseBase α) (f : Filing α) : Bool :=
  W.all fun i => !(replies k (D i) f).isEmpty

theorem playable_exact {k W D f} :
    playable k (ι := ι) W D (f : Filing α) = true ↔ ∀ i ∈ W, ∃ r, LegalReplyBounded k (D i) f r := by
  simp only [playable, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · intro h i hi
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ (h i hi)
    exact ⟨r,replies_exact.mp hr⟩
  · rintro h i hi eq
    obtain ⟨r,hr⟩ := h i hi
    exact List.not_mem_nil (eq ▸ replies_exact.mpr hr)

def terminal (W : List ι) (D : ι → CaseBase α) (q : Scenario α) (s : Side) : Bool :=
  W.all fun i => decide (ParaForced (D i) q s)

def search (k : Nat) (P : List (Filing α)) (q : Scenario α) (s : Side) :
    Nat → List ι → (ι → CaseBase α) → Bool
  | 0, W, D => terminal W D q s
  | n+1, W, D => terminal W D q s || P.any fun f =>
    admissible f && playable k W D f && (reachable k W D f).all fun r =>
      search k P q s n (survivors k W D f r) (fun i => r :: D i)

theorem search_exact (k : Nat) (P : List (Filing α)) (q : Scenario α) (s : Side) (n : Nat)
    (W : List ι) (D : ι → CaseBase α) :
    search k P q s n W D = true ↔ UniformWinsWithin k n (· ∈ W) D P q s := by
  induction n generalizing W D with
  | zero => simp [search, terminal, UniformWinsWithin]
  | succ n ih =>
    simp only [search, UniformWinsWithin, Bool.or_eq_true, terminal, List.all_eq_true,
      decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, admissible_exact,
      playable_exact, reachable_exact, ih]
    have after f r : (fun i => i ∈ survivors k W D f r) = After k (· ∈ W) D f r :=
      funext fun _ => propext survivors_exact
    simp only [after, and_assoc]

theorem all_horizons (k : Nat) (P : List (Filing α)) (q : Scenario α) (s : Side)
    (W : List ι) (D : ι → CaseBase α) :
    search k P q s (ComplexityBounds.extDedup P).length W D = true ↔
      ∃ n, UniformWinsWithin k n (· ∈ W) D P q s :=
  ⟨fun h => ⟨_,(search_exact ..).mp h⟩,
   fun ⟨_,h⟩ => (search_exact ..).mpr (ComplexityBounds.uniform_ext_horizon h)⟩
/-- At positive depth a certificate lists filings, observations and smaller certificates.
Winning certificates can keep one successful filing; refutations can keep one adverse
observation per playable filing. Terminal states need no children. -/
@[reducible] def Advice (α : Type) : Nat → Type
  | 0 => Unit
  | n+1 => List (Filing α × List (Case α × Advice α n))

abbrev Row (α : Type) (n : Nat) := Filing α × List (Case α × Advice α n)

def listed (a : List (Row α n)) (f : Filing α) (r : Case α) (child : Advice α n → Bool) : Bool :=
  a.any fun row => f == row.1 && row.2.any fun col => r == col.1 && child col.2

theorem listed_exact {a : List (Row α n)} {f r child} : listed a f r child = true ↔
    ∃ row ∈ a, f = row.1 ∧ ∃ col ∈ row.2, r = col.1 ∧ child col.2 = true := by
  simp [listed]

def check (k : Nat) (P : List (Filing α)) (q : Scenario α) (s : Side) (v : Bool) :
    (n : Nat) → List ι → (ι → CaseBase α) → Advice α n → Bool
  | 0, W, D, _ => terminal W D q s == v
  | n+1, W, D, a =>
    let good f := admissible f && playable k W D f
    let child f r c := check k P q s v n (survivors k W D f r) (fun i => r :: D i) c
    if v then terminal W D q s || P.any fun f =>
      good f && (reachable k W D f).all (fun r => listed a f r (child f r))
    else !terminal W D q s && P.all fun f =>
      !good f || (reachable k W D f).any (fun r => listed a f r (child f r))

/-- A finite full certificate usable with either polarity. -/
def tree (k : Nat) (P : List (Filing α)) :
    (n : Nat) → List ι → (ι → CaseBase α) → Advice α n
  | 0, _, _ => ()
  | n+1, W, D => P.map fun f => (f,(reachable k W D f).map fun r =>
      (r, tree k P n (survivors k W D f r) (fun i => r :: D i)))

theorem check_sound (k : Nat) (P : List (Filing α)) (q : Scenario α) (s : Side)
    (v : Bool) (n : Nat) (W : List ι) (D : ι → CaseBase α) (a : Advice α n)
    (ok : check k P q s v n W D a = true) : search k P q s n W D = v := by
  induction n generalizing W D with
  | zero => simpa [check, search] using ok
  | succ n ih =>
    cases v with
    | true =>
      simp only [check, ↓reduceIte, Bool.or_eq_true, List.any_eq_true,
        Bool.and_eq_true, List.all_eq_true] at ok
      simp only [search, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.all_eq_true]
      rcases ok with done | ⟨f,hf,good,branches⟩
      · exact .inl done
      · refine .inr ⟨f,hf,good,fun r hr => ?_⟩
        obtain ⟨⟨_,cs⟩,_,_,⟨_,c⟩,_,_,hc⟩ := listed_exact.mp (branches r hr)
        exact ih _ _ c hc
    | false =>
      simp only [check, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true, List.any_eq_true] at ok
      simp only [search, Bool.or_eq_false_iff, List.any_eq_false]
      refine ⟨ok.1,fun f hf good => ?_⟩
      simp only [Bool.and_eq_true] at good
      obtain ⟨⟨adm,play⟩,all⟩ := good
      rcases ok.2 f hf with bad | ⟨r,hr,w⟩
      · simp [adm,play] at bad
      · obtain ⟨⟨_,cs⟩,_,_,⟨_,c⟩,_,_,hc⟩ := listed_exact.mp w
        have x := List.all_eq_true.mp all r hr
        rw [ih _ _ c hc] at x
        contradiction

private theorem failed_branch {β : Type} (xs : List β) (p : β → Bool) (h : xs.all p = false) :
    ∃ x ∈ xs, p x = false := by
  induction xs with
  | nil => nomatch h
  | cons x xs ih =>
    cases px : p x with
    | false => exact ⟨x,List.mem_cons_self,px⟩
    | true =>
      obtain ⟨y,hy,py⟩ := ih (by simpa only [List.all_cons,px,Bool.true_and] using h)
      exact ⟨y,List.mem_cons_of_mem _ hy,py⟩

theorem tree_complete (k : Nat) (P : List (Filing α)) (q : Scenario α) (s : Side)
    (n : Nat) (W : List ι) (D : ι → CaseBase α) (v : Bool)
    (result : search k P q s n W D = v) :
    check k P q s v n W D (tree k P n W D) = true := by
  induction n generalizing W D v with
  | zero => simp [check, ← result,search]
  | succ n ih =>
    have entry (f : Filing α) (hf : f ∈ P) (r : Case α) (hr : r ∈ reachable k W D f)
        (h : search k P q s n (survivors k W D f r) (fun i => r :: D i) = v) :
        ∃ row ∈ (tree k P (n+1) W D : List (Row α n)), f = row.1 ∧ ∃ col ∈ row.2, r = col.1 ∧
          check k P q s v n (survivors k W D f r) (fun i => r :: D i) col.2 = true := by
      refine ⟨_,List.mem_map_of_mem hf,rfl,_,List.mem_map_of_mem hr,rfl,ih _ _ _ h⟩
    cases v with
    | true =>
      simp only [search, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.all_eq_true] at result
      simp only [check, ↓reduceIte, Bool.or_eq_true, List.any_eq_true,
        Bool.and_eq_true, List.all_eq_true, listed_exact]
      rcases result with done | ⟨f,hf,good,h⟩
      · exact .inl done
      · exact .inr ⟨f,hf,good,fun r hr => entry f hf r hr (h r hr)⟩
    | false =>
      simp only [search, Bool.or_eq_false_iff, List.any_eq_false] at result
      simp only [check, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true, List.any_eq_true, listed_exact]
      refine ⟨result.1,fun f hf => ?_⟩
      cases good : admissible f && playable k W D f with
      | false => exact .inl rfl
      | true =>
        have b := result.2 f hf
        rw [good,Bool.true_and] at b
        obtain ⟨r,hr,h⟩ := failed_branch _ _ (Bool.eq_false_iff.mpr b)
        exact .inr ⟨r,hr,entry f hf r hr h⟩

private theorem tail_consistent {r : Case α} {D} (h : Consistent (r::D)) : Consistent D := by
  intro bad
  obtain ⟨x,hx,y,hy,hxy⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
  exact h ((inconsistent_iff_pairwise_conflict _).mpr
    ⟨x,List.mem_cons_of_mem _ hx,y,List.mem_cons_of_mem _ hy,hxy⟩)

theorem goal_update {r : Case α} {D} (h : Consistent (r::D)) (q : Scenario α) (s : Side) :
    ParaForced (r::D) q s ↔ ParaForced D q s ∨ Supports r q s := by
  rw [paraForced_conservative_extension _ h, paraForced_conservative_extension _ (tail_consistent h)]
  change (∃ c ∈ r::D, Supports c q s) ↔ (∃ c ∈ D, Supports c q s) ∨ Supports r q s
  simp [or_comm]

omit [DecidableEq α] in
private theorem clash_swap {x y : Case α} (h : PairwiseConflict x y) : PairwiseConflict y x :=
  ⟨by rw [h.1,Side.flip_flip],h.2.2,h.2.1⟩

theorem menu_update {r t : Case α} {D f k} (h : Consistent (r::D)) :
    LegalReplyBounded k (r::D) f t ↔ LegalReplyBounded k D f t ∧ ¬PairwiseConflict t r := by
  have iff : Consistent (t::r::D) ↔ Consistent (t::D) ∧ ¬PairwiseConflict t r := by
    have test (B : CaseBase α) : Consistent B ↔ ∀ x ∈ B, ∀ y ∈ B, ¬ PairwiseConflict x y := by
      simp [Consistent,inconsistent_iff_pairwise_conflict]
    simp only [test,List.forall_mem_cons] at h ⊢
    constructor
    · rintro ⟨⟨tt,tr,tb⟩,⟨_,_,_⟩,b⟩
      exact ⟨⟨⟨tt,tb⟩,fun x hx => ⟨(b x hx).1,(b x hx).2.2⟩⟩,tr⟩
    · rintro ⟨⟨⟨tt,tb⟩,b⟩,tr⟩
      exact ⟨⟨tt,tr,tb⟩,⟨fun bad => tr (clash_swap bad),h.1⟩,
        fun x hx => ⟨(b x hx).1,h.2 x hx⟩⟩
  simp only [LegalReplyBounded,LegalReply,Permissible,iff]
  exact ⟨fun ⟨⟨hm,hc,ok⟩,cap⟩ => ⟨⟨⟨hm,hc⟩,cap⟩,ok⟩,
    fun ⟨⟨⟨hm,hc⟩,cap⟩,ok⟩ => ⟨⟨hm,hc,ok⟩,cap⟩⟩

/-- Fixed pool, cap, target and side. The profile records literal legal menus and the goal bit. -/
structure SameProfile (k : Nat) (P : List (Filing α)) (q : Scenario α) (s : Side)
    (D E : CaseBase α) : Prop where
  goal : ParaForced D q s ↔ ParaForced E q s
  menu : ∀ f ∈ P, ∀ t, LegalReplyBounded k D f t ↔ LegalReplyBounded k E f t

theorem profile_step {k P q s D E} (same : SameProfile k P q s D E)
    {f : Filing α} {r} (hf : f ∈ P) (legal : LegalReplyBounded k D f r) :
    SameProfile k P q s (r::D) (r::E) := by
  have other := (same.menu f hf r).mp legal
  exact ⟨(goal_update legal.1.2 q s).trans
    ((or_congr_left same.goal).trans (goal_update other.1.2 q s).symm),
    fun g _ t => (menu_update legal.1.2).trans
      ((and_congr_left (fun _ => same.menu g ‹g ∈ P› t)).trans (menu_update other.1.2).symm)⟩

theorem profile_transfer {k P q s} (n : Nat) {A A' : ι → Prop} {D E : ι → CaseBase α}
    (live : ∀ i, A i ↔ A' i) (p : ∀ i, A i → SameProfile k P q s (D i) (E i))
    (win : UniformWinsWithin k n A D P q s) : UniformWinsWithin k n A' E P q s := by
  induction n generalizing A A' D E with
  | zero => exact fun i hi => (p i ((live i).mpr hi)).goal.mp (win i ((live i).mpr hi))
  | succ n ih =>
    rcases win with done | ⟨f,hf,adm,play,next⟩
    · exact .inl fun i hi => (p i ((live i).mpr hi)).goal.mp (done i ((live i).mpr hi))
    · have after r i : After k A D f r i ↔ After k A' E f r i :=
        ⟨fun h => ⟨(live i).mp h.1,((p i h.1).menu f hf r).mp h.2⟩,fun h =>
           ⟨(live i).mpr h.1,((p i ((live i).mpr h.1)).menu f hf r).mpr h.2⟩⟩
      refine .inr ⟨f,hf,adm,fun i hi => ?_,fun r possible => ?_⟩
      · obtain ⟨r,hr⟩ := play i ((live i).mpr hi)
        exact ⟨r,((p i ((live i).mpr hi)).menu f hf r).mp hr⟩
      · obtain ⟨i,hi⟩ := possible
        exact ih (after r) (fun j h => profile_step (p j h.1) hf h.2)
          (next r ⟨i,(after r i).mpr hi⟩)

theorem profile_game_iff {k P q s n} {A A' : ι → Prop} {D E : ι → CaseBase α}
    (live : ∀ i, A i ↔ A' i) (p : ∀ i, A i → SameProfile k P q s (D i) (E i)) :
    UniformWinsWithin k n A D P q s ↔ UniformWinsWithin k n A' E P q s :=
  ⟨profile_transfer n live p,profile_transfer n (fun i => (live i).symm) (fun i h =>
     let a := p i ((live i).mpr h)
     ⟨a.goal.symm,fun f hf r => (a.menu f hf r).symm⟩)⟩

namespace MenuControl

private abbrev p : Factor Nat := ⟨0,.plaintiff⟩
private abbrev d0 : Factor Nat := ⟨0,.defendant⟩
private abbrev d1 : Factor Nat := ⟨1,.defendant⟩
private def a : Case Nat := ⟨"",[p,d0],[p],.plaintiff,by decide,by decide,by decide⟩
private def b : Case Nat := ⟨"",[p,d1],[p],.plaintiff,by decide,by decide,by decide⟩
private def c : Case Nat := ⟨"",[p,d0,d1],[p],.plaintiff,by decide,by decide,by decide⟩
def small := [a,b]
def large := c :: small
def target := [p,d0,d1]

private theorem small_clash {t : Case Nat} (cap : t.ratio.length ≤ 1)
    (h : PairwiseConflict t c) : PairwiseConflict t a ∨ PairwiseConflict t b := by
  obtain ⟨out,sub,has⟩ := h
  have factor : p ∈ t.facts := has _ (by decide)
  have hs : t.ratio ≠ [] := t.ratio_nonempty
  match e : t.ratio with
  | [] => exact False.elim (hs e)
  | x::xs =>
    have z : xs = [] := by
      rw [e,List.length_cons] at cap
      exact List.length_eq_zero_iff.mp (by omega)
    subst xs
    have mem : x ∈ t.ratio := e ▸ List.mem_cons_self
    have inC := sub x mem
    have opp := t.ratio_polarity x mem
    simp only [c,List.mem_cons,List.not_mem_nil,or_false] at inC
    obtain rfl | rfl | rfl := inC
    · rw [out] at opp
      contradiction
    · left
      exact ⟨out,by rw [e]; decide,fun _ hy => (List.mem_singleton.mp hy) ▸ factor⟩
    · right
      exact ⟨out,by rw [e]; decide,fun y hy => (List.mem_singleton.mp hy) ▸ factor⟩

/-- The legal menus agree for every filing, even outside a fixed test pool. -/
theorem same_menus (f : Filing Nat) (t : Case Nat) :
    LegalReplyBounded 1 small f t ↔ LegalReplyBounded 1 large f t := by
  have safe : Consistent large := by
    rw [Consistent,inconsistent_iff_pairwise_conflict]
    decide
  rw [large,menu_update safe]
  refine ⟨fun ok => ⟨ok,fun clash => ?_⟩,And.left⟩
  rcases small_clash ok.2 clash with ha | hb
  · exact ok.1.2 ((inconsistent_iff_pairwise_conflict _).mpr
      ⟨t,List.mem_cons_self,a,List.mem_cons_of_mem _ (by simp [small]),ha⟩)
  · exact ok.1.2 ((inconsistent_iff_pairwise_conflict _).mpr
      ⟨t,List.mem_cons_self,b,List.mem_cons_of_mem _ (by simp [small]),hb⟩)

theorem goal_differs : ¬ParaForced small target .plaintiff ∧ ParaForced large target .plaintiff := by
  decide

end MenuControl

/-- Nonempty initial beliefs, a public outcome, and a finite certificate for that outcome. -/
def solve (k : Nat) (P : List (Filing α)) (q : Scenario α) (s : Side)
    (first : ι) (rest : List ι) (D : ι → CaseBase α) :=
  let n := (ComplexityBounds.extDedup P).length
  (search k P q s n (first::rest) D,tree k P n (first::rest) D)

theorem solve_checked (k : Nat) (P : List (Filing α)) (q : Scenario α) (s : Side)
    (first : ι) (rest : List ι) (D : ι → CaseBase α) :
    let (v,c) := solve k P q s first rest D
    check k P q s v (ComplexityBounds.extDedup P).length (first::rest) D c = true :=
  tree_complete _ _ _ _ _ _ _ _ rfl

theorem observed_nonempty {k W D f} {r : Case α} (h : r ∈ reachable k (ι := ι) W D f) :
    survivors k W D f r ≠ [] := by
  obtain ⟨i,hi⟩ := reachable_exact.mp h
  exact fun eq => List.not_mem_nil (eq ▸ survivors_exact.mpr hi)


end PrecedentLean.CapturePolicy
