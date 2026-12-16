import Generalize

/-! An all-horizon sufficient condition for literal strategy transfer.
    Record initial target satisfaction and feasible replies TOGETHER per
    reading. Agreement is set equality of those profiles, ignoring counts.
    No horizon bound, fixed width assumption or prespecified signal roles. -/
set_option warningAsError true

namespace SemanticProfile
open PrecedentLean Language PrecedentGames CapturePolicy BoundedSearch BoundedWidthGames

variable {α ι : Type} [DecidableEq α] (g : Game α)

def Match (d e : CaseBase α) : Prop :=
  (ParaForced d g.q g.s ↔ ParaForced e g.q g.s) ∧
  ∀ f ∈ g.P, ∀ r, r ∈ replies g.k d f ↔ r ∈ replies g.k e f

def sameRow (d e : CaseBase α) : Bool :=
  (decide (ParaForced d g.q g.s) == decide (ParaForced e g.q g.s)) &&
    g.P.all fun f ↦
      let a := replies g.k d f
      let b := replies g.k e f
      a.all b.contains && b.all a.contains

theorem sameRow_iff (d e : CaseBase α) : sameRow g d e = true ↔ Match g d e := by
  simp only [sameRow,Match,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem]
  refine and_congr ?_ ?_
  · rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  · constructor
    · intro h f hf r
      obtain ⟨a,b⟩ := h f hf
      exact ⟨a r,b r⟩
    · intro h f hf
      exact ⟨fun r ↦ (h f hf r).mp,fun r ↦ (h f hf r).mpr⟩

def Covers (x y : Position α ι) : Prop :=
  ∀ i ∈ x.W, ∃ j ∈ y.W, Match g (x.D i) (y.D j)

def Both (x y : Position α ι) : Prop := Covers g x y ∧ Covers g y x

def included (x y : Position α ι) : Bool :=
  x.W.all fun i ↦ y.W.any fun j ↦ sameRow g (x.D i) (y.D j)

theorem included_iff (x y : Position α ι) : included g x y = true ↔ Covers g x y := by
  simp only [included,Covers,List.all_eq_true,List.any_eq_true,sameRow_iff]

def equal (x y : Position α ι) : Bool := included g x y && included g y x

theorem equal_iff (x y : Position α ι) : equal g x y = true ↔ Both g x y := by
  simp only [equal,Both,Bool.and_eq_true,included_iff]

private theorem after_target {d : CaseBase α} (r : Case α) (ok : Consistent (r :: d)) :
    ParaForced (r :: d) g.q g.s ↔ Supports r g.q g.s ∨ ParaForced d g.q g.s := by
  rw [paraForced_conservative_extension _ ok]
  constructor
  · rintro ⟨a,ha,uses⟩
    rcases List.mem_cons.mp ha with rfl | mem
    · exact Or.inl uses
    · right
      refine ⟨a,mem,uses,?_⟩
      rintro ⟨b,hb,bad⟩
      exact ok ((inconsistent_iff_pairwise_conflict _).mpr
        ⟨a,List.mem_cons_of_mem _ mem,b,List.mem_cons_of_mem _ hb,bad⟩)
  · rintro (h | ⟨a,ha,h,_⟩)
    · exact ⟨r,List.mem_cons_self,h⟩
    · exact ⟨a,List.mem_cons_of_mem _ ha,h⟩

private theorem after_menu (d : CaseBase α) (f t : Filing α) (r s : Case α)
    (yes : r ∈ replies g.k d f) :
    s ∈ replies g.k (r::d) t ↔
      s ∈ replies g.k d t ∧ ¬ PairwiseConflict r s ∧ ¬ PairwiseConflict s r := by
  let x : Position α Unit := ⟨[()],fun _ ↦ d⟩
  have eq := Generalize.joint_iff g x f t r s
  simpa [x,obs,step,reachable,survivors,yes] using eq

theorem closed {d e : CaseBase α} (tie : Match g d e) (f : Filing α) (hf : f ∈ g.P)
    (r : Case α) (yes : r ∈ replies g.k d f) : Match g (r::d) (r::e) := by
  have there := (tie.2 f hf r).mp yes
  obtain ⟨⟨_,okD⟩,_⟩ := replies_exact.mp yes
  obtain ⟨⟨_,okE⟩,_⟩ := replies_exact.mp there
  constructor
  · rw [after_target g r okD,after_target g r okE,tie.1]
  · intro t ht s
    rw [after_menu g d f t r s yes,after_menu g e f t r s there,tie.2 t ht s]

variable {x y : Position α ι}

theorem follows (cover : Covers g x y) (f : Filing α) (hf : f ∈ g.P) (r : Case α) :
    Covers g (step g x f r) (step g y f r) := by
  intro i hi
  obtain ⟨mem,legalHere⟩ := survivors_exact.mp hi
  obtain ⟨j,hj,tie⟩ := cover i mem
  have ok := replies_exact.mpr legalHere
  have there := (tie.2 f hf r).mp ok
  exact ⟨j,survivors_exact.mpr ⟨hj,replies_exact.mp there⟩,closed g tie f hf r ok⟩

private theorem sameObs (cover : Covers g x y) (f : Filing α) (hf : f ∈ g.P) :
    obs g x f ⊆ obs g y f := by
  intro r hr
  obtain ⟨i,mem,yes⟩ := reachable_exact.mp hr
  obtain ⟨j,hj,tie⟩ := cover i mem
  exact reachable_exact.mpr ⟨j,hj,replies_exact.mp ((tie.2 f hf r).mp (replies_exact.mpr yes))⟩

private theorem legalAt (cover : Covers g y x) (f : Filing α) (hf : f ∈ g.P)
    (ok : legal g x f = true) : legal g y f = true := by
  obtain ⟨adm,each⟩ := (legal_iff ..).mp ok
  refine (legal_iff ..).mpr ⟨adm,?_⟩
  intro i hi
  obtain ⟨j,hj,tie⟩ := cover i hi
  obtain ⟨r,yes⟩ := each j hj
  exact ⟨r,replies_exact.mp ((tie.2 f hf r).mpr (replies_exact.mpr yes))⟩

private theorem terminalAt (cover : Covers g y x) (ok : done g x = true) : done g y = true := by
  apply (done_iff ..).mpr
  intro i hi
  obtain ⟨j,hj,tie⟩ := cover i hi
  exact tie.1.mpr ((done_iff ..).mp ok j hj)

private theorem transfer (h : Nat) (both : Both g x y) (v : Bool) (a : Advice α h)
    (pass : run g x v h a = true) : run g y v h a = true := by
  induction h generalizing x y with
  | zero =>
    have eq := Bool.eq_iff_iff.mpr
      ⟨terminalAt g both.2,terminalAt g both.1⟩
    simp only [run_iff,eq] at pass ⊢
    exact pass
  | succ m ih =>
    have after (f) (hf : f ∈ g.P) (r) :
        Both g (step g x f r) (step g y f r) :=
      ⟨follows g both.1 f hf r,follows g both.2 f hf r⟩
    cases v with
    | true =>
      rw [pos] at pass ⊢
      rcases pass with stop | ⟨f,hf,ok,each⟩
      · exact .inl (terminalAt g both.2 stop)
      refine .inr ⟨f,hf,legalAt g both.2 f hf ok,?_⟩
      intro r hr
      obtain ⟨b,shown,yes⟩ := each r (sameObs g both.2 f hf hr)
      exact ⟨b,shown,ih (after f hf r) b yes⟩
    | false =>
      rw [neg] at pass ⊢
      obtain ⟨live,refute⟩ := pass
      constructor
      · apply Bool.eq_false_iff.mpr
        intro stop
        simp [terminalAt g both.1 stop] at live
      intro f hf ok
      obtain ⟨r,hr,b,shown,yes⟩ := refute f hf (legalAt g both.1 f hf ok)
      exact ⟨r,sameObs g both.1 f hf hr,b,shown,ih (after f hf r) b yes⟩

theorem all_horizons (profiles : equal g x y = true) (n : Nat) : Same g x y n := by
  intro v a
  obtain ⟨xy,yx⟩ := (equal_iff ..).mp profiles
  exact Bool.eq_iff_iff.mpr
    ⟨transfer g n ⟨xy,yx⟩ v a,transfer g n ⟨yx,xy⟩ v a⟩

theorem no_leak (profiles : equal g x y = true) (n : Nat) :
    ReadOnly.leak g n x y = none := by
  rw [ReadOnly.safe_iff,ReadOnly.directional]
  intro a pass
  rw [all_horizons g profiles n true a]
  exact pass

#print axioms equal_iff
#print axioms closed
#print axioms all_horizons
#print axioms no_leak


/-- Propose one representative per joint profile. The returned indices are
    trusted only after checking set equality on the actual candidate subset. -/
def representatives (d : ι → CaseBase α) : List ι → List ι
  | [] => []
  | i :: tail =>
    let keep := representatives d tail
    if keep.any (fun j ↦ sameRow g (d i) (d j)) then keep else i :: keep

theorem subset (d : ι → CaseBase α) (w : List ι) : representatives g d w ⊆ w := by
  induction w with
  | nil => exact fun _ h ↦ h
  | cons i tail ih =>
    rw [representatives]
    split
    · exact fun _ h ↦ List.mem_cons_of_mem _ (ih h)
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

theorem compress (z : Position α ι) :
    equal g z { z with W := representatives g z.D z.W } = true := by
  apply (equal_iff ..).mpr
  have refl (d : CaseBase α) : Match g d d :=
    ⟨Iff.rfl,fun _ _ _ ↦ Iff.rfl⟩
  have cover (w : List ι) : ∀ i ∈ w,
      ∃ j ∈ representatives g z.D w, Match g (z.D i) (z.D j) := by
    induction w with
    | nil => simp
    | cons a tail ih =>
      intro i hi
      rw [representatives]
      split
      · rename_i hit
        rcases List.mem_cons.mp hi with rfl | mem
        · obtain ⟨j,hj,tie⟩ := List.any_eq_true.mp hit
          exact ⟨j,hj,(sameRow_iff ..).mp tie⟩
        · exact ih i mem
      · rcases List.mem_cons.mp hi with rfl | mem
        · exact ⟨_,List.mem_cons_self,refl _⟩
        obtain ⟨j,hj,tie⟩ := ih i mem
        exact ⟨j,List.mem_cons_of_mem _ hj,tie⟩
  exact ⟨cover z.W,fun i hi ↦ ⟨i,subset g z.D z.W hi,refl _⟩⟩

theorem compression_exact (z : Position α ι) (n : Nat) :
    Same g z { z with W := representatives g z.D z.W } n :=
  all_horizons g (compress g z) n

def certificate (req : JsonAudit.Request) : Option String := do
  let ids := representatives req.g req.x.D req.x.W
  let selected := {req.x with W := ids}
  guard (equal req.g req.x selected = true)
  return JsonAudit.array [JsonAudit.numbers ids,
    (JsonAudit.bit (equal req.g req.x req.y)).repr]

#print axioms compress
#print axioms subset
#print axioms compression_exact
#print axioms certificate

end SemanticProfile
