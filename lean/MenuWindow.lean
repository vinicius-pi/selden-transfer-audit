import SemanticProfile

/-! h filings at a time suffice at horizon h. The representative may
    depend on the selected filings. We compare sets of projected rows,
    not frequencies. No hypothesis about a fixed menu size is needed.
    This is the bounded-depth equivalence argument known from n-step
    bisimulation and length-h testing, stated for multi-reading games. -/
set_option warningAsError true

namespace MenuWindow
open PrecedentLean Language PrecedentGames CapturePolicy BoundedSearch BoundedWidthGames

variable {α ι : Type} [DecidableEq α] (g : Game α)

def cover (h : Nat) (x y : Position α ι) : Prop :=
  ∀ fs : List (Filing α), fs ⊆ g.P → fs.length ≤ h →
    SemanticProfile.Covers {g with P := fs} x y

def agree (h : Nat) (x y : Position α ι) : Prop := cover g h x y ∧ cover g h y x

variable {h : Nat} {x y : Position α ι}

theorem follows (H : cover g (h+1) x y) (f : Filing α) (hf : f ∈ g.P) (r : Case α) :
    cover g h (step g x f r) (step g y f r) := by
  intro fs sub short i hi
  have subset : f::fs ⊆ g.P := List.cons_subset.mpr ⟨hf,sub⟩
  have wider := H (f::fs) subset (by simpa using short)
  have track := SemanticProfile.follows _ wider f List.mem_cons_self r
  obtain ⟨j,hj,target,tie⟩ := track i hi
  exact ⟨j,hj,target,fun t ht s ↦ tie t (List.mem_cons_of_mem _ ht) s⟩

theorem terminal (H : cover g h y x) (ok : done g x = true) :
    done g y = true := by
  apply (done_iff ..).mpr
  intro i hi
  obtain ⟨j,hj,target,_⟩ := H [] (by simp) (by simp) i hi
  exact target.mpr ((done_iff ..).mp ok j hj)

theorem plays (H : cover g (h+1) y x) (f : Filing α) (hf : f ∈ g.P)
    (ok : legal g x f = true) : legal g y f = true := by
  obtain ⟨adm,each⟩ := (legal_iff ..).mp ok
  refine (legal_iff ..).mpr ⟨adm,?_⟩
  intro i hi
  obtain ⟨j,hj,_,tie⟩ := H [f] (by simpa using hf) (by simp) i hi
  obtain ⟨r,yes⟩ := each j hj
  exact ⟨r,replies_exact.mp ((tie f List.mem_cons_self r).mpr (replies_exact.mpr yes))⟩

theorem observes (H : cover g (h+1) x y) (f : Filing α) (hf : f ∈ g.P) :
    obs g x f ⊆ obs g y f := by
  intro r hr
  obtain ⟨i,hi,yes⟩ := reachable_exact.mp hr
  obtain ⟨j,hj,_,tie⟩ := H [f] (by simpa using hf) (by simp) i hi
  exact reachable_exact.mpr ⟨j,hj,
    replies_exact.mp ((tie f List.mem_cons_self r).mp (replies_exact.mpr yes))⟩

private theorem carry (H : agree g h x y) (v : Bool) (a : Advice α h)
    (pass : run g x v h a = true) : run g y v h a = true := by
  induction h generalizing x y with
  | zero =>
    have eq := Bool.eq_iff_iff.mpr ⟨terminal g H.2,terminal g H.1⟩
    simp only [run_iff,eq] at pass ⊢
    exact pass
  | succ m ih =>
    have next (f) (hf : f ∈ g.P) (r) :
        agree g m (step g x f r) (step g y f r) :=
      ⟨follows g H.1 f hf r,follows g H.2 f hf r⟩
    cases v with
    | true =>
      rw [pos] at pass ⊢
      rcases pass with stop | ⟨f,hf,ok,each⟩
      · exact .inl (terminal g H.2 stop)
      refine .inr ⟨f,hf,plays g H.2 f hf ok,?_⟩
      intro r hr
      obtain ⟨b,shown,yes⟩ := each r (observes g H.2 f hf hr)
      exact ⟨b,shown,ih (next f hf r) b yes⟩
    | false =>
      rw [neg] at pass ⊢
      obtain ⟨live,refute⟩ := pass
      constructor
      · apply Bool.eq_false_iff.mpr
        intro stop
        simp [terminal g H.1 stop] at live
      intro f hf ok
      obtain ⟨r,hr,b,shown,yes⟩ := refute f hf (plays g H.1 f hf ok)
      exact ⟨r,observes g H.1 f hf hr,b,shown,ih (next f hf r) b yes⟩

/-- Agreement of joint menus on every list of at most h filings gives
    agreement on every literal plan of either sign through h rounds. -/
theorem sufficient (H : agree g h x y) : Same g x y h := by
  intro v a
  exact Bool.eq_iff_iff.mpr ⟨carry g H v a,carry g ⟨H.2,H.1⟩ v a⟩

theorem safe (H : agree g h x y) : ReadOnly.leak g h x y = none := by
  rw [ReadOnly.safe_iff,ReadOnly.directional]
  intro a pass
  rw [sufficient g H true a]
  exact pass

#print axioms follows
#print axioms sufficient
#print axioms safe

/-- All queries of length at most h. Repetition is allowed. -/
def queries : Nat → List (List (Filing α))
  | 0 => [[]]
  | m+1 => [] :: g.P.flatMap (fun f ↦ (queries m).map (f :: ·))

omit [DecidableEq α] in
theorem queries_iff (fs : List (Filing α)) :
    fs ∈ queries g h ↔ fs ⊆ g.P ∧ fs.length ≤ h := by
  induction h generalizing fs with
  | zero =>
    simp [queries]
    exact fun e ↦ e ▸ List.nil_subset _
  | succ m ih =>
    cases fs with
    | nil => simp [queries]
    | cons f tail =>
      simp [queries,ih,List.cons_subset,and_assoc]
      constructor
      · rintro ⟨_,hf,_,sub,len,rfl,rfl⟩
        exact ⟨hf,sub,len⟩
      · rintro ⟨hf,sub,len⟩
        exact ⟨f,hf,tail,sub,len,rfl,rfl⟩

def check (h : Nat) (x y : Position α ι) : Bool :=
  (queries g h).all fun fs ↦ SemanticProfile.equal {g with P := fs} x y

theorem check_iff : check g h x y = true ↔ agree g h x y := by
  simp only [check,List.all_eq_true,queries_iff,SemanticProfile.equal_iff]
  constructor
  · intro ok
    exact ⟨fun fs sub len ↦ (ok fs ⟨sub,len⟩).1,fun fs sub len ↦ (ok fs ⟨sub,len⟩).2⟩
  · rintro ⟨xy,yx⟩ fs ⟨sub,len⟩
    exact ⟨xy fs sub len,yx fs sub len⟩

theorem certified (ok : check g h x y = true) : Same g x y h :=
  sufficient g ((check_iff ..).mp ok)

#print axioms check_iff
#print axioms certified

end MenuWindow
