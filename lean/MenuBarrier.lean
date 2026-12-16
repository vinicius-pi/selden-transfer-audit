import MenuWindow
import OrderBarrier

/-! Lower bound matching MenuWindow.sufficient. Each filing can award
    clearance or defer. One bit of a reading says if deferral is vetoed.
    The odd cube guarantees at least one veto. The even cube includes
    a reading in which every filing can keep deferring. -/
set_option warningAsError true
set_option maxHeartbeats 900000

namespace MenuBarrier
open PrecedentLean Language JsonAudit PrecedentGames CapturePolicy BoundedSearch
  BoundedWidthGames VetoMoments
open OrderBarrier (goal objection clearance zeros zero_mem)

abbrev Panel := Position Nat VetoMoments.Row

-- Arithmetic simplification below excludes two library rewrites whose
-- proofs use an extra axiom. Successor disjointness is enough.
def delay (j : Nat) : Fact := ⟨Nat.succ j,.plaintiff⟩
def veto (j : Nat) := pin (objection 0) (delay j)
def file (j : Nat) : File :=
  ⟨j.repr,[goal,delay j,objection 0,objection 1]⟩

def game (n : Nat) : Game Nat :=
  ⟨1,(List.range n).map file,[goal,objection 0,objection 1],.plaintiff⟩

def award (j : Nat) : Case Nat :=
  ⟨(file j).id,(file j).scenario,[goal],.plaintiff,by simp,
    by simp [file,SubFactors],by simp [goal]⟩
def waitFor (j : Nat) : Case Nat :=
  ⟨(file j).id,(file j).scenario,[delay j],.plaintiff,by simp,
    by simp [file,SubFactors],by simp [delay]⟩

def book (n : Nat) (x : VetoMoments.Row) : CaseBase Nat :=
  clearance 0 :: clearance 1 ::
    ((List.range n).filter fun i ↦ x[i]? == some true).map veto

def root (n : Nat) (rows : List VetoMoments.Row) : Panel := ⟨rows,book n⟩

variable {n j : Nat} {x : VetoMoments.Row} {z : Panel}

/-- A surviving history includes the original vetoes and possibly
    previously observed deferrals. -/
structure Live (n : Nat) (x : VetoMoments.Row) (d : CaseBase Nat) : Prop where
  valid : Consistent d
  kept : book n x ⊆ d
  only : ∀ r ∈ d, r ∈ book n x ∨ ∃ i, r = waitFor i

def Open (n : Nat) (z : Panel) : Prop := ∀ x ∈ z.W, Live n x (z.D x)

theorem initial (n : Nat) (rows : List VetoMoments.Row) : Open n (root n rows) := by
  intro x _
  refine ⟨?_,List.Subset.refl _,fun _ hr ↦ Or.inl hr⟩
  intro bad
  obtain ⟨a,ha,b,hb,c⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
  simp only [root,book,List.mem_cons,List.mem_map] at ha hb
  rcases ha with rfl|rfl|⟨i,_,rfl⟩ <;> rcases hb with rfl|rfl|⟨k,_,rfl⟩ <;>
    simp [clearance,veto,pin,PairwiseConflict,SubFactors,goal,objection,delay,Side.flip,
        -Nat.right_eq_add,-Nat.add_eq_right] at c

variable {d : CaseBase Nat}

theorem unset (live : Live n x d) : ¬ ParaForced d (game n).q (game n).s := by
  rintro ⟨c,mem,s,_⟩
  rcases live.only c mem with orig|⟨i,rfl⟩
  · simp only [book,List.mem_cons,List.mem_map] at orig
    rcases orig with rfl|rfl|⟨i,_,rfl⟩ <;>
      simp [Supports,clearance,veto,game,pin,SubFactors,Scenario.forSide,goal,objection,Side.flip] at s
  · simp [Supports,waitFor,game,SubFactors,goal,objection,delay,-Nat.right_eq_add,-Nat.add_eq_right] at s

theorem awardable (live : Live n x d) (j : Nat) : award j ∈ replies 1 d (file j) := by
  refine replies_exact.mpr ⟨⟨⟨rfl,rfl⟩,OrderBarrier.extend live.valid ?_⟩,by simp [award]⟩
  intro c hc
  rcases live.only c hc with orig|⟨i,rfl⟩
  · simp only [book,List.mem_cons,List.mem_map] at orig
    rcases orig with rfl|rfl|⟨i,_,rfl⟩ <;>
      simp [PairwiseConflict,award,clearance,veto,pin,SubFactors,goal,objection,delay,Side.flip,
        -Nat.right_eq_add,-Nat.add_eq_right]
  · simp [PairwiseConflict,award,waitFor,Side.flip]

theorem defer (live : Live n x d) (free : x[j]? ≠ some true) :
    waitFor j ∈ replies 1 d (file j) := by
  refine replies_exact.mpr ⟨⟨⟨rfl,rfl⟩,OrderBarrier.extend live.valid ?_⟩,by simp [waitFor]⟩
  intro c hc
  rcases live.only c hc with orig|⟨i,rfl⟩
  · simp only [book,List.mem_cons,List.mem_map] at orig
    rcases orig with rfl|rfl|⟨i,hit,rfl⟩
    · simp [PairwiseConflict,waitFor,clearance,pin,goal,Side.flip]
    · simp [PairwiseConflict,waitFor,clearance,pin,goal,Side.flip]
    · have ne : j ≠ i := by
        intro e
        subst i
        exact free (beq_iff_eq.mp (List.mem_filter.mp hit).2)
      simp [PairwiseConflict,waitFor,veto,pin,SubFactors,objection,delay,ne,-Nat.right_eq_add,-Nat.add_eq_right]
  · simp [PairwiseConflict,waitFor,Side.flip]

theorem menu (live : Live n x d) (lt : j < n) (r : Case Nat) :
    r ∈ replies 1 d (file j) ↔ r = award j ∨ (r = waitFor j ∧ x[j]? ≠ some true) := by
  constructor
  · intro yes
    obtain ⟨u,h,e⟩ := OrderBarrier.shape _ yes
    obtain ⟨⟨_,ok⟩,_⟩ := replies_exact.mp yes
    have co (v) (mem : v ∈ book n x) : ¬ PairwiseConflict r v :=
      fun bad ↦ ok ((inconsistent_iff_pairwise_conflict _).mpr
        ⟨r,List.mem_cons_self,v,List.mem_cons_of_mem _ (live.kept mem),bad⟩)
    have hm := h
    simp only [file,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · exact .inl e
    · refine .inr ⟨e,?_⟩
      intro hit
      apply co (veto j) (by
        simp [book]
        exact Or.inr (Or.inr ⟨j,⟨lt,hit⟩,rfl⟩))
      rw [e]
      simp [PairwiseConflict,veto,pin,file,SubFactors,delay,objection,Side.flip,
        -Nat.right_eq_add,-Nat.add_eq_right]
    · exfalso
      apply co (clearance 0) (by simp [book])
      rw [e]
      simp [PairwiseConflict,clearance,pin,file,SubFactors,goal,objection,Side.flip]
    · exfalso
      apply co (clearance 1) (by simp [book])
      rw [e]
      simp [PairwiseConflict,clearance,pin,file,SubFactors,goal,objection,Side.flip]
  · rintro (rfl|⟨rfl,free⟩)
    · exact awardable live _
    · exact defer live free

theorem advance (live : Open n z) (j : Nat) :
    Open n (step (game n) z (file j) (waitFor j)) := by
  intro i hi
  obtain ⟨mem,⟨_,ok⟩,_⟩ := survivors_exact.mp hi
  have prev := live i mem
  refine ⟨ok,fun _ hr ↦ List.mem_cons_of_mem _ (prev.kept hr),?_⟩
  intro r hr
  rcases List.mem_cons.mp hr with rfl|here
  · exact .inr ⟨_,rfl⟩
  · exact prev.only r here

theorem plays (live : Open n z) (j : Nat) : legal (game n) z (file j) = true := by
  refine (legal_iff ..).mpr ⟨?_,fun i hi ↦ ⟨_,replies_exact.mp (awardable (live i hi) _)⟩⟩
  intro s
  cases s <;> simp [file,Scenario.forSide,goal,objection,delay,-Nat.right_eq_add,-Nat.add_eq_right]

theorem cleared (z : Panel) (j : Nat) :
    done (game n) (step (game n) z (file j) (award j)) = true := by
  apply (done_iff ..).mpr
  intro i hi
  obtain ⟨_,⟨_,ok⟩,_⟩ := survivors_exact.mp hi
  apply (paraForced_conservative_extension _ ok _ _).mpr
  refine ⟨award j,List.mem_cons_self,rfl,by simp [award,SubFactors,game],?_⟩
  simp [SubFactors,award,file,game,Scenario.forSide,goal,objection,delay,-Nat.right_eq_add,-Nat.add_eq_right]

theorem stopped (z : Panel) (h : Nat) (ok : done (game n) z = true) :
    signAt (game n) z h = true := by
  cases h with
  | zero => exact ok
  | succ m => exact (next_sign ..).mpr (.inl ok)

theorem separate (j : Nat) : waitFor j ≠ award j := by
  intro bad
  have eq := congrArg Case.ratio bad
  simp [waitFor,award,delay,goal,-Nat.right_eq_add,-Nat.add_eq_right] at eq

theorem scan (ids : List Nat) (bound : ∀ i ∈ ids, i < n) (live : Open n z)
    (hit : ∀ x ∈ z.W, ∃ i ∈ ids, x[i]? = some true) :
    signAt (game n) z ids.length = true := by
  induction ids generalizing z with
  | nil =>
    apply stopped _ _
    apply (done_iff ..).mpr
    intro x hx
    obtain ⟨_,bad,_⟩ := hit x hx
    exact (List.not_mem_nil bad).elim
  | cons j tail ih =>
    have lt : j < n := bound j List.mem_cons_self
    apply (next_sign ..).mpr
    refine .inr ⟨file j,List.mem_map.mpr ⟨j,List.mem_range.mpr lt,rfl⟩,plays live j,?_⟩
    intro r hr
    obtain ⟨x,hx,can⟩ := reachable_exact.mp hr
    rcases (menu (live x hx) lt r).mp (replies_exact.mpr can) with rfl|⟨rfl,_⟩
    · exact stopped _ _ (cleared ..)
    apply ih (fun i hi ↦ bound i (List.mem_cons_of_mem _ hi)) (advance live j)
    intro y hy
    obtain ⟨mem,ok⟩ := survivors_exact.mp hy
    have free := ((menu (live y mem) lt _).mp (replies_exact.mpr ok)).resolve_left (separate j)
    obtain ⟨i,hi,yes⟩ := hit y mem
    exact ⟨i,(List.mem_cons.mp hi).resolve_left (fun e ↦ free.2 (e ▸ yes)),yes⟩

theorem unbounded (live : Open n z) (zero : zeros n ∈ z.W) (h : Nat) :
    signAt (game n) z h = false := by
  induction h generalizing z with
  | zero =>
    apply Bool.eq_false_iff.mpr
    intro ok
    exact unset (live _ zero) ((done_iff ..).mp ok _ zero)
  | succ h ih =>
    apply Bool.eq_false_iff.mpr
    intro ok
    rcases (next_sign ..).mp ok with stop | ⟨f,mem,_,each⟩
    · exact unset (live _ zero) ((done_iff ..).mp stop _ zero)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    have lt := List.mem_range.mp hi
    have reply := replies_exact.mp (defer (j := i) (live _ zero) (by simp [zeros,lt]))
    have win := each (waitFor i) (reachable_exact.mpr ⟨_,zero,reply⟩)
    have lose := ih (advance live i) (survivors_exact.mpr ⟨zero,reply⟩)
    simp [lose] at win

def retained (n : Nat) := cube n true
def harmless (n : Nat) := retained n ++ retained n
def harmful (n : Nat) := retained n ++ cube n false

theorem wins (n : Nat) : signAt (game n) (root n (retained n)) n = true := by
  have visit := scan (List.range n) (fun _ mem ↦ List.mem_range.mp mem)
    (initial n (retained n)) (by
      intro x hx
      obtain ⟨i,lt,yes⟩ := OrderBarrier.odd n hx
      exact ⟨i,List.mem_range.mpr lt,yes⟩)
  simpa using visit

theorem loses (n : Nat) (h : Nat) : signAt (game n) (root n (harmful n)) h = false :=
  unbounded (initial n (harmful n)) (List.mem_append_right _ (zero_mem _)) h

theorem leaked (n : Nat) :
    ReadOnly.leak (game n) n (root n (harmful n)) (root n (retained n)) ≠ none := by
  intro none
  have incl := (ReadOnly.directional ..).mp ((ReadOnly.safe_iff ..).mp none)
  have yes := incl _ (completeTree _ _ true _ (wins n))
  have wrong := valid _ _ _ _ _ yes
  simp [loses] at wrong

#print axioms menu
#print axioms wins
#print axioms loses
#print axioms leaked

/-- Complete record of which selected filings can defer. Every reading allows
    the award on every filing and no initial history meets the target. -/
def pattern (ids : List Nat) (y : VetoMoments.Row) := ids.map (fun i ↦ y[i]?)

def frequency (rows : List VetoMoments.Row) (ids : List Nat) (p : List (Option Bool)) :=
  (rows.map (pattern ids)).count p

private theorem asSum (rows : List VetoMoments.Row) (ids : List Nat) (p : List (Option Bool)) :
    (frequency rows ids p : Int) =
      (rows.map fun r ↦ if pattern ids r == p then (1 : Int) else 0).sum := by
  unfold frequency
  induction rows with
  | nil => rfl
  | cons a rs ih =>
    simp only [List.map_cons,List.count_cons,List.sum_cons,Int.natCast_add,ih]
    split <;> simp [Int.add_comm]

theorem frequencies (ids : List Nat) (short : ids.length < n) (p : List (Option Bool)) :
    frequency (cube n false) ids p = frequency (cube n true) ids p := by
  apply Int.ofNat_inj.mp
  rw [asSum,asSum]
  apply low_order n (coords := ids) _ short
  intro u v agree
  have same : pattern ids u = pattern ids v := List.map_congr_left agree
  simp only [same]

theorem counts (ids : List Nat) (short : ids.length < n) (p : List (Option Bool)) :
    frequency (harmless n) ids p = frequency (harmful n) ids p := by
  have eq := frequencies ids short p
  simp only [frequency] at eq
  simp only [harmless,harmful,frequency,retained,List.map_append,List.count_append,eq]

private theorem indices (fs : List File) (sub : fs ⊆ (game n).P) :
    ∃ ids : List Nat, (∀ i ∈ ids, i < n) ∧ fs = ids.map file := by
  induction fs with
  | nil => exact ⟨[],by simp⟩
  | cons f fs ih =>
    obtain ⟨hf,s⟩ := List.cons_subset.mp sub
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
    obtain ⟨ids,b,rfl⟩ := ih s
    refine ⟨i::ids,?_,rfl⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | mem
    · exact List.mem_range.mp hi
    · exact b j mem

theorem project {a b : List VetoMoments.Row} {h : Nat} (short : h < n)
    (matchCount : ∀ ids : List Nat, ids.length < n → ∀ p,
      frequency a ids p = frequency b ids p) :
    MenuWindow.cover (game n) h (root n a) (root n b) := by
  intro fs sub len x hx
  obtain ⟨ids,inside,rfl⟩ := indices fs sub
  simp only [List.length_map] at len
  have present : 0 < frequency a ids (pattern ids x) :=
    List.count_pos_iff.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
  rw [matchCount ids (Nat.lt_of_le_of_lt len short)] at present
  obtain ⟨y,hy,same⟩ := List.mem_map.mp (List.count_pos_iff.mp present)
  have one := initial n a x hx
  have two := initial n b y hy
  refine ⟨y,hy,iff_of_false (unset one) (unset two),?_⟩
  intro f hf r
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
  have lt := inside j hj
  have tie : y[j]? = x[j]? := List.map_inj_left.mp same j hj
  have other := menu two lt r
  rw [tie] at other
  exact (menu one lt r).trans other.symm

theorem near (h : Nat) (short : h < n) :
    MenuWindow.agree (game n) h (root n (harmless n)) (root n (harmful n)) :=
  ⟨project short counts,project short (fun ids k p ↦ (counts ids k p).symm)⟩

theorem preserve (n : Nat) (h : Nat) :
    Same (game n) (root n (harmless n)) (root n (retained n)) h := by
  apply SemanticProfile.all_horizons
  apply (SemanticProfile.equal_iff ..).mpr
  have iden (i : VetoMoments.Row) : SemanticProfile.Match (game n) (book n i) (book n i) :=
    ⟨Iff.rfl,fun _ _ _ ↦ Iff.rfl⟩
  exact ⟨fun i hi ↦ ⟨i,(List.mem_append.mp hi).elim id id,iden i⟩,
    fun i hi ↦ ⟨i,List.mem_append_left _ hi,iden i⟩⟩

theorem equal_size (positive : 0 < n) : (harmless n).length = (harmful n).length := by
  cases n with
  | zero => omega
  | succ n => simp [harmless,harmful,retained,cube,Nat.add_comm]

theorem nonempty (positive : 0 < n) : retained n ≠ [] := by
  cases n with
  | zero => omega
  | succ n =>
    have mem : true::zeros n ∈ retained (n+1) := by
      rw [retained,cube]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨zeros n,zero_mem _,rfl⟩)
    intro empty
    rw [empty] at mem
    exact List.not_mem_nil mem

theorem same_below (h : Nat) (short : h < n) :
    Same (game n) (root n (harmless n)) (root n (harmful n)) h :=
  MenuWindow.sufficient _ (near h short)

theorem transfers (n : Nat) :
    ReadOnly.leak (game n) n (root n (harmless n)) (root n (retained n)) = none := by
  rw [ReadOnly.safe_iff,ReadOnly.directional]
  exact fun a pass ↦ (preserve n n true a).trans pass

/-- The harmless and harmful extensions agree on all lower projections,
    including multiplicities, and on every shorter literal advice. The
    very same retained panel transfers to exactly one at horizon n.
    The two cubes are the even and odd parity classes, so this is the
    parity construction behind k-wise independence (Minsky and Papert,
    1969) placed inside the precedent game. The clauses are the named
    lemmas `equal_size`, `nonempty`, `counts`, `near`, `same_below`,
    `transfers` and `leaked`. -/
theorem sharp (n : Nat) (positive : 0 < n) :
    (harmless n).length = (harmful n).length ∧
    retained n ≠ [] ∧
    (∀ ids : List Nat, ids.length < n → ∀ p,
      frequency (harmless n) ids p = frequency (harmful n) ids p) ∧
    (∀ h < n, MenuWindow.agree (game n) h (root n (harmless n)) (root n (harmful n)) ∧
      Same (game n) (root n (harmless n)) (root n (harmful n)) h) ∧
    ReadOnly.leak (game n) n (root n (harmless n)) (root n (retained n)) = none ∧
    ReadOnly.leak (game n) n (root n (harmful n)) (root n (retained n)) ≠ none :=
  ⟨equal_size positive,nonempty positive,counts,
    fun h short ↦ ⟨near h short,same_below h short⟩,transfers n,leaked n⟩

#print axioms frequencies
#print axioms counts
#print axioms near
#print axioms equal_size
#print axioms nonempty
#print axioms same_below
#print axioms transfers
#print axioms sharp

end MenuBarrier
