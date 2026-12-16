import VetoMoments
import SemanticProfile

/-! A width-one game for every positive order m. All products of at most
    m raw historical pin indicators agree across two equal-sized extensions.
    A single piece of positive advice passes on exactly one of them.
    The extensions differ by the parity of their veto rows, and low-order
    statistics cannot see parity: the classical observation of Minsky and
    Papert (1969) behind k-wise independence, placed inside the game. -/
set_option warningAsError true
set_option maxHeartbeats 1200000

namespace OrderBarrier
open PrecedentLean Language JsonAudit PrecedentGames CapturePolicy BoundedSearch
  BoundedWidthGames VetoMoments

abbrev Panel := Position Nat VetoMoments.Row

def goal : Fact := ⟨0,.plaintiff⟩
def alternate (b : Bool) : Fact := ⟨if b then 2 else 1,.plaintiff⟩
def objection (i : Nat) : Fact := ⟨i,.defendant⟩

def clearance (i : Nat) := pin goal (objection i)
def veto (i : Nat) := pin (objection i) (alternate (i != 0))
def columns (m : Nat) := List.range (m+1)
def active (m : Nat) (x : VetoMoments.Row) :=
  (columns m).filter fun i ↦ x[i]? == some true

def book (m : Nat) (x : VetoMoments.Row) :=
  (columns m).map clearance ++ (active m x).map veto

def filing (m : Nat) (b : Bool) : File :=
  ⟨if b then "complete" else "inspect",goal :: alternate b :: (columns m).map objection⟩

def game (m : Nat) : Game Nat :=
  ⟨1,[filing m false,filing m true],[goal,objection 0,objection 1],.plaintiff⟩

def award (m : Nat) (b : Bool) : Case Nat :=
  let f := filing m b
  ⟨f.id,f.scenario,[goal],.plaintiff,by simp,by simp [f,filing,SubFactors],by simp [goal]⟩

def other (m : Nat) (b : Bool) : Case Nat :=
  let f := filing m b
  ⟨f.id,f.scenario,[alternate b],.plaintiff,by simp,by simp [f,filing,SubFactors],
    by simp [alternate]⟩

def Free (m : Nat) (x : VetoMoments.Row) (b : Bool) : Prop :=
  ∀ i ∈ active m x, (i != 0) ≠ b

variable (m : Nat) (x : VetoMoments.Row) (b : Bool)

theorem alt_ne (b : Bool) : goal ≠ alternate b := by cases b <;> decide

theorem alt_eq (a b : Bool) : alternate a = alternate b ↔ a = b := by
  cases a <;> cases b <;> simp [alternate]

private theorem conflict_swap {a c : Case Nat} (bad : PairwiseConflict a c) :
    PairwiseConflict c a := by
  obtain ⟨flip,f,g⟩ := bad
  exact ⟨by rw [flip,Side.flip_flip],g,f⟩

theorem extend {d : CaseBase Nat} {a : Case Nat} (ok : Consistent d)
    (compatible : ∀ c ∈ d, ¬ PairwiseConflict a c) : Consistent (a::d) := by
  intro fail
  obtain ⟨r,hr,s,hs,bad⟩ := (inconsistent_iff_pairwise_conflict _).mp fail
  rcases List.mem_cons.mp hr with rfl|rIn <;> rcases List.mem_cons.mp hs with rfl|sIn
  · obtain ⟨impossible,_⟩ := bad
    generalize Case.outcome _ = side at impossible
    cases side <;> contradiction
  · exact compatible _ sIn bad
  · exact compatible _ rIn (conflict_swap bad)
  · exact ok ((inconsistent_iff_pairwise_conflict _).mpr ⟨r,rIn,s,sIn,bad⟩)

theorem consistent : Consistent (book m x) := by
  intro bad
  obtain ⟨a,ha,c,hc,conf⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
  simp only [book,List.mem_append,List.mem_map] at ha hc
  rcases ha with ⟨i,_,rfl⟩|⟨i,_,rfl⟩ <;> rcases hc with ⟨j,_,rfl⟩|⟨j,_,rfl⟩ <;>
    simp [clearance,veto,pin,PairwiseConflict,SubFactors,goal,objection,alternate,Side.flip] at conf <;>
    split at conf <;> omega

theorem award_ok : Consistent (award m b :: book m x) := by
  apply extend (consistent m x)
  intro c hc
  simp only [book,List.mem_append,List.mem_map] at hc
  rcases hc with ⟨i,_,rfl⟩|⟨i,_,rfl⟩ <;>
    simp [award,clearance,veto,pin,PairwiseConflict,SubFactors,goal,objection,alternate,Side.flip] <;> split <;> simp

theorem other_ok (free : Free m x b) : Consistent (other m b :: book m x) := by
  apply extend (consistent m x)
  intro c hc
  simp only [book,List.mem_append,List.mem_map] at hc
  rcases hc with ⟨i,_,rfl⟩|⟨i,hi,rfl⟩
  · simp [other,clearance,pin,PairwiseConflict,goal,Side.flip]
  · have ne := Ne.symm (free i hi)
    intro bad
    obtain ⟨_,missing,_⟩ := bad
    have mem := missing (alternate b) (by simp [other])
    simp only [veto,pin,List.mem_cons,List.not_mem_nil,or_false,alt_eq,ne,or_false] at mem
    cases mem

theorem approved : award m b ∈ replies 1 (book m x) (filing m b) :=
  replies_exact.mpr ⟨⟨⟨rfl,rfl⟩,award_ok m x b⟩,by simp [award]⟩

theorem allowed (free : Free m x b) : other m b ∈ replies 1 (book m x) (filing m b) :=
  replies_exact.mpr ⟨⟨⟨rfl,rfl⟩,other_ok m x b free⟩,by simp [other]⟩

theorem shape (f : File) {d : CaseBase Nat} {r : Case Nat}
    (hr : r ∈ replies 1 d f) :
    ∃ u, ∃ h : u ∈ f.scenario, r = ⟨f.id,f.scenario,[u],u.side,by simp,
      by simpa [SubFactors] using h,by simp⟩ := by
  obtain ⟨⟨⟨id,scen⟩,_⟩,bound⟩ := replies_exact.mp hr
  obtain ⟨name,facts,reason,side,nonempty,subset,polarity⟩ := r
  simp only at id scen bound
  subst name facts
  cases reason with
  | nil => contradiction
  | cons u t =>
    cases t with
    | cons => simp at bound
    | nil =>
      have eq := polarity u List.mem_cons_self
      subst side
      exact ⟨u,subset u List.mem_cons_self,rfl⟩

theorem form (r : Case Nat) (hr : r ∈ replies 1 (book m x) (filing m b)) :
    r = award m b ∨ (r = other m b ∧ Free m x b) := by
  obtain ⟨u,h,eq⟩ := shape _ hr
  have can : Consistent (r :: book m x) := by
    obtain ⟨⟨_,ok⟩,_⟩ := replies_exact.mp hr
    exact ok
  have co (v) (mem : v ∈ book m x) : ¬PairwiseConflict r v :=
    fun bad ↦ can ((inconsistent_iff_pairwise_conflict _).mpr
      ⟨r,List.mem_cons_self,v,List.mem_cons_of_mem _ mem,bad⟩)
  have hm := h
  simp only [filing,List.mem_cons,List.mem_map] at hm
  rcases hm with rfl | rfl | ⟨i,hi,rfl⟩
  · exact .inl eq
  · refine .inr ⟨eq,?_⟩
    intro i hi same
    have inRange := (List.mem_filter.mp hi).1
    apply co (veto i) (List.mem_append_right _ (List.mem_map.mpr ⟨i,hi,rfl⟩))
    rw [eq]
    simp [veto,pin,PairwiseConflict,filing,SubFactors,same,inRange,objection,Side.flip,alternate]
  · exfalso
    apply co (clearance i) (List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩))
    rw [eq]
    simp [clearance,pin,PairwiseConflict,filing,SubFactors,goal,objection,Side.flip]

def zeros (n : Nat) := List.replicate n false

theorem zero_mem (n : Nat) : zeros n ∈ cube n false := by
  induction n with
  | zero => exact List.mem_cons_self
  | succ n ih =>
    rw [cube]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨zeros n,ih,by simp [zeros,List.replicate_succ]⟩)

theorem zero_free : Free m (zeros (m+1)) b := by
  intro i hi
  obtain ⟨mem,entry⟩ := List.mem_filter.mp hi
  have lt := List.mem_range.mp mem
  simp [zeros,lt] at entry

theorem odd (n : Nat) {l : VetoMoments.Row} (h : l ∈ cube n true) :
    ∃ i < n, l[i]? = some true := by
  induction n generalizing l with
  | zero => simp [cube] at h
  | succ n ih =>
    rw [cube] at h
    rcases List.mem_append.mp h with no | yes
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp no
      obtain ⟨i,lt,hit⟩ := ih ht
      exact ⟨i+1,by omega,hit⟩
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp yes
      exact ⟨0,by omega,rfl⟩

theorem barrier (h : x ∈ cube (m+1) true) (first : Free m x false)
    (second : Free m x true) : False := by
  obtain ⟨i,hi,hit⟩ := odd _ h
  have mem : i ∈ active m x := List.mem_filter.mpr ⟨List.mem_range.mpr hi,by simp [hit]⟩
  cases e : i != 0
  · exact first i mem e
  · exact second i mem e

def root (w : List VetoMoments.Row) : Panel := ⟨w,book m⟩

theorem admissible_file (lt : 0 < m) : AdmissibleFiling (filing m b) := by
  intro s
  have mem : objection 0 ∈ (filing m b).scenario :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),rfl⟩))
  have hl : goal ∈ (filing m b).scenario := List.mem_cons_self
  cases s with
  | plaintiff =>
    have hit : goal ∈ (filing m b).scenario.forSide .plaintiff := List.mem_filter.mpr ⟨hl,rfl⟩
    intro e
    rw [e] at hit
    exact List.not_mem_nil hit
  | defendant =>
    have hit : objection 0 ∈ (filing m b).scenario.forSide .defendant := List.mem_filter.mpr ⟨mem,rfl⟩
    intro e
    rw [e] at hit
    exact List.not_mem_nil hit

theorem opening (w : List VetoMoments.Row) (lt : 0 < m) :
    legal (game m) (root m w) (filing m b) = true :=
  (legal_iff ..).mpr ⟨admissible_file m b lt,fun i _ ↦ ⟨_,replies_exact.mp (approved m i b)⟩⟩

theorem award_wins (lt : 0 < m) (z : Panel) :
    done (game m) (step (game m) z (filing m b) (award m b)) = true := by
  apply (done_iff ..).mpr
  intro i hi
  obtain ⟨_,⟨_,ok⟩,_⟩ := survivors_exact.mp hi
  apply (paraForced_conservative_extension _ ok _ _).mpr
  refine ⟨award m b,List.mem_cons_self,rfl,by simp [award,SubFactors,game],?_⟩
  simp [SubFactors,award,filing,game,Scenario.forSide,goal,objection,columns,lt]

theorem no_award (d : CaseBase Nat)
    (provenance : ∀ c ∈ d, (∃ i, c = clearance i) ∨ (∃ i, c = veto i) ∨
      (∃ t, c = other m t)) :
    ¬ ParaForced d (game m).q (game m).s := by
  rintro ⟨c,mem,uses,_⟩
  rcases provenance c mem with ⟨i,rfl⟩|⟨i,rfl⟩|⟨t,rfl⟩
  · simp [Supports,clearance,game,pin,SubFactors,Scenario.forSide,goal,objection,Side.flip] at uses
    omega
  · simp [Supports,veto,game,pin,objection] at uses
  · cases t <;> simp [Supports,other,game,SubFactors,alternate,goal,objection] at uses

theorem child_reply {y : Position Nat VetoMoments.Row}
    {f : File} {r : Case Nat} (hr : r ∈ replies 1 (y.D x) f)
    (s : Case Nat) (hs : s ∈ replies 1 (y.D x) (filing m b))
    (same : r.outcome = s.outcome) :
    s ∈ replies 1 (r :: y.D x) (filing m b) := by
  have conflict (p q : Case Nat) (eq : p.outcome = q.outcome) : ¬PairwiseConflict p q := by
    rintro ⟨bad,_⟩
    rw [eq] at bad
    cases e : q.outcome <;> simp [e,Side.flip] at bad
  let z : Panel := ⟨[x],y.D⟩
  have hit : s ∈ obs (game m) (step (game m) z f r) (filing m b) :=
    (Generalize.joint_iff ..).mpr ⟨x,List.mem_cons_self,hr,hs,
      conflict _ _ same,conflict _ _ same.symm⟩
  simpa [game,obs,step,z,reachable,survivors,hr] using hit

def child (w : List VetoMoments.Row) :=
  step (game m) (root m w) (filing m false) (other m false)

theorem reply_after {w : List VetoMoments.Row} (mem : x ∈ (child m w).W)
    (s : Case Nat) (hs : s ∈ replies 1 (book m x) (filing m true)) (ok : s.outcome = .plaintiff) :
    s ∈ replies 1 ((child m w).D x) (filing m true) := by
  obtain ⟨_,hr⟩ := survivors_exact.mp mem
  exact child_reply m x true (y := root m w) (replies_exact.mpr hr) s hs ok.symm

theorem available (w : List VetoMoments.Row) (lt : 0 < m) :
    legal (game m) (child m w) (filing m true) = true := by
  apply (legal_iff ..).mpr
  refine ⟨admissible_file m true lt,?_⟩
  intro i hi
  exact ⟨_,replies_exact.mp (reply_after m i hi _ (approved m i true) rfl)⟩

theorem restricted (w : List VetoMoments.Row) (h : ∀ a ∈ w, a ∈ cube (m+1) true)
    (r : Case Nat) (hr : r ∈ obs (game m) (child m w) (filing m true)) : r = award m true := by
  obtain ⟨i,mem,one,two,_⟩ := (Generalize.joint_iff ..).mp hr
  rcases form m i true r two with yes | ⟨_,free⟩
  · exact yes
  rcases form m i false _ one with bad | ⟨_,early⟩
  · have eq := congrArg Case.ratio bad
    simp [award,other,goal,alternate] at eq
  exact (barrier m i (h i mem) early free).elim

theorem stillLive (w : List VetoMoments.Row) (mem : x ∈ (root m w).W) :
    done (game m) (root m w) = false := by
  apply Bool.eq_false_iff.mpr
  intro stop
  apply no_award m _ _ ((done_iff ..).mp stop x mem)
  intro c hc
  simp only [root,book,List.mem_append,List.mem_map] at hc
  rcases hc with ⟨i,_,rfl⟩|⟨i,_,rfl⟩
  · exact .inl ⟨i,rfl⟩
  · exact .inr (.inl ⟨i,rfl⟩)

theorem childLive (w : List VetoMoments.Row) (mem : x ∈ (child m w).W) :
    done (game m) (child m w) = false := by
  apply Bool.eq_false_iff.mpr
  intro stop
  apply no_award m _ _ ((done_iff ..).mp stop x mem)
  intro c hc
  simp only [child,step,root,book,List.mem_cons,List.mem_append,List.mem_map] at hc
  rcases hc with rfl | ⟨i,_,rfl⟩|⟨i,_,rfl⟩
  · exact .inr (.inr ⟨false,rfl⟩)
  · exact .inl ⟨i,rfl⟩
  · exact .inr (.inl ⟨i,rfl⟩)

def finish : Advice Nat 1 := [(filing m true,[(award m true,())])]
def advice : Advice Nat 2 :=
  [(filing m false,[(award m false,[]),(other m false,finish m)])]

theorem passes (w : List VetoMoments.Row) (lt : 0 < m) (h : ∀ a ∈ w, a ∈ cube (m+1) true) :
    run (game m) (root m w) true 2 (advice m) = true := by
  apply (pos ..).mpr
  refine .inr ⟨_,List.mem_cons_self,opening m false w lt,?_⟩
  intro r hr
  obtain ⟨i,_,legalHere⟩ := reachable_exact.mp hr
  rcases form m i false r (replies_exact.mpr legalHere) with rfl | ⟨rfl,_⟩
  · refine ⟨[],by simp [Has,advice],?_⟩
    exact (pos ..).mpr (.inl (award_wins m false lt _))
  refine ⟨finish m,by simp [Has,advice],?_⟩
  apply (pos ..).mpr
  refine .inr ⟨filing m true,by simp [game],available m w lt,?_⟩
  intro s hs
  rw [restricted m w h s hs]
  refine ⟨(),by simp [Has,finish],?_⟩
  exact (run_iff ..).mpr (award_wins m true lt _)

theorem distinct : other m b ≠ award m b := by
  intro bad
  have eq := congrArg Case.ratio bad
  simp [award,other,Ne.symm (alt_ne b)] at eq

theorem fails (w : List VetoMoments.Row) (mem : zeros (m+1) ∈ w) :
    run (game m) (root m w) true 2 (advice m) = false := by
  let z := zeros (m+1)
  have free : other m false ∈ replies 1 (book m z) (filing m false) :=
    allowed m z false (zero_free m false)
  have surviving : z ∈ (child m w).W :=
    survivors_exact.mpr ⟨mem,replies_exact.mp free⟩
  have obsOne : other m false ∈ obs (game m) (root m w) (filing m false) :=
    reachable_exact.mpr ⟨z,mem,replies_exact.mp free⟩
  have obsTwo : other m true ∈ obs (game m) (child m w) (filing m true) :=
    reachable_exact.mpr ⟨z,surviving,replies_exact.mp (reply_after m z surviving _
      (allowed m z true (zero_free m true)) rfl)⟩
  have no : run (game m) (child m w) true 1 (finish m) ≠ true := by
    intro ok
    rcases (pos ..).mp ok with stop | ⟨f,_,legalF,all⟩
    · simp [childLive m z w surviving] at stop
    obtain ⟨s,hs⟩ := someReply _ _ f (childLive m z w surviving) legalF
    obtain ⟨_,entry,_⟩ := all s hs
    simp [Has,finish] at entry
    obtain ⟨_,⟨rfl,_⟩,_⟩ := entry
    obtain ⟨_,bad,_⟩ := all _ obsTwo
    simp [Has,finish,distinct] at bad
  apply Bool.eq_false_iff.mpr
  intro ok
  rcases (pos ..).mp ok with stop | ⟨f,_,legalF,all⟩
  · simp [stillLive m z w mem] at stop
  obtain ⟨s,hs⟩ := someReply _ _ f (stillLive m z w mem) legalF
  obtain ⟨_,entry,_⟩ := all s hs
  simp [Has,advice] at entry
  obtain ⟨_,⟨rfl,_⟩,_⟩ := entry
  obtain ⟨c,hc,yes⟩ := all _ obsOne
  simp [Has,advice,distinct] at hc
  subst c
  exact no yes

def core := cube (m+1) true
def safe := core m ++ core m
def harmful := core m ++ cube (m+1) false

theorem split_plan (lt : 0 < m) :
    run (game m) (root m (core m)) true 2 (advice m) = true ∧
    run (game m) (root m (safe m)) true 2 (advice m) = true ∧
    run (game m) (root m (harmful m)) true 2 (advice m) = false := by
  exact ⟨passes m _ lt (fun _ h ↦ h),passes m _ lt
    (fun _ h ↦ (List.mem_append.mp h).elim id id),
    fails m _ (List.mem_append_right _ (zero_mem _))⟩

theorem leaked (lt : 0 < m) :
    ReadOnly.leak (game m) 2 (root m (harmful m)) (root m (core m)) ≠ none := by
  obtain ⟨yes,_,no⟩ := split_plan m lt
  intro none
  have ok := (ReadOnly.directional ..).mp ((ReadOnly.safe_iff ..).mp none)
  simp [ok (advice m) yes] at no

#print axioms split_plan
#print axioms leaked

/-- Arbitrary literal pin channels, including pins that never occur. -/
def axis (c : Case Nat) : Nat := resultId c

private theorem member (c : Case Nat) (y : VetoMoments.Row)
    (tie : x[axis c]? = y[axis c]?) (mem : c ∈ book m x) : c ∈ book m y := by
  simp only [book,List.mem_append,List.mem_map] at mem
  rcases mem with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
  · have eq : x[i]? = y[i]? := tie
    obtain ⟨lt,yes⟩ := List.mem_filter.mp hi
    rw [eq] at yes
    exact List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨lt,yes⟩,rfl⟩)

def raw (cs : List (Case Nat)) (row : VetoMoments.Row) : Int :=
  (cs.map fun c ↦ if c ∈ book m row then (1 : Int) else 0).prod

theorem local_pins (cs : List (Case Nat)) : Uses (raw m cs) (cs.map axis) := by
  intro y z eq
  unfold raw
  congr 1
  apply List.map_congr_left
  intro c hc
  have tied := eq (axis c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
  have same : c ∈ book m y ↔ c ∈ book m z :=
    ⟨member m y c z tied,member m z c y tied.symm⟩
  simp only [same]

theorem indistinguishable (cs : List (Case Nat)) (low : cs.length ≤ m) :
    ((safe m).map (raw m cs)).sum = ((harmful m).map (raw m cs)).sum := by
  have same := low_order (m+1) (local_pins m cs) (by rw [List.length_map]; omega)
  simp only [total] at same
  simp only [safe,harmful,core,List.map_append,List.sum_append,same]

theorem size : (safe m).length = (harmful m).length := by
  simp [safe,harmful,core,cube,Nat.add_comm]

theorem harmless (n : Nat) : Same (game m) (root m (safe m)) (root m (core m)) n := by
  apply SemanticProfile.all_horizons
  apply (SemanticProfile.equal_iff ..).mpr
  have iden (i : VetoMoments.Row) : SemanticProfile.Match (game m) (book m i) (book m i) :=
    ⟨Iff.rfl,fun _ _ _ ↦ Iff.rfl⟩
  constructor
  · intro i hi
    exact ⟨i,(List.mem_append.mp hi).elim id id,iden i⟩
  · intro i hi
    exact ⟨i,List.mem_append_left _ hi,iden i⟩

#print axioms indistinguishable
#print axioms size
#print axioms harmless

private theorem filtered {α : Type} (xs : List α) (p q : α → Bool)
    (same : ∀ a, a ∈ xs.filter p ↔ a ∈ xs.filter q) : xs.filter p = xs.filter q := by
  apply List.filter_congr
  intro a ha
  exact Bool.eq_iff_iff.mpr (by simpa [ha] using same a)

private theorem unrelated {j : Nat} (skip : (j != 0) ≠ b)
    {u v : VetoMoments.Row} (tie : ∀ i, i ≠ j → u[i]? = v[i]?)
    (free : Free m u b) : Free m v b := by
  intro i hi matchBit
  have ne : i ≠ j := by
    intro eq
    exact skip (eq ▸ matchBit)
  obtain ⟨mem,hit⟩ := List.mem_filter.mp hi
  rw [← tie i ne] at hit
  exact free i (List.mem_filter.mpr ⟨mem,hit⟩) matchBit

private theorem sameReplies {u v : VetoMoments.Row} (same : Free m u b ↔ Free m v b) :
    replies 1 (book m u) (filing m b) = replies 1 (book m v) (filing m b) := by
  apply filtered
  intro r
  change r ∈ replies 1 (book m u) (filing m b) ↔ r ∈ replies 1 (book m v) (filing m b)
  constructor
  · intro hr
    rcases form m u b r hr with rfl|⟨rfl,free⟩
    · exact approved ..
    · exact allowed m v b (same.mp free)
  · intro hr
    rcases form m v b r hr with rfl|⟨rfl,free⟩
    · exact approved ..
    · exact allowed m u b (same.mpr free)

private theorem asSum (xs : List VetoMoments.Row) (r : Case Nat) :
    ((obs (game m) (root m xs) (filing m b)).count r : Int) =
      (xs.map fun u ↦ ((replies 1 (book m u) (filing m b)).count r : Int)).sum := by
  simp only [obs,root,game,reachable]
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons,List.count_append,Int.natCast_add,List.map_cons,List.sum_cons,ih]

theorem multiplicities (r : Case Nat) (lt : 0 < m) :
    (obs (game m) (root m (safe m)) (filing m b)).count r =
      (obs (game m) (root m (harmful m)) (filing m b)).count r := by
  let j := if b then 0 else 1
  have inside : j < m+1 := by unfold j; split <;> omega
  have skipped : (j != 0) ≠ b := by unfold j; cases b <;> simp
  let occ := fun a ↦ ((replies 1 (book m a) (filing m b)).count r : Int)
  have eq : total occ (m+1) false = total occ (m+1) true := by
    apply cancellation _ j inside
    intro u v tie
    have same := sameReplies m b (u := u) (v := v)
      ⟨unrelated m b skipped tie,unrelated m b skipped (fun i hi ↦ (tie i hi).symm)⟩
    simp only [occ,same]
  apply Int.ofNat_inj.mp
  rw [asSum,asSum]
  change ((safe m).map occ).sum = ((harmful m).map occ).sum
  unfold total at eq
  simp only [safe,harmful,core,List.map_append,List.sum_append,eq]

theorem equal_roots (lt : 0 < m) : ∀ f ∈ (game m).P,
    legal (game m) (root m (safe m)) f = true ∧
    legal (game m) (root m (harmful m)) f = true ∧
    ∀ r, (obs (game m) (root m (safe m)) f).count r =
      (obs (game m) (root m (harmful m)) f).count r := by
  intro f hf
  simp only [game,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · exact ⟨opening m _ _ lt,opening m _ _ lt,fun r ↦ multiplicities m false r lt⟩
  · exact ⟨opening m _ _ lt,opening m _ _ lt,fun r ↦ multiplicities m true r lt⟩

#print axioms equal_roots

private theorem base_live (w : List VetoMoments.Row) :
    done (game m) (root m (core m ++ w)) = false := by
  have h : true :: zeros m ∈ core m := by
    rw [core,cube]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨zeros m,zero_mem m,rfl⟩)
  exact stillLive m _ _ (List.mem_append_left _ h)

private theorem status (lt : 0 < m) (w : List VetoMoments.Row) (r : Case Nat)
    (hr : r ∈ obs (game m) (root m w) (filing m b)) :
    done (game m) (step (game m) (root m w) (filing m b) r) = true ↔ r = award m b := by
  constructor
  · intro stop
    obtain ⟨i,mem,ruling⟩ := reachable_exact.mp hr
    rcases form m i b r (replies_exact.mpr ruling) with good | ⟨rfl,_⟩
    · exact good
    exfalso
    apply no_award m _ _ ((done_iff ..).mp stop i (survivors_exact.mpr ⟨mem,ruling⟩))
    intro c hc
    simp only [step,root,book,List.mem_cons,List.mem_append,List.mem_map] at hc
    rcases hc with rfl | ⟨j,_,rfl⟩|⟨j,_,rfl⟩
    · exact .inr (.inr ⟨b,rfl⟩)
    · exact .inl ⟨j,rfl⟩
    · exact .inr (.inl ⟨j,rfl⟩)
  · rintro rfl
    exact award_wins m b lt _

private theorem liftOne {a d : List VetoMoments.Row} (lt : 0 < m)
    (liveA : done (game m) (root m a) = false) (liveD : done (game m) (root m d) = false)
    (tie : ∀ f ∈ (game m).P, ∀ r, r ∈ obs (game m) (root m a) f ↔
      r ∈ obs (game m) (root m d) f) (v : Bool) (tree : Advice Nat 1)
    (ok : run (game m) (root m a) v 1 tree = true) :
    run (game m) (root m d) v 1 tree = true := by
  have enabled (w) (f) (hf : f ∈ (game m).P) :
      legal (game m) (root m w) f = true := by
    simp only [game,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl <;> exact opening m _ _ lt
  have transfer (f) (hf : f ∈ (game m).P) (r) (hr : r ∈ obs (game m) (root m a) f) :
      done (game m) (step (game m) (root m a) f r) =
      done (game m) (step (game m) (root m d) f r) := by
    have dest := (tie f hf r).mp hr
    apply Bool.eq_iff_iff.mpr
    simp only [game,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · exact (status m _ lt _ r hr).trans (status m _ lt _ r dest).symm
    · exact (status m _ lt _ r hr).trans (status m _ lt _ r dest).symm
  cases v with
  | true =>
    rw [pos] at ok ⊢
    rcases ok with early | ⟨f,hf,_,each⟩
    · simp [liveA] at early
    refine .inr ⟨f,hf,enabled _ f hf,?_⟩
    intro r hr
    have source := (tie f hf r).mpr hr
    obtain ⟨c,entry,yes⟩ := each r source
    refine ⟨c,entry,?_⟩
    simp only [run_iff,transfer f hf r source] at yes ⊢
    exact yes
  | false =>
    rw [neg] at ok ⊢
    refine ⟨liveD,?_⟩
    intro f hf _
    obtain ⟨r,hr,c,entry,yes⟩ := ok.2 f hf (enabled _ f hf)
    refine ⟨r,(tie f hf r).mp hr,c,entry,?_⟩
    simp only [run_iff,transfer f hf r hr] at yes ⊢
    exact yes

theorem one_round (lt : 0 < m) :
    Same (game m) (root m (safe m)) (root m (harmful m)) 1 := by
  intro v tree
  have same : ∀ f ∈ (game m).P, ∀ r, r ∈ obs (game m) (root m (safe m)) f ↔
      r ∈ obs (game m) (root m (harmful m)) f := by
    intro f hf r
    obtain ⟨_,_,counts⟩ := equal_roots m lt f hf
    rw [← List.count_pos_iff,← List.count_pos_iff,counts r]
  apply Bool.eq_iff_iff.mpr
  exact ⟨liftOne m lt (base_live ..) (base_live ..) same v tree,
    liftOne m lt (base_live ..) (base_live ..) (fun f hf r ↦ (same f hf r).symm) v tree⟩

#print axioms one_round

/-- Invariance under all the information supplied to an order-m rule.
    The game, retained panel, and literal filing names are fixed. -/
def Limited (classify : List VetoMoments.Row → Bool) : Prop :=
  ∀ a d : List VetoMoments.Row, a.length = d.length →
    (∀ cs : List (Case Nat), cs.length ≤ m → (a.map (raw m cs)).sum = (d.map (raw m cs)).sum) →
    (∀ f ∈ (game m).P, legal (game m) (root m a) f = true ∧
      legal (game m) (root m d) f = true ∧
      ∀ r, (obs (game m) (root m a) f).count r = (obs (game m) (root m d) f).count r) →
    Same (game m) (root m a) (root m d) 1 → classify a = classify d

/-- Even restricted to extensions of one retained panel, no classifier
    invariant under these observations can decide transfer on both.
    The separating pair is the parity construction credited above. -/
theorem obstruction (lt : 0 < m) (classify : List VetoMoments.Row → Bool)
    (low : Limited m classify) :
    ¬ ∀ extra, classify (core m ++ extra) = true ↔
      ReadOnly.leak (game m) 2 (root m (core m ++ extra)) (root m (core m)) = none := by
  intro correct
  have tie := low (safe m) (harmful m) (size m) (indistinguishable m)
    (equal_roots m lt) (one_round m lt)
  have yes : classify (safe m) = true := by
    apply (correct (core m)).mpr
    rw [ReadOnly.safe_iff,ReadOnly.directional]
    intro a pass
    exact (harmless m 2 true a).trans pass
  exact leaked m lt ((correct (cube (m+1) false)).mp (tie.symm.trans yes))

#print axioms obstruction

end OrderBarrier
