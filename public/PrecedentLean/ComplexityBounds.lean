import PrecedentLean.SameCapHittingSet
import PrecedentLean.Dimensions
import PrecedentLean.QuantifiedSize
import PrecedentLean.WidthLift
import PrecedentLean.EpistemicGames

namespace PrecedentLean.ComplexityBounds
open PrecedentGames BoundedWidthGames Dimensions EpistemicGames

def bitLen (n : Nat) := n.log2 + 1

/-- Self-delimiting natural: unary payload length, one delimiter, and binary payload. -/
def natBits (n : Nat) := 2 * bitLen n + 1

/-- One tag per cons and one terminal tag. -/
def listBits (cost : β → Nat) : List β → Nat
  | [] => 1
  | x :: xs => 1 + cost x + listBits cost xs

def factorBits (label : β → Nat) (a : Factor β) := 1 + label a.id
def nameBits (s : String) := natBits s.utf8ByteSize + 8*s.utf8ByteSize

def caseBits (label : β → Nat) (c : Case β) :=
  nameBits c.name + listBits (factorBits label) c.facts + 1 + listBits (factorBits label) c.ratio

def baseBits (label : β → Nat) (B : CaseBase β) := listBits (caseBits label) B
def filingBits (label : β → Nat) (f : Filing β) := nameBits f.id + listBits (factorBits label) f.scenario
def cnfBits (M : QuantifiedCNF.Matrix) :=
  listBits (listBits (fun l : QuantifiedCNF.Lit => natBits l.var + 1)) M
def qbfBits (Q : QuantifiedCNF.Formula) :=
  listBits (fun _ => 1) Q.quantifiers + cnfBits Q.matrix
def hittingSetBits (U : List Nat) (H : List (List Nat)) (k : Nat) :=
  listBits natBits U + listBits (listBits natBits) H + natBits k

private theorem log2pow (m : Nat) : (2^m : Nat).log2 = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.pow_succ, Nat.log2_def (2^m*2)]
    have h : 2 ≤ 2^m * 2 := Nat.mul_le_mul_right 2 (Nat.two_pow_pos _)
    rw [ite_eq_left h,Nat.mul_div_cancel _ (by decide),ih]

/-- Exact cost obstruction for the existing explicit list representation at a binary cap.
The source universe and its single edge stay fixed throughout the family. -/
theorem binary_cap_expansion (m : Nat) :
    bitLen (2^m) = m+1 ∧
    (SameCapHittingSet.filing [0] (2^m)).scenario.length = 1+2*(2^m+1) := by
  refine ⟨by simp only [bitLen,log2pow],?_⟩
  simp only [SameCapHittingSet.filing,List.length_append,List.length_map]
  change 1 + (List.range (2^m+1)).length + (List.range (2^m+1)).length = _
  simp only [List.length_range,Nat.two_mul,Nat.add_assoc]

/-- Every fixed polynomial majorant in the cap's bit length fails on a fixed singleton
instance. Counting one step per emitted list cell gives the same lower bound on emission
steps. This counts explicit output, independently of a particular tape model. The
TransversalGap extremal family instead explicitly enumerates all (k+1)-subsets of
a (2k+1)-element universe, of cardinality binom(2k+1,k+1), of order 4^k / sqrt(k). -/
theorem no_binary_polynomial_for_filing (C d : Nat) :
    ∃ k, C * (bitLen k)^d < (SameCapHittingSet.filing [0] k).scenario.length := by
  let t := C + d + 1
  let b := 2*t+2
  let m := 2^b
  have top : 2*(t+1) ≤ 2^(t+1) := by
    rw [Nat.pow_succ, Nat.mul_comm (2^t) 2]
    exact Nat.mul_le_mul_left 2 Nat.lt_two_pow_self
  have square := Nat.mul_le_mul top top
  rw [← Nat.pow_add] at square
  have expBound : C + (b+1)*d < m := by
    have hd : d ≤ t := Nat.le.step (Nat.le_add_left d C)
    have hc : C ≤ t := Nat.le.step (Nat.le_add_right C d)
    have beq : t+1+(t+1) = b := by dsimp [b]; rw [Nat.two_mul]; change t+1+(t+1)=t+t+(1+1); simp only [Nat.add_left_comm,Nat.add_comm]
    rw [beq] at square
    apply Nat.lt_of_lt_of_le _ square
    calc
      C + (b+1)*d ≤ t + (b+1)*t := Nat.add_le_add hc (Nat.mul_le_mul_left _ hd)
      _ = (b+2)*t := by rw [Nat.succ_mul (b+1) t]; exact Nat.add_comm ..
      _ ≤ (4*(t+1))*t := by
        apply Nat.mul_le_mul_right
        change 2*t+2+2 ≤ 4*(t+1)
        rw [Nat.mul_succ]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right t (by decide : 2 ≤ 4)) 4
      _ < (4*(t+1))*(t+1) := by
        rw [Nat.mul_succ]
        exact Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) (Nat.zero_lt_succ _))
      _ = _ := by change (2*2*(t+1))*(t+1) = _; simp only [Nat.mul_left_comm,Nat.mul_comm]
  have major : C*(m+1)^d ≤ 2^(C+(b+1)*d) := by
    rw [Nat.pow_add,Nat.pow_mul]
    apply Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self)
    apply Nat.pow_le_pow_left
    change 2^b+1 ≤ 2^(b+1)
    rw [Nat.pow_succ 2 b]
    rw [Nat.mul_two]
    exact Nat.add_le_add_left (Nat.two_pow_pos b) _
  have strict (j : Nat) : 2^j < 2^(j+1) := by
    rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
  have growth := Nat.lt_of_le_of_lt major (Nat.lt_of_lt_of_le (strict _)
    (Nat.pow_le_pow_right (by decide : 0 < 2) expBound))
  refine ⟨2^m,?_⟩
  rw [(binary_cap_expansion m).1,(binary_cap_expansion m).2]
  exact Nat.lt_of_lt_of_le growth (Nat.le_trans (Nat.le_succ _) (Nat.le_trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (Nat.le_add_left _ _)))

private theorem listBits_count {β : Type} (cost : β → Nat) (L : List β) : L.length ≤ listBits cost L := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    change xs.length+1 ≤ 1+cost x+listBits cost xs
    rw [Nat.add_comm xs.length 1,Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.le_trans ih (Nat.le_add_left _ _)) 1

/-- Failure of the proposed size bound directly on the specified binary source and
explicit binary target representations, including the source universe, edges and cap. -/
theorem no_polynomial_same_cap_encoding (C d : Nat) :
    ∃ k, C * (hittingSetBits [0] [[0]] k)^d <
      filingBits (fun a : SameCapHittingSet.Label =>
        match a with | .real i | .marker i => 1 + natBits i) (SameCapHittingSet.filing [0] k) := by
  obtain ⟨k,h⟩ := no_binary_polynomial_for_filing (C * 15^d) d
  refine ⟨k,?_⟩
  have src : hittingSetBits [0] [[0]] k ≤ 15*bitLen k := by
    change 5 + 7 + (2*bitLen k + 1) ≤ 15*bitLen k
    have pos : 0 < bitLen k := Nat.zero_lt_succ _
    calc
      5+7+(2*bitLen k+1) = 13*1+2*bitLen k := by change 12+(2*bitLen k+1) = (12+1)+2*bitLen k; simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
      _ ≤ 13*bitLen k+2*bitLen k := Nat.add_le_add_right (Nat.mul_le_mul_left 13 pos) _
      _ = _ := by rw [←Nat.add_mul]
  have cost := Nat.mul_le_mul_left C (Nat.pow_le_pow_left src d)
  rw [Nat.mul_pow,←Nat.mul_assoc] at cost
  apply Nat.lt_of_le_of_lt cost
  apply Nat.lt_of_lt_of_le h
  apply Nat.le_trans (listBits_count _ _)
  exact Nat.le_add_left _ _


variable {α : Type} [DecidableEq α]

/-- Same signed atoms in possibly different list order and multiplicity. -/
def SameFacts (X Y : Scenario α) := ∀ x, x ∈ X ↔ x ∈ Y

def SameFilingExt (f g : Filing α) := SameFacts f.scenario g.scenario

structure Equivalent (a b : Case α) : Prop where
  outcome : a.outcome = b.outcome
  facts : SameFacts a.facts b.facts
  ratio : SameFacts a.ratio b.ratio

omit [DecidableEq α] in
private theorem erefl (a : Case α) : Equivalent a a := ⟨rfl,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
omit [DecidableEq α] in
private theorem esymm {a b : Case α} (e : Equivalent a b) : Equivalent b a :=
  ⟨e.outcome.symm,fun x => (e.facts x).symm, fun x => (e.ratio x).symm⟩
omit [DecidableEq α] in
private theorem sub_congr {X Y U V : Scenario α} (xy : SameFacts X Y) (uv : SameFacts U V) :
    SubFactors X U ↔ SubFactors Y V :=
  ⟨fun h x hx => (uv x).mp (h x ((xy x).mpr hx)),
   fun h x hx => (uv x).mpr (h x ((xy x).mp hx))⟩

omit [DecidableEq α] in
private theorem conflict_congr {a b c d : Case α} (ab : Equivalent a b) (cd : Equivalent c d) :
    PairwiseConflict a c ↔ PairwiseConflict b d := by
  unfold PairwiseConflict
  rw [ab.outcome,cd.outcome,sub_congr ab.ratio cd.facts,sub_congr cd.ratio ab.facts]

private def Covers (B C : CaseBase α) := ∀ a ∈ B, ∃ b ∈ C, Equivalent a b
private def SameBase (B C : CaseBase α) := Covers B C ∧ Covers C B

omit [DecidableEq α] in
private theorem base_refl (B : CaseBase α) : SameBase B B := by
  have h : Covers B B := fun a ha => ⟨a,ha,erefl a⟩
  exact ⟨h,h⟩

omit [DecidableEq α] in
private theorem cover_cons {B C : CaseBase α} {a b} (bc : Covers B C) (ab : Equivalent a b) :
    Covers (a::B) (b::C) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨b,List.mem_cons_self,ab⟩
  · obtain ⟨d,hd,h⟩ := bc c hc
    exact ⟨d,List.mem_cons_of_mem _ hd,h⟩

omit [DecidableEq α] in
private theorem base_cons {B C : CaseBase α} {a b} (bc : SameBase B C) (ab : Equivalent a b) :
    SameBase (a::B) (b::C) := ⟨cover_cons bc.1 ab,cover_cons bc.2 (esymm ab)⟩

private theorem transfer_bad {B C : CaseBase α} (bc : Covers B C) (h : Inconsistent B) :
    Inconsistent C := by
  obtain ⟨a,ha,b,hb,clash⟩ := (inconsistent_iff_pairwise_conflict _).mp h
  obtain ⟨a',ha',aa⟩ := bc a ha
  obtain ⟨b',hb',bb⟩ := bc b hb
  exact (inconsistent_iff_pairwise_conflict _).mpr ⟨a',ha',b',hb',(conflict_congr aa bb).mp clash⟩

private theorem consistent_congr {B C : CaseBase α} (bc : SameBase B C) :
    Consistent B ↔ Consistent C :=
  ⟨fun h bad => h (transfer_bad bc.2 bad), fun h bad => h (transfer_bad bc.1 bad)⟩

def replaceRatio (r : Case α) (L : Reason α) (e : SameFacts r.ratio L) : Case α :=
  { r with ratio := L
           ratio_nonempty := by
             intro h
             obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ r.ratio_nonempty
             exact List.not_mem_nil (h ▸ (e a).mp ha)
           ratio_in_facts := fun a ha => r.ratio_in_facts a ((e a).mpr ha)
           ratio_polarity := fun a ha => r.ratio_polarity a ((e a).mpr ha) }

private theorem erase_short (L : List (Factor α)) : L.eraseDups.length ≤ L.length := by
  cases L with
  | nil => exact Nat.le_refl _
  | cons a l =>
    rw [List.eraseDups_cons]
    exact Nat.succ_le_succ (Nat.le_trans (erase_short _) (List.length_filter_le _ _))
termination_by L.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

private theorem nodup_erase (L : List (Factor α)) : L.eraseDups.Nodup := by
  cases L with
  | nil => exact .nil
  | cons a l =>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨fun h => ?_,nodup_erase _⟩
    have h' := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
    simp at h'
termination_by L.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem replace_ratio_legal {B : CaseBase α} {f r k} {L : Reason α}
    (eqv : SameFacts r.ratio L) (len : L.length ≤ k) (hr : LegalReplyBounded k B f r) :
    LegalReplyBounded k B f (replaceRatio r L eqv) :=
  ⟨⟨hr.1.1,(consistent_congr (base_cons (base_refl B)
    (show Equivalent r (replaceRatio r L eqv) from ⟨rfl,fun _ => Iff.rfl,eqv⟩))).mp hr.1.2⟩,len⟩

theorem permuted_ratio_iff {B : CaseBase α} {f r k} {L : Reason α} (perm : r.ratio.Perm L) :
    LegalReplyBounded k B f (replaceRatio r L (fun _ => perm.mem_iff)) ↔ LegalReplyBounded k B f r := by
  let r' := replaceRatio r L (fun _ => perm.mem_iff)
  have eqv : Equivalent r r' := ⟨rfl,fun _ => Iff.rfl,fun _ => perm.mem_iff⟩
  have same := consistent_congr (base_cons (base_refl B) eqv)
  exact ⟨fun h => ⟨⟨h.1.1,same.mpr h.1.2⟩,(perm.length_eq.symm ▸ h.2 : r.ratio.length ≤ k)⟩,
    fun h => replace_ratio_legal _ ((perm.length_eq ▸ h.2 : L.length ≤ k)) h⟩

theorem canonical_ratio_iff (B : CaseBase α) (f : Filing α) (k : Nat) :
    (∃ r, LegalReplyBounded k B f r) ↔ ∃ r, LegalReplyBounded k B f r ∧ r.ratio.Nodup := by
  constructor
  · rintro ⟨r,h⟩
    have e : SameFacts r.ratio r.ratio.eraseDups := fun _ => List.mem_eraseDups.symm
    have nd := nodup_erase r.ratio
    exact ⟨replaceRatio r _ e,replace_ratio_legal e
      (Nat.le_trans (erase_short _) h.2) h,nd⟩
  · rintro ⟨r,h,_⟩; exact ⟨r,h⟩

/-- Each signed atom has its own two-valued coordinate. Presence raises a plaintiff
coordinate and lowers a defendant coordinate. Simultaneous opposite signs are allowed. -/
def binaryFacts (X : Scenario α) (a : Factor α) : Int :=
  match a.side with
  | .plaintiff => if a ∈ X then 1 else 0
  | .defendant => if a ∈ X then 0 else 1

def statement (a : Factor α) : DimStatement (Factor α) :=
  ⟨a,if a.side = .plaintiff then 1 else 0,a.side⟩

private theorem binary_meets (X : Scenario α) (a : Factor α) :
    DimScenario.satisfies (binaryFacts X) (statement a) ↔ a ∈ X := by
  cases a with | mk id s =>
    cases s with
    | plaintiff =>
      by_cases h : (⟨id,.plaintiff⟩ : Factor α) ∈ X <;>
        simp only [DimScenario.satisfies,statement,binaryFacts,leForSide,h,ite_true,ite_false] <;> decide
    | defendant =>
      by_cases h : (⟨id,.defendant⟩ : Factor α) ∈ X <;>
        simp only [DimScenario.satisfies,statement,binaryFacts,leForSide,h,ite_true,ite_false,
          reduceCtorEq] <;> decide

private def limit (s : Side) (X : Scenario α) (a : Factor α) : Int :=
  if a.side = s.flip then binaryFacts X a else if s = .plaintiff then 0 else 1

def binaryBound (s : Side) (X : Scenario α) (a : Factor α) : OppBound :=
  .capped (limit s X a)

private theorem coherent (s : Side) (X : Scenario α) (a : Factor α) :
    (binaryBound s X a).outweighs s (binaryFacts X a) := by
  cases a with | mk i side =>
    cases s <;> cases side <;>
      simp only [binaryBound,limit,OppBound.outweighs,binaryFacts,Side.flip,leForSide,
        ite_false,ite_true,reduceCtorEq] <;> split <;> decide

def binaryCase (c : Case α) : ModDimCase (Factor α) where
  name := c.name
  facts := binaryFacts c.facts
  ratio := c.ratio.map statement
  outcome := c.outcome
  oppBound := binaryBound c.outcome c.facts
  ratio_nonempty := by simpa using c.ratio_nonempty
  ratio_sat := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    exact (binary_meets _ _).mpr (c.ratio_in_facts x hx)
  ratio_polarity := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    exact c.ratio_polarity x hx
  bound_coherence := coherent _ _

private theorem bound_at_opposite (s : Side) (X : Scenario α) (a : Factor α) (h : a.side = s.flip) :
    (binaryBound s X a).outweighs s (statement a).val ↔ a ∈ X := by
  simp only [binaryBound,limit,h,ite_true,OppBound.outweighs]
  change leForSide s.flip (statement a).val (binaryFacts X a) ↔ _
  rw [←h]
  exact binary_meets X a

private theorem opposing_ratio_bound (a b : Case α) (op : a.outcome = b.outcome.flip) :
    (∀ t ∈ (binaryCase a).ratio, ((binaryCase b).oppBound t.dim).outweighs b.outcome t.val) ↔
      SubFactors a.ratio b.facts := by
  constructor
  · intro h x hx
    exact (bound_at_opposite _ _ _ ((a.ratio_polarity x hx).trans op)).mp
      (h (statement x) (List.mem_map.mpr ⟨x,hx,rfl⟩))
  · intro h t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    exact (bound_at_opposite _ _ _ ((a.ratio_polarity x hx).trans op)).mpr (h x hx)

theorem binary_conflict_iff (a b : Case α) :
    ModPairwiseConflict (binaryCase a) (binaryCase b) ↔ PairwiseConflict a b := by
  by_cases op : a.outcome = b.outcome.flip
  · have rev : b.outcome = a.outcome.flip := by rw [op,Side.flip_flip]
    exact and_congr Iff.rfl (and_congr (opposing_ratio_bound a b op) (opposing_ratio_bound b a rev))
  · exact ⟨fun h => False.elim (op h.1),fun h => False.elim (op h.1)⟩

private theorem exists_image {β γ : Type} {L : List β} {f : β → γ} {P : γ → Prop} :
    (∃ b ∈ L.map f, P b) ↔ ∃ a ∈ L, P (f a) := by
  constructor
  · rintro ⟨b,hb,h⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact ⟨a,ha,h⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨f a,List.mem_map.mpr ⟨a,ha,rfl⟩,h⟩

theorem binary_consistent_iff (B : CaseBase α) :
    ModDimConsistent (B.map binaryCase) ↔ Consistent B := by
  have forward (bad : ModDimInconsistent (B.map binaryCase)) : Inconsistent B := by
    obtain ⟨W,Z,⟨a,ha,wPol,zPol,wBound,zEnt⟩,⟨b,hb,zPol',wPol',zBound,wEnt⟩⟩ := bad
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp ha
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp hb
    have nonempty : Z ≠ [] := by
      intro e
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ a.ratio_nonempty
      have sat := zEnt (binaryFacts ([] : Scenario α))
        (fun t ht => False.elim (List.not_mem_nil (e ▸ ht))) (statement x)
        (List.mem_map.mpr ⟨x,hx,rfl⟩)
      exact List.not_mem_nil ((binary_meets _ x).mp sat)
    obtain ⟨st,hst⟩ := List.exists_mem_of_ne_nil _ nonempty
    have flip : a.outcome = b.outcome.flip := (zPol st hst).symm.trans (zPol' st hst)
    have rev : b.outcome = a.outcome.flip := by rw [flip,Side.flip_flip]
    have satisfiesAt (c : Case α) (L : DimReason (Factor α))
        (pol : ∀ t ∈ L, t.side = c.outcome.flip)
        (bound : ∀ t ∈ L, ((binaryCase c).oppBound t.dim).outweighs c.outcome t.val) :
        DimScenario.satisfiesReason (limit c.outcome c.facts) L := by
      intro t ht
      change leForSide t.side t.val _
      rw [pol t ht]
      exact bound t ht
    have sub (a b : Case α) (op : a.outcome = b.outcome.flip)
        (sat : DimScenario.satisfiesReason (limit b.outcome b.facts) (binaryCase a).ratio) :
        SubFactors a.ratio b.facts := by
      intro x hx
      have st := sat (statement x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
      have side := (a.ratio_polarity x hx).trans op
      change leForSide x.side (statement x).val (limit b.outcome b.facts x) at st
      rw [limit,ite_eq_left side] at st
      exact (binary_meets _ x).mp st
    exact (inconsistent_iff_pairwise_conflict _).mpr ⟨a,ma,b,mb,flip,
      sub a b flip (zEnt _ (satisfiesAt b Z zPol' zBound)),
      sub b a rev (wEnt _ (satisfiesAt a W wPol wBound))⟩
  have backward (bad : Inconsistent B) : ModDimInconsistent (B.map binaryCase) := by
    obtain ⟨a,ha,b,hb,conf⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
    obtain ⟨op,h₁,h₂⟩ := (binary_conflict_iff a b).mpr conf
    have rev : (binaryCase b).outcome = (binaryCase a).outcome.flip := by rw [op,Side.flip_flip]
    refine ⟨(binaryCase b).ratio,(binaryCase a).ratio,
      ⟨binaryCase a,List.mem_map.mpr ⟨a,ha,rfl⟩,?_,(binaryCase a).ratio_polarity,h₂,fun _ h => h⟩,
      ⟨binaryCase b,List.mem_map.mpr ⟨b,hb,rfl⟩,?_,(binaryCase b).ratio_polarity,h₁,fun _ h => h⟩⟩
    · exact fun t ht => ((binaryCase b).ratio_polarity t ht).trans rev
    · exact fun t ht => ((binaryCase a).ratio_polarity t ht).trans op
  exact ⟨fun h b => h (backward b),fun h b => h (forward b)⟩

private theorem bound_at_facts (X Y : Scenario α) (s : Side) (a : Factor α) :
    (binaryBound s X a).outweighs s (binaryFacts Y a) ↔
      (a.side = s.flip → a ∈ Y → a ∈ X) := by
  cases a with | mk n side =>
    cases s <;> cases side <;>
      simp only [binaryBound,limit,binaryFacts,OppBound.outweighs,Side.flip,leForSide,ite_true,ite_false,
        reduceCtorEq,false_implies,true_implies] <;>
      repeat' first | split
    all_goals (try simp_all only [implies_true,true_implies]) <;> decide

theorem binary_required_iff (B : CaseBase α) (X : Scenario α) (s : Side) :
    ModDimRequired (B.map binaryCase) (binaryFacts X) s ↔ Required B X s := by
  unfold ModDimRequired Required
  simp only [exists_image]
  apply exists_congr
  intro c
  apply and_congr_right
  intro _
  apply and_congr_right
  intro outcome
  constructor
  · rintro ⟨ratio,bounds⟩
    refine ⟨fun x hx => (binary_meets _ _).mp (ratio _ (List.mem_map.mpr ⟨x,hx,rfl⟩)),?_⟩
    intro x hx
    obtain ⟨h,e⟩ := List.mem_filter.mp hx
    have b := bounds x
    change (binaryBound c.outcome c.facts x).outweighs s (binaryFacts X x) at b
    change c.outcome = s at outcome
    rw [outcome] at b
    exact (bound_at_facts _ _ _ _).mp b (beq_iff_eq.mp e) h
  · rintro ⟨ratio,bounds⟩
    refine ⟨?_,?_⟩
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
      exact (binary_meets _ _).mpr (ratio x hx)
    · intro a
      change (binaryBound c.outcome c.facts a).outweighs s (binaryFacts X a)
      change c.outcome = s at outcome
      rw [outcome]
      exact (bound_at_facts _ _ _ _).mpr (fun e h => bounds _ (List.mem_filter.mpr ⟨h,beq_iff_eq.mpr e⟩))

theorem binary_ratio_width (c : Case α) : (binaryCase c).ratio.length = c.ratio.length :=
  List.length_map ..

/-- Legality and the width cap on the image of the two-valued embedding. Filing
identity and the original ordered scenario still determine a match. -/
theorem binary_legal_reply_iff (B : CaseBase α) (f : Filing α) (r : Case α) (k : Nat) :
    LegalReplyBounded k B f r ↔
      (MatchesFiling f r ∧ ModDimConsistent (binaryCase r :: B.map binaryCase)) ∧
        (binaryCase r).ratio.length ≤ k := by
  exact and_congr (and_congr Iff.rfl (binary_consistent_iff (r :: B)).symm)
    (by rw [binary_ratio_width])


omit [DecidableEq α] in
private theorem facts_symm {X Y : Scenario α} (h : SameFacts X Y) : SameFacts Y X :=
  fun x => (h x).symm

omit [DecidableEq α] in
private theorem facts_trans {X Y Z : Scenario α} (h : SameFacts X Y) (g : SameFacts Y Z) :
    SameFacts X Z := fun x => (h x).trans (g x)

/-- Replay an equivalent ruling using precisely the externally specified name and facts. -/
def refile (r : Case α) (f : Filing α) (e : SameFacts r.facts f.scenario) : Case α :=
  { r with name := f.id, facts := f.scenario,
           ratio_in_facts := fun x h => (e x).mp (r.ratio_in_facts x h) }

omit [DecidableEq α] in
private theorem refile_equiv {r : Case α} {f : Filing α} (e : SameFacts r.facts f.scenario) :
    Equivalent r (refile r f e) := ⟨rfl,e,fun _ => Iff.rfl⟩

private def represented (f : Filing α) (L : List (Filing α)) :=
  ∃ g ∈ L, SubFactors f.scenario g.scenario ∧ SubFactors g.scenario f.scenario

private instance (f : Filing α) (L : List (Filing α)) : Decidable (represented f L) :=
  inferInstanceAs (Decidable (∃ g ∈ L, SubFactors f.scenario g.scenario ∧ SubFactors g.scenario f.scenario))

omit [DecidableEq α] in
private theorem represented_iff {f : Filing α} {L} :
    represented f L ↔ ∃ g ∈ L, SameFilingExt f g := by
  constructor
  · rintro ⟨g,hg,h,k⟩
    exact ⟨g,hg,fun x => ⟨h x,k x⟩⟩
  · rintro ⟨g,hg,h⟩
    exact ⟨g,hg,fun x => (h x).mp,fun x => (h x).mpr⟩

def extDedup : List (Filing α) → List (Filing α)
  | [] => []
  | f :: fs =>
    let rest := extDedup fs
    if represented f rest then rest else f :: rest

theorem extDedup_covers {f : Filing α} {P : List (Filing α)} (h : f ∈ P) :
    ∃ g ∈ extDedup P, SameFilingExt f g := by
  induction P with
  | nil => contradiction
  | cons a L ih =>
    simp only [extDedup]
    split <;> rename_i test
    · rcases List.mem_cons.mp h with rfl | h
      · exact represented_iff.mp test
      · exact ih h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨f,List.mem_cons_self,fun _ => Iff.rfl⟩
      · obtain ⟨g,hg,e⟩ := ih h
        exact ⟨g,List.mem_cons_of_mem _ hg,e⟩

theorem extDedup_distinct (P : List (Filing α)) :
    (extDedup P).Pairwise (fun f g => ¬ SameFilingExt f g) := by
  induction P with
  | nil => exact .nil
  | cons f P ih =>
    simp only [extDedup]
    split
    · exact ih
    · rename_i no
      exact .cons (fun g hg e => no (represented_iff.mpr ⟨g,hg,e⟩)) ih

omit [DecidableEq α] in
private theorem forced_transfer {B C : CaseBase α} (bc : SameBase B C) {q s}
    (forced : ParaForced B q s) : ParaForced C q s := by
  obtain ⟨a,ha,⟨out,rat,opp⟩,safe⟩ := forced
  obtain ⟨b,hb,ab⟩ := bc.1 a ha
  refine ⟨b,hb,⟨ab.outcome.symm.trans out,fun x hx => rat x ((ab.ratio x).mpr hx),
    fun x hx => (ab.facts x).mp (opp x hx)⟩,?_⟩
  rintro ⟨c,hc,clash⟩
  obtain ⟨d,hd,cd⟩ := bc.2 c hc
  exact safe ⟨d,hd,(conflict_congr (esymm ab) cd).mp clash⟩

private theorem legal_congr {B C : CaseBase α} (bc : SameBase B C) {f r k} :
    LegalReplyBounded k B f r ↔ LegalReplyBounded k C f r := by
  unfold LegalReplyBounded LegalReply Permissible
  rw [consistent_congr (base_cons bc (erefl r))]

private theorem uniform_transfer {ι : Type u} {A A' : ι → Prop} {D E : ι → CaseBase α}
    {k n P q s} (alive : ∀ i, A i ↔ A' i) (bases : ∀ i, A i → SameBase (D i) (E i))
    (win : UniformWinsWithin k n A D P q s) : UniformWinsWithin k n A' E P q s := by
  induction n generalizing A A' D E with
  | zero => exact fun i hi => forced_transfer (bases i ((alive i).mpr hi)) (win i ((alive i).mpr hi))
  | succ n ih =>
    rcases win with stop | ⟨f,hf,adm,play,next⟩
    · exact .inl (fun i hi => forced_transfer (bases i ((alive i).mpr hi)) (stop i ((alive i).mpr hi)))
    · have after r i : After k A D f r i ↔ After k A' E f r i :=
        ⟨fun h => ⟨(alive i).mp h.1,(legal_congr (bases i h.1)).mp h.2⟩,
         fun h => ⟨(alive i).mpr h.1,(legal_congr (bases i ((alive i).mpr h.1))).mpr h.2⟩⟩
      refine .inr ⟨f,hf,adm,?_,?_⟩
      · intro i hi
        obtain ⟨r,hr⟩ := play i ((alive i).mpr hi)
        exact ⟨r,(legal_congr (bases i ((alive i).mpr hi))).mp hr⟩
      · rintro r ⟨i,hi⟩
        exact ih (after r) (fun j hj => base_cons (bases j hj.1) (erefl r))
          (next r ⟨i,(after r i).mpr hi⟩)

omit [DecidableEq α] in
private theorem sem_duplicate {B : CaseBase α} {r t : Case α} (h : r ∈ B) (rt : Equivalent r t) :
    SameBase (t::B) B := by
  constructor
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨r,h,esymm rt⟩
    · exact ⟨x,hx,erefl x⟩
  · exact fun x hx => ⟨x,List.mem_cons_of_mem _ hx,erefl x⟩

omit [DecidableEq α] in
private theorem early {ι : Type u} {A : ι → Prop} {D : ι → CaseBase α} {k P q s}
    (stop : ∀ i, A i → ParaForced (D i) q s) (n : Nat) : UniformWinsWithin k n A D P q s := by
  cases n with
  | zero => exact stop
  | succ => exact .inl stop

private theorem normalize_ext {ι : Type u} {A : ι → Prop} {D : ι → CaseBase α} {k n P q s}
    (win : UniformWinsWithin k n A D P q s) (L : List (Filing α))
    (seen : ∀ f ∈ P, ¬ represented f L → ∃ t : Case α, SameFacts t.facts f.scenario ∧
      t.ratio.length ≤ k ∧ (∃ i, A i) ∧ ∀ i, A i → t ∈ D i) :
    UniformWinsWithin k L.length A D P q s := by
  induction n generalizing A D L with
  | zero => exact early win _
  | succ n ih =>
    rcases win with stop | ⟨f,hf,adm,play,next⟩
    · exact early stop _
    · by_cases fresh : represented f L
      · obtain ⟨g,hg,fg⟩ := represented_iff.mp fresh
        obtain ⟨before,tail,rfl⟩ := List.append_of_mem hg
        have size : (before ++ g :: tail).length = (before ++ tail).length + 1 := by simp only [List.length_append,List.length_cons,Nat.add_succ]
        rw [size]
        refine .inr ⟨f,hf,adm,play,?_⟩
        intro r possible
        obtain ⟨i,hi⟩ := possible
        apply ih (next r ⟨i,hi⟩) (before++tail)
        intro z hz absent
        by_cases was : represented z (before ++ g :: tail)
        · obtain ⟨v,hv,zv⟩ := represented_iff.mp was
          have vg : v = g := by
            rcases List.mem_append.mp hv with h | h
            · exact False.elim (absent (represented_iff.mpr ⟨v,List.mem_append_left _ h,zv⟩))
            · rcases List.mem_cons.mp h with e | h
              · exact e
              · exact False.elim (absent (represented_iff.mpr ⟨v,List.mem_append_right _ h,zv⟩))
          subst v
          have matchFacts := hi.2.1.1.2
          exact ⟨r,matchFacts ▸ facts_trans fg (facts_symm zv),hi.2.2,⟨i,hi⟩,
            fun _ _ => List.mem_cons_self⟩
        · obtain ⟨t,te,cap,_,old⟩ := seen z hz was
          exact ⟨t,te,cap,⟨i,hi⟩,fun j live => List.mem_cons_of_mem _ (old j live.1)⟩
      · obtain ⟨t,te,cap,⟨i,hi⟩,old⟩ := seen f hf fresh
        let r := refile t f te
        have same j (hj : A j) : SameBase (r :: D j) (D j) := sem_duplicate (old j hj) (refile_equiv te)
        have legal j (hj : A j) : LegalReplyBounded k (D j) f r := by
          obtain ⟨u,hu⟩ := play j hj
          have ok : Consistent (D j) := fun bad => hu.1.2 (transfer_bad
            (C := u :: D j) (fun a h => ⟨a,List.mem_cons_of_mem _ h,erefl a⟩) bad)
          exact ⟨⟨⟨rfl,rfl⟩,(consistent_congr (same j hj)).mpr ok⟩,cap⟩
        apply ih (A := A) (D := D) _ L seen
        exact uniform_transfer (fun j => ⟨fun h => h.1,fun h => ⟨h,legal j h⟩⟩)
          (fun j h => same j h.1) (next r ⟨i,hi,legal i hi⟩)

theorem uniform_ext_horizon {ι : Type u} {A : ι → Prop} {D : ι → CaseBase α} {k n P q s}
    (win : UniformWinsWithin k n A D P q s) : UniformWinsWithin k (extDedup P).length A D P q s :=
  normalize_ext win _ (fun _ hf no => False.elim (no (represented_iff.mpr (extDedup_covers hf))))

theorem bounded_ext_horizon {B : CaseBase α} {k n P q s} (win : Win k n P B q s) :
    Win k (extDedup P).length P B q s :=
  (uniformWins_singleton_iff k _ () (fun _ => B) P q s).mp
    (uniform_ext_horizon ((uniformWins_singleton_iff k n () (fun _ => B) P q s).mpr win))

/-- The repository's structural filing equality distinguishes these two admissible
filings, while the extensional pool charges their common signed scenario once. -/
theorem reordered_pool_strict :
    let a : Factor Nat := ⟨0,.plaintiff⟩
    let b : Factor Nat := ⟨1,.defendant⟩
    let P : List (Filing Nat) := [⟨String.ofList [],[a,b]⟩,⟨String.ofList [],[b,a]⟩]
    (extDedup P).length = 1 ∧ P.eraseDups.length = 2 := by decide

namespace SameCapHittingSetClamped
open VerifiedSolver SameCapHittingSet

def HasHittingSet (U : List Nat) (H : List (List Nat)) (k : Nat) : Prop :=
  ∃ S : List Nat, S.length ≤ k ∧ S ⊆ U ∧ Hits S H

/-- Empty ratios are excluded by the case structure at every filing and docket. -/
theorem no_zero_reply {β : Type} [DecidableEq β] (B : CaseBase β) (f : Filing β) :
    ¬ ∃ r, LegalReplyBounded 0 B f r := by
  rintro ⟨r,hr⟩
  exact r.ratio_nonempty (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hr.2))

theorem source_zero_iff (U : List Nat) (H : List (List Nat)) :
    HasHittingSet U H 0 ↔ H = [] := by
  constructor
  · rintro ⟨S,h,_,hits⟩
    obtain rfl : S = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
    cases H with
    | nil => rfl
    | cons E H =>
      obtain ⟨_,_,bad⟩ := hits E List.mem_cons_self
      cases bad
  · rintro rfl
    exact ⟨[],Nat.le_refl 0,List.nil_subset _,fun _ h ↦ nomatch h⟩

theorem zero_cap_obstruction {β : Type} [DecidableEq β] (U : List Nat)
    (B : CaseBase β) (f : Filing β) :
    HasHittingSet U [] 0 ∧ ¬ ∃ r, LegalReplyBounded 0 B f r :=
  ⟨(source_zero_iff U []).mpr rfl,no_zero_reply B f⟩

private abbrev yesAtom : Factor Label := ⟨.real 0,.plaintiff⟩

private def small (yes : Bool) : Filing Label :=
  ⟨String.ofList [],if yes then [yesAtom,⟨.real 0,.defendant⟩] else []⟩

private def yesCase : Case Label where
  name := String.ofList []
  facts := (small true).scenario
  ratio := [yesAtom]
  outcome := .plaintiff
  ratio_nonempty := by decide
  ratio_in_facts := fun _ h ↦ List.mem_cons.mp h |>.elim (fun e ↦ e ▸ List.mem_cons_self) (fun h ↦ nomatch h)
  ratio_polarity := by intro x h; obtain rfl := List.mem_singleton.mp h; rfl

private theorem small_correct (yes : Bool) (k : Nat) (pos : 0 < k) :
    (∃ r, LegalReplyBounded k [] (small yes) r) ↔ yes = true := by
  cases yes with
  | false =>
    constructor
    · rintro ⟨r,hr⟩
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ r.ratio_nonempty
      have mem := r.ratio_in_facts _ hx
      rw [hr.1.1.2] at mem
      exact False.elim (List.not_mem_nil mem)
    · intro h; cases h
  | true =>
    refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨yesCase,⟨⟨rfl,rfl⟩,?_⟩,pos⟩⟩
    intro bad
    obtain ⟨a,ha,b,hb,h⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
    obtain rfl := List.mem_singleton.mp ha
    obtain rfl := List.mem_singleton.mp hb
    cases h.1

def allHit (U : List Nat) (H : List (List Nat)) : Bool :=
  H.all fun E ↦ E.any fun x ↦ U.contains x

theorem allHit_iff (U : List Nat) (H : List (List Nat)) :
    allHit U H = true ↔ Hits U H := by
  simp only [allHit,List.all_eq_true,List.any_eq_true,List.contains_iff_mem,Hits]

private theorem large_source {U H k} (bound : List.length U ≤ k) :
    HasHittingSet U H k ↔ allHit U H = true := by
  rw [allHit_iff]
  constructor
  · rintro ⟨S,_,sub,hits⟩ E hE
    obtain ⟨x,hx,mem⟩ := hits E hE
    exact ⟨x,hx,sub mem⟩
  · exact fun h ↦ ⟨U,bound,fun _ h ↦ h,h⟩

/-- The cap is supplied unchanged to the target. At zero the only possible target
answer is negative. The small negative filing has no facts. -/
def encode (U : List Nat) (H : List (List Nat)) (k : Nat) : CaseBase Label × Filing Label :=
  if pos : 0 < k then
    if k ≤ U.length then (SameCapHittingSet.base U H k pos,SameCapHittingSet.filing U k)
    else ([],small (allHit U H))
  else ([],small false)

theorem exact_positive {U H k} (pos : 0 < k) :
    HasHittingSet U H k ↔ ∃ r, LegalReplyBounded k (encode U H k).1 (encode U H k).2 r := by
  unfold encode
  rw [dite_eq_left pos]
  split
  · exact same_cap_hitting_set_iff U H k pos
  · rename_i large
    exact (large_source (Nat.le_of_lt (Nat.lt_of_not_ge large))).trans
      (small_correct _ k pos).symm

/-- The sole excluded inputs are precisely the zero-cap instances with no edges. -/
theorem exact_domain (U : List Nat) (H : List (List Nat)) (k : Nat) :
    (HasHittingSet U H k ↔ ∃ r, LegalReplyBounded k (encode U H k).1 (encode U H k).2 r) ↔
      0 < k ∨ H ≠ [] := by
  cases k with
  | succ n => exact ⟨fun _ ↦ Or.inl (Nat.zero_lt_succ n), fun _ ↦ exact_positive (Nat.zero_lt_succ n)⟩
  | zero =>
    have impossible := no_zero_reply (encode U H 0).1 (encode U H 0).2
    rw [source_zero_iff]
    exact ⟨fun h ↦ Or.inr (fun e ↦ impossible (h.mp e)),
      fun h ↦ ⟨fun e ↦ False.elim (h.elim (Nat.lt_irrefl 0) (fun ne ↦ ne e)),
        fun r ↦ False.elim (impossible r)⟩⟩

theorem historical_cap (U : List Nat) (H : List (List Nat)) (k : Nat) :
    ∀ c ∈ (encode U H k).1, c.ratio.length ≤ k := by
  unfold encode
  split
  · rename_i pos
    split
    · exact fun c hc ↦ ((reduction_size U H k pos).2.2.2.2 c hc).2.1
    · exact fun _ h ↦ nomatch h
  · exact fun _ h ↦ nomatch h

def labelBits : Label → Nat
  | .real i | .marker i => 1 + natBits i

private theorem bit_mem {β : Type} (w : β → Nat) {L : List β} {x : β}
    (hx : x ∈ L) : w x ≤ listBits w L := by
  induction L with
  | nil => cases hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact Nat.le_add_right_of_le (Nat.le_add_left _ _)
    · exact Nat.le_add_left_of_le (ih h)

private theorem list_budget {β : Type} (w : β → Nat) (L : List β) (b : Nat)
    (bound : ∀ x ∈ L, w x ≤ b) : listBits w L ≤ 1 + L.length * (1+b) := by
  induction L with
  | nil => simp only [listBits,List.length_nil,Nat.zero_mul,Nat.add_zero,Nat.le_refl]
  | cons x xs ih =>
    change (1 + w x) + listBits w xs ≤ _
    rw [List.length_cons,Nat.succ_mul,←Nat.add_assoc,Nat.add_comm _ (1+b)]
    exact Nat.add_le_add (Nat.add_le_add_left (bound x List.mem_cons_self) 1)
      (ih (fun y hy ↦ bound y (List.mem_cons_of_mem _ hy)))

private abbrev realF (i : Nat) : Factor Label := ⟨.real i,.plaintiff⟩
private abbrev markF (i : Nat) : Factor Label := ⟨.marker i,.plaintiff⟩
private abbrev oppF (i : Nat) : Factor Label := ⟨.marker i,.defendant⟩

private def inRange (U : List Nat) (k : Nat) (x : Factor Label) : Prop :=
  match x.id with
  | .real i => i ∈ U
  | .marker i => i ≤ k

private theorem within_file (U : List Nat) (k : Nat) :
    ∀ x ∈ (SameCapHittingSet.filing U k).scenario, inRange U k x := by
  intro x hx
  change x ∈ (U.map realF ++ (List.range (k+1)).map markF) ++ (List.range (k+1)).map oppF at hx
  rcases List.mem_append.mp hx with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact hi
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact Nat.le_of_lt_succ (List.mem_range.mp hi)
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact Nat.le_of_lt_succ (List.mem_range.mp hi)

private theorem rest_bound {k j t : Nat}
    (h : t ∈ (List.range k).map (fun i ↦ if i < j then i else i+1)) : t ≤ k := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have lt := List.mem_range.mp hi
  split
  · exact Nat.le_of_lt lt
  · exact lt

private theorem within_case {U H k hk c} (hc : c ∈ SameCapHittingSet.base U H k hk) :
    c.name = String.ofList [] ∧ ∀ x ∈ c.facts, inRange U k x := by
  unfold SameCapHittingSet.base at hc
  rcases List.mem_append.mp hc with a | b
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp a
    refine ⟨rfl,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact Nat.le_of_lt_succ (List.mem_range.mp hi)
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
      exact rest_bound hj
  · obtain ⟨E,_,h⟩ := List.mem_flatMap.mp b
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    refine ⟨rfl,?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
        exact (List.mem_filter.mp hi).1
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
        exact rest_bound hi
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact rest_bound hi

private theorem atom_budget {U k x N} (h : inRange U k x) (u : listBits natBits U ≤ N)
    (cap : k ≤ N) : factorBits labelBits x ≤ 1+(1+(2*(N+1)+1)) := by
  cases x with | mk id side =>
    cases id with
    | real i =>
      apply Nat.add_le_add_left
      apply Nat.add_le_add_left
      have b := Nat.le_trans (bit_mem natBits h) u
      exact Nat.le_trans b (Nat.le.step (Nat.le_trans (Nat.le_succ _)
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))))
    | marker i =>
      apply Nat.add_le_add_left
      apply Nat.add_le_add_left
      exact Nat.add_le_add_right
        (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.le_trans (Nat.log2_le_self i) (Nat.le_trans h cap)))) 1

private def atomBudget (n : Nat) := 1+(1+(2*(n+1)+1))
private def seqBudget (len elem : Nat) := 1+len*(1+elem)

/-- A degree-four upper bound. The guard-block count is quadratic, each case
has linearly many entries and each output identifier costs at most linearly many bits. -/
def rawBitBudget (n : Nat) : Nat :=
  let entry := atomBudget n
  let caseCost := 3 + seqBudget (n+2*n) entry + 1 + seqBudget n entry
  seqBudget ((n+1)+n*(n+1)) caseCost + (3 + seqBudget (n+2*(n+1)) entry)

private theorem seq_le {β : Type} {w : β → Nat} {L : List β} {b n}
    (size : L.length ≤ n) (el : ∀ x ∈ L, w x ≤ b) : listBits w L ≤ seqBudget n b :=
  Nat.le_trans (list_budget w L b el) (Nat.add_le_add_left (Nat.mul_le_mul_right _ size) 1)

private theorem raw_bits {U H k n} (hk : 0 < k)
    (u : listBits natBits U ≤ n) (rows : H.length ≤ n) (cap : k ≤ n) :
    baseBits labelBits (SameCapHittingSet.base U H k hk) +
      filingBits labelBits (SameCapHittingSet.filing U k) ≤ rawBitBudget n := by
  have len := Nat.le_trans (listBits_count natBits U) u
  obtain ⟨_,_,nb,nf,sizes⟩ := reduction_size U H k hk
  apply Nat.add_le_add
  · apply seq_le (nb ▸ Nat.add_le_add (Nat.succ_le_succ cap) (Nat.mul_le_mul rows (Nat.succ_le_succ cap)))
    intro c hc
    obtain ⟨nm,inv⟩ := within_case hc
    obtain ⟨_,r,f⟩ := sizes c hc
    unfold caseBits
    rw [nm]
    refine Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left ?_ 3) 1) ?_
    · exact seq_le (Nat.le_trans f (Nat.add_le_add len (Nat.mul_le_mul_left 2 cap)))
        (fun x hx ↦ atom_budget (inv x hx) u cap)
    · exact seq_le (Nat.le_trans r cap) (fun x hx ↦ atom_budget (inv x (c.ratio_in_facts x hx)) u cap)
  · apply Nat.add_le_add_left _ 3
    exact seq_le (nf ▸ Nat.add_le_add len (Nat.mul_le_mul_left 2 (Nat.succ_le_succ cap)))
      (fun x hx ↦ atom_budget (within_file U k x hx) u cap)

private theorem universe_bits (U H k) : listBits natBits U ≤ hittingSetBits U H k :=
  Nat.le_add_right_of_le (Nat.le_add_right _ _)

private theorem rows_bits (U H k) : List.length H ≤ hittingSetBits U H k :=
  Nat.le_add_right_of_le (Nat.le_add_left_of_le (listBits_count (listBits natBits) H))

theorem raw_binary_size (U H k) (hk : 0 < k) :
    baseBits labelBits (SameCapHittingSet.base U H k hk) +
      filingBits labelBits (SameCapHittingSet.filing U k) ≤ rawBitBudget (hittingSetBits U H k + k) :=
  raw_bits hk (Nat.le_add_right_of_le (universe_bits U H k))
    (Nat.le_add_right_of_le (rows_bits U H k)) (Nat.le_add_left _ _)

/-- The bounded positive branch reuses the frozen construction. Both other branches
emit constant data, including their empty docket. The cap is an external target parameter. -/
theorem clamped_binary_size (U H k) :
    baseBits labelBits (encode U H k).1 + filingBits labelBits (encode U H k).2 ≤
      rawBitBudget (hittingSetBits U H k) + 20 := by
  have smallBound (b : Bool) :
      baseBits labelBits [] + filingBits labelBits (small b) ≤ 20 := by cases b <;> decide
  unfold encode
  split
  · rename_i hk
    split
    · rename_i cap
      exact Nat.le_add_right_of_le (raw_bits hk (universe_bits U H k) (rows_bits U H k)
        (Nat.le_trans cap (Nat.le_trans (listBits_count natBits U) (universe_bits U H k))))
    · exact Nat.le_add_left_of_le (smallBound _)
  · exact Nat.le_add_left_of_le (smallBound _)

private def firstRuling {β : Type} (f : Filing β) (x : Factor β) (hx : x ∈ f.scenario) :
    Case β where
  name := f.id
  facts := f.scenario
  ratio := [x]
  outcome := x.side
  ratio_nonempty := List.cons_ne_nil _ _
  ratio_in_facts := fun _ h ↦ List.mem_singleton.mp h ▸ hx
  ratio_polarity := fun _ h ↦ List.mem_singleton.mp h ▸ rfl

/-- Exact admissibility boundary for any empty-docket terminal gadget at a positive cap.
In particular, an admissible filing cannot encode a negative answer this way. -/
theorem empty_docket_iff {β : Type} [DecidableEq β] (k : Nat) (pos : 0 < k) (f : Filing β) :
    (∃ r, LegalReplyBounded k [] f r) ↔ f.scenario ≠ [] := by
  constructor
  · rintro ⟨r,hr⟩ e
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ r.ratio_nonempty
    have mem := r.ratio_in_facts _ hx
    rw [hr.1.1.2,e] at mem
    cases mem
  · intro ne
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
    let r := firstRuling f x hx
    refine ⟨r,⟨⟨rfl,rfl⟩,?_⟩,pos⟩
    intro bad
    obtain ⟨a,ha,b,hb,h⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
    obtain rfl := List.mem_singleton.mp ha
    obtain rfl := List.mem_singleton.mp hb
    have e := h.1
    cases side : (firstRuling f x hx).outcome <;> rw [side] at e <;> contradiction

theorem oversized_no_witness (k : Nat) (pos : 0 < k) :
    ¬ HasHittingSet [] [[]] k ∧
      (encode [] [[]] k).1 = [] ∧ (encode [] [[]] k).2.scenario = [] := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨S,_,_,hits⟩
    obtain ⟨x,h,_⟩ := hits [] List.mem_cons_self
    cases h
  all_goals simp only [encode,dite_eq_left pos,List.length_nil,ite_eq_right (Nat.not_le_of_gt pos)] <;> rfl

/-- A full-pass reference evaluator. One step observes one list cell or its terminal
tag. A numeric comparison is one additional primitive. Both operands have already
been decoded as natural numbers. This is a list-operation model, not a tape model. -/
private def scanAny {β : Type} (p : β → Bool × Nat) : List β → Bool × Nat
  | [] => (false,1)
  | x :: xs =>
    let (answer,work) := p x
    let (tail,rest) := scanAny p xs
    (answer || tail,1+work+rest)

private theorem scanAny_value {β : Type} (p : β → Bool × Nat) (xs : List β) :
    (scanAny p xs).1 = xs.any (fun x ↦ (p x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [scanAny,List.any_cons,←ih]

private theorem scanAny_cost {β : Type} (p : β → Bool × Nat) (xs : List β) (b : Nat)
    (bounded : ∀ x ∈ xs, (p x).2 ≤ b) : (scanAny p xs).2 ≤ seqBudget xs.length b := by
  induction xs with
  | nil => simp only [scanAny,seqBudget,List.length_nil,Nat.zero_mul,Nat.add_zero,Nat.le_refl]
  | cons x xs ih =>
    change 1+(p x).2+(scanAny p xs).2 ≤ _
    rw [seqBudget,List.length_cons,Nat.succ_mul,←Nat.add_assoc,Nat.add_comm _ (1+b)]
    exact Nat.add_le_add (Nat.add_le_add_left (bounded x List.mem_cons_self) _)
      (ih (fun _ h ↦ bounded _ (List.mem_cons_of_mem _ h)))

private def lookup (xs : List Nat) (x : Nat) := scanAny (fun y ↦ (y == x,1)) xs

private theorem lookup_value (xs : List Nat) (x : Nat) : (lookup xs x).1 = xs.contains x := by
  rw [lookup,scanAny_value]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,beq_iff_eq,List.contains_iff_mem]
  exact ⟨fun ⟨_,h,e⟩ ↦ e ▸ h,fun h ↦ ⟨x,h,rfl⟩⟩

/-- Computes the oversized-branch result together with its actual list-pass charge.
All passes are exhaustive, even if a short-circuiting implementation could stop early. -/
def decideHitsCounted (U : List Nat) (H : List (List Nat)) : Bool × Nat :=
  let scan := scanAny (fun E ↦
    let row := scanAny (lookup U) E
    (!row.1,row.2)) H
  (!scan.1,scan.2)

theorem decideHitsCounted_value (U H) : (decideHitsCounted U H).1 = allHit U H := by
  simp only [decideHitsCounted,scanAny_value,lookup_value,allHit,List.all_eq_not_any_not]

private theorem seq_mono {a b c d : Nat} (len : a ≤ c) (el : b ≤ d) :
    seqBudget a b ≤ seqBudget c d :=
  Nat.add_le_add_left (Nat.mul_le_mul len (Nat.add_le_add_left el 1)) 1

private theorem row_len {H : List (List Nat)} {E : List Nat} (he : E ∈ H) :
    E.length ≤ listBits (listBits natBits) H := Nat.le_trans (listBits_count natBits E) (bit_mem _ he)

private theorem matrix_bits (U H k) : listBits (listBits natBits) H ≤ hittingSetBits U H k :=
  Nat.le_add_right_of_le (Nat.le_add_left _ _)

def decisionStepBudget (n : Nat) := seqBudget n (seqBudget n (seqBudget n 1))

theorem decideHitsCounted_steps (U H k) :
    (decideHitsCounted U H).2 ≤ decisionStepBudget (hittingSetBits U H k) := by
  let n := hittingSetBits U H k
  have lu := Nat.le_trans (listBits_count natBits U) (universe_bits U H k)
  apply Nat.le_trans (scanAny_cost _ H _ ?_) (seq_mono (rows_bits U H k) (Nat.le_refl _))
  intro E he
  apply Nat.le_trans (scanAny_cost _ E _ ?_) (seq_mono (Nat.le_trans (row_len he) (matrix_bits U H k)) (Nat.le_refl _))
  intro x _
  exact Nat.le_trans (scanAny_cost _ U 1 (fun _ _ ↦ Nat.le_refl _)) (seq_mono lu (Nat.le_refl _))

/-- The reduction always produces a consistent history. On nontrivial positive
inputs it preserves both reduction promises, including admissibility of the filing. -/
theorem consistent_history (U H k) : Consistent (encode U H k).1 := by
  have emptyOK : Consistent ([] : CaseBase Label) := by
    intro h
    obtain ⟨_,m,_⟩ := (inconsistent_iff_pairwise_conflict _).mp h
    cases m
  unfold encode
  split
  · rename_i hk
    split
    · exact (reduction_size U H k hk).1
    · exact emptyOK
  · exact emptyOK

theorem admissible_iff (U H k) :
    AdmissibleFiling (encode U H k).2 ↔ 0 < k ∧ (k ≤ U.length ∨ Hits U H) := by
  have smallAdm (b : Bool) : AdmissibleFiling (small b) ↔ b = true := by
    cases b with
    | false => exact ⟨fun h ↦ False.elim (h .plaintiff rfl),fun h ↦ nomatch h⟩
    | true => exact ⟨fun _ ↦ rfl, fun _ s ↦ by cases s <;> decide⟩
  unfold encode
  split
  · rename_i hk
    split
    · rename_i h
      exact ⟨fun _ ↦ ⟨hk,Or.inl h⟩,fun _ ↦ (reduction_size U H k hk).2.1⟩
    · rename_i h
      exact ⟨fun a ↦ ⟨hk,Or.inr ((allHit_iff U H).mp ((smallAdm _).mp a))⟩,
        fun a ↦ (smallAdm _).mpr ((allHit_iff U H).mpr (a.2.resolve_left h))⟩
  · rename_i hk
    exact ⟨fun a ↦ False.elim (Bool.noConfusion ((smallAdm false).mp a)),
      fun h ↦ False.elim (hk h.1)⟩

/-- Charging a finite range of known length uses one tag per iteration and one at the
end. The body is charged separately. A marker skipping index i compares its index
with i and adds zero or one. The reference traversal charges both operations. -/
private def rangeCost (n body : Nat) := seqBudget n body

/-- Loop visits of a direct streaming traversal of the raw constructor. The filing
streams U and two marker ranges. Each initial guard traverses one skipped-index
range. Each edge has one case per marker; each such case scans U against E, then
emits three skipped-index ranges (two in its facts and one in its ratio). Every
lookup traverses its actual input, with one tag and one equality per element.
The separate bit-emission term below pays for every emitted tag and payload bit. -/
def rawVisits (U : List Nat) (H : List (List Nat)) (k : Nat) : Nat :=
  let file := rangeCost U.length 0 + 2*rangeCost (k+1) 0
  let first := rangeCost (k+1) (rangeCost k 2)
  let later := listBits (fun E ↦ rangeCost (k+1)
    (listBits (fun x ↦ (lookup E x).2) U + 3*rangeCost k 2)) H
  file+first+later

def rawSteps (U H k) (hk : 0 < k) :=
  rawVisits U H k +
    (baseBits labelBits (SameCapHittingSet.base U H k hk) +
     filingBits labelBits (SameCapHittingSet.filing U k))

def rawVisitBudget (z : Nat) : Nat :=
  rangeCost z 0 + 2*rangeCost (z+1) 0 + rangeCost (z+1) (rangeCost z 2) +
    seqBudget z (rangeCost (z+1) (seqBudget z (seqBudget z 1) + 3*rangeCost z 2))

private theorem visits_bound {U H k z} (u : U.length ≤ z) (h : H.length ≤ z)
    (e : ∀ E ∈ H, List.length E ≤ z) (b : k ≤ z) : rawVisits U H k ≤ rawVisitBudget z := by
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (seq_mono u (Nat.le_refl 0))
    (Nat.mul_le_mul_left 2 (seq_mono (Nat.succ_le_succ b) (Nat.le_refl 0))))
    (seq_mono (Nat.succ_le_succ b) (seq_mono b (Nat.le_refl 2)))) (seq_le h ?_)
  intro E he
  apply seq_mono (Nat.succ_le_succ b)
  refine Nat.add_le_add (seq_le u ?_) (Nat.mul_le_mul_left 3 (seq_mono b (Nat.le_refl 2)))
  intro x _
  exact Nat.le_trans (scanAny_cost _ E 1 (fun _ _ ↦ Nat.le_refl _)) (seq_mono (e E he) (Nat.le_refl 1))

private theorem raw_work {U H k z} (hk : 0 < k) (n : hittingSetBits U H k ≤ z) (b : k ≤ z) :
    rawSteps U H k hk ≤ rawVisitBudget z + rawBitBudget z := by
  have u := Nat.le_trans (universe_bits U H k) n
  have h := Nat.le_trans (rows_bits U H k) n
  exact Nat.add_le_add (visits_bound (Nat.le_trans (listBits_count _ _) u) h
    (fun _ he ↦ Nat.le_trans (row_len he) (Nat.le_trans (matrix_bits U H k) n)) b)
    (raw_bits hk u h b)

theorem raw_steps_bound (U H k) (pos : 0 < k) :
    rawSteps U H k pos ≤ rawVisitBudget (hittingSetBits U H k+k) + rawBitBudget (hittingSetBits U H k+k) :=
  raw_work pos (Nat.le_add_right _ _) (Nat.le_add_left _ _)

/-- A full traversal of U computes its length, followed by two branch comparisons.
Output is serialized explicitly. Numeric comparisons are primitive operations
on decoded identifiers; this is not a Turing-machine tape model. -/
def stepCount (U : List Nat) (H : List (List Nat)) (k : Nat) : Nat :=
  U.length+3 + (if pos : 0 < k then
    if k ≤ U.length then rawSteps U H k pos
    else (decideHitsCounted U H).2 +
      (baseBits labelBits [] + filingBits labelBits (small (decideHitsCounted U H).1))
    else baseBits labelBits [] + filingBits labelBits (small false))

def stepBudget (n : Nat) := n+3 + ((rawVisitBudget n+rawBitBudget n)+(decisionStepBudget n+20))

/-- The list-step bound and the output-size bound both cover zero and oversized caps. -/
theorem clamped_steps_bound (U H k) : stepCount U H k ≤ stepBudget (hittingSetBits U H k) := by
  have u := Nat.le_trans (listBits_count _ U) (universe_bits U H k)
  have smallBound (b : Bool) : baseBits labelBits [] + filingBits labelBits (small b) ≤ 20 := by
    cases b <;> decide
  apply Nat.add_le_add (Nat.add_le_add_right u 3)
  split
  · rename_i pos
    split
    · rename_i b
      exact Nat.le_add_right_of_le (raw_work pos (Nat.le_refl _) (Nat.le_trans b u))
    · exact Nat.le_add_left_of_le (Nat.add_le_add (decideHitsCounted_steps U H k) (smallBound _))
  · exact Nat.le_add_left_of_le (Nat.le_add_left_of_le (smallBound false))

/-- Wire size and work when the target explicitly stores the identical binary cap too. -/
theorem clamped_full_cost (U H k) :
    let size := hittingSetBits U H k
    (baseBits labelBits (encode U H k).1 + filingBits labelBits (encode U H k).2 + natBits k ≤
      rawBitBudget size + 20 + size) ∧
      stepCount U H k + natBits k ≤ stepBudget size + size := by
  have cap : natBits k ≤ hittingSetBits U H k := Nat.le_add_left _ _
  exact ⟨Nat.add_le_add (clamped_binary_size U H k) cap,Nat.add_le_add (clamped_steps_bound U H k) cap⟩

/-- Inhabited positive-cap branches, including a repeated factor and an empty edge. -/
theorem branch_witnesses :
    HasHittingSet [0,0] [[0],[0]] 1 ∧ HasHittingSet [0] [[0]] 2 ∧
      ¬ HasHittingSet [0] [[]] 2 := by
  refine ⟨⟨[0],by decide,by decide,?_⟩,⟨[0],by decide,by decide,?_⟩,?_⟩
  · intro E h
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at h
    subst E; exact ⟨0,List.mem_cons_self,List.mem_cons_self⟩
  · intro E h; obtain rfl := List.mem_singleton.mp h
    exact ⟨0,List.mem_cons_self,List.mem_cons_self⟩
  · rintro ⟨_,_,_,hit⟩
    obtain ⟨_,bad,_⟩ := hit _ List.mem_cons_self
    cases bad

end SameCapHittingSetClamped

namespace QuantifiedBinary
open QuantifiedCNF QuantifiedCapture WidthOne

private def fileIndex : File → Nat
  | .variableAt i _ | .clauseAt i => i
  | .bridge | .goal => 0

private def pivotIndices : Pivot → Nat × Nat
  | .value i _ | .variableEscape i _ | .clauseEscape i => (i,0)
  | .literal j l => (j,l.var)
  | _ => (0,0)

private def indices : Id → Nat × Nat
  | .plain p => pivotIndices p
  | .guard f _ => (fileIndex f,0)

/-- A seven-bit tag encodes the constructor and Boolean flags, including the sign
of a literal. Two self-delimiting natural fields carry indices; unused fields are zero. -/
def labelBits (a : Id) : Nat := 7+natBits (indices a).1+natBits (indices a).2

private theorem source_counts (Q : Formula) :
    Q.quantifiers.length ≤ qbfBits Q ∧ Q.matrix.length ≤ qbfBits Q ∧
    occurrences Q.matrix ≤ qbfBits Q := by
  have lits (m : Matrix) : occurrences m ≤ cnfBits m := by
    induction m with
    | nil => decide
    | cons c m ih =>
      change (c ++ m.flatten).length ≤ _
      rw [List.length_append]
      exact Nat.add_le_add (Nat.le_add_left_of_le (listBits_count _ c)) ih
  exact ⟨Nat.le_add_right_of_le (listBits_count _ Q.quantifiers),
    Nat.le_add_left_of_le (listBits_count _ Q.matrix),Nat.le_add_left_of_le (lits Q.matrix)⟩

private theorem owner_index (Q : Formula) (f : File) (hf : f ∈ files Q) :
    fileIndex f ≤ qbfBits Q + 1 := by
  have ⟨vs,cs,_⟩ := source_counts Q
  have ⟨ps,ms,_⟩ := normalization_size Q
  change f ∈ (((paddedPrefix Q).zipIdx.flatMap (fun (q,i) ↦ variableFiles i q) ++ [.bridge]) ++
    (List.range (matrix Q).length).map File.clauseAt) ++ [.goal] at hf
  rcases List.mem_append.mp hf with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨⟨q,i⟩,hi,off⟩ := List.mem_flatMap.mp h
        have mem : i ∈ (List.range (paddedPrefix Q).length) := by
          rw [List.range_eq_range',←List.zipIdx_map_snd]
          exact List.mem_map.mpr ⟨(q,i),hi,rfl⟩
        have lim := List.mem_range.mp mem
        have b : i ≤ qbfBits Q+1 :=
          Nat.le_trans (Nat.le_of_lt lim) (Nat.le_trans ps (Nat.succ_le_succ vs))
        cases q <;> simp only [variableFiles,List.mem_cons,List.not_mem_nil,or_false] at off
        · rcases off with rfl | rfl <;> exact b
        · obtain rfl := off; exact b
      · obtain rfl := List.mem_singleton.mp h; exact Nat.zero_le _
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      exact Nat.le.step (Nat.le_trans (Nat.le_of_lt (List.mem_range.mp hj)) (Nat.le_trans ms cs))
  · obtain rfl := List.mem_singleton.mp h; exact Nat.zero_le _

private theorem lookup_mem {β : Type} {xs : List β} {j : Nat} {x : β}
    (h : xs[j]? = some x) : x ∈ xs := by
  induction xs generalizing j with
  | nil => cases j <;> cases h
  | cons a xs ih =>
    cases j with
    | zero => exact Option.some.inj h ▸ List.mem_cons_self
    | succ j => exact List.mem_cons_of_mem a (ih h)

private def cachedOptions (m : Matrix) : File → List Pivot
  | .variableAt i b =>
    (if i = 0 then [] else [.variableEscape i b]) ++
      (match b with | none => [.value i false,.value i true] | some v => [.value i v])
  | .bridge => [.bridgeEscape,.bridgeProgress]
  | .clauseAt j => .clauseEscape j :: ((m[j]?).getD []).map (.literal j)
  | .goal => [.goalEscape,.goalProgress]

private theorem pivot_bound_indices {Q f p} (hf : f ∈ files Q) (hp : p ∈ options Q f) :
    (pivotIndices p).1 ≤ qbfBits Q+1 ∧ (pivotIndices p).2 ≤ qbfBits Q+1 := by
  have b := owner_index Q f hf
  have eq : cachedOptions (matrix Q) f = options Q f := by cases f <;> rfl
  rw [←eq] at hp
  cases f with
  | variableAt i choice =>
    rcases List.mem_append.mp hp with skip | value
    · split at skip
      · cases skip
      · obtain rfl := List.mem_singleton.mp skip; exact ⟨b,Nat.zero_le _⟩
    · cases choice with
      | none =>
        rcases List.mem_cons.mp value with rfl | h
        · exact ⟨b,Nat.zero_le _⟩
        · obtain rfl := List.mem_singleton.mp h; exact ⟨b,Nat.zero_le _⟩
      | some v => obtain rfl := List.mem_singleton.mp value; exact ⟨b,Nat.zero_le _⟩
  | clauseAt j =>
    rcases List.mem_cons.mp hp with rfl | hm
    · exact ⟨b,Nat.zero_le _⟩
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
      refine ⟨b,?_⟩
      have cMem : ((matrix Q)[j]?).getD [] ∈ matrix Q := by
        cases e : (matrix Q)[j]? with
        | none => simp only [e,Option.getD_none,List.not_mem_nil] at hl
        | some c => exact lookup_mem e
      obtain ⟨c,hc,eq⟩ := List.mem_map.mp cMem
      rw [←eq] at hl
      exact Nat.le.step (Nat.le_trans (Nat.le_of_lt (Q.wellScoped c (List.mem_filter.mp hc).1 l
        (List.mem_eraseDups.mp hl))) (source_counts Q).1)
  | bridge | goal =>
    rcases List.mem_cons.mp hp with rfl | h
    · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    · obtain rfl := List.mem_singleton.mp h; exact ⟨Nat.zero_le _,Nat.zero_le _⟩

private theorem menu_indices {Q f x} (hf : f ∈ files Q) (hx : x ∈ (menu Q f).facts) :
    (pivotIndices x.id).1 ≤ qbfBits Q+1 ∧ (pivotIndices x.id).2 ≤ qbfBits Q+1 := by
  obtain ⟨p,hm,rfl⟩ := List.mem_map.mp hx
  rcases List.mem_append.mp hm with h | h
  · rcases List.mem_append.mp h with h | h
    · exact pivot_bound_indices hf h
    · obtain ⟨i,hi,ho⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
      exact pivot_bound_indices hi ho
  · split at h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    · cases h

private def AtMost (n : Nat) (x : Factor Id) : Prop :=
  (indices x.id).1 ≤ n ∧ (indices x.id).2 ≤ n

private theorem filing_indices {Q f} (hf : f ∈ files Q) (x : Factor Id)
    (hx : x ∈ (WidthOne.filing (menu Q) f).scenario) : AtMost (qbfBits Q+1) x := by
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact menu_indices hf ha
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> exact ⟨owner_index Q f hf,Nat.zero_le _⟩

private theorem guard_indices {Q c} (hc : c ∈ initial Q) :
    c.name = String.ofList [] ∧ ∀ x ∈ c.facts, AtMost (qbfBits Q+1) x := by
  obtain ⟨f,hf,h⟩ := List.mem_flatMap.mp hc
  have localGuard (b : Bool) (s : Side) :
      ∀ x ∈ ([pin f b s, pin f (if s = .plaintiff then b else !b) s.flip] ++
        (((menu Q f).facts.filter (fun x ↦ x.side == s.flip && !(menu Q f).pivots.contains x)).map
          (fun x ↦ (⟨.plain x.id,x.side⟩ : Factor Id)))), AtMost (qbfBits Q+1) x := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl <;> exact ⟨owner_index Q f hf,Nat.zero_le _⟩
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact menu_indices hf (List.mem_filter.mp ha).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact ⟨rfl,localGuard _ _⟩
private def qsource (n : Nat) := 1+n+n+n
private def nfiles (n : Nat) := 2*qsource n+2
private def ncases (n : Nat) := 8*qsource n+8
private def npivots (n : Nat) := 4*(n+1)+n+n+4
private def factCost (n : Nat) := 1+(7+(2*(n+2)+1)+(2*(n+2)+1))

private def seqB (l b : Nat) := 1+l*(1+b)

/-- Explicit cubic bit-size bound for the QBF-specialized width-one constructor;
its filing, historical fact and historical ratio lists are all physically charged. -/
def outputBudget (n : Nat) : Nat :=
  let atom := factCost n
  let fileCost := 3+seqB (2*npivots n+5) atom
  let caseCost := 3+seqB (2*npivots n+3) atom+1+seqB 1 atom
  seqB (nfiles n) fileCost + seqB (ncases n) caseCost

private theorem qt_atom {x : Factor Id} {n : Nat} (h : AtMost (n+1) x) :
    factorBits labelBits x ≤ factCost n := by
  have cost (i : Nat) (b : i ≤ n+1) : natBits i ≤ 2*(n+2)+1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.succ_le_succ (Nat.le_trans (Nat.log2_le_self i) b))) 1
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left (cost _ h.1) 7) (cost _ h.2)) 1

theorem compiler_binary_size (Q : Formula) :
    listBits (filingBits labelBits) (pool Q) + baseBits labelBits (initial Q) ≤
      outputBudget (qbfBits Q) := by
  let n := qbfBits Q
  obtain ⟨v,m,l⟩ := source_counts Q
  have src : sourceSize Q ≤ qsource n := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left v 1) m) l
  obtain ⟨filesBound,oldBound,_⟩ := compiler_size Q
  have filesSize := Nat.le_trans filesBound (Nat.add_le_add_right (Nat.mul_le_mul_left 2 src) 2)
  have oldSize := Nat.le_trans oldBound (Nat.add_le_add_right (Nat.mul_le_mul_left 8 src) 8)
  obtain ⟨pfx,mat,occ⟩ := normalization_size Q
  have piv : (allPivots Q).length ≤ npivots n := Nat.le_trans (pivot_bound Q)
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left 4 (Nat.le_trans pfx (Nat.succ_le_succ v))) (Nat.le_trans mat m))
      (Nat.le_trans occ l)) 4)
  obtain ⟨ff,fc⟩ := fact_bounds Q
  apply Nat.add_le_add
  · apply SameCapHittingSetClamped.seq_le filesSize
    intro f hf
    have len := Nat.le_trans (ff f hf) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 piv) 5)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
    exact Nat.add_le_add_left (SameCapHittingSetClamped.seq_le len
      (fun x hx ↦ qt_atom (filing_indices hi x hx))) 3
  · apply SameCapHittingSetClamped.seq_le oldSize
    intro c hc
    have len := Nat.le_trans (fc c hc) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 piv) 3)
    obtain ⟨name,inv⟩ := guard_indices hc
    have r := ((guards_inventory (menu Q) (files Q)).2 c hc).1
    unfold caseBits
    rw [name]
    refine Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left
      (SameCapHittingSetClamped.seq_le len (fun x hx ↦ qt_atom (inv x hx))) 3) 1) ?_
    exact SameCapHittingSetClamped.seq_le (Nat.le_of_eq r)
      (fun x hx ↦ qt_atom (inv x (c.ratio_in_facts x hx)))

/-- List visits in width-one realization from an explicitly supplied finite menu
table. Each owner emits one filing and four guards. Each guard tests every fact
against the pivot list; the filing itself streams the facts once. -/
def widthOneVisits {β ι : Type} (M : ι → Menu β) (I : List ι) : Nat :=
  listBits (fun i ↦ seqB (M i).facts.length 0 +
    4*seqB (M i).facts.length (1+seqB (M i).pivots.length 1)) I

def widthOneBudget (owners facts pivots : Nat) :=
  seqB owners (seqB facts 0 + 4*seqB facts (1+seqB pivots 1))

theorem widthOne_visits_bound {β ι : Type} {M : ι → Menu β} {I : List ι} {a b c}
    (owners : I.length ≤ a) (rows : ∀ i ∈ I, (M i).facts.length ≤ b ∧ (M i).pivots.length ≤ c) :
    widthOneVisits M I ≤ widthOneBudget a b c := by
  apply SameCapHittingSetClamped.seq_le owners
  intro i hi
  obtain ⟨hf,hp⟩ := rows i hi
  exact Nat.add_le_add (SameCapHittingSetClamped.seq_mono hf (Nat.le_refl 0)) (Nat.mul_le_mul_left 4
    (SameCapHittingSetClamped.seq_mono hf (Nat.add_le_add_left
      (SameCapHittingSetClamped.seq_mono hp (Nat.le_refl 1)) 1)))

private theorem flat_part {β γ : Type} (f : β → List γ) {xs : List β} {x : β} (h : x ∈ xs) :
    (f x).length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp h with rfl | tail
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left_of_le (ih tail)

private theorem prep_limits (Q : Formula) :
    (files Q).length ≤ nfiles (qbfBits Q) ∧ (allPivots Q).length ≤ npivots (qbfBits Q) ∧
    (matrix Q).length ≤ qbfBits Q ∧ (paddedPrefix Q).length ≤ qbfBits Q+1 := by
  have ⟨v,m,l⟩ := source_counts Q
  have ⟨pfx,mat,occ⟩ := normalization_size Q
  have src : sourceSize Q ≤ qsource (qbfBits Q) := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left v 1) m) l
  refine ⟨?_,Nat.le_trans (pivot_bound Q) (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left 4 (Nat.le_trans pfx (Nat.succ_le_succ v))) (Nat.le_trans mat m))
    (Nat.le_trans occ l)) 4),Nat.le_trans mat m,Nat.le_trans pfx (Nat.succ_le_succ v)⟩
  have b := (compiler_size Q).1
  rw [QuantifiedCapture.pool,List.length_map] at b
  exact Nat.le_trans b (Nat.add_le_add_right (Nat.mul_le_mul_left 2 src) 2)

private theorem option_len (Q : Formula) (i : File) (hi : i ∈ files Q) :
    (options Q i).length ≤ npivots (qbfBits Q) :=
  Nat.le_trans (flat_part (options Q) hi) (prep_limits Q).2.1

private theorem menu_lens (Q : Formula) (i : File) (hi : i ∈ files Q) :
    (menu Q i).facts.length ≤ (npivots (qbfBits Q)+npivots (qbfBits Q))+1 ∧
      (menu Q i).pivots.length ≤ npivots (qbfBits Q) := by
  have opt := option_len Q i hi
  have extra := Nat.le_trans (List.length_filter_le (incoming Q i) (allPivots Q)) (prep_limits Q).2.1
  simp only [menu,List.length_map,List.length_append]
  refine ⟨Nat.add_le_add (Nat.add_le_add opt extra) ?_,opt⟩
  split <;> decide

private theorem clause_len (Q : Formula) (c : Clause) (hc : c ∈ Q.matrix) : c.length ≤ qbfBits Q :=
  Nat.le_add_left_of_le (Nat.le_trans (listBits_count _ c)
    (SameCapHittingSetClamped.bit_mem (listBits (fun l : Lit ↦ natBits l.var+1)) hc))

/-- Full-pass preprocessing: each literal scans its clause twice (complement test
and earlier-duplicate test). A masked full pass over a clause gives the same
first-occurrence order as eraseDups. Each retained literal and clause is copied.
Subsequent menu construction shares this normalized matrix and the prefix length. -/
def normalizeVisits (M : Matrix) :=
  listBits (fun c ↦ seqB c.length (2*seqB c.length 1+2)) M

/-- A decoded incidence test is charged by branch. Clause/value incidences inspect
the cached matrix for the indexed clause and compare the literal in that clause.
All simple branches are charged four primitive tag, index, or Boolean operations.
The reference scan may inspect the full matrix even when the index is small. -/
private def incidenceCost (Q : Formula) : File → Pivot → Nat
  | .clauseAt j, .value _ _ => 4+seqB (matrix Q).length 1+seqB (((matrix Q)[j]?).getD []).length 1
  | _,_ => 4

private theorem indexed_len (Q : Formula) (j : Nat) : (((matrix Q)[j]?).getD []).length ≤ qbfBits Q := by
  cases e : (matrix Q)[j]? with
  | none => exact Nat.zero_le _
  | some c =>
    have hm := lookup_mem e
    have sz : c.length ≤ occurrences (matrix Q) := by
      simpa only [occurrences,List.flatMap_id,id_eq] using (flat_part id hm)
    exact Nat.le_trans sz (Nat.le_trans (normalization_size Q).2.2 (source_counts Q).2.2)

private def incidenceBudget (n : Nat) := 4+seqB n 1+seqB n 1

private theorem incidence_le (Q : Formula) (f : File) (p : Pivot) :
    incidenceCost Q f p ≤ incidenceBudget (qbfBits Q) := by
  have simple : 4 ≤ incidenceBudget (qbfBits Q) := Nat.le_add_right_of_le (Nat.le_add_right _ _)
  cases f <;> cases p <;> try exact simple
  exact Nat.add_le_add
    (Nat.add_le_add_left (SameCapHittingSetClamped.seq_mono (prep_limits Q).2.2.1 (Nat.le_refl 1)) 4)
    (SameCapHittingSetClamped.seq_mono (indexed_len Q _) (Nat.le_refl 1))

/-- Shared-table reference schedule. An owner is evaluated while its menu is in scope.
The options pass indexes the cached matrix, enumerates the options, then concatenates
them into the pivot universe. The second pass performs every incoming test, copies
the menu and pivot views, and emits the width-one structure. The output bit charge
includes all copied factor occurrences. This is a primitive list-operation model. -/
def compilerVisits (Q : Formula) : Nat :=
  let owners := files Q
  let pivots := allPivots Q
  let filesWork := seqB (paddedPrefix Q).length 3 + seqB (matrix Q).length 2 + 4
  let opts := listBits (fun f ↦ seqB (matrix Q).length 1 + seqB (options Q f).length 3) owners
  let table := listBits (fun f ↦ listBits (incidenceCost Q f) pivots +
    seqB (menu Q f).facts.length 2 + seqB (menu Q f).pivots.length 2) owners
  normalizeVisits Q.matrix+filesWork+opts+table+widthOneVisits (menu Q) owners

def visitBudget (n : Nat) : Nat :=
  let v := npivots n
  let f := nfiles n
  let m := v+v+1
  seqB n (seqB n (2*seqB n 1+2)) + (seqB (n+1) 3 + seqB n 2 + 4) +
    seqB f (seqB n 1 + seqB v 3) +
    seqB f (seqB v (incidenceBudget n) + seqB m 2 + seqB v 2) +
    widthOneBudget f m v

theorem compiler_visits_bound (Q : Formula) : compilerVisits Q ≤ visitBudget (qbfBits Q) := by
  have ⟨F,V,M,P⟩ := prep_limits Q
  have leSeq {m l : Nat} (b : Nat) (h : m ≤ l) : seqB m b ≤ seqB l b :=
    SameCapHittingSetClamped.seq_mono h (Nat.le_refl _)
  apply Nat.add_le_add _ (widthOne_visits_bound F (menu_lens Q))
  apply Nat.add_le_add _ (SameCapHittingSetClamped.seq_le F ?_)
  · apply Nat.add_le_add _ (SameCapHittingSetClamped.seq_le F ?_)
    · apply Nat.add_le_add _ (Nat.add_le_add_right (Nat.add_le_add (leSeq 3 P) (leSeq 2 M)) 4)
      apply SameCapHittingSetClamped.seq_le (source_counts Q).2.1
      intro c hc
      exact SameCapHittingSetClamped.seq_mono (clause_len Q c hc)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (leSeq 1 (clause_len Q c hc))) 2)
    · intro f hf; exact Nat.add_le_add (leSeq 1 M) (leSeq 3 (option_len Q f hf))
  · intro f hf
    obtain ⟨facts,piv⟩ := menu_lens Q f hf
    exact Nat.add_le_add (Nat.add_le_add (SameCapHittingSetClamped.seq_le V
      (fun p _ ↦ incidence_le Q f p)) (leSeq 2 facts)) (leSeq 2 piv)

def compilerSteps (Q : Formula) :=
  compilerVisits Q + (listBits (filingBits labelBits) (pool Q) + baseBits labelBits (initial Q))

theorem compiler_steps_bound (Q : Formula) :
    compilerSteps Q ≤ visitBudget (qbfBits Q)+outputBudget (qbfBits Q) :=
  Nat.add_le_add (compiler_visits_bound Q) (compiler_binary_size Q)

private def cachedIncoming (vars clauses : Nat) (m : Matrix) : File → Pivot → Bool
  | .variableAt j _, .value i _ => j == i+1
  | .variableAt j _, .variableEscape i _ => i == j+1
  | .variableAt j _, .bridgeEscape => j+1 == vars
  | .variableAt j choice, .literal _ l => j == l.var && (choice.isNone || choice == some (!l.sign))
  | .bridge, .value i _ => i+1 == vars
  | .bridge, .clauseEscape j => j == 0
  | .bridge, .goalEscape => m.isEmpty
  | .clauseAt j, .value i v => ((m[j]?).getD []).contains ⟨i,!v⟩
  | .clauseAt j, .bridgeProgress => j == 0
  | .clauseAt j, .literal t _ => j == t+1
  | .clauseAt j, .clauseEscape t => t == j+1
  | .clauseAt j, .goalEscape => j+1 == clauses
  | .goal, .bridgeProgress => m.isEmpty
  | .goal, .literal j _ => j+1 == clauses
  | _,_ => false

private def tableMenu (vars clauses : Nat) (m : Matrix) (allP : List Pivot) (f : File) (opts : List Pivot) :
    Menu Pivot :=
  ⟨(opts ++ allP.filter (cachedIncoming vars clauses m f) ++
    (if f = File.goal then [Pivot.opponent] else [])).map atom, opts.map atom⟩

private def emitMenus (rows : List (File × Menu Pivot)) : List (Filing Id) × CaseBase Id :=
  (rows.map (fun (f,m) ↦ WidthOne.filing (fun _ ↦ m) f),
   rows.flatMap (fun (f,m) ↦ WidthOne.guards (fun _ ↦ m) [f]))

/-- Evaluate normalization, owner options, the pivot list, and each finite menu once.
The primitive visit bounds use this shared finite-table implementation. -/
def compile (Q : Formula) : List (Filing Id) × CaseBase Id :=
  let p := paddedPrefix Q
  let m := matrix Q
  let vars := p.length
  let clauses := m.length
  let owners := p.zipIdx.flatMap (fun (q,i) ↦ variableFiles i q) ++ [.bridge] ++
    (List.range clauses).map File.clauseAt ++ [.goal]
  let opts := owners.map (fun f ↦ (f,cachedOptions m f))
  let allP := opts.flatMap Prod.snd
  emitMenus (opts.map (fun (f,offered) ↦ (f,tableMenu vars clauses m allP f offered)))

private theorem table_eq (Q : Formula) (f : File) :
    tableMenu (paddedPrefix Q).length (matrix Q).length (matrix Q) (allPivots Q) f (options Q f) =
      menu Q f := by
  have eq : cachedIncoming (paddedPrefix Q).length (matrix Q).length (matrix Q) f = incoming Q f := by
    funext p
    cases f <;> cases p <;> rfl
  simp only [tableMenu,menu,eq]

theorem compile_exact (Q : Formula) : compile Q = (pool Q,initial Q) := by
  have opt : cachedOptions (matrix Q) = options Q := by funext f; cases f <;> rfl
  change emitMenus ((((files Q).map (fun f ↦ (f,cachedOptions (matrix Q) f))).map _)) = _
  rw [opt]
  simp only [List.flatMap_map,List.map_map,Function.comp_def]
  change emitMenus ((files Q).map (fun f ↦ (f,tableMenu _ _ _ (allPivots Q) f (options Q f)))) = _
  simp only [table_eq,emitMenus,List.map_map,List.flatMap_map,Function.comp_def]
  apply Prod.ext
  · rfl
  · change ((files Q).flatMap (fun f ↦ WidthOne.guards (fun _ ↦ menu Q f) [f])) = _
    simp only [initial,WidthOne.guards,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl

end QuantifiedBinary

namespace LiftBinary
open WidthLift
variable {α : Type}

def inputBits (w : α → Nat) (P : List (Filing α)) (G : CaseBase α) :=
  listBits (filingBits w) P + baseBits w G

def labelBits (w : α → Nat) : WidthLift.Id α → Nat
  | .inl a => 1 + w a
  | .inr i => 1 + natBits i

private def atomBound (z : Nat) := 1+(1+(z+(2*(z+1)+1)))

private theorem markedCost {w : α → Nat} {Z : Scenario α} {n z}
    (hn : n ≤ z) (hw : ∀ x ∈ Z, w x.id ≤ z) (x : Factor (WidthLift.Id α))
    (hx : x ∈ WidthLift.facts n Z) : factorBits (labelBits w) x ≤ atomBound z := by
  have pinCost (i : Nat) (s : Side) (h : i ∈ List.range (n+1)) :
      factorBits (labelBits w) ⟨.inr i,s⟩ ≤ atomBound z := by
    have b := Nat.le_trans (Nat.le_of_lt_succ (List.mem_range.mp h)) hn
    exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_left_of_le
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.succ_le_succ
        (Nat.le_trans (Nat.log2_le_self i) b))) 1)) 1) 1
  rcases List.mem_append.mp hx with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_right_of_le (hw a ha)) 1) 1
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact pinCost _ _ hi
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact pinCost _ _ hi

private def seqB (l b : Nat) := 1+l*(1+b)

private def columns (z : Nat) := z+(z+1)+(z+1)

/-- Binary output length on the complete lifted pool and historical docket. For a
fixed lift parameter this polynomial is in the binary input length alone. -/
def outputBudget (z : Nat) :=
  let X := seqB (columns z) (atomBound z)
  seqB z (z+X) + seqB (z+2*z) ((z+3)+X+1+X)

private theorem original_atom {w : α → Nat} {X : Scenario α} {x : Factor α} (h : x ∈ X) :
    w x.id ≤ listBits (factorBits w) X :=
  Nat.le_trans (Nat.le_add_left _ 1) (SameCapHittingSetClamped.bit_mem (factorBits w) h)

private theorem pool_len (w : α → Nat) (P : List (Filing α)) :
    (poolFactors P).length ≤ listBits (filingBits w) P := by
  induction P with
  | nil => exact Nat.zero_le _
  | cons f P ih =>
    change (f.scenario ++ poolFactors P).length ≤ _
    rw [List.length_append]
    exact Nat.add_le_add (Nat.le_add_left_of_le (Nat.le_add_left_of_le
      (listBits_count (factorBits w) f.scenario))) ih

private theorem column_len {n z} {X : Scenario α} (l : X.length ≤ z) (b : n ≤ z) :
    (facts n X).length ≤ columns z := by
  change ((_ ++ (List.range (n+1)).map _) ++ (List.range (n+1)).map _).length ≤ _
  simp only [List.length_append,List.length_map,List.length_range]
  exact Nat.add_le_add (Nat.add_le_add l (Nat.succ_le_succ b)) (Nat.succ_le_succ b)

theorem binary_size [DecidableEq α] (w : α → Nat) (P : List (Filing α)) (G : CaseBase α)
    (n : Nat) :
    listBits (filingBits (labelBits w)) (pool n P) +
      baseBits (labelBits w) (docket n (poolFactors P) G) ≤ outputBudget (inputBits w P G+n) := by
  let z := inputBits w P G+n
  have hp : listBits (filingBits w) P ≤ z := Nat.le_add_right_of_le (Nat.le_add_right _ _)
  have hg : listBits (caseBits w) G ≤ z := Nat.le_add_right_of_le (Nat.le_add_left _ _)
  have hn : n ≤ z := Nat.le_add_left _ _
  have pf (f : Filing α) (h : f ∈ P) : filingBits w f ≤ z :=
    Nat.le_trans (SameCapHittingSetClamped.bit_mem _ h) hp
  have fileFacts (f : Filing α) (h : f ∈ P) : listBits (factorBits w) f.scenario ≤ z :=
    Nat.le_trans (Nat.le_add_left _ _) (pf f h)
  have fileName (f : Filing α) (h : f ∈ P) : nameBits f.id ≤ z :=
    Nat.le_trans (Nat.le_add_right _ _) (pf f h)
  have scenario (X : Scenario α) (len : X.length ≤ z) (el : ∀ x ∈ X, w x.id ≤ z) :
      listBits (factorBits (labelBits w)) (facts n X) ≤ seqB (columns z) (atomBound z) :=
    SameCapHittingSetClamped.seq_le (column_len len hn) (markedCost hn el)
  apply Nat.add_le_add
  · apply SameCapHittingSetClamped.seq_le
    · rw [pool,List.length_map]
      exact Nat.le_trans (listBits_count _ P) hp
    · intro file hf
      obtain ⟨f,mem,rfl⟩ := List.mem_map.mp hf
      exact Nat.add_le_add (fileName f mem) (scenario _ (Nat.le_trans (listBits_count _ _) (fileFacts f mem))
        (fun x hx ↦ Nat.le_trans (original_atom hx) (fileFacts f mem)))
  · apply SameCapHittingSetClamped.seq_le
    · rw [docket,List.length_append,List.length_map,guard_count]
      exact Nat.add_le_add (Nat.le_trans (listBits_count _ G) hg) (Nat.mul_le_mul_left 2 hn)
    · intro c hc
      have finish (c : Case (WidthLift.Id α)) (name : nameBits c.name ≤ z+3)
          (lf : c.facts.length ≤ columns z) (lr : c.ratio.length ≤ columns z)
          (atoms : ∀ x ∈ c.facts, factorBits (labelBits w) x ≤ atomBound z) :
          caseBits (labelBits w) c ≤ (z+3)+seqB (columns z) (atomBound z)+1+seqB (columns z) (atomBound z) :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add name
          (SameCapHittingSetClamped.seq_le lf atoms)) 1)
          (SameCapHittingSetClamped.seq_le lr (fun x hx ↦ atoms x (c.ratio_in_facts x hx)))
      rcases List.mem_append.mp hc with old | fresh
      · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp old
        have sz := Nat.le_trans (SameCapHittingSetClamped.bit_mem (caseBits w) hd) hg
        have pair : nameBits d.name + listBits (factorBits w) d.facts ≤ z :=
          Nat.le_trans (Nat.le_add_right_of_le (Nat.le_add_right _ _)) sz
        have fb := Nat.le_trans (Nat.le_add_left _ _) pair
        have r : listBits (factorBits w) d.ratio ≤ z := Nat.le_trans (Nat.le_add_left _ _) sz
        apply finish
        · exact Nat.le_add_right_of_le (Nat.le_trans (Nat.le_add_right _ _) pair)
        · exact column_len (Nat.le_trans (listBits_count _ _) fb) hn
        · rw [ratio_length]
          exact Nat.le_add_right_of_le (Nat.add_le_add hn (Nat.le.step (Nat.le_trans (listBits_count _ _) r)))
        · exact markedCost hn (fun x hx ↦ Nat.le_trans (original_atom hx) fb)
      · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp fresh
        have L := column_len (Nat.le_trans (pool_len w P) hp) hn
        have bounds (x : Factor α) (hx : x ∈ poolFactors P) : w x.id ≤ z := by
          obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp hx
          exact Nat.le_trans (original_atom hx) (fileFacts f hf)
        have ratioSize : n+1 ≤ columns z :=
          Nat.le_trans (Nat.succ_le_succ hn) (Nat.le_add_left _ _)
        rcases List.mem_cons.mp h with rfl | h
        · apply finish
          · exact Nat.le_add_left 3 z
          · exact Nat.le_trans (List.length_filter_le ..) L
          · change ((List.range (n+1)).map _).length ≤ _
            simpa only [List.length_map,List.length_range] using ratioSize
          · intro x hx; exact markedCost hn bounds x (List.mem_filter.mp hx).1
        · obtain rfl := List.mem_singleton.mp h
          apply finish
          · exact Nat.le_add_left 3 z
          · exact Nat.le_trans (List.length_filter_le ..) L
          · change ((List.range (n+1)).map _).length ≤ _
            simpa only [List.length_map,List.length_range] using ratioSize
          · intro x hx; exact markedCost hn bounds x (List.mem_filter.mp hx).1
/-- Direct streaming traversal. Each original list cell is inspected once per map.
For each guard the two pin ranges and the pooled facts are visited for its fact
list, with one additional comparison per candidate. Its ratio visits one range.
The pooled input can be shared. Serialization charges each output bit separately. -/
def visits (P : List (Filing α)) (G : CaseBase α) (n : Nat) : Nat :=
  let lifted (m : Nat) := seqB m 0 + 2*seqB (n+1) 0
  let pooled := listBits (fun f ↦ seqB f.scenario.length 1) P
  let files := listBits (fun f ↦ lifted f.scenario.length) P
  let old := listBits (fun c ↦ lifted c.facts.length + seqB n 0 + seqB c.ratio.length 0) G
  let guard := seqB (poolFactors P).length 1 + 2*seqB (n+1) 1 + seqB (n+1) 0
  pooled+files+old+seqB n (2*guard)

def visitBudget (z : Nat) :=
  let lifted := seqB z 0 + 2*seqB (z+1) 0
  seqB z (seqB z 1) + seqB z lifted + seqB z (lifted+seqB z 0+seqB z 0) +
    seqB z (2*(seqB z 1+2*seqB (z+1) 1+seqB (z+1) 0))

def stepCount [DecidableEq α] (w : α → Nat) (P : List (Filing α)) (G : CaseBase α) (n : Nat) :=
  visits P G n + (listBits (filingBits (labelBits w)) (pool n P) +
    baseBits (labelBits w) (docket n (poolFactors P) G))

theorem steps_bound [DecidableEq α] (w : α → Nat) (P : List (Filing α)) (G : CaseBase α)
    (n : Nat) : stepCount w P G n ≤ visitBudget (inputBits w P G+n)+outputBudget (inputBits w P G+n) := by
  let z := inputBits w P G+n
  have hp : listBits (filingBits w) P ≤ z := Nat.le_add_right_of_le (Nat.le_add_right _ _)
  have hg : listBits (caseBits w) G ≤ z := Nat.le_add_right_of_le (Nat.le_add_left _ _)
  have hn : n ≤ z := Nat.le_add_left _ _
  have lp := Nat.le_trans (listBits_count _ _) hp
  have lg := Nat.le_trans (listBits_count _ _) hg
  have len (f : Filing α) (hf : f ∈ P) : f.scenario.length ≤ z :=
    Nat.le_trans (listBits_count _ _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans
      (SameCapHittingSetClamped.bit_mem (filingBits w) hf) hp))
  have leSeq {m l : Nat} (b : Nat) (h : m ≤ l) : seqB m b ≤ seqB l b :=
    SameCapHittingSetClamped.seq_mono h (Nat.le_refl _)
  have lift {m} (h : m ≤ z) : seqB m 0 + 2*seqB (n+1) 0 ≤ seqB z 0 + 2*seqB (z+1) 0 :=
    Nat.add_le_add (leSeq _ h) (Nat.mul_le_mul_left 2 (leSeq _ (Nat.succ_le_succ hn)))
  apply Nat.add_le_add _ (binary_size w P G n)
  apply Nat.add_le_add
  · refine Nat.add_le_add (Nat.add_le_add (SameCapHittingSetClamped.seq_le lp
      (fun f hf ↦ leSeq 1 (len f hf))) (SameCapHittingSetClamped.seq_le lp
      (fun f hf ↦ lift (len f hf)))) (SameCapHittingSetClamped.seq_le lg ?_)
    intro c hc
    have cs := Nat.le_trans (SameCapHittingSetClamped.bit_mem (caseBits w) hc) hg
    have rat : c.ratio.length ≤ z := Nat.le_trans (listBits_count _ _) (Nat.le_trans (Nat.le_add_left _ _) cs)
    have factsSize : c.facts.length ≤ z := Nat.le_trans (listBits_count _ _)
      (Nat.le_trans (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_left _ _))) cs)
    exact Nat.add_le_add (Nat.add_le_add (lift factsSize) (leSeq _ hn)) (leSeq _ rat)
  · exact SameCapHittingSetClamped.seq_mono hn (Nat.mul_le_mul_left 2 (Nat.add_le_add
      (Nat.add_le_add (leSeq _ (Nat.le_trans (pool_len w P) hp))
        (Nat.mul_le_mul_left 2 (leSeq _ (Nat.succ_le_succ hn)))) (leSeq _ (Nat.succ_le_succ hn))))

/-- Specialization to the width-one QBF compiler. The lifted cap is n+1.
For fixed n the displayed bound is a polynomial in the original binary QBF size. -/
theorem qbf_lift_size_steps (Q : QuantifiedCNF.Formula) (n : Nat) :
    let P := QuantifiedCapture.pool Q
    let G := QuantifiedCapture.initial Q
    let z := QuantifiedBinary.outputBudget (qbfBits Q)+n
    (listBits (filingBits (labelBits QuantifiedBinary.labelBits)) (pool n P) +
      baseBits (labelBits QuantifiedBinary.labelBits) (docket n (poolFactors P) G) ≤ outputBudget z) ∧
    QuantifiedBinary.compilerSteps Q + stepCount QuantifiedBinary.labelBits P G n ≤
      (QuantifiedBinary.visitBudget (qbfBits Q)+QuantifiedBinary.outputBudget (qbfBits Q)) +
        (visitBudget z+outputBudget z) := by
  let old := inputBits QuantifiedBinary.labelBits (QuantifiedCapture.pool Q) (QuantifiedCapture.initial Q)+n
  let newSize := QuantifiedBinary.outputBudget (qbfBits Q)+n
  have h : old ≤ newSize := Nat.add_le_add_right (QuantifiedBinary.compiler_binary_size Q) n
  have seq {a b c d : Nat} (l : a ≤ c) (e : b ≤ d) : seqB a b ≤ seqB c d :=
    SameCapHittingSetClamped.seq_mono l e
  have succ := Nat.succ_le_succ h
  have twice {a b : Nat} (h : a ≤ b) := Nat.mul_le_mul_left 2 h
  have atom : atomBound old ≤ atomBound newSize := Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add h (Nat.add_le_add_right (twice succ) 1)) 1) 1
  have X := seq (Nat.add_le_add (Nat.add_le_add h succ) succ) atom
  have out : outputBudget old ≤ outputBudget newSize := Nat.add_le_add (seq h (Nat.add_le_add h X))
    (seq (Nat.add_le_add h (twice h)) (Nat.add_le_add (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add_right h 3) X) 1) X))
  have z := seq h (Nat.le_refl 0)
  have z1 := seq h (Nat.le_refl 1)
  have s0 := seq succ (Nat.le_refl 0)
  have lift := Nat.add_le_add z (twice s0)
  have vis : visitBudget old ≤ visitBudget newSize := Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (seq h z1) (seq h lift)) (seq h (Nat.add_le_add (Nat.add_le_add lift z) z)))
    (seq h (twice (Nat.add_le_add (Nat.add_le_add z1 (twice (seq succ (Nat.le_refl 1)))) s0)))
  exact ⟨Nat.le_trans (binary_size ..) out,Nat.add_le_add (QuantifiedBinary.compiler_steps_bound Q)
    (Nat.le_trans (steps_bound ..) (Nat.add_le_add vis out))⟩

end LiftBinary

end PrecedentLean.ComplexityBounds
