import PrecedentLean.Paraconsistent

namespace PrecedentLean.IndexedResilience

variable {α : Type} (Γ : CaseBase α)
abbrev Ix := Fin Γ.length

-- Keep index membership constructive, independent of optimized BEq internals.
private def indexMem {n : Nat} (i : Fin n) : (l : List (Fin n)) → Decidable (i ∈ l)
  | [] => isFalse (fun h => nomatch h)
  | a :: l =>
    match decEq i a, indexMem i l with
    | isTrue h, _ => isTrue (List.mem_cons.mpr (.inl h))
    | _, isTrue h => isTrue (List.mem_cons.mpr (.inr h))
    | isFalse h, isFalse g => isFalse (fun e => (List.mem_cons.mp e).elim h g)

local instance (priority := high) {n : Nat} (i : Fin n) (l : List (Fin n)) :
    Decidable (i ∈ l) := indexMem i l

private theorem subsetLen {β : Type} {l r : List β} (hn : l.Nodup) (hs : l ⊆ r) :
    l.length ≤ r.length := by
  induction l generalizing r with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (hs List.mem_cons_self)
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hn
    have h := ih hl (r := s ++ t) (by
      intro b hb
      rcases List.mem_append.mp (hs (List.mem_cons.mpr (.inr hb))) with h | h
      · exact List.mem_append.mpr (.inl h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact False.elim (ha hb)
        · exact List.mem_append.mpr (.inr h))
    simp only [List.length_append,List.length_cons] at *
    omega

def ids := List.finRange Γ.length

@[simp] theorem all_mem (i : Ix Γ) : i ∈ ids Γ := List.mem_finRange _

def pick (P : Ix Γ → Prop) [DecidablePred P] :=
  (ids Γ).filter fun i => decide (P i)

def countWhere (P : Ix Γ → Prop) [DecidablePred P] := (pick Γ P).length

@[simp] theorem mem_pick {P : Ix Γ → Prop} [DecidablePred P] {i : Ix Γ} :
    i ∈ pick Γ P ↔ P i := by simp [pick]

theorem nd (P : Ix Γ → Prop) [DecidablePred P] : (pick Γ P).Nodup :=
  List.filter_sublist.nodup (List.nodup_finRange _)

def restrictBase (L A : List (Ix Γ)) : CaseBase α :=
  (pick Γ (fun i => i ∈ L ∧ i ∉ A)).map Γ.get

def fullAfter (A : List (Ix Γ)) := restrictBase Γ (ids Γ) A

def FlatResilient (L : List (Ix Γ)) (k : Nat) : Prop :=
  ∀ A : List (Ix Γ), A.Nodup → A.length ≤ k →
    ∀ X s, Required (restrictBase Γ L A) X s ↔ Required (fullAfter Γ A) X s

def ParaResilient (L : List (Ix Γ)) (k : Nat) : Prop :=
  ∀ A : List (Ix Γ), A.Nodup → A.length ≤ k →
    ∀ X s, ParaForced (restrictBase Γ L A) X s ↔ ParaForced (fullAfter Γ A) X s

def Dominates (i j : Ix Γ) : Prop :=
  (Γ.get i).outcome = (Γ.get j).outcome ∧
  SubFactors (Γ.get i).ratio (Γ.get j).ratio ∧
  SubFactors ((Γ.get j).facts.forSide (Γ.get j).outcome.flip)
    ((Γ.get i).facts.forSide (Γ.get i).outcome.flip)

def SameCone (i j : Ix Γ) := Dominates Γ i j ∧ Dominates Γ j i
def StrictDom (i j : Ix Γ) := Dominates Γ i j ∧ ¬ Dominates Γ j i
def Enemy (i j : Ix Γ) := PairwiseConflict (Γ.get i) (Γ.get j)
def SameNeighbors (i j : Ix Γ) := ∀ a ∈ ids Γ, Enemy Γ i a ↔ Enemy Γ j a

def tip (i : Ix Γ) : Scenario α :=
  (Γ.get i).ratio ++ (Γ.get i).facts.forSide (Γ.get i).outcome.flip

private theorem side_mem {f : Factor α} {X : Scenario α} {s : Side} :
    f ∈ X.forSide s ↔ f ∈ X ∧ f.side = s := by simp [Scenario.forSide]

private theorem neqFlip (s : Side) : s ≠ s.flip := by cases s <;> decide

theorem self_tip (i : Ix Γ) : Supports (Γ.get i) (tip Γ i) (Γ.get i).outcome := by
  refine ⟨rfl, fun _ h => List.mem_append.mpr (.inl h), ?_⟩
  intro f hf
  obtain ⟨hm,hs⟩ := side_mem.mp hf
  rcases List.mem_append.mp hm with hr | ho
  · exact False.elim (neqFlip _ (((Γ.get i).ratio_polarity f hr).symm.trans hs))
  · exact (side_mem.mp ho).1

theorem dom_tip {i j : Ix Γ} (h : Supports (Γ.get i) (tip Γ j) (Γ.get j).outcome) :
    Dominates Γ i j := by
  refine ⟨h.1, ?_, ?_⟩
  · intro f hf
    rcases List.mem_append.mp (h.2.1 f hf) with hr | ho
    · exact hr
    · exact False.elim (neqFlip _ ((((Γ.get i).ratio_polarity f hf).trans h.1).symm.trans
        (side_mem.mp ho).2))
  · intro f hf
    have hs := (side_mem.mp hf).2
    exact side_mem.mpr ⟨h.2.2 f (side_mem.mpr ⟨List.mem_append.mpr (.inr hf),hs⟩),
      by rw [h.1]; exact hs⟩

theorem lift {i j : Ix Γ} (h : Dominates Γ i j) {X : Scenario α} {s : Side}
    (hs : Supports (Γ.get j) X s) : Supports (Γ.get i) X s := by
  refine ⟨h.1.trans hs.1,fun _ hf => hs.2.1 _ (h.2.1 _ hf),?_⟩
  intro f hf
  exact (side_mem.mp (h.2.2 f (side_mem.mpr ⟨hs.2.2 _ hf,
    by rw [hs.1]; exact (side_mem.mp hf).2⟩))).1

theorem dominates_iff (i j : Ix Γ) :
    Dominates Γ i j ↔ ∀ X s, Supports (Γ.get j) X s → Supports (Γ.get i) X s :=
  ⟨fun h _ _ => lift Γ h,fun h => dom_tip Γ (h _ _ (self_tip Γ j))⟩

theorem reflD (i : Ix Γ) : Dominates Γ i i := dom_tip Γ (self_tip Γ i)
theorem transD {i j l : Ix Γ} (a : Dominates Γ i j) (b : Dominates Γ j l) :
    Dominates Γ i l := dom_tip Γ (lift Γ a (lift Γ b (self_tip Γ l)))

theorem enemy_mono_of_dominates {i j h : Ix Γ} (d : Dominates Γ i j)
    (e : Enemy Γ j h) : Enemy Γ i h := by
  refine ⟨d.1.trans e.1,fun _ a => e.2.1 _ (d.2.1 _ a),?_⟩
  intro f hf
  exact (side_mem.mp (d.2.2 f (side_mem.mpr ⟨e.2.2 f hf,
    by rw [e.1,Side.flip_flip]; exact (Γ.get h).ratio_polarity f hf⟩))).1

theorem sameCone_sameNeighbors {i j : Ix Γ} (h : SameCone Γ i j) :
    SameNeighbors Γ i j := fun _ _ =>
  ⟨enemy_mono_of_dominates Γ h.2,enemy_mono_of_dominates Γ h.1⟩

private theorem no_enemy {i j : Ix Γ} (d : Dominates Γ i j) : ¬ Enemy Γ i j :=
  fun h => neqFlip _ (d.1.symm.trans h.1)

variable [DecidableEq α]

instance (i j : Ix Γ) : Decidable (Dominates Γ i j) := by
  unfold Dominates
  infer_instance

instance (i j : Ix Γ) : Decidable (SameCone Γ i j) := by
  unfold SameCone
  infer_instance

instance (i j : Ix Γ) : Decidable (StrictDom Γ i j) := by
  unfold StrictDom
  infer_instance

instance (i j : Ix Γ) : Decidable (Enemy Γ i j) := by
  unfold Enemy
  infer_instance

instance (i j : Ix Γ) : Decidable (SameNeighbors Γ i j) := by
  unfold SameNeighbors
  infer_instance

def cardSel (L : List (Ix Γ)) := countWhere Γ (fun i => i ∈ L)
def cls (L : List (Ix Γ)) (i : Ix Γ) := pick Γ (fun j => j ∈ L ∧ SameCone Γ j i)
def strict (i : Ix Γ) := pick Γ (fun j => StrictDom Γ j i)
def cover (L : List (Ix Γ)) (i : Ix Γ) := pick Γ (fun j => j ∈ L ∧ Dominates Γ j i)
def foes (L : List (Ix Γ)) (i : Ix Γ) := pick Γ (fun j => j ∈ L ∧ Enemy Γ i j)
def peers (L : List (Ix Γ)) (i : Ix Γ) :=
  pick Γ (fun j => j ∈ L ∧ Dominates Γ j i ∧ SameNeighbors Γ j i)

def classCount (L : List (Ix Γ)) (i : Ix Γ) := (cls Γ L i).length
def strictCount (i : Ix Γ) := (strict Γ i).length
def enemyCount (L : List (Ix Γ)) (i : Ix Γ) := (foes Γ L i).length
def quota (k : Nat) (i : Ix Γ) :=
  min (classCount Γ (ids Γ) i) (k + 1 - strictCount Γ i)

omit [DecidableEq α] in
private theorem flat_iff (L A : List (Ix Γ)) (X : Scenario α) (s : Side) :
    Required (restrictBase Γ L A) X s ↔
    ∃ i ∈ L, i ∉ A ∧ Supports (Γ.get i) X s := by
  constructor
  · rintro ⟨c,hc,h⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    exact ⟨i,(mem_pick Γ).mp hi |>.1,(mem_pick Γ).mp hi |>.2,h⟩
  · rintro ⟨i,hi,ha,h⟩
    exact ⟨_,List.mem_map.mpr ⟨i,(mem_pick Γ).mpr ⟨hi,ha⟩,rfl⟩,h⟩

omit [DecidableEq α] in
private theorem outside {l A : List (Ix Γ)} (hl : l.Nodup) (hlt : A.length < l.length) :
    ∃ j ∈ l, j ∉ A := by
  apply Decidable.byContradiction
  intro hn
  exact Nat.not_le_of_lt hlt (subsetLen hl fun {j} hj =>
    Decidable.byContradiction fun h => hn ⟨j,hj,h⟩)

theorem flat_resilient_iff_dominators (L : List (Ix Γ)) (k : Nat) :
    FlatResilient Γ L k ↔ ∀ i : Ix Γ, i ∉ L → k + 1 ≤ (cover Γ L i).length := by
  constructor
  · intro h i hi
    apply Nat.le_of_not_gt
    intro ht
    have hn : i ∉ cover Γ L i := fun hm => hi ((mem_pick Γ).mp hm).1
    have hh := (h (cover Γ L i) (nd Γ _) (by omega) _ _).mpr
      ((flat_iff Γ _ _ _ _).mpr ⟨i,all_mem Γ i,hn,self_tip Γ i⟩)
    obtain ⟨j,hj,ha,hs⟩ := (flat_iff Γ _ _ _ _).mp hh
    exact ha ((mem_pick Γ).mpr ⟨hj,dom_tip Γ hs⟩)
  · intro h A _ hA X s
    rw [fullAfter,flat_iff,flat_iff]
    constructor
    · rintro ⟨i,_,hi,hs⟩; exact ⟨i,all_mem Γ i,hi,hs⟩
    · rintro ⟨i,_,ha,hs⟩
      by_cases hi : i ∈ L
      · exact ⟨i,hi,ha,hs⟩
      · obtain ⟨j,hj,hout⟩ := outside Γ (l := cover Γ L i) (A := A) (nd Γ _)
          (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hA) (h i hi))
        obtain ⟨hL,hd⟩ := (mem_pick Γ).mp hj
        exact ⟨j,hL,hout,lift Γ hd hs⟩

def Shield (L : List (Ix Γ)) (k : Nat) : Prop :=
  ∀ i ∈ L, min (k+1) (enemyCount Γ (ids Γ) i) ≤ enemyCount Γ L i

def Resurrection (L : List (Ix Γ)) (k : Nat) : Prop :=
  ∀ i ∈ ids Γ, i ∉ L → enemyCount Γ (ids Γ) i ≤ k →
    k + 1 - enemyCount Γ (ids Γ) i ≤ (peers Γ L i).length

instance (L : List (Ix Γ)) (k : Nat) : Decidable (Shield Γ L k) := by
  unfold Shield; infer_instance
instance (L : List (Ix Γ)) (k : Nat) : Decidable (Resurrection Γ L k) := by
  unfold Resurrection; infer_instance

private theorem para_iff (L A : List (Ix Γ)) (X : Scenario α) (s : Side) :
    ParaForced (restrictBase Γ L A) X s ↔
    ∃ i ∈ L, i ∉ A ∧ Supports (Γ.get i) X s ∧ foes Γ L i ⊆ A := by
  constructor
  · rintro ⟨c,hc,hs,hu⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    obtain ⟨hL,hA⟩ := (mem_pick Γ).mp hi
    refine ⟨i,hL,hA,hs,?_⟩
    intro j hj
    obtain ⟨hJ,he⟩ := (mem_pick Γ).mp hj
    exact Decidable.byContradiction fun hn => hu
      ⟨_,List.mem_map.mpr ⟨j,(mem_pick Γ).mpr ⟨hJ,hn⟩,rfl⟩,he⟩
  · rintro ⟨i,hi,ha,hs,hf⟩
    refine ⟨_,List.mem_map.mpr ⟨i,(mem_pick Γ).mpr ⟨hi,ha⟩,rfl⟩,hs,?_⟩
    rintro ⟨c,hc,he⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    obtain ⟨hL,hA⟩ := (mem_pick Γ).mp hj
    exact hA (hf ((mem_pick Γ).mpr ⟨hL,he⟩))

omit [DecidableEq α] in
private theorem strictLen {l r : List (Ix Γ)} (hr : r.Nodup) (h : r ⊆ l)
    {i : Ix Γ} (hi : i ∈ l) (hn : i ∉ r) : r.length < l.length :=
  subsetLen (List.nodup_cons.mpr ⟨hn,hr⟩)
    (show i :: r ⊆ l from fun {_} ha =>
      (List.mem_cons.mp ha).elim (fun e => e.symm ▸ hi) (fun e => h e))

private theorem shield_lift {L A : List (Ix Γ)} {k : Nat} (h : Shield Γ L k)
    (hk : A.length ≤ k) {i : Ix Γ} (hi : i ∈ L) (hf : foes Γ L i ⊆ A) :
    foes Γ (ids Γ) i ⊆ A := by
  intro j hj
  apply Decidable.byContradiction
  intro hn
  have le := h i hi
  unfold enemyCount at le
  unfold foes at le
  have bound := subsetLen (nd Γ _) hf
  have lt := strictLen Γ (r := foes Γ L i) (nd Γ _)
    (fun {_} he => (mem_pick Γ).mpr ⟨all_mem Γ _,((mem_pick Γ).mp he).2⟩) hj
    (fun z => hn (hf z))
  unfold foes at lt
  omega

theorem para_resilient_implies_shield (L : List (Ix Γ)) (k : Nat)
    (h : ParaResilient Γ L k) : Shield Γ L k := by
  intro i hi
  unfold enemyCount
  by_cases hk : (foes Γ L i).length ≤ k
  · have hn : i ∉ foes Γ L i := fun he => no_enemy Γ (reflD Γ i) ((mem_pick Γ).mp he).2
    have hh := (h (foes Γ L i) (nd Γ _) hk _ _).mp
      ((para_iff Γ _ _ _ _).mpr ⟨i,hi,hn,self_tip Γ i,fun {_} e => e⟩)
    obtain ⟨j,_,_,hs,hf⟩ := (para_iff Γ _ _ _ _).mp hh
    apply Nat.le_trans (Nat.min_le_right _ _)
    apply subsetLen (nd Γ _)
    intro a ha
    exact hf ((mem_pick Γ).mpr ⟨all_mem Γ _,enemy_mono_of_dominates Γ
      (dom_tip Γ hs) ((mem_pick Γ).mp ha).2⟩)
  · omega

private theorem joint_nd (L : List (Ix Γ)) (i : Ix Γ) :
    (foes Γ (ids Γ) i ++ peers Γ L i).Nodup := by
  refine List.nodup_append.mpr ⟨nd Γ _,nd Γ _,?_⟩
  rintro a ha b hb rfl
  have hd := ((mem_pick Γ).mp hb).2.1
  exact neqFlip _ ((((mem_pick Γ).mp ha).2.1).trans
    (congrArg Side.flip hd.1))

theorem para_resilient_iff (L : List (Ix Γ)) (k : Nat) :
    ParaResilient Γ L k ↔ Shield Γ L k ∧ Resurrection Γ L k := by
  constructor
  · intro h
    have sh := para_resilient_implies_shield Γ L k h
    refine ⟨sh,?_⟩
    intro i _ hi hr
    unfold enemyCount at *
    apply Nat.le_of_not_gt
    intro ht
    let A := foes Γ (ids Γ) i ++ peers Γ L i
    have hk : A.length ≤ k := by unfold A; rw [List.length_append]; omega
    have hn : i ∉ A := by
      intro he
      rcases List.mem_append.mp he with e | e
      · exact no_enemy Γ (reflD Γ i) ((mem_pick Γ).mp e).2
      · exact hi ((mem_pick Γ).mp e).1
    have hh := (h A (joint_nd Γ L i) hk _ _).mpr
      ((para_iff Γ _ _ _ _).mpr ⟨i,all_mem Γ _,hn,self_tip Γ i,
        fun {_} he => List.mem_append.mpr (.inl he)⟩)
    obtain ⟨j,hj,ha,hs,hf⟩ := (para_iff Γ _ _ _ _).mp hh
    have hd := dom_tip Γ hs
    apply ha
    apply List.mem_append.mpr
    right
    refine (mem_pick Γ).mpr ⟨hj,hd,?_⟩
    intro a hm
    refine ⟨fun e => ?_,enemy_mono_of_dominates Γ hd⟩
    have he := shield_lift Γ sh hk hj hf ((mem_pick Γ).mpr ⟨hm,e⟩)
    rcases List.mem_append.mp he with he | he
    · exact ((mem_pick Γ).mp he).2
    · have hdi := ((mem_pick Γ).mp he).2.1
      exact False.elim (neqFlip _ (hd.1.symm.trans (e.1.trans (congrArg Side.flip hdi.1))))
  · rintro ⟨sh,re⟩ A _ hk X s
    rw [fullAfter,para_iff,para_iff]
    constructor
    · rintro ⟨i,hi,ha,hs,hf⟩
      exact ⟨i,all_mem Γ _,ha,hs,shield_lift Γ sh hk hi hf⟩
    · rintro ⟨i,hm,ha,hs,hf⟩
      by_cases hi : i ∈ L
      · exact ⟨i,hi,ha,hs,fun {_} e =>
          hf ((mem_pick Γ).mpr ⟨all_mem Γ _,((mem_pick Γ).mp e).2⟩)⟩
      · have hl := re i hm hi (Nat.le_trans (subsetLen (nd Γ _) hf) hk)
        unfold enemyCount at hl
        obtain ⟨j,hj,hout⟩ := outside Γ (A := A) (joint_nd Γ L i)
          (by rw [List.length_append]; omega)
        have hp := (List.mem_append.mp hj).resolve_left fun h => hout (hf h)
        obtain ⟨hL,hd,he⟩ := (mem_pick Γ).mp hp
        exact ⟨j,hL,hout,lift Γ hd hs,fun {a} e =>
          hf ((mem_pick Γ).mpr ⟨all_mem Γ _,(he a (all_mem Γ _)).mp ((mem_pick Γ).mp e).2⟩)⟩


private theorem shrink {i j : Ix Γ} (h : StrictDom Γ j i) :
    strictCount Γ j < strictCount Γ i := by
  apply strictLen Γ (nd Γ _) _ (i := j)
  · exact (mem_pick Γ).mpr h
  · exact fun e => ((mem_pick Γ).mp e).2 (reflD Γ _)
  · intro a ha
    obtain ⟨d,hn⟩ := (mem_pick Γ).mp ha
    exact (mem_pick Γ).mpr ⟨transD Γ d h.1,fun e => hn (transD Γ h.1 e)⟩

private theorem domFromQuota (L : List (Ix Γ)) (k : Nat)
    (h : ∀ i, quota Γ k i ≤ classCount Γ L i) (n : Nat)
    (i : Ix Γ) (hn : strictCount Γ i ≤ n) (hi : i ∉ L) :
    k+1 ≤ (cover Γ L i).length := by
  induction n generalizing i with
  | _ =>
    by_cases hex : ∃ j ∈ strict Γ i, j ∉ L
    · obtain ⟨j,hj,hjl⟩ := hex
      have hd := (mem_pick Γ).mp hj
      have lt := shrink Γ hd
      have le : (cover Γ L j).length ≤ (cover Γ L i).length := by
        apply subsetLen (nd Γ _)
        intro a ha
        obtain ⟨hl,d⟩ := (mem_pick Γ).mp ha
        exact (mem_pick Γ).mpr ⟨hl,transD Γ d hd.1⟩
      first | omega | apply Nat.le_trans _ le; apply_assumption <;> first | omega | assumption
    · have lt : classCount Γ L i < classCount Γ (ids Γ) i := by
        apply strictLen Γ (nd Γ _) _ (i := i)
        · exact (mem_pick Γ).mpr ⟨all_mem Γ _,reflD Γ _,reflD Γ _⟩
        · exact fun e => hi ((mem_pick Γ).mp e).1
        · exact fun {_} e => (mem_pick Γ).mpr ⟨all_mem Γ _,((mem_pick Γ).mp e).2⟩
      have le : classCount Γ L i + strictCount Γ i ≤ (cover Γ L i).length := by
        change (cls Γ L i).length + (strict Γ i).length ≤ _
        rw [← List.length_append]
        apply subsetLen
        · refine List.nodup_append.mpr ⟨nd Γ _,nd Γ _,?_⟩
          rintro a ha b hb rfl
          exact ((mem_pick Γ).mp hb).2 ((mem_pick Γ).mp ha).2.2
        · intro a ha
          rcases List.mem_append.mp ha with e | e
          · obtain ⟨hl,d,_⟩ := (mem_pick Γ).mp e
            exact (mem_pick Γ).mpr ⟨hl,d⟩
          · exact (mem_pick Γ).mpr ⟨Decidable.byContradiction fun hz => hex ⟨a,e,hz⟩,
              ((mem_pick Γ).mp e).1⟩
      have hiq := h i
      unfold quota at hiq
      omega

theorem flat_resilient_iff_quota (L : List (Ix Γ)) (k : Nat) :
    FlatResilient Γ L k ↔ ∀ i, quota Γ k i ≤ classCount Γ L i := by
  rw [flat_resilient_iff_dominators]
  refine ⟨?_,fun h i => domFromQuota Γ L k h _ i (Nat.le_refl _)⟩
  intro h i
  by_cases hex : ∃ j ∈ cls Γ (ids Γ) i, j ∉ L
  · obtain ⟨j,hj,hjl⟩ := hex
    have hd := ((mem_pick Γ).mp hj).2
    have le : (cover Γ L j).length ≤ classCount Γ L i + strictCount Γ i := by
      change _ ≤ (cls Γ L i).length + (strict Γ i).length
      rw [← List.length_append]
      apply subsetLen (nd Γ _)
      intro a ha
      obtain ⟨hl,d⟩ := (mem_pick Γ).mp ha
      have da := transD Γ d hd.1
      by_cases he : Dominates Γ i a
      · exact List.mem_append.mpr (.inl ((mem_pick Γ).mpr ⟨hl,da,he⟩))
      · exact List.mem_append.mpr (.inr ((mem_pick Γ).mpr ⟨da,he⟩))
    have := h j hjl
    unfold quota
    omega
  · apply Nat.le_trans (Nat.min_le_left _ _)
    apply subsetLen (nd Γ _)
    intro a ha
    exact (mem_pick Γ).mpr ⟨Decidable.byContradiction fun hz => hex ⟨a,ha,hz⟩,
      ((mem_pick Γ).mp ha).2⟩

private theorem eqClass {i j : Ix Γ} (h : SameCone Γ i j) (L : List (Ix Γ)) :
    cls Γ L i = cls Γ L j := by
  have he : ∀ a, SameCone Γ a i ↔ SameCone Γ a j := fun a =>
    ⟨fun t => ⟨transD Γ t.1 h.1,transD Γ h.2 t.2⟩,
     fun t => ⟨transD Γ t.1 h.2,transD Γ h.1 t.2⟩⟩
  unfold cls pick
  apply List.filter_congr
  intro a _
  simp only [he a]

private theorem quota_eq (k : Nat) {i j : Ix Γ} (h : SameCone Γ i j) :
    quota Γ k i = quota Γ k j := by
  have he : ∀ a, StrictDom Γ a i ↔ StrictDom Γ a j := fun a =>
    ⟨fun t => ⟨transD Γ t.1 h.1,fun e => t.2 (transD Γ h.1 e)⟩,
     fun t => ⟨transD Γ t.1 h.2,fun e => t.2 (transD Γ h.2 e)⟩⟩
  have hs : strict Γ i = strict Γ j := by
    unfold strict pick
    apply List.filter_congr
    intro a _
    simp only [he a]
  unfold quota classCount strictCount
  rw [eqClass Γ h,hs]

def slice (q : Ix Γ → Nat) (i : Ix Γ) := (cls Γ (ids Γ) i).take (q i)
def allocate (q : Ix Γ → Nat) := pick Γ (fun i => i ∈ slice Γ q i)

private theorem allocation_exact (q : Ix Γ → Nat)
    (eq : ∀ {i j}, SameCone Γ i j → q i = q j)
    (le : ∀ i, q i ≤ classCount Γ (ids Γ) i) (i : Ix Γ) :
    classCount Γ (allocate Γ q) i = q i := by
  have hs : ∀ j, SameCone Γ j i → slice Γ q j = slice Γ q i := by
    intro j h
    unfold slice
    rw [eq h,eqClass Γ h]
  have he : ∀ j, j ∈ cls Γ (allocate Γ q) i ↔ j ∈ slice Γ q i := by
    intro j
    constructor
    · intro hj
      obtain ⟨ha,hc⟩ := (mem_pick Γ).mp hj
      rw [← hs j hc]
      exact (mem_pick Γ (P := fun a => a ∈ slice Γ q a)).mp ha
    · intro hj
      have hc := ((mem_pick Γ).mp ((List.take_sublist _ (cls Γ (ids Γ) i)).subset hj)).2
      exact (mem_pick Γ).mpr ⟨(mem_pick Γ).mpr (by rw [hs j hc]; exact hj),hc⟩
  have hn : (slice Γ q i).Nodup := (List.take_sublist _ _).nodup (nd Γ _)
  have hl : (slice Γ q i).length = q i := by
    unfold slice; rw [List.length_take]; exact Nat.min_eq_left (le i)
  exact (Nat.le_antisymm
    (subsetLen (nd Γ _) (fun {_} h => (he _).mp h))
    (subsetLen hn (fun {_} h => (he _).mpr h))).trans hl

private theorem splitLen {β : Type} (l : List β) (f : β → Bool) :
    (l.filter f).length + (l.filter fun x => !f x).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h] <;> omega

private theorem compareClasses (L M : List (Ix Γ)) (hn : L.Nodup)
    (h : ∀ i, classCount Γ L i ≤ classCount Γ M i) (n : Nat) (hl : L.length ≤ n) :
    L.length ≤ M.length := by
  induction n generalizing L M with
  | zero => omega
  | succ n ih =>
    cases L with
    | nil => exact Nat.zero_le _
    | cons i t =>
      let L := i :: t
      let f := fun a => decide (SameCone Γ a i)
      let rest := fun l : List (Ix Γ) => l.filter fun x => !f x
      have mem : ∀ l a, a ∈ rest l ↔ a ∈ l ∧ ¬ SameCone Γ a i := by
        intro l a; simp [rest,f]
      have hl' : L.length ≤ n+1 := hl
      have hpos : 0 < (L.filter f).length :=
        List.length_pos_iff_exists_mem.mpr ⟨i,List.mem_filter.mpr
          ⟨List.mem_cons_self,decide_eq_true ⟨reflD Γ _,reflD Γ _⟩⟩⟩
      have sumL : (L.filter f).length + (rest L).length = L.length := splitLen L f
      have sumM : (M.filter f).length + (rest M).length = M.length := splitLen M f
      have main : (L.filter f).length ≤ (M.filter f).length := by
        apply Nat.le_trans _ (Nat.le_trans (h i) _)
        · exact subsetLen (List.filter_sublist.nodup hn) fun {_} e =>
            (mem_pick Γ).mpr ⟨(List.mem_filter.mp e).1,of_decide_eq_true (List.mem_filter.mp e).2⟩
        · exact subsetLen (nd Γ _) fun {_} e =>
            List.mem_filter.mpr ⟨((mem_pick Γ).mp e).1,decide_eq_true ((mem_pick Γ).mp e).2⟩
      have other : (rest L).length ≤ (rest M).length := by
        apply ih (rest L) (rest M) (List.filter_sublist.nodup hn) _ (by omega)
        intro j
        by_cases he : SameCone Γ j i
        · have e : cls Γ (rest L) j = [] := by
            apply List.eq_nil_of_length_eq_zero
            apply Nat.eq_zero_of_not_pos
            intro hp
            obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp hp
            obtain ⟨hr,hd⟩ := (mem_pick Γ).mp ha
            exact ((mem _ _).mp hr).2 ⟨transD Γ hd.1 he.1,transD Γ he.2 hd.2⟩
          unfold classCount; rw [e]; exact Nat.zero_le _
        · apply Nat.le_trans _ (Nat.le_trans (h j) _)
          · apply subsetLen (nd Γ _)
            intro a ha
            obtain ⟨hr,hd⟩ := (mem_pick Γ).mp ha
            exact (mem_pick Γ).mpr ⟨((mem _ _).mp hr).1,hd⟩
          · apply subsetLen (nd Γ _)
            intro a ha
            obtain ⟨hr,hd⟩ := (mem_pick Γ).mp ha
            exact (mem_pick Γ).mpr ⟨(mem _ _).mpr ⟨hr,fun e =>
              he ⟨transD Γ hd.2 e.1,transD Γ e.2 hd.1⟩⟩,hd⟩
      change L.length ≤ _
      omega

private theorem cardCompare (L M : List (Ix Γ))
    (h : ∀ i, classCount Γ L i ≤ classCount Γ M i) : cardSel Γ L ≤ cardSel Γ M := by
  apply compareClasses Γ _ _ (nd Γ _) _ _ (Nat.le_refl _)
  intro i
  exact Nat.le_trans (subsetLen (nd Γ _) (fun {_} e =>
    (mem_pick Γ).mpr ⟨(mem_pick Γ).mp ((mem_pick Γ).mp e).1,((mem_pick Γ).mp e).2⟩))
    (Nat.le_trans (h i) (subsetLen (nd Γ _) (fun {_} e =>
      (mem_pick Γ).mpr ⟨(mem_pick Γ).mpr ((mem_pick Γ).mp e).1,((mem_pick Γ).mp e).2⟩)))

theorem exists_flat_pointwise_minimum (k : Nat) :
    ∃ L : List (Ix Γ), L.Nodup ∧ FlatResilient Γ L k ∧
      (∀ i, classCount Γ L i = quota Γ k i) ∧
      ∀ M, FlatResilient Γ M k → cardSel Γ L ≤ cardSel Γ M := by
  have h := allocation_exact Γ (quota Γ k) (fun e => quota_eq Γ k e)
    (fun _ => Nat.min_le_left _ _)
  exact ⟨allocate Γ (quota Γ k),nd Γ _,(flat_resilient_iff_quota Γ _ k).mpr
    (fun i => Nat.le_of_eq (h i).symm),h,fun M hm => cardCompare Γ _ _ fun i =>
    Nat.le_trans (Nat.le_of_eq (h i)) ((flat_resilient_iff_quota Γ M k).mp hm i)⟩

def Eligible (i : Ix Γ) := ∀ j ∈ ids Γ, ¬ Enemy Γ i j
instance (i : Ix Γ) : Decidable (Eligible Γ i) := by unfold Eligible; infer_instance

theorem eligible_iff (i : Ix Γ) : Eligible Γ i ↔ ¬ Undercuts Γ (Γ.get i) := by
  constructor
  · rintro h ⟨c,hc,he⟩
    obtain ⟨n,rfl⟩ := List.mem_iff_get.mp hc
    exact h n (all_mem Γ _) he
  · exact fun h j _ he => h ⟨_,List.get_mem Γ j,he⟩

def MaxEligible (i : Ix Γ) := Eligible Γ i ∧
  ∀ j ∈ ids Γ, Eligible Γ j → Dominates Γ j i → Dominates Γ i j

instance (i : Ix Γ) : Decidable (MaxEligible Γ i) := by unfold MaxEligible; infer_instance

omit [DecidableEq α] in
private theorem down {j i : Ix Γ} (d : Dominates Γ j i) (h : Eligible Γ j) :
    Eligible Γ i := fun a ha he => h a ha (enemy_mono_of_dominates Γ d he)

private theorem maxDown {i j : Ix Γ} (e : SameCone Γ i j) (h : MaxEligible Γ i) :
    MaxEligible Γ j :=
  ⟨down Γ e.1 h.1,fun _ ha he hd => transD Γ e.2 (h.2 _ ha he (transD Γ hd e.2))⟩

private theorem top (n : Nat) (i : Ix Γ) (hi : Eligible Γ i) (hn : strictCount Γ i ≤ n) :
    ∃ j, MaxEligible Γ j ∧ Dominates Γ j i := by
  induction n generalizing i with
  | _ =>
    by_cases h : ∃ j ∈ ids Γ, Eligible Γ j ∧ StrictDom Γ j i
    · obtain ⟨j,_,hj,d⟩ := h
      have lt := shrink Γ d
      first
      | omega
      | have hex : ∃ a, MaxEligible Γ a ∧ Dominates Γ a j := by
          apply_assumption <;> first | omega | assumption
        obtain ⟨a,ha,da⟩ := hex
        exact ⟨a,ha,transD Γ da d.1⟩
    · exact ⟨i,⟨hi,fun j hm he hd => Decidable.byContradiction fun e =>
        h ⟨j,hm,he,hd,e⟩⟩,reflD Γ _⟩

def zeroQuota (i : Ix Γ) : Nat := if MaxEligible Γ i then 1 else 0

private theorem maximal_required {M : List (Ix Γ)} (hm : ParaResilient Γ M 0)
    {i : Ix Γ} (hi : MaxEligible Γ i) : 1 ≤ classCount Γ M i := by
  have hn : foes Γ (ids Γ) i ⊆ [] := fun {a} ha =>
    False.elim (hi.1 a (all_mem Γ _) ((mem_pick Γ).mp ha).2)
  have hh := (hm [] (by simp) (Nat.le_refl 0) _ _).mpr
    ((para_iff Γ _ _ _ _).mpr ⟨i,all_mem Γ _,by simp,self_tip Γ _,hn⟩)
  obtain ⟨j,hj,_,hs,hf⟩ := (para_iff Γ _ _ _ _).mp hh
  have hfull := shield_lift Γ (A := []) (para_resilient_implies_shield Γ M 0 hm)
    (Nat.le_refl 0) hj hf
  have he : Eligible Γ j := fun a ha e => nomatch hfull ((mem_pick Γ).mpr ⟨ha,e⟩)
  have d := dom_tip Γ hs
  exact List.length_pos_iff_exists_mem.mpr
    ⟨j,(mem_pick Γ).mpr ⟨hj,d,hi.2 _ (all_mem Γ _) he d⟩⟩

theorem para_zero_minimum :
    ∃ L : List (Ix Γ), L.Nodup ∧ ParaResilient Γ L 0 ∧
      (∀ i ∈ L, MaxEligible Γ i) ∧
      (∀ i, MaxEligible Γ i → classCount Γ L i = 1) ∧
      ∀ M, ParaResilient Γ M 0 → cardSel Γ L ≤ cardSel Γ M := by
  let L := allocate Γ (zeroQuota Γ)
  have exactQ : ∀ i, classCount Γ L i = zeroQuota Γ i := by
    apply allocation_exact
    · intro i j e
      have he : MaxEligible Γ i ↔ MaxEligible Γ j :=
        ⟨maxDown Γ e,maxDown Γ ⟨e.2,e.1⟩⟩
      simp only [zeroQuota,he]
    · intro i
      unfold zeroQuota
      split
      · exact List.length_pos_iff_exists_mem.mpr
          ⟨i,(mem_pick Γ).mpr ⟨all_mem Γ _,reflD Γ _,reflD Γ _⟩⟩
      · exact Nat.zero_le _
  have hl : ∀ i ∈ L, MaxEligible Γ i := by
    intro i hi
    have h : 0 < classCount Γ L i := List.length_pos_iff_exists_mem.mpr
      ⟨i,(mem_pick Γ).mpr ⟨hi,reflD Γ _,reflD Γ _⟩⟩
    rw [exactQ] at h
    unfold zeroQuota at h
    split at h
    · assumption
    · contradiction
  have ho : ∀ i, MaxEligible Γ i → classCount Γ L i = 1 :=
    fun i h => (exactQ i).trans (if_pos h)
  refine ⟨L,nd Γ _,?_,hl,ho,?_⟩
  · intro A _ hk X s
    have ea : A = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst A
    rw [fullAfter,para_iff,para_iff]
    constructor
    · rintro ⟨i,hi,ha,hs,_⟩
      exact ⟨i,all_mem Γ _,ha,hs,fun {a} he =>
        False.elim ((hl i hi).1 a (all_mem Γ _) ((mem_pick Γ).mp he).2)⟩
    · rintro ⟨i,_,_,hs,hf⟩
      have he : Eligible Γ i := fun a ha e => nomatch hf ((mem_pick Γ).mpr ⟨ha,e⟩)
      obtain ⟨j,hj,d⟩ := top Γ _ i he (Nat.le_refl _)
      have hp : 0 < (cls Γ L j).length := Nat.le_of_eq (ho j hj).symm
      obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp hp
      obtain ⟨hL,hc⟩ := (mem_pick Γ).mp ha
      exact ⟨a,hL,by simp,lift Γ (transD Γ hc.1 d) hs,fun {b} hb =>
        False.elim ((hl a hL).1 b (all_mem Γ _) ((mem_pick Γ).mp hb).2)⟩
  · intro M hm
    apply cardCompare
    intro i
    rw [exactQ]
    unfold zeroQuota
    split
    · exact maximal_required Γ hm (by assumption)
    · exact Nat.zero_le _

end PrecedentLean.IndexedResilience
