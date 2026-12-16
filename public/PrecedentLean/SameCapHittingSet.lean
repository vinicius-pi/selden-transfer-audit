import PrecedentLean.BoundedWidthGames
import PrecedentLean.VerifiedSolver

namespace PrecedentLean.SameCapHittingSet
open BoundedWidthGames PrecedentGames VerifiedSolver

inductive Label where
  | real (n : Nat)
  | marker (n : Nat)
  deriving DecidableEq

private def real (x : Nat) : Factor Label := ⟨.real x,.plaintiff⟩
private def mark (i : Nat) : Factor Label := ⟨.marker i,.plaintiff⟩
private def opp (i : Nat) : Factor Label := ⟨.marker i,.defendant⟩
private abbrev idx (k : Nat) := List.range (k+1)

/-- All indices through k except i, with list length definitionally independent of i. -/
private def rest (k i : Nat) := (List.range k).map (fun j => if j < i then j else j+1)

private theorem rest_mem {k i j} (hi : i ≤ k) : j ∈ rest k i ↔ j ≤ k ∧ j ≠ i := by
  constructor
  · intro h
    obtain ⟨t,ht,e⟩ := List.mem_map.mp h
    have := List.mem_range.mp ht
    split at e <;> constructor <;> omega
  · rintro ⟨hj,ne⟩
    by_cases h : j < i
    · exact List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),ite_eq_left h⟩
    · refine List.mem_map.mpr ⟨j-1,List.mem_range.mpr (by omega),?_⟩
      split <;> omega

def filing (U : List Nat) (k : Nat) : Filing Label :=
  ⟨String.ofList [],U.map real ++ (idx k).map mark ++ (idx k).map opp⟩

private def a (k j : Nat) : Case Label where
  name := String.ofList []
  facts := mark j :: (rest k j).map opp
  ratio := [mark j]
  outcome := .plaintiff
  ratio_nonempty := by simp
  ratio_in_facts := by simp [SubFactors]
  ratio_polarity := by simp [mark]

private def b (U E : List Nat) (k i : Nat) (hk : 0 < k) : Case Label where
  name := String.ofList []
  facts := ((U.filter (fun x => x ∉ E)).map real ++ (rest k i).map mark) ++ (rest k i).map opp
  ratio := (rest k i).map opp
  outcome := .defendant
  ratio_nonempty := fun eq => by have h := congrArg List.length eq; simp [rest] at h; omega
  ratio_in_facts := fun _ hx => List.mem_append_right _ hx
  ratio_polarity := by intro x hx; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx; rfl

def base (U : List Nat) (H : List (List Nat)) (k : Nat) (hk : 0 < k) : CaseBase Label :=
  (idx k).map (a k) ++ H.flatMap (fun E => (idx k).map (fun i => b U E k i hk))

private theorem members {U H k hk c} : c ∈ base U H k hk ↔
    (∃ j, j ≤ k ∧ a k j = c) ∨ ∃ E ∈ H, ∃ i, i ≤ k ∧ b U E k i hk = c := by
  simp [base,List.mem_map,List.mem_flatMap,Nat.lt_succ_iff]

private theorem ma {k i j} (hi : i ≤ k) : opp j ∈ (a k i).facts ↔ j ≤ k ∧ j ≠ i := by
  simp [a,opp,mark,List.mem_map,rest_mem hi]

private theorem mb {U E k hk i j} (hi : i ≤ k) :
    mark j ∈ (b U E k i hk).facts ↔ j ≤ k ∧ j ≠ i := by
  simp [b,opp,mark,real,List.mem_map,rest_mem hi]

private theorem rb {U E k hk i x} : real x ∈ (b U E k i hk).facts ↔ x ∈ U ∧ x ∉ E := by
  simp [b,opp,mark,real,List.mem_map]

private theorem opp_in {U k j} (hj : j ≤ k) : opp j ∈ (filing U k).scenario :=
  List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩)

private theorem real_in {U k j} (hj : j ∈ U) : real j ∈ (filing U k).scenario :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨j,hj,rfl⟩))

private theorem mark_in {U k j} (hj : j ≤ k) : mark j ∈ (filing U k).scenario :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩))

private theorem symmConf {r c : Case Label} (h : PairwiseConflict r c) : PairwiseConflict c r :=
  ⟨by rw [h.1,Side.flip_flip],h.2.2,h.2.1⟩

private theorem cross {k hk i j U E} (hi : i ≤ k) (hj : j ≤ k) :
    ¬ PairwiseConflict (a k j) (b U E k i hk) := by
  intro h
  have ne := ((mb hi).mp (h.2.1 _ List.mem_cons_self)).2
  have member : opp j ∈ (b U E k i hk).ratio :=
    List.mem_map.mpr ⟨j,(rest_mem hi).mpr ⟨hj,ne⟩,rfl⟩
  exact ((ma hj).mp (h.2.2 _ member)).2 rfl

private theorem consistent {U H k hk} : Consistent (base U H k hk) := by
  intro bad
  obtain ⟨r,hr,c,hc,h⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
  rcases members.mp hr with ⟨i,hi,rfl⟩ | ⟨E,_,i,hi,rfl⟩ <;>
    rcases members.mp hc with ⟨j,hj,rfl⟩ | ⟨F,_,j,hj,rfl⟩
  · exact Side.noConfusion h.1
  · exact cross hj hi h
  · exact cross hi hj (symmConf h)
  · exact Side.noConfusion h.1


private theorem missing {β : Type} [DecidableEq β] (f : Nat → β)
    (inj : ∀ a b, f a = f b → a = b) (k : Nat) (R : List β) (cap : R.length ≤ k) :
    ∃ j, j ≤ k ∧ f j ∉ R := by
  induction k generalizing R with
  | zero =>
    have e : R = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨0,by omega,by simp [e]⟩
  | succ k ih =>
    by_cases h : f (k+1) ∈ R
    · let smaller := R.filter (fun x => x != f (k+1))
      have short : smaller.length < R.length := List.length_filter_lt_length_iff_exists.mpr
        ⟨_,h,by simp⟩
      obtain ⟨j,hj,absent⟩ := ih smaller (by omega)
      refine ⟨j,by omega,fun mem => absent (List.mem_filter.mpr ⟨mem,?_⟩)⟩
      have ne : f j ≠ f (k+1) := fun eq => by have := inj _ _ eq; omega
      simpa using ne
    · exact ⟨k+1,by omega,h⟩

private theorem no_conf {r c : Case Label} {B} (hc : Consistent (r :: B)) (h : c ∈ B) :
    ¬ PairwiseConflict r c := fun bad => hc ((inconsistent_iff_pairwise_conflict _).mpr
      ⟨_,List.mem_cons_self,_,List.mem_cons_of_mem _ h,bad⟩)

private theorem plaintiff_only {U H k hk r} (hr : LegalReplyBounded k (base U H k hk) (filing U k) r) :
    r.outcome = .plaintiff := by
  cases side : r.outcome with
  | plaintiff => rfl
  | defendant =>
    exfalso
    obtain ⟨j,hj,skip⟩ := missing opp (by simp [opp]) k r.ratio hr.2
    apply no_conf hr.1.2 (members.mpr (.inl ⟨j,hj,rfl⟩))
    refine ⟨side,?_,?_⟩
    · intro x hx
      have h := hr.1.1.2 ▸ r.ratio_in_facts x hx
      have pol := (r.ratio_polarity x hx).trans side
      simp only [filing,List.mem_append,List.mem_map] at h
      rcases h with (⟨u,_,rfl⟩ | ⟨u,_,rfl⟩) | ⟨u,hu,rfl⟩
      · contradiction
      · contradiction
      · exact (ma hj).mpr ⟨by have := List.mem_range.mp hu; omega,fun e => skip (e ▸ hx)⟩
    · intro x hx
      obtain rfl : x = mark j := List.mem_singleton.mp hx
      exact hr.1.1.2 ▸ mark_in hj

private def project (R : List (Factor Label)) := R.filterMap (fun x => match x with
  | ⟨.real u,.plaintiff⟩ => some u
  | _ => none)

private theorem project_mem {u R} : u ∈ project R ↔ real u ∈ R := by
  rw [project,List.mem_filterMap]
  constructor
  · rintro ⟨⟨l,s⟩,hx,h⟩
    cases l <;> cases s <;> simp_all [real]
  · intro h; exact ⟨_,h,rfl⟩

private theorem recover {U H k hk r} (hr : LegalReplyBounded k (base U H k hk) (filing U k) r) :
    (project r.ratio).length ≤ k ∧ project r.ratio ⊆ U ∧ Hits (project r.ratio) H := by
  have side := plaintiff_only hr
  refine ⟨Nat.le_trans (List.length_filterMap_le _ _) hr.2,?_,?_⟩
  · intro x hx
    have h := hr.1.1.2 ▸ r.ratio_in_facts _ (project_mem.mp hx)
    simpa [filing,real,mark,opp,List.mem_map] using h
  · intro E hE
    by_cases hit : ∃ u ∈ E, u ∈ project r.ratio
    · exact hit
    · exfalso
      obtain ⟨i,hi,skip⟩ := missing mark (by simp [mark]) k r.ratio hr.2
      apply no_conf hr.1.2 (members.mpr (.inr ⟨E,hE,i,hi,rfl⟩))
      refine ⟨side,?_,?_⟩
      · intro x hx
        have h := hr.1.1.2 ▸ r.ratio_in_facts x hx
        have pol := (r.ratio_polarity x hx).trans side
        simp only [filing,List.mem_append,List.mem_map] at h
        rcases h with (⟨u,hu,rfl⟩ | ⟨j,hj,rfl⟩) | ⟨j,_,rfl⟩
        · exact rb.mpr ⟨hu,fun e => hit ⟨u,e,project_mem.mpr hx⟩⟩
        · exact (mb hi).mpr ⟨by have := List.mem_range.mp hj; omega,fun e => skip (e ▸ hx)⟩
        · contradiction
      · intro x hx
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
        exact hr.1.1.2 ▸ opp_in ((rest_mem hi).mp hj).1


private def ruling (U : List Nat) (k : Nat) (R : List (Factor Label)) (ne : R ≠ [])
    (sub : SubFactors R (filing U k).scenario) (pol : ∀ x ∈ R, x.side = .plaintiff) :
    Case Label where
  name := (filing U k).id
  facts := (filing U k).scenario
  ratio := R
  outcome := .plaintiff
  ratio_nonempty := ne
  ratio_in_facts := sub
  ratio_polarity := pol

private theorem encode {U H k hk R ne sub pol} (cap : R.length ≤ k)
    (dist : ∀ E ∈ H, ∃ x ∈ E, real x ∈ R) :
    LegalReplyBounded k (base U H k hk) (filing U k) (ruling U k R ne sub pol) := by
  refine ⟨⟨⟨rfl,rfl⟩,?_⟩,cap⟩
  let r := ruling U k R ne sub pol
  have safe (c) (hc : c ∈ base U H k hk) (conf : PairwiseConflict r c) : False := by
    rcases members.mp hc with ⟨j,_,rfl⟩ | ⟨E,hE,i,_,rfl⟩
    · exact Side.noConfusion conf.1
    · obtain ⟨x,hx,hr⟩ := dist E hE
      exact (rb.mp (conf.2.1 (real x) hr)).2 hx
  intro bad
  obtain ⟨c,hc,d,hd,h⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
  rcases List.mem_cons.mp hc with eq | old <;> rcases List.mem_cons.mp hd with eq' | old'
  · subst c; subst d; exact Side.noConfusion h.1
  · subst c; exact safe _ old' h
  · subst d; exact safe _ old (symmConf h)
  · exact consistent ((inconsistent_iff_pairwise_conflict _).mpr ⟨_,old,_,old',h⟩)

/-- The budget is identical on both sides. Mixed marker/real ratios decode by
    projection, even for repeated edges, repeated factors, or an empty family. -/
theorem same_cap_hitting_set_iff (U : List Nat) (H : List (List Nat)) (k : Nat) (hk : 0 < k) :
    (∃ S : List Nat, S.length ≤ k ∧ S ⊆ U ∧ Hits S H) ↔
    ∃ r, LegalReplyBounded k (base U H k hk) (filing U k) r := by
  constructor
  · rintro ⟨S,cap,sub,hits⟩
    cases S with
    | nil =>
      have dist (E) (hE : E ∈ H) : ∃ x ∈ E, real x ∈ [mark 0] := by
        obtain ⟨_,_,bad⟩ := hits E hE
        exact False.elim (List.not_mem_nil bad)
      exact ⟨_,encode (ne := by simp) (sub := by simpa [SubFactors] using mark_in (U := U) (k := k) (Nat.zero_le k))
        (pol := by simp [mark]) (by change 1 ≤ k; omega) dist⟩
    | cons x xs =>
      let S := x :: xs
      have ne : S.map real ≠ [] := by simp [S]
      have includeR : SubFactors (S.map real) (filing U k).scenario := by
        intro z hz
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
        exact real_in (sub hu)
      have pol (z) (hz : z ∈ S.map real) : z.side = .plaintiff := by
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz; rfl
      have dist (E) (hE : E ∈ H) : ∃ u ∈ E, real u ∈ S.map real := by
        obtain ⟨u,he,hs⟩ := hits E hE
        exact ⟨u,he,List.mem_map.mpr ⟨u,hs,rfl⟩⟩
      exact ⟨_,encode (ne := ne) (sub := includeR) (pol := pol) (by simpa [S] using cap) dist⟩
  · rintro ⟨r,hr⟩
    exact ⟨_,recover hr⟩

/-- Size bounds in list entries. Each edge contributes k+1 historical rulings. -/
theorem reduction_size (U : List Nat) (H : List (List Nat)) (k : Nat) (hk : 0 < k) :
    Consistent (base U H k hk) ∧ AdmissibleFiling (filing U k) ∧
    (base U H k hk).length = (k+1) + H.length * (k+1) ∧
    (filing U k).scenario.length = U.length + 2*(k+1) ∧
    ∀ c ∈ base U H k hk, (c.ratio.length = 1 ∨ c.ratio.length = k) ∧
      c.ratio.length ≤ k ∧ c.facts.length ≤ U.length + 2*k := by
  have blocks (L : List (List Nat)) :
      (L.flatMap (fun E => (idx k).map (fun i => b U E k i hk))).length = L.length * (k+1) := by
    induction L with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons,ih,Nat.succ_mul,Nat.add_comm]
  refine ⟨consistent,?_,by simp [base,blocks],by simp [filing,Nat.mul_add]; omega,?_⟩
  · intro s
    cases s with
    | plaintiff =>
      have h := mark_in (U := U) (k := k) (Nat.zero_le k)
      have mem : mark 0 ∈ (filing U k).scenario.forSide .plaintiff := List.mem_filter.mpr ⟨h,rfl⟩
      exact fun e => List.not_mem_nil (e ▸ mem)
    | defendant =>
      have h := opp_in (U := U) (k := k) (Nat.zero_le k)
      have mem : opp 0 ∈ (filing U k).scenario.forSide .defendant := List.mem_filter.mpr ⟨h,rfl⟩
      exact fun e => List.not_mem_nil (e ▸ mem)
  · intro c hc
    rcases members.mp hc with ⟨j,_,rfl⟩ | ⟨E,_,i,_,rfl⟩
    · refine ⟨Or.inl rfl,?_,?_⟩ <;> simp [a,rest] <;> omega
    · have bound := List.length_filter_le (fun x => !decide (x ∈ E)) U
      simp [b,rest]; omega

end PrecedentLean.SameCapHittingSet
