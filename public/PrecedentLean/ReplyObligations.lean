import PrecedentLean.BoundedWidthGames
import PrecedentLean.VerifiedSolver

namespace PrecedentLean.ReplyObligations
open PrecedentGames BoundedWidthGames VerifiedSolver

private abbrev atom (s : Side) (i : Nat) : Factor Nat := ⟨i,s⟩
private def ids (f : Filing Nat) (s : Side) := (f.scenario.forSide s).map Factor.id

private theorem ids_mem {f s x} : x ∈ ids f s ↔ atom s x ∈ f.scenario := by
  constructor
  · intro h
    obtain ⟨⟨n,t⟩,hm,rfl⟩ := List.mem_map.mp h
    obtain ⟨mem,e⟩ := List.mem_filter.mp hm
    obtain rfl : t = s := beq_iff_eq.mp e
    exact mem
  · intro h
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨h,by simp⟩,rfl⟩

private def active (f : Filing Nat) (s : Side) (c : Case Nat) : Bool :=
  decide (s = c.outcome.flip ∧ SubFactors c.ratio f.scenario)

private def gaps (f : Filing Nat) (s : Side) (c : Case Nat) :=
  (ids f s).filter (fun i => atom s i ∉ c.facts)

/-- Include the full side as an obligation because a ruling must cite a nonempty ratio. -/
def rows (B : CaseBase Nat) (f : Filing Nat) (s : Side) :=
  ids f s :: (B.filter (active f s)).map (gaps f s)

private theorem symmConf {a b : Case Nat} (h : PairwiseConflict a b) : PairwiseConflict b a :=
  ⟨by rw [h.1,Side.flip_flip],h.2.2,h.2.1⟩

private theorem safe_iff {B : CaseBase Nat} (hc : Consistent B) (r : Case Nat) :
    Permissible B r ↔ ∀ c ∈ B, ¬ PairwiseConflict r c := by
  constructor
  · intro ok c h conflict
    exact ok ((inconsistent_iff_pairwise_conflict _).mpr ⟨_,List.mem_cons_self,_,List.mem_cons_of_mem _ h,conflict⟩)
  · intro safe bad
    obtain ⟨a,ha,b,hb,conf⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
    rcases List.mem_cons.mp ha with e | ma <;> rcases List.mem_cons.mp hb with e' | mb
    · subst a; subst b
      have h := conf.1; cases e : r.outcome <;> rw [e] at h <;> contradiction
    · subst a; exact safe b mb conf
    · subst b; exact safe a ma (symmConf conf)
    · exact hc ((inconsistent_iff_pairwise_conflict _).mpr ⟨_,ma,_,mb,conf⟩)

private theorem row_sub {B f s E} (h : E ∈ rows B f s) : E ⊆ ids f s := by
  rcases List.mem_cons.mp h with rfl | h
  · exact fun _ hx => hx
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact fun _ hx => (List.mem_filter.mp hx).1

private theorem ruling_hits {B f r k} (hc : Consistent B) (hr : LegalReplyBounded k B f r) :
    Hits (r.ratio.map Factor.id) (rows B f r.outcome) := by
  have atomEq (x) (hx : x ∈ r.ratio) : atom r.outcome x.id = x := by
    cases x with
    | mk n s => have e := r.ratio_polarity _ hx; cases e; rfl
  have inside (x) (hx : x ∈ r.ratio) : x.id ∈ ids f r.outcome :=
    ids_mem.mpr (by rw [atomEq x hx, ←hr.1.1.2]; exact r.ratio_in_facts _ hx)
  intro E hE
  rcases List.mem_cons.mp hE with rfl | h
  · cases eq : r.ratio with
    | nil => exact False.elim (r.ratio_nonempty eq)
    | cons x xs =>
      have mem : x ∈ r.ratio := by simp [eq]
      exact ⟨_,inside x mem,List.mem_map.mpr ⟨x,List.mem_cons_self,rfl⟩⟩
  · obtain ⟨c,hc',rfl⟩ := List.mem_map.mp h
    obtain ⟨mem,test⟩ := List.mem_filter.mp hc'
    obtain ⟨op,sub⟩ := of_decide_eq_true test
    by_cases found : ∃ x ∈ r.ratio, x ∉ c.facts
    · obtain ⟨x,hx,miss⟩ := found
      exact ⟨_,List.mem_filter.mpr ⟨inside x hx,by simpa [atomEq x hx] using miss⟩,
        List.mem_map.mpr ⟨x,hx,rfl⟩⟩
    · exfalso
      apply (safe_iff hc r).mp hr.1.2 c mem
      refine ⟨op,?_,by rw [hr.1.1.2]; exact sub⟩
      intro x hx
      by_cases hit : x ∈ c.facts
      · exact hit
      · exact False.elim (found ⟨x,hx,hit⟩)

/-- Characterize the proposed ruling itself, including the raw list length cap. -/
theorem legal_ratio_iff_hits {B : CaseBase Nat} {f : Filing Nat} {r : Case Nat} {k : Nat}
    (ok : Consistent B) (hm : MatchesFiling f r) :
    LegalReplyBounded k B f r ↔ r.ratio.length ≤ k ∧ Hits (r.ratio.map Factor.id) (rows B f r.outcome) := by
  refine ⟨fun legal => ⟨legal.2,ruling_hits ok legal⟩,?_⟩
  rintro ⟨width,hits⟩
  refine ⟨⟨hm,(safe_iff ok r).mpr ?_⟩,width⟩
  intro c hc conf
  have activeC : active f r.outcome c = true := decide_eq_true ⟨conf.1,hm.2 ▸ conf.2.2⟩
  have row : gaps f r.outcome c ∈ rows B f r.outcome := List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hc,activeC⟩,rfl⟩)
  obtain ⟨i,hi,hr⟩ := hits _ row
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  have equal : atom r.outcome x.id = x := by
    obtain ⟨id,s⟩ := x
    have side := r.ratio_polarity _ hx
    change s = r.outcome at side
    cases side; rfl
  have miss := of_decide_eq_true (List.mem_filter.mp hi).2
  apply miss
  rw [equal]
  exact conf.2.1 _ hx

private theorem hits_ruling {B f s k S} (hc : Consistent B) (cap : S.length ≤ k)
    (hits : Hits S (rows B f s)) : ∃ r, r.outcome = s ∧ LegalReplyBounded k B f r := by
  let cited := S.filter (fun i => i ∈ ids f s)
  have keep {E} (h : E ∈ rows B f s) : ∃ x ∈ E, x ∈ cited := by
    obtain ⟨x,hx,hs⟩ := hits E h
    exact ⟨x,hx,List.mem_filter.mpr ⟨hs,by simpa using row_sub h hx⟩⟩
  obtain ⟨x,_,hx⟩ := keep (List.mem_cons_self (a := ids f s) ..)
  let r : Case Nat := {
    name := f.id, facts := f.scenario, outcome := s, ratio := cited.map (atom s)
    ratio_nonempty := fun e => List.not_mem_nil (e ▸ List.mem_map.mpr ⟨x,hx,rfl⟩)
    ratio_in_facts := by
      intro z hz; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      exact ids_mem.mp (of_decide_eq_true (List.mem_filter.mp hi).2)
    ratio_polarity := by intro z hz; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz; rfl }
  refine ⟨r,rfl,⟨⟨rfl,rfl⟩,(safe_iff hc r).mpr ?_⟩,?_⟩
  · intro c mem conf
    have ac : active f s c = true := decide_eq_true ⟨conf.1,conf.2.2⟩
    have row : gaps f s c ∈ rows B f s :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨mem,ac⟩,rfl⟩)
    obtain ⟨u,hu,inCited⟩ := keep row
    have miss : atom s u ∉ c.facts := of_decide_eq_true (List.mem_filter.mp hu).2
    exact miss (conf.2.1 _ (List.mem_map.mpr ⟨u,inCited,rfl⟩))
  · change (cited.map (atom s)).length ≤ k
    rw [List.length_map]; exact Nat.le_trans (List.length_filter_le _ _) cap

private instance (S : List Nat) (A : List (List Nat)) : Decidable (Hits S A) :=
  inferInstanceAs (Decidable (∀ E ∈ A, ∃ x ∈ E, x ∈ S))

private def product (A D : List (List Nat)) := A.flatMap (fun a => D.map (fun d => a ++ d))

private theorem hits_product {S A D} :
    Hits S (product A D) ↔ Hits S A ∨ Hits S D := by
  constructor
  · intro h
    by_cases yes : Hits S A
    · exact .inl yes
    · right
      have missing : ∃ a ∈ A, ¬ ∃ x ∈ a, x ∈ S := by
        by_cases found : ∃ a ∈ A, ¬ ∃ x ∈ a, x ∈ S
        · exact found
        · exfalso; apply yes; intro a ha
          by_cases present : ∃ x ∈ a, x ∈ S
          · exact present
          · exact False.elim (found ⟨a,ha,present⟩)
      obtain ⟨a,ha,miss⟩ := missing
      intro d hd
      obtain ⟨x,hx,hs⟩ := h (a ++ d) (List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨d,hd,rfl⟩⟩)
      exact ⟨x,(List.mem_append.mp hx).resolve_left (fun e => miss ⟨x,e,hs⟩),hs⟩
  · intro h E he
    obtain ⟨a,ha,pair⟩ := List.mem_flatMap.mp he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp pair
    rcases h with h | h
    · obtain ⟨x,hx,hs⟩ := h _ ha
      exact ⟨x,List.mem_append_left _ hx,hs⟩
    · obtain ⟨x,hx,hs⟩ := h _ hd
      exact ⟨x,List.mem_append_right _ hx,hs⟩

private def bad (B : CaseBase Nat) := ∃ a ∈ B, ∃ b ∈ B, PairwiseConflict a b
private instance (B : CaseBase Nat) : Decidable (bad B) := inferInstanceAs
  (Decidable (∃ a ∈ B, ∃ b ∈ B, PairwiseConflict a b))

/-- A single Hitting Set instance for either possible outcome. An inconsistent
    starting docket produces one empty, hence un-hittable, obligation. -/
def obligations (B : CaseBase Nat) (f : Filing Nat) : List (List Nat) :=
  if bad B then [[]] else product (rows B f .plaintiff) (rows B f .defendant)

theorem reply_iff_hitting_set (B : CaseBase Nat) (f : Filing Nat) (k : Nat) :
    (∃ r, LegalReplyBounded k B f r) ↔ ∃ S : List Nat, S.length ≤ k ∧ Hits S (obligations B f) := by
  unfold obligations
  split
  · rename_i conflict
    obtain ⟨a,ha,b,hb,h⟩ := conflict
    constructor
    · rintro ⟨r,hr⟩
      exact False.elim (hr.1.2 ((inconsistent_iff_pairwise_conflict _).mpr
        ⟨_,List.mem_cons_of_mem _ ha,_,List.mem_cons_of_mem _ hb,h⟩))
    · rintro ⟨_,_,hits⟩
      obtain ⟨_,impossible,_⟩ := hits [] List.mem_cons_self
      exact False.elim (List.not_mem_nil impossible)
  · rename_i clear
    have hc : Consistent B := fun h => clear ((inconsistent_iff_pairwise_conflict _).mp h)
    constructor
    · rintro ⟨r,hr⟩
      refine ⟨r.ratio.map Factor.id,by simpa only [List.length_map] using hr.2,hits_product.mpr ?_⟩
      have h := ruling_hits hc hr
      cases e : r.outcome <;> rw [e] at h
      · exact .inl h
      · exact .inr h
    · rintro ⟨S,cap,hits⟩
      rcases hits_product.mp hits with h | h <;>
        obtain ⟨r,_,hr⟩ := hits_ruling hc cap h <;> exact ⟨r,hr⟩

private theorem row_size {B f s E} (h : E ∈ rows B f s) : E.length ≤ f.scenario.length := by
  have hi : (ids f s).length ≤ f.scenario.length := by
    rw [ids,List.length_map]; exact List.length_filter_le _ _
  rcases List.mem_cons.mp h with rfl | hm
  · exact hi
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp hm
    exact Nat.le_trans (List.length_filter_le _ _) hi

theorem obligations_size (B : CaseBase Nat) (f : Filing Nat) :
    (obligations B f).length ≤ (B.length+1)*(B.length+1) ∧
    ∀ E ∈ obligations B f, E.length ≤ 2*f.scenario.length := by
  unfold obligations
  split
  · refine ⟨?_,?_⟩
    · exact Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    · intro E h; obtain rfl : E = [] := List.mem_singleton.mp h; exact Nat.zero_le _
  · have size (s : Side) : (rows B f s).length ≤ B.length+1 := by
      simp only [rows,List.length_cons,List.length_map]
      exact Nat.succ_le_succ (List.length_filter_le _ _)
    have count (A D : List (List Nat)) : (product A D).length = A.length * D.length := by
      induction A with
      | nil => simp [product]
      | cons a A ih => simp [product,List.flatMap_cons] at ih ⊢; rw [ih,Nat.succ_mul,Nat.add_comm]
    refine ⟨(count _ _).symm ▸ Nat.mul_le_mul (size .plaintiff) (size .defendant),?_⟩
    intro E h
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
    have hp := row_size ha
    have hn := row_size hd
    simp only [List.length_append]; omega

end PrecedentLean.ReplyObligations
