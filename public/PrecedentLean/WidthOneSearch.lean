import PrecedentLean.WidthOneRealization

namespace PrecedentLean.WidthOneSearch
open PrecedentGames BoundedWidthGames

variable {α : Type} [DecidableEq α]

private def single (f : Filing α) (x : Factor α) (hx : x ∈ f.scenario) : Case α where
  name := f.id
  facts := f.scenario
  ratio := [x]
  outcome := x.side
  ratio_nonempty := by simp
  ratio_in_facts := by simpa [SubFactors] using hx
  ratio_polarity := by simp

def replies (f : Filing α) := f.scenario.attach.map (fun x => single f x.val x.property)

omit [DecidableEq α] in
private theorem member {f : Filing α} {r} : r ∈ replies f ↔
    MatchesFiling f r ∧ r.ratio.length ≤ 1 := by
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact ⟨⟨rfl,rfl⟩,Nat.le_refl 1⟩
  · rintro ⟨matchF,width⟩
    obtain ⟨name,facts,ratio,side,ne,sub,pol⟩ := r
    obtain ⟨rfl,rfl⟩ := matchF
    cases ratio with
    | nil => exact False.elim (ne rfl)
    | cons x xs =>
      cases xs with
      | nil =>
        cases pol x List.mem_cons_self
        exact List.mem_map.mpr ⟨⟨x,sub x List.mem_cons_self⟩, List.mem_attach ..,rfl⟩
      | cons y ys => simp at width

private def safe (B : CaseBase α) (r : Case α) : Bool :=
  !(B.any (fun c => decide (PairwiseConflict r c)))

private def clean (B : CaseBase α) := !(B.any (fun c => B.any (fun d => decide (PairwiseConflict c d))))

private theorem clean_iff {B : CaseBase α} : clean B = true ↔ Consistent B := by
  simp [clean,Consistent,inconsistent_iff_pairwise_conflict]

private theorem legal_iff {B : CaseBase α} {f : Filing α} {r} (hc : Consistent B) :
    LegalReplyBounded 1 B f r ↔ r ∈ replies f ∧ safe B r = true := by
  have free : Consistent (r :: B) ↔ ∀ c ∈ B, ¬ PairwiseConflict r c :=
    WidthOne.cons_iff hc _
  simp only [LegalReplyBounded,LegalReply,Permissible,free,member]
  simp [safe,and_assoc,and_comm]

private def twoSided (f : Filing α) :=
  !(f.scenario.forSide .plaintiff).isEmpty && !(f.scenario.forSide .defendant).isEmpty

omit [DecidableEq α] in
private theorem admissible {f : Filing α} : twoSided f = true ↔ AdmissibleFiling f := by
  simp only [twoSided,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,AdmissibleFiling]
  exact ⟨fun ⟨p,d⟩ s => by cases s <;> assumption,fun h => ⟨h _,h _⟩⟩

/-- Depth-first minimax, generating singleton rulings from actual filing factors.
    The terminal test precedes the consistency test on an initial inconsistent docket. -/
def search (pool : List (Filing α)) (q : Scenario α) (s : Side) (n : Nat) (B : CaseBase α) : Bool :=
  decide (ParaForced B q s) || match n with
    | 0 => false
    | h+1 => clean B && pool.any (fun f => twoSided f &&
      let rs := (replies f).filter (safe B)
      !rs.isEmpty && rs.all (fun r => search pool q s h (r :: B)))

theorem search_correct (pool : List (Filing α)) (q : Scenario α) (s : Side) (n : Nat)
    (B : CaseBase α) : search pool q s n B = true ↔ Win 1 n pool B q s := by
  induction n generalizing B with
  | zero => simp [search,Win]
  | succ n ih =>
    simp only [search,Win,Bool.or_eq_true,decide_eq_true_eq]
    apply or_congr_right
    simp only [Bool.and_eq_true,clean_iff,List.any_eq_true,admissible,Bool.not_eq_true',
      List.isEmpty_eq_false_iff,List.all_eq_true,List.mem_filter,ih]
    constructor
    · rintro ⟨hc,f,hf,adm,nonempty,all⟩
      obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ nonempty
      exact ⟨f,hf,adm,⟨r,(legal_iff hc).mpr (List.mem_filter.mp hr)⟩,
        fun r h => all r ((legal_iff hc).mp h)⟩
    · rintro ⟨f,hf,adm,⟨r,hr⟩,all⟩
      have hc : Consistent B := by
        intro bad
        obtain ⟨c,cm,d,dm,conf⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
        exact hr.1.2 ((inconsistent_iff_pairwise_conflict _).mpr
          ⟨_,List.mem_cons_of_mem _ cm,_,List.mem_cons_of_mem _ dm,conf⟩)
      refine ⟨hc,f,hf,adm,?_,fun t ht => all t ((legal_iff hc).mpr ht)⟩
      intro e
      have h := List.mem_filter.mpr ((legal_iff hc).mp hr)
      rw [e] at h; contradiction

theorem decide_capture (P : List (Filing α)) (q : Scenario α) (s : Side) (B : CaseBase α) :
    search P q s P.eraseDups.length B = true ↔ ∃ n, Win 1 n P B q s := by
  rw [search_correct]
  exact ⟨fun h => ⟨_,h⟩,fun ⟨_,h⟩ => pool_horizon_bound h⟩
end PrecedentLean.WidthOneSearch
