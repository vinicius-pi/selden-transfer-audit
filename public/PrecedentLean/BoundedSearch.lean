import PrecedentLean.FiniteCapacity
import PrecedentLean.BoundedWidthGames

namespace PrecedentLean.BoundedSearch
open PrecedentGames BoundedWidthGames FiniteCapacity

variable {α : Type} [DecidableEq α]

private def readRatio (f : Filing α) : Reason α → Option (Case α)
  | [] => none
  | x :: xs =>
    if h : SubFactors (x :: xs) f.scenario ∧ (∀ y ∈ x :: xs, y.side = x.side) then
      some ⟨f.id,f.scenario,x :: xs,x.side,by simp,h.1,h.2⟩
    else none

private theorem read_iff {f : Filing α} {l r} :
    readRatio f l = some r ↔ MatchesFiling f r ∧ r.ratio = l := by
  cases l with
  | nil => simp [readRatio,r.ratio_nonempty]
  | cons x xs =>
    constructor
    · rw [readRatio]; split
      · rintro eq; cases eq; exact ⟨⟨rfl,rfl⟩,rfl⟩
      · simp
    · obtain ⟨id,F,R,s,ne,sub,pol⟩ := r
      rintro ⟨⟨rfl,rfl⟩,rfl⟩
      cases pol _ List.mem_cons_self
      rw [readRatio,dite_eq_left ⟨sub,pol⟩]

def replies (k : Nat) (G : CaseBase α) (f : Filing α) :=
  ((words f.scenario k).filterMap (readRatio f)).filter (fun r => isConsistent (r :: G))

theorem replies_exact {k G f} {r : Case α} :
    r ∈ replies k G f ↔ LegalReplyBounded k G f r := by
  have checked (B : CaseBase α) : isConsistent B = true ↔ Consistent B := by
    simp [isConsistent,Consistent,inconsistent_iff_pairwise_conflict]
  simp only [replies,List.mem_filter,List.mem_filterMap,word_mem,read_iff,checked]
  constructor
  · rintro ⟨⟨l,⟨cap,_⟩,hm,rfl⟩,safe⟩
    exact ⟨⟨hm,safe⟩,cap⟩
  · rintro ⟨⟨hm,safe⟩,cap⟩
    exact ⟨⟨r.ratio,⟨cap,hm.2 ▸ r.ratio_in_facts⟩,hm,rfl⟩,safe⟩

/-- For fixed k each filing contributes at most the words through length k on its
    explicitly listed factors. Depth-first evaluation retains one path of dockets. -/
def search (k : Nat) (P : List (Filing α)) (q : Scenario α) (s : Side)
    (depth : Nat) (G : CaseBase α) : Bool :=
  decide (ParaForced G q s) || match depth with
  | 0 => false
  | n+1 => P.any fun f =>
      let rs := replies k G f
      !((f.scenario.forSide .plaintiff).isEmpty || (f.scenario.forSide .defendant).isEmpty) &&
        !rs.isEmpty && rs.all (fun r => search k P q s n (r :: G))

theorem search_correct (k : Nat) (P : List (Filing α)) (q : Scenario α) (s : Side)
    (n : Nat) (G : CaseBase α) : search k P q s n G = true ↔ Win k n P G q s := by
  induction n generalizing G with
  | zero => simp [search,Win]
  | succ n ih =>
    simp only [search,Win,Bool.or_eq_true,decide_eq_true_eq]
    apply or_congr_right
    simp only [List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff,
      List.isEmpty_eq_false_iff,List.all_eq_true,replies_exact,ih]
    constructor
    · rintro ⟨f,hf,⟨⟨p,d⟩,ne⟩,all⟩
      obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ ne
      exact ⟨f,hf,(fun s => by cases s <;> assumption),⟨r,replies_exact.mp hr⟩,all⟩
    · rintro ⟨f,hf,adm,⟨r,legal⟩,all⟩
      refine ⟨f,hf,⟨⟨adm _,adm _⟩,?_⟩,all⟩
      intro eq
      exact List.not_mem_nil (eq ▸ replies_exact.mpr legal)

theorem decide_capture (k : Nat) (P : List (Filing α)) (q : Scenario α) (s : Side) (G : CaseBase α) :
    search k P q s P.eraseDups.length G = true ↔ ∃ n, Win k n P G q s := by
  rw [search_correct]
  exact ⟨fun h => ⟨_,h⟩,fun ⟨_,h⟩ => pool_horizon_bound h⟩

end PrecedentLean.BoundedSearch
