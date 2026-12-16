import PrecedentLean.BoundedWidthGames

namespace PrecedentLean.WidthOne
open PrecedentGames BoundedWidthGames

/-- A menu distinguishes the allowed pivots from the full facts of a filing.
    Incoming pivots in the facts transmit conflicts without becoming replies. -/
structure Menu (α : Type) where
  facts : List (Factor α)
  pivots : List (Factor α)

inductive Label (α ι : Type) where
  | plain (value : α)
  | guard (owner : ι) (bit : Bool)
  deriving DecidableEq

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
private def liftF (x : Factor α) : Factor (Label α ι) := ⟨.plain x.id,x.side⟩
def pin (i : ι) (b : Bool) (s : Side) : Factor (Label α ι) := ⟨.guard i b,s⟩
omit [DecidableEq α] [DecidableEq ι] in
private theorem lift_eq {x y : Factor α} :
    liftF (ι := ι) x = liftF y ↔ x = y := by cases x; cases y; simp [liftF]
omit [DecidableEq α] [DecidableEq ι] in
private theorem lift_mem {x : Factor α} {L : List (Factor α)} :
    liftF (ι := ι) x ∈ L.map liftF ↔ x ∈ L := by simp [List.mem_map,lift_eq]

def filing (M : ι → Menu α) (i : ι) : Filing (Label α ι) :=
  ⟨String.ofList [],(M i).facts.map liftF ++
    [pin i false .plaintiff,pin i true .plaintiff,pin i false .defendant,pin i true .defendant]⟩

private def unitCase (f : Filing (Label α ι)) (x : Factor (Label α ι)) (h : x ∈ f.scenario) :
    Case (Label α ι) where
  name := f.id
  facts := f.scenario
  ratio := [x]
  outcome := x.side
  ratio_nonempty := by simp
  ratio_in_facts := by simpa [SubFactors] using h
  ratio_polarity := by simp

omit [DecidableEq α] [DecidableEq ι] in
private theorem lift_in_file {M : ι → Menu α} {i x} :
    liftF x ∈ (filing M i).scenario ↔ x ∈ (M i).facts := by
  simp only [filing,List.mem_append,lift_mem]; simp [pin,liftF]

def reply (M : ι → Menu α) (i : ι) (x : Factor α) (h : x ∈ (M i).facts) :=
  unitCase (filing M i) (liftF x) (lift_in_file.mpr h)

private def badPivots (m : Menu α) (s : Side) :=
  (m.facts.filter (fun x => x.side == s && !m.pivots.contains x)).map (liftF (ι := ι))

private def guardCase (M : ι → Menu α) (i : ι) (b : Bool) (s : Side) :
    Case (Label α ι) :=
  let other := if s = .plaintiff then b else !b
  let f := Filing.mk (String.ofList []) ([pin i b s, pin i other s.flip] ++ badPivots (M i) s.flip)
  unitCase f (pin i b s) (by simp [f])

def guards (M : ι → Menu α) (I : List ι) := I.flatMap (fun i =>
  [guardCase M i false .plaintiff,guardCase M i true .plaintiff,
   guardCase M i false .defendant,guardCase M i true .defendant])

omit [DecidableEq ι] in
private theorem member {M : ι → Menu α} {I c} : c ∈ guards M I ↔
    ∃ i ∈ I, ∃ b s, c = guardCase M i b s := by
  constructor
  · intro h
    obtain ⟨i,hi,hc⟩ := List.mem_flatMap.mp h
    refine ⟨i,hi,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with e|e|e|e
    · exact ⟨false,.plaintiff,e⟩
    · exact ⟨true,.plaintiff,e⟩
    · exact ⟨false,.defendant,e⟩
    · exact ⟨true,.defendant,e⟩
  · rintro ⟨i,hi,b,s,rfl⟩
    apply List.mem_flatMap.mpr; refine ⟨i,hi,?_⟩
    cases b <;> cases s <;> simp

omit [DecidableEq α] [DecidableEq ι] in
private theorem unit_conf {f g : Filing (Label α ι)} {x y hx hy} :
    PairwiseConflict (unitCase f x hx) (unitCase g y hy) ↔
      x.side = y.side.flip ∧ x ∈ g.scenario ∧ y ∈ f.scenario := by
  simp [PairwiseConflict,unitCase,SubFactors]

omit [DecidableEq ι] in
private theorem pin_bad {i b s t} {m : Menu α} : pin (α := α) (i : ι) b s ∉ badPivots m t := by
  simp [pin,badPivots,List.mem_map,liftF]

omit [DecidableEq ι] in
private theorem guards_safe (M : ι → Menu α) (i j : ι) (a b : Bool) (s t : Side) :
    ¬ PairwiseConflict (guardCase M i a s) (guardCase M j b t) := by
  cases s <;> cases t <;> cases a <;> cases b <;>
    simp [guardCase,unit_conf,Side.flip,pin,badPivots,liftF,List.mem_map]

theorem guards_consistent (M : ι → Menu α) (I : List ι) : Consistent (guards M I) := by
  intro bad
  obtain ⟨c,hc,d,hd,conf⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
  obtain ⟨i,_,a,s,rfl⟩ := member.mp hc
  obtain ⟨j,_,b,t,rfl⟩ := member.mp hd
  exact guards_safe M i j a b s t conf

omit [DecidableEq α] [DecidableEq ι] in
/-- The conflict rectangle for two concrete singleton options. -/
theorem reply_conflict {M : ι → Menu α} {i j x y hx hy} :
    PairwiseConflict (reply M i x hx) (reply M j y hy) ↔
      x.side = y.side.flip ∧ x ∈ (M j).facts ∧ y ∈ (M i).facts := by
  simp only [reply,unit_conf,lift_in_file]; rfl

/-- A consistent docket remains consistent precisely when the new ruling has no blocker. -/
theorem cons_iff {β : Type} [DecidableEq β] {B : CaseBase β} (hc : Consistent B) (r : Case β) :
    Consistent (r :: B) ↔ ∀ c ∈ B, ¬ PairwiseConflict r c := by
  constructor
  · intro ok c cm h
    exact ok ((inconsistent_iff_pairwise_conflict _).mpr ⟨_,List.mem_cons_self,_,List.mem_cons_of_mem _ cm,h⟩)
  · intro safe bad
    obtain ⟨a,ha,b,hb,h⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
    rcases List.mem_cons.mp ha with e|oa <;> rcases List.mem_cons.mp hb with e'|ob
    · subst a; subst b
      have ne := h.1; cases hs : r.outcome <;> rw [hs] at ne <;> contradiction
    · subst a; exact safe b ob h
    · subst b; exact safe a oa ⟨by rw [h.1,Side.flip_flip],h.2.2,h.2.1⟩
    · exact hc ((inconsistent_iff_pairwise_conflict _).mpr ⟨_,oa,_,ob,h⟩)

omit [DecidableEq α] [DecidableEq ι] in
private theorem pin_file {M : ι → Menu α} {i j b s} :
    pin j b s ∈ (filing M i).scenario ↔ j = i := by
  cases b <;> cases s <;> simp [filing,pin,List.mem_map,liftF]

omit [DecidableEq ι] in
private theorem ordinary_guard {M : ι → Menu α} {i j x hx b s} :
    PairwiseConflict (reply M i x hx) (guardCase M j b s) ↔
      j = i ∧ x.side = s.flip ∧ x ∉ (M j).pivots := by
  simp only [reply,guardCase,unit_conf,pin_file,List.mem_append,badPivots,lift_mem,
    List.mem_filter,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true']
  simp [liftF,pin]
  constructor
  · rintro ⟨_,⟨_,_,hm⟩,rfl⟩; exact ⟨rfl,by assumption,hm⟩
  · rintro ⟨rfl,hs,hm⟩; exact ⟨hs,⟨hx,hs,hm⟩,rfl⟩

private theorem singleton {β : Type} {r : Case β} {f : Filing β}
    (matchF : MatchesFiling f r) (width : r.ratio.length ≤ 1) :
    ∃ x ∈ f.scenario, r.ratio = [x] := by
  cases h : r.ratio with
  | nil => exact False.elim (r.ratio_nonempty h)
  | cons x xs =>
    cases xs with
    | nil => exact ⟨_,matchF.2 ▸ r.ratio_in_facts x (by simp [h]),rfl⟩
    | cons y ys => simp [h] at width

omit [DecidableEq α] [DecidableEq ι] in
private theorem as_unit {f : Filing (Label α ι)} {r x} (matchF : MatchesFiling f r)
    (hx : x ∈ f.scenario) (ratio : r.ratio = [x]) : r = unitCase f x hx := by
  obtain ⟨name,facts,ratio',outcome,ne,sub,pol⟩ := r
  obtain ⟨rfl,rfl⟩ := matchF
  cases ratio
  cases pol x (List.mem_cons_self ..)
  rfl

omit [DecidableEq ι] in
private theorem marker_blocked {M : ι → Menu α} {i b s h} :
    ∃ a t, PairwiseConflict (unitCase (filing M i) (pin i b s) h) (guardCase M i a t) := by
  cases s with
  | plaintiff => exact ⟨!b,.defendant,by cases b <;> simp [guardCase,unit_conf,Side.flip,pin,filing]⟩
  | defendant => exact ⟨b,.plaintiff,by cases b <;> simp [guardCase,unit_conf,Side.flip,pin,filing]⟩

/-- Characterize every bounded reply on an arbitrary consistent history extending the guards. -/
theorem legal_iff {M : ι → Menu α} {I : List ι} {i H r} (hi : i ∈ I)
    (hc : Consistent (H ++ guards M I)) :
    LegalReplyBounded 1 (H ++ guards M I) (filing M i) r ↔
      ∃ x, ∃ hx : x ∈ (M i).facts, x ∈ (M i).pivots ∧ r = reply M i x hx ∧
        ∀ c ∈ H, ¬ PairwiseConflict r c := by
  constructor
  · intro hr
    obtain ⟨y,hy,eq⟩ := singleton hr.1.1 hr.2
    obtain rfl := as_unit hr.1.1 hy eq
    have ok := (cons_iff hc _).mp hr.1.2
    have guardOK (b s) := ok _ (List.mem_append_right H (member.mpr ⟨i,hi,b,s,rfl⟩))
    cases y with
    | mk id side =>
      cases id with
      | plain a =>
        let x : Factor α := ⟨a,side⟩
        have hx : x ∈ (M i).facts := lift_in_file.mp hy
        refine ⟨x,hx,?_,rfl,fun c cm => ok c (List.mem_append_left _ cm)⟩
        by_cases p : x ∈ (M i).pivots
        · exact p
        · exact False.elim (guardOK false side.flip ((ordinary_guard (hx := hx)).mpr
            ⟨rfl,(Side.flip_flip side).symm,p⟩))
      | guard j b =>
        have e : j = i := pin_file.mp hy
        subst j
        obtain ⟨a,t,conf⟩ := marker_blocked (h := hy)
        exact False.elim (guardOK a t conf)
  · rintro ⟨x,hx,p,rfl,safe⟩
    refine ⟨⟨⟨rfl,rfl⟩,(cons_iff hc _).mpr ?_⟩,Nat.le_refl 1⟩
    intro c cm conf
    rcases List.mem_append.mp cm with old | g
    · exact safe c old conf
    · obtain ⟨j,_,b,s,rfl⟩ := member.mp g
      obtain ⟨rfl,_,abs⟩ := ordinary_guard.mp conf
      exact abs p


omit [DecidableEq ι] in
theorem guards_inventory (M : ι → Menu α) (I : List ι) :
    (guards M I).length = 4 * I.length ∧ ∀ c ∈ guards M I,
      c.ratio.length = 1 ∧ ∃ i b, c.ratio = [pin i b c.outcome] := by
  constructor
  · induction I with
    | nil => rfl
    | cons i tail ih => simp [guards,List.flatMap_cons] at ih ⊢; omega
  · intro c hc
    obtain ⟨i,_,b,s,rfl⟩ := member.mp hc
    exact ⟨rfl,i,b,rfl⟩

omit [DecidableEq α] [DecidableEq ι] in
/-- The fresh guard pins also make different filings distinguishable by their facts. -/
theorem filing_injective (M : ι → Menu α) {i j} (e : filing M i = filing M j) : i = j := by
  apply (pin_file (M := M) (b := false) (s := .plaintiff)).mp
  rw [←e]; exact pin_file.mpr rfl

omit [DecidableEq α] [DecidableEq ι] in
theorem filing_admissible (M : ι → Menu α) (i : ι) : AdmissibleFiling (filing M i) := by
  intro s e
  have member' : pin i false s ∈ (filing M i).scenario.forSide s :=
    List.mem_filter.mpr ⟨pin_file.mpr rfl,by simp [pin]⟩
  rw [e] at member'; contradiction


omit [DecidableEq ι] in
theorem guard_fact_bound (M : ι → Menu α) (I : List ι) {c : Case (Label α ι)}
    (hc : c ∈ guards M I) : ∃ i ∈ I, c.facts.length ≤ (M i).facts.length+2 := by
  obtain ⟨i,hi,b,s,rfl⟩ := member.mp hc
  refine ⟨i,hi,?_⟩
  simp only [guardCase,unitCase,List.length_append,List.length_cons,List.length_nil,
    badPivots,List.length_map]
  have h := List.length_filter_le (fun x => x.side == s.flip && !(M i).pivots.contains x) (M i).facts
  omega

end PrecedentLean.WidthOne
