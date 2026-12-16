import PrecedentLean.QuantifiedCNF
import PrecedentLean.WidthOneSearch

namespace PrecedentLean.QuantifiedCapture
open QuantifiedCNF WidthOne PrecedentGames BoundedWidthGames

inductive File where
  | variableAt (i : Nat) (choice : Option Bool)
  | bridge
  | clauseAt (j : Nat)
  | goal
  deriving DecidableEq, Repr

inductive Pivot where
  | value (i : Nat) (b : Bool)
  | variableEscape (i : Nat) (choice : Option Bool)
  | bridgeEscape | bridgeProgress
  | literal (j : Nat) (l : Lit)
  | clauseEscape (j : Nat)
  | goalEscape | goalProgress | opponent
  deriving DecidableEq, Repr

def side : Pivot → Side
  | .value .. | .clauseEscape .. | .goalEscape | .opponent => .defendant
  | _ => .plaintiff

def atom (p : Pivot) : Factor Pivot := ⟨p,side p⟩

def variableFiles (i : Nat) : Quant → List File
  | .someValue => [.variableAt i (some false),.variableAt i (some true)]
  | .everyValue => [.variableAt i none]

/-- A dummy final quantifier handles the empty prefix. Scope ensures that it cannot affect the matrix. -/
def paddedPrefix (Q : Formula) : List Quant := if Q.quantifiers.isEmpty then [.everyValue] else Q.quantifiers

def matrix (Q : Formula) := normalize Q.matrix

def files (Q : Formula) : List File :=
  (paddedPrefix Q).zipIdx.flatMap (fun (q,i) => variableFiles i q) ++
  [.bridge] ++ (List.range (matrix Q).length).map File.clauseAt ++ [.goal]

def options (Q : Formula) : File → List Pivot
  | .variableAt i b =>
      (if i = 0 then [] else [.variableEscape i b]) ++
      (match b with | none => [Pivot.value i false,.value i true] | some v => [.value i v])
  | .bridge => [.bridgeEscape,.bridgeProgress]
  | .clauseAt j => .clauseEscape j :: ((matrix Q)[j]?.getD []).map (.literal j)
  | .goal => [.goalEscape,.goalProgress]

/-- Cross-filing conflicts, written with the plaintiff pivot first. -/
def crosses (n c : Nat) : Pivot → Pivot → Bool
  | .variableEscape i _, .value t _ => i == t+1
  | .bridgeEscape, .value t _ => t+1 == n
  | .literal _ l, .value t v => t == l.var && v != l.sign
  | .bridgeProgress, .clauseEscape j => j == 0
  | .literal j _, .clauseEscape t => t == j+1
  | .bridgeProgress, .goalEscape => c == 0
  | .literal j _, .goalEscape => j+1 == c
  | _,_ => false

private def mentionsFalse (Q : Formula) (j i : Nat) (v : Bool) : Bool :=
  ((matrix Q)[j]?.getD []).contains ⟨i,!v⟩

/-- One direction of the incidence table. Conflict needs both incidences.
    In particular, a universal filing contains both assignment pivots. -/
def incoming (Q : Formula) : File → Pivot → Bool
  | .variableAt j _, .value i _ => j == i+1
  | .variableAt j _, .variableEscape i _ => i == j+1
  | .variableAt j _, .bridgeEscape => j+1 == (paddedPrefix Q).length
  | .variableAt j choice, .literal _ l =>
      j == l.var && (choice.isNone || choice == some (!l.sign))
  | .bridge, .value i _ => i+1 == (paddedPrefix Q).length
  | .bridge, .clauseEscape j => j == 0
  | .bridge, .goalEscape => (matrix Q).isEmpty
  | .clauseAt j, .value i v => mentionsFalse Q j i v
  | .clauseAt j, .bridgeProgress => j == 0
  | .clauseAt j, .literal t _ => j == t+1
  | .clauseAt j, .clauseEscape t => t == j+1
  | .clauseAt j, .goalEscape => j+1 == (matrix Q).length
  | .goal, .bridgeProgress => (matrix Q).isEmpty
  | .goal, .literal j _ => j+1 == (matrix Q).length
  | _,_ => false

def allPivots (Q : Formula) := (files Q).flatMap (options Q)

def menu (Q : Formula) (f : File) : Menu Pivot :=
  let pivots := options Q f
  let extra := (allPivots Q).filter (incoming Q f)
  ⟨(pivots ++ extra ++ (if f = File.goal then [Pivot.opponent] else [])).map atom,pivots.map atom⟩

def pool (Q : Formula) := (files Q).map (filing (menu Q))
def initial (Q : Formula) := guards (menu Q) (files Q)
abbrev Id := Label Pivot File
def target : Scenario Id := [⟨.plain .goalProgress,.plaintiff⟩,⟨.plain .opponent,.defendant⟩]
def opposing : Case Id where
  name := String.ofList []
  facts := target
  outcome := .defendant
  ratio := [⟨.plain .opponent,.defendant⟩]
  ratio_nonempty := by decide
  ratio_in_facts := by decide
  ratio_polarity := by decide

def captures (Q : Formula) := ∃ n, Win 1 n (pool Q) (initial Q) target .plaintiff

theorem finite_capture_iff (Q : Formula) :
    captures Q ↔ WidthOneSearch.search (pool Q) target .plaintiff (pool Q).eraseDups.length (initial Q) = true :=
  (WidthOneSearch.decide_capture ..).symm

theorem base_consistent (Q : Formula) : Consistent (initial Q) := guards_consistent (menu Q) (files Q)

private theorem empty_matrix_scoped (Q : Formula) (h : Q.quantifiers = []) (c : Clause)
    (hc : c ∈ Q.matrix) : c = [] := by
  cases e : c with
  | nil => rfl
  | cons l ls =>
    have bound := Q.wellScoped c hc l (by simp [e])
    simp [h] at bound

theorem source_correct (Q : Formula) :
    eval (matrix Q) (paddedPrefix Q) 0 (fun _ => false) = truth Q := by
  rw [matrix,eval_normalize]
  unfold paddedPrefix truth
  split
  · rename_i emp
    have e := List.isEmpty_iff.mp emp
    have no (v w : Nat → Bool) : satisfies Q.matrix v = satisfies Q.matrix w := by
      apply Bool.eq_iff_iff.mpr
      simp only [satisfies,List.all_eq_true]
      constructor <;> intro h c hc <;> have nil := empty_matrix_scoped Q e c hc <;>
        have yes := h c hc <;> simp [nil] at yes
    rw [e]
    simp only [eval,no _ (fun _ => false),Bool.and_self]
  · rfl


theorem boundary (Q : Formula) :
    opposing.facts = target ∧ opposing.outcome = .defendant ∧ opposing.ratio.length = 1 ∧
    Consistent (opposing :: initial Q) ∧
    (∀ c ∈ initial Q, c.ratio.length = 1) ∧
    (∀ f ∈ pool Q, AdmissibleFiling f ∧ f.scenario ≠ target) ∧
    (initial Q).length = 4 * (pool Q).length := by
  have inv := guards_inventory (menu Q) (files Q)
  refine ⟨rfl,rfl,rfl,(cons_iff (base_consistent Q) _).mpr ?_,fun c hc => (inv.2 c hc).1,?_,?_⟩
  · intro c hc conf
    obtain ⟨i,b,e⟩ := (inv.2 c hc).2
    have hm := conf.2.2 (pin i b c.outcome) (by rw [e]; exact List.mem_cons_self)
    simp [opposing,target,pin] at hm
  · intro f hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    refine ⟨filing_admissible _ _,fun e => ?_⟩
    have lens := congrArg List.length e
    simp [filing,target] at lens
  · simpa only [pool,initial,List.length_map] using inv.1

private theorem variable_count (l : List (Quant × Nat)) :
    (l.flatMap (fun (q,i) => variableFiles i q)).length ≤ 2*l.length := by
  induction l with
  | nil => decide
  | cons a as ih =>
    obtain ⟨q,i⟩ := a
    cases q <;> simp [List.flatMap_cons,variableFiles] at * <;> omega

theorem file_bound (Q : Formula) : (pool Q).length ≤
    2*(paddedPrefix Q).length + (matrix Q).length + 2 := by
  have h := variable_count (paddedPrefix Q).zipIdx
  simp only [List.length_zipIdx] at h
  simp only [pool,files,List.length_map,List.length_append,List.length_cons,List.length_nil,List.length_range]
  omega


/-- Only a pivot offered by the selected filing can occur as a game event. -/
structure Event (Q : Formula) where
  file : File
  pivot : Pivot
  offered : pivot ∈ options Q file

private theorem ordinary_in {Q f p} (hp : p ∈ options Q f) :
    atom p ∈ (menu Q f).facts := List.mem_map.mpr
      ⟨_,List.mem_append_left _ (List.mem_append_left _ hp),rfl⟩

def Event.ruling {Q} (e : Event Q) := reply (menu Q) e.file (atom e.pivot) (ordinary_in e.offered)

def historyBase {Q} (h : List (Event Q)) := h.map Event.ruling ++ initial Q

def Available {Q} (h : List (Event Q)) (e : Event Q) :=
  ∀ d ∈ h, ¬ (side e.pivot = (side d.pivot).flip ∧ atom e.pivot ∈ (menu Q d.file).facts ∧
    atom d.pivot ∈ (menu Q e.file).facts)

private theorem event_safe {Q h} {e : Event Q} : Available h e ↔
    ∀ c ∈ h.map Event.ruling, ¬ PairwiseConflict e.ruling c := by
  simp only [Available,List.forall_mem_map,Event.ruling,reply_conflict,atom]

theorem event_reply_iff {Q h i r} (hi : i ∈ files Q) (hc : Consistent (historyBase h)) :
    LegalReplyBounded 1 (historyBase h) (filing (menu Q) i) r ↔
      ∃ e : Event Q, e.file = i ∧ e.ruling = r ∧ Available h e := by
  rw [historyBase,initial,legal_iff hi hc]
  constructor
  · rintro ⟨x,hx,allowed,rfl,safe⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp allowed
    exact ⟨⟨i,p,hp⟩,rfl,rfl,event_safe.mpr safe⟩
  · rintro ⟨e,rfl,rfl,avail⟩
    exact ⟨_,ordinary_in e.offered,List.mem_map.mpr ⟨_,e.offered,rfl⟩,rfl,event_safe.mp avail⟩

private theorem goal_owner {Q : Formula} {f : File} (h : Pivot.goalProgress ∈ options Q f) :
    f = .goal := by
  cases f with
  | variableAt i choice =>
    cases choice <;> simp [options] at h <;> split at h <;> simp at h
  | bridge => simp [options] at h
  | clauseAt j => simp [options,List.mem_map] at h
  | goal => rfl

private theorem event_support {Q : Formula} (e : Event Q) :
    Supports e.ruling target .plaintiff ↔ e.pivot = .goalProgress := by
  constructor
  · intro h
    have incl := h.2.1 _ List.mem_cons_self
    change (⟨.plain e.pivot,side e.pivot⟩ : Factor Id) ∈ target at incl
    have pol : side e.pivot = .plaintiff := h.1
    simp [target,pol] at incl
    exact incl
  · intro eq
    have file := goal_owner (eq ▸ e.offered)
    refine ⟨by change side e.pivot = _; rw [eq]; rfl,?_,?_⟩
    · change SubFactors [⟨Label.plain e.pivot,side e.pivot⟩] target
      rw [eq]; simp [SubFactors,target,side]
    · change SubFactors (target.forSide Side.plaintiff.flip) (filing (menu Q) e.file).scenario
      rw [file]
      simp [SubFactors,target,Scenario.forSide,Side.flip,filing,menu,List.mem_map,
        atom,side]
      exact .inr (.inr (.inl rfl))

theorem event_terminal {Q : Formula} (h : List (Event Q)) (hc : Consistent (historyBase h)) :
    ParaForced (historyBase h) target .plaintiff ↔ ∃ e ∈ h, e.pivot = .goalProgress := by
  rw [paraForced_conservative_extension _ hc]
  constructor
  · rintro ⟨c,mem,sup⟩
    rcases List.mem_append.mp mem with old | guard
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp old
      exact ⟨_,he,(event_support e).mp sup⟩
    · obtain ⟨i,b,ratio⟩ := ((guards_inventory _ _).2 c guard).2
      have impossible := sup.2.1 _ (by rw [ratio]; exact List.mem_cons_self)
      simp [pin,target] at impossible
  · rintro ⟨e,he,eq⟩
    exact ⟨e.ruling,List.mem_append_left _ (List.mem_map.mpr ⟨e,he,rfl⟩),(event_support e).mpr eq⟩

def eventWin (Q : Formula) : Nat → List (Event Q) → Prop
  | 0,h => ∃ e ∈ h, e.pivot = .goalProgress
  | n+1,h => (∃ e ∈ h, e.pivot = .goalProgress) ∨ ∃ i ∈ files Q,
      (∃ e, e.file = i ∧ Available h e) ∧
      ∀ e, e.file = i → Available h e → eventWin Q n (e :: h)

theorem event_simulation {Q : Formula} (n : Nat) (h : List (Event Q)) (hc : Consistent (historyBase h)) :
    Win 1 n (pool Q) (historyBase h) target .plaintiff ↔ eventWin Q n h := by
  induction n generalizing h with
  | zero => exact event_terminal h hc
  | succ n ih =>
    simp only [Win,eventWin,event_terminal h hc]
    apply or_congr_right
    constructor
    · rintro ⟨f,hf,_,⟨r,hr⟩,all⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
      obtain ⟨e,file,_,avail⟩ := (event_reply_iff hi hc).mp hr
      refine ⟨i,hi,⟨e,file,avail⟩,?_⟩
      intro t ht ok
      have legal := (event_reply_iff hi hc).mpr ⟨t,ht,rfl,ok⟩
      exact (ih (t :: h) legal.1.2).mp (all _ legal)
    · rintro ⟨i,hi,⟨e,ef,ok⟩,all⟩
      refine ⟨_,List.mem_map.mpr ⟨i,hi,rfl⟩,filing_admissible _ _,⟨_,(event_reply_iff hi hc).mpr
        ⟨e,ef,rfl,ok⟩⟩,?_⟩
      intro r hr
      obtain ⟨t,ht,rfl,avail⟩ := (event_reply_iff hi hc).mp hr
      exact (ih (t :: h) hr.1.2).mpr (all t ht avail)


private instance available_dec {Q} (h : List (Event Q)) (e : Event Q) : Decidable (Available h e) :=
  inferInstanceAs (Decidable (∀ d ∈ h, ¬ (_ ∧ _ ∧ _)))


private def candidates (Q : Formula) (i : File) : List (Event Q) :=
  (options Q i).attach.map (fun x => ⟨i,x.val,x.property⟩)

private theorem candidate_iff {Q i} {e : Event Q} : e ∈ candidates Q i ↔ e.file = i := by
  constructor
  · intro h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; rfl
  · rintro rfl
    exact List.mem_map.mpr ⟨⟨_,e.offered⟩,List.mem_attach ..,rfl⟩

/-- Executable reflection over the actual compiled menus, with no abstract edge oracle. -/
def run (Q : Formula) : Nat → List (Event Q) → Bool
  | 0, h => h.any (fun e => e.pivot == .goalProgress)
  | n+1, h => h.any (fun e => e.pivot == .goalProgress) || (files Q).any (fun i =>
      let replies := (candidates Q i).filter (fun e => decide (Available h e))
      !replies.isEmpty && replies.all (fun e => run Q n (e :: h)))

theorem run_correct {Q : Formula} (n : Nat) (h : List (Event Q)) :
    run Q n h = true ↔ eventWin Q n h := by
  induction n generalizing h with
  | zero => simp [run,eventWin,List.any_eq_true]
  | succ n ih =>
    simp only [run,eventWin,Bool.or_eq_true,List.any_eq_true,beq_iff_eq,Bool.and_eq_true,
      Bool.not_eq_true',List.isEmpty_eq_false_iff,List.all_eq_true,List.mem_filter,
      candidate_iff,decide_eq_true_eq,ih]
    apply or_congr_right
    constructor
    · rintro ⟨i,hi,ne,all⟩
      obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ ne
      obtain ⟨file,ok⟩ := List.mem_filter.mp he
      exact ⟨i,hi,⟨e,candidate_iff.mp file,of_decide_eq_true ok⟩,fun t ht safe => all t ⟨ht,safe⟩⟩
    · rintro ⟨i,hi,⟨e,he,safe⟩,all⟩
      refine ⟨i,hi,?_,fun t ht => all t ht.1 ht.2⟩
      intro no
      have hmem : e ∈ (candidates Q i).filter (fun t => decide (Available h t)) := List.mem_filter.mpr ⟨candidate_iff.mpr he,decide_eq_true safe⟩
      rw [no] at hmem; contradiction

theorem compiled_decision (Q : Formula) :
    run Q (pool Q).eraseDups.length [] = true ↔ captures Q := by
  rw [run_correct,←event_simulation _ [] (base_consistent Q)]
  exact ⟨fun h => ⟨_,h⟩,fun ⟨_,h⟩ => pool_horizon_bound h⟩


theorem atom_in_menu {Q f p} (inUniverse : p ∈ allPivots Q) (ordinary : p ≠ .opponent) :
    atom p ∈ (menu Q f).facts ↔ p ∈ options Q f ∨ incoming Q f p = true := by
  have inject (a b : Pivot) : atom a = atom b ↔ a = b :=
    ⟨fun eq => congrArg Factor.id eq,fun eq => eq ▸ rfl⟩
  simp only [menu,List.mem_map,inject,exists_eq_right,List.mem_append,List.mem_filter]
  split <;> simp [inUniverse,ordinary]

private theorem member_clause {Q : Formula} {j : Nat} {l : Lit} (h : l ∈ (matrix Q)[j]?.getD []) :
    (matrix Q)[j]?.getD [] ∈ matrix Q := by
  cases e : (matrix Q)[j]? with
  | none => simp [e] at h
  | some a => simpa [e] using List.mem_of_getElem? e

/-- Sharing a universal filing cannot create a second falsifying literal pivot:
    a clause containing both signs was removed by normalization. -/
theorem literal_gate {Q : Formula} {j i : Nat} {b : Bool} {l : Lit}
    (occurs : l ∈ (matrix Q)[j]?.getD []) (varEq : i = l.var) :
    incoming Q (.clauseAt j) (.value i b) = true ↔ b ≠ l.sign := by
  subst i
  change ((matrix Q)[j]?.getD []).contains ⟨l.var,!b⟩ = true ↔ _
  rw [List.contains_iff_mem]
  constructor
  · intro other eq
    subst b
    exact no_complements (member_clause occurs) occurs other
  · intro diff
    have eq : (!b) = l.sign := by cases b <;> cases v : l.sign <;> simp_all
    rw [eq]; exact occurs


/-- Inhabitants classify every designated reply by its actual owner and payload. -/
inductive Kind (Q : Formula) : File → Pivot → Prop where
  | value (i b) (c : Option Bool) : (c = none ∨ c = some b) →
      Kind Q (.variableAt i c) (.value i b)
  | skip (i c) : i ≠ 0 → Kind Q (.variableAt i c) (.variableEscape i c)
  | bridgeE : Kind Q .bridge .bridgeEscape
  | bridgeP : Kind Q .bridge .bridgeProgress
  | witness (j l) : l ∈ (matrix Q)[j]?.getD [] → Kind Q (.clauseAt j) (.literal j l)
  | clauseD (j) : Kind Q (.clauseAt j) (.clauseEscape j)
  | goalE : Kind Q .goal .goalEscape
  | goalP : Kind Q .goal .goalProgress

theorem kind_iff {Q f p} : Kind Q f p ↔ p ∈ options Q f := by
  constructor
  · intro h
    cases h with
    | value i b c h => rcases h with rfl | rfl <;> cases b <;> simp [options]
    | skip i c h => simp [options,h]
    | witness j l h => simp [options,List.mem_map,h]
    | _ => simp [options]
  · intro h
    cases f with
    | variableAt i c =>
      rcases List.mem_append.mp h with skip | val
      · by_cases z : i = 0
        · simp [z] at skip
        · simp [z] at skip; subst p; exact .skip i c z
      · cases c with
        | none =>
          simp at val
          rcases val with rfl | rfl <;> exact .value _ _ _ (.inl rfl)
        | some v => simp at val; subst p; exact .value _ _ _ (.inr rfl)
    | bridge =>
      simp [options] at h
      rcases h with rfl | rfl
      · exact .bridgeE
      · exact .bridgeP
    | clauseAt j =>
      rcases List.mem_cons.mp h with rfl | h
      · exact .clauseD _
      · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h; exact .witness _ _ hl
    | goal =>
      simp [options] at h
      rcases h with rfl | rfl
      · exact .goalE
      · exact .goalP

private theorem offered_somewhere {Q f p} (hi : f ∈ files Q) (hp : Kind Q f p) : p ∈ allPivots Q :=
  List.mem_flatMap.mpr ⟨f,hi,kind_iff.mp hp⟩

private theorem ordinary_option {Q f p} (hp : Kind Q f p) : p ≠ .opponent := by
  cases hp <;> intro e <;> contradiction

private theorem owned {Q f p} (h : Kind Q f p) : atom p ∈ (menu Q f).facts := ordinary_in (kind_iff.mp h)


private theorem var_options {Q i c p} : p ∈ options Q (.variableAt i c) ↔
    (i ≠ 0 ∧ p = .variableEscape i c) ∨
      ∃ b, p = .value i b ∧ (c = none ∨ c = some b) := by
  constructor
  · intro h
    replace h := kind_iff.mpr h
    cases h with
    | skip _ _ h => exact .inl ⟨h,rfl⟩
    | value _ b _ h => exact .inr ⟨b,rfl,h⟩
  · rintro (⟨h,rfl⟩ | ⟨b,rfl,h⟩)
    · exact kind_iff.mp (.skip _ _ h)
    · exact kind_iff.mp (.value _ _ _ h)

private theorem clause_options {Q j p} : p ∈ options Q (.clauseAt j) ↔
    p = .clauseEscape j ∨ ∃ l ∈ (matrix Q)[j]?.getD [], .literal j l = p := by
  simp [options,List.mem_map]

attribute [-simp] Nat.right_eq_add Nat.add_eq_right Nat.add_eq_left Nat.left_eq_add in
/-- With the plaintiff pivot first, the entire realized conflict table consists
    of same-file conflicts and the explicit cross-file edges. -/
theorem signed_rectangle {Q f g p d} (hf : f ∈ files Q) (hg : g ∈ files Q)
    (hp : Kind Q f p) (hd : Kind Q g d) (sp : side p = .plaintiff) (sd : side d = .defendant) :
    (atom p ∈ (menu Q g).facts ∧ atom d ∈ (menu Q f).facts) ↔
      f = g ∨ crosses (paddedPrefix Q).length (matrix Q).length p d = true := by
  rw [atom_in_menu (offered_somewhere hf hp) (ordinary_option hp),
      atom_in_menu (offered_somewhere hg hd) (ordinary_option hd)]
  cases hp <;> cases hd <;> try contradiction
  all_goals try simp only [var_options,clause_options]
  all_goals simp_all [options,incoming,crosses,side]
  case skip.value i c pos j b d allowed =>
    constructor
    · rintro ⟨(⟨_,eq,eq'⟩ | edge),_⟩
      · exact .inl ⟨eq,eq'⟩
      · exact .inr edge
    · rintro (⟨rfl,rfl⟩ | edge)
      · cases j <;> simp_all
      · exact ⟨.inr edge,.inr edge⟩
  case witness.value j l mem i b c allowed =>
    constructor
    · rintro ⟨⟨rfl,_⟩,lit⟩
      exact ⟨rfl,(literal_gate mem rfl).mp lit⟩
    · rintro ⟨rfl,diff⟩
      have eq : b = (!l.sign) := by cases b <;> cases v : l.sign <;> simp_all
      exact ⟨⟨rfl,eq ▸ allowed⟩,(literal_gate mem rfl).mpr diff⟩
  case witness.clauseD j l mem t =>
    constructor
    · rintro ⟨_,eq|edge⟩
      · exact .inl eq.symm
      · exact .inr edge
    · rintro (rfl|edge)
      · exact ⟨.inl ⟨mem,rfl⟩,.inl rfl⟩
      · exact ⟨.inr edge,.inr edge⟩


/-- A reachable event's owner belongs to the reusable input pool. -/
def InPool {Q : Formula} (h : List (Event Q)) := ∀ d ∈ h, d.file ∈ files Q

def block (Q : Formula) (f : File) (p : Pivot) (g : File) (q : Pivot) : Bool :=
  side p != side q && (f == g || crosses (paddedPrefix Q).length (matrix Q).length p q ||
    crosses (paddedPrefix Q).length (matrix Q).length q p)

private theorem wrong_order {p q : Pivot} {n c} (d : side p = .defendant) :
    crosses n c p q = false := by cases p <;> cases q <;> simp_all [side,crosses]

theorem block_iff {Q} (e d : Event Q) (he : e.file ∈ files Q) (hd : d.file ∈ files Q) :
    block Q e.file e.pivot d.file d.pivot = true ↔
      side e.pivot = (side d.pivot).flip ∧ atom e.pivot ∈ (menu Q d.file).facts ∧
        atom d.pivot ∈ (menu Q e.file).facts := by
  cases s : side e.pivot <;> cases t : side d.pivot
  · simp [block,s,t,Side.flip]
  · have rect := signed_rectangle he hd (kind_iff.mpr e.offered) (kind_iff.mpr d.offered) s t
    simpa [block,s,t,Side.flip,wrong_order t] using rect.symm
  · have rect := signed_rectangle hd he (kind_iff.mpr d.offered) (kind_iff.mpr e.offered) t s
    simp [block,s,t,Side.flip,wrong_order s]
    constructor
    · intro h
      have pair := rect.mpr (h.imp_left Eq.symm)
      exact ⟨pair.2,pair.1⟩
    · rintro ⟨a,b⟩
      exact (rect.mp ⟨b,a⟩).imp_left Eq.symm
  · simp [block,s,t,Side.flip]

def openReply {Q} (h : List (Event Q)) (e : Event Q) :=
  !(h.any fun d => block Q e.file e.pivot d.file d.pivot)

theorem open_iff {Q h} {e : Event Q} (hist : InPool h) (he : e.file ∈ files Q) :
    openReply h e = true ↔ Available h e := by
  simp only [openReply,Bool.not_eq_true',List.any_eq_false]
  constructor
  · intro all d hd conf
    have yes := (block_iff e d he (hist d hd)).mpr conf
    exact all d hd yes
  · intro all d hd eq
    exact all d hd ((block_iff e d he (hist d hd)).mp eq)

def fastRun (Q : Formula) : Nat → List (Event Q) → Bool
  | 0, h => h.any fun e => e.pivot == .goalProgress
  | n+1,h => h.any (fun e => e.pivot == .goalProgress) || (files Q).any (fun i =>
      let rs := (candidates Q i).filter (openReply h)
      !rs.isEmpty && rs.all (fun e => fastRun Q n (e :: h)))

theorem fast_correct {Q h} (hist : InPool (Q := Q) h) (n : Nat) :
    fastRun Q n h = true ↔ eventWin Q n h := by
  induction n generalizing h with
  | zero => simp [fastRun,eventWin,List.any_eq_true]
  | succ n ih =>
    simp only [fastRun,eventWin,Bool.or_eq_true,List.any_eq_true,beq_iff_eq,Bool.and_eq_true,
      Bool.not_eq_true',List.isEmpty_eq_false_iff,List.all_eq_true,List.mem_filter,candidate_iff]
    apply or_congr_right
    have next (e : Event Q) (mem : e.file ∈ files Q) : InPool (e :: h) :=
      fun d hd => (List.mem_cons.mp hd).elim (fun eq => eq ▸ mem) (hist d)
    constructor
    · rintro ⟨i,hi,ne,all⟩
      obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ ne
      obtain ⟨file,ok⟩ := List.mem_filter.mp he
      have eq := candidate_iff.mp file
      refine ⟨i,hi,⟨e,eq,(open_iff hist (eq ▸ hi)).mp ok⟩,?_⟩
      intro t ht safe
      exact (ih (next t (ht ▸ hi))).mp (all t ⟨ht,(open_iff hist (ht ▸ hi)).mpr safe⟩)
    · rintro ⟨i,hi,⟨e,he,safe⟩,all⟩
      refine ⟨i,hi,?_,?_⟩
      · intro no
        have mem : e ∈ (candidates Q i).filter (openReply h) := List.mem_filter.mpr
          ⟨candidate_iff.mpr he,(open_iff hist (he ▸ hi)).mpr safe⟩
        rw [no] at mem; contradiction
      · rintro t ⟨ht,op⟩
        exact (ih (next t (ht ▸ hi))).mpr (all t ht ((open_iff hist (ht ▸ hi)).mp op))

end PrecedentLean.QuantifiedCapture
