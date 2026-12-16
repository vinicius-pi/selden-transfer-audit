import Gaps

/-! Executable audits of a finite support relation. Positions need no equality
    procedure. In directional mode Y is the source of positive approvals, X
    the position to which they should transfer. -/
set_option warningAsError true

namespace AuditEngine
open PrecedentLean Language CapturePolicy

inductive Mode where
  | symmetric
  | directional

structure Edge (α ι : Type) (h : Nat) where
  x : Position α ι
  y : Position α ι
  probe : Probe α h

variable {α ι R : Type} [DecidableEq α] [DecidableEq R]
variable (G : Game α) (U : List (Position α ι)) (h : Nat)
variable (obsTarget : Position α ι → List R)

/-- Restrict the observation relation, including the decoder criterion, to U. -/
def seen (x : Position α ι) (r : R) : Prop := x ∈ U ∧ r ∈ obsTarget x

def overlap (x y : Position α ι) : Bool := (obsTarget x).any (obsTarget y).contains

omit [DecidableEq α] in
theorem overlap_iff (x y : Position α ι) :
    overlap obsTarget x y = true ↔ ∃ r, r ∈ obsTarget x ∧ r ∈ obsTarget y := by
  simp only [overlap, List.any_eq_true, List.contains_iff_mem]

/- For wide pools, materializing all trees before find? dominates the audit.
   Fuse the search with tests and prove equality of the *first* witness, not
   just agreement on the existence of some distinguishing advice. -/
def seek (v : Bool) : (n : Nat) → Position α ι →
    (Advice α n → Bool) → Option (Advice α n)
  | 0, _, test => [()].find? test
  | n+1, z, test =>
    let all := allTree G z (n+1)
    match test all with
    | true => some all
    | false =>
      match test [] with
      | true => some []
      | false =>
        G.P.findSome? fun f ↦
          let row := if v then onlyRow G z f (fill G z f n) else without G z f n
          match test row with
          | true => some row
          | false =>
            (obs G z f).findSome? fun r ↦
              let extend := fun b ↦ if v then
                  onlyRow G z f (fun t ↦ if t = r then b else fill G z f n t)
                else single G z f r b
              (seek v n (step G z f r) (test ∘ extend)).map extend

theorem seek_exact (v : Bool) (n : Nat) (z : Position α ι) (test : Advice α n → Bool) :
    seek G v n z test = (tests G v n z).find? test := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [seek, tests, List.find?_cons, List.find?_flatMap, List.find?_map, ih]
    rfl

def streamSeparate (x y : Position α ι) : Option (Probe α h) :=
  [true,false].findSome? fun v ↦
    let test := fun a ↦ run G x v h a != run G y v h a
    ((seek G v h x test).orElse (fun _ ↦ seek G v h y test)).map (v, ·)

theorem streamSeparate_exact (x y : Position α ι) :
    streamSeparate G h x y = separate G x y h := by
  have lazyOr (a b : Option (Advice α h)) : a.orElse (fun _ ↦ b) = a.or b := by
    cases a <;> rfl
  simp only [streamSeparate, separate, suite, List.find?_flatMap, List.find?_map,
    List.find?_append, seek_exact, lazyOr, Function.comp_def]

def streamLeak (x y : Position α ι) : Option (Advice α h) :=
  seek G true h y fun a ↦ run G y true h a && !run G x true h a

theorem streamLeak_exact (x y : Position α ι) :
    streamLeak G h x y = ReadOnly.leak G h x y :=
  seek_exact ..

#print axioms streamSeparate_exact
#print axioms streamLeak_exact

/-- The short circuit avoids constructing an exhaustive suite for a safe pair. -/
def pick (mode : Mode) (x y : Position α ι) : Option (Probe α h) :=
  match mode with
  | .symmetric => if equivalent G x y h then none else streamSeparate G h x y
  | .directional =>
    if subsumes G true h y x then none else (streamLeak G h x y).map (true, ·)

theorem pick_symmetric (x y : Position α ι) :
    pick G h .symmetric x y = separate G x y h := by
  simp only [pick, streamSeparate_exact]
  split
  · rename_i eqv
    exact ((Language.exact G x y h).mpr ((equivalent_iff G x y h).mp eqv)).symm
  · rfl

theorem pick_directional (x y : Position α ι) :
    pick G h .directional x y = (ReadOnly.leak G h x y).map (true, ·) := by
  simp only [pick, streamLeak_exact]
  split
  · rename_i tr
    rw [(ReadOnly.safe_iff G h x y).mpr tr]
    rfl
  · rfl

def conflictEdges (mode : Mode := .symmetric) : List (Edge α ι h) :=
  U.flatMap fun x ↦ U.filterMap fun y ↦
    if overlap obsTarget x y then
      (pick G h mode x y).map fun p ↦ ⟨x,y,p⟩
    else none

/-- An edge keeps the actual result of the pinned witness procedure. -/
theorem mem_conflictEdges_iff (mode : Mode) (e : Edge α ι h) :
    e ∈ conflictEdges G U h obsTarget mode ↔
    e.x ∈ U ∧ e.y ∈ U ∧ overlap obsTarget e.x e.y = true ∧
      pick G h mode e.x e.y = some e.probe := by
  simp only [conflictEdges, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨x,hx,y,hy,hit⟩
    split at hit
    · rename_i shared
      obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨hx,hy,shared,hp⟩
    · contradiction
  · rintro ⟨hx,hy,shared,hp⟩
    exact ⟨e.x,hx,e.y,hy,by rw [ite_eq_left shared, hp]; rfl⟩

theorem conflictEdges_sound (mode : Mode) {e : Edge α ι h}
    (edge : e ∈ conflictEdges G U h obsTarget mode) :
    (∃ r, seen U obsTarget e.x r ∧ seen U obsTarget e.y r) ∧
    run G e.x e.probe.1 h e.probe.2 ≠ run G e.y e.probe.1 h e.probe.2 := by
  obtain ⟨hx,hy,o,hit⟩ := (mem_conflictEdges_iff ..).mp edge
  obtain ⟨r,rx,ry⟩ := (overlap_iff ..).mp o
  refine ⟨⟨r,⟨hx,rx⟩,⟨hy,ry⟩⟩,?_⟩
  cases mode with
  | symmetric =>
    rw [pick_symmetric] at hit
    exact witness G e.x e.y hit
  | directional =>
    rw [pick_directional] at hit
    obtain ⟨a,ha,eq⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨accept,reject⟩ := ReadOnly.exposes G h e.x e.y ha
    rw [← eq]
    exact fun bad ↦ Bool.false_ne_true (reject.symm.trans (bad.trans accept))

theorem directional_replay {e : Edge α ι h}
    (edge : e ∈ conflictEdges G U h obsTarget .directional) :
    e.probe.1 = true ∧ ReadOnly.leak G h e.x e.y = some e.probe.2 ∧
    run G e.y true h e.probe.2 = true ∧ run G e.x true h e.probe.2 = false := by
  obtain ⟨_,_,_,hit⟩ := (mem_conflictEdges_iff ..).mp edge
  rw [pick_directional] at hit
  obtain ⟨a,ha,eq⟩ := Option.map_eq_some_iff.mp hit
  rw [← eq]
  exact ⟨rfl,ha,ReadOnly.exposes G h e.x e.y ha⟩

private theorem noPairs (mode : Mode) :
    conflictEdges G U h obsTarget mode = [] ↔
    ∀ x y r, seen U obsTarget x r → seen U obsTarget y r → pick G h mode x y = none := by
  simp only [conflictEdges, List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff]
  constructor
  · rintro ok x y r ⟨hx,rx⟩ ⟨hy,ry⟩
    have row := ok x hx y hy
    rw [ite_eq_left ((overlap_iff ..).mpr ⟨r,rx,ry⟩), Option.map_eq_none_iff] at row
    exact row
  · intro ok x hx y hy
    split
    · rename_i shared
      obtain ⟨r,rx,ry⟩ := (overlap_iff ..).mp shared
      rw [ok x y r ⟨hx,rx⟩ ⟨hy,ry⟩]
      rfl
    · rfl

theorem conflictEdges_empty_iff :
    conflictEdges G U h obsTarget = [] ↔
    Common.compatible (ReadOnly.system G ι h) (seen U obsTarget) := by
  rw [noPairs]
  constructor
  · intro ok
    apply (Common.criterion (ReadOnly.system G ι h) (seen U obsTarget)).mpr
    intro x y r hx hy
    apply (ReadOnly.eqv G h x y).mpr
    apply (Language.exact G x y h).mp
    exact (pick_symmetric G h x y).symm.trans (ok x y r hx hy)
  · intro compatible x y r hx hy
    have same := (Common.criterion (ReadOnly.system G ι h) (seen U obsTarget)).mp
      compatible x y r hx hy
    rw [pick_symmetric, Language.exact]
    exact (ReadOnly.eqv G h x y).mp same

theorem directional_empty_iff :
    conflictEdges G U h obsTarget .directional = [] ↔
    ∀ x y r, seen U obsTarget x r → seen U obsTarget y r →
      ∀ a, run G y true h a = true → run G x true h a = true := by
  rw [noPairs]
  simp only [pick_directional, Option.map_eq_none_iff, ReadOnly.safe_iff, ReadOnly.directional]

#print axioms conflictEdges_sound
#print axioms conflictEdges_empty_iff
#print axioms directional_empty_iff
#print axioms directional_replay


section Color

variable (c : Position α ι → Nat) (k : Nat)

def Bounded : Prop := ∀ x ∈ U, c x < k

def Proper (edges : List (Edge α ι h)) : Prop := ∀ e ∈ edges, c e.x ≠ c e.y

/-- Accept a materialized edge list so that the expensive witnesses can be reused. -/
def colorOn (edges : List (Edge α ι h)) : Bool :=
  U.all (fun x ↦ decide (c x < k)) && edges.all (fun e ↦ c e.x != c e.y)

omit [DecidableEq α] in
theorem colorOn_iff (edges : List (Edge α ι h)) :
    colorOn U h c k edges = true ↔ Bounded U c k ∧ Proper h c edges := by
  simp only [colorOn, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne,
    Bounded, Proper]

def checkColoring : Bool := colorOn U h c k (conflictEdges G U h obsTarget)

theorem checkColoring_iff : checkColoring G U h obsTarget c k = true ↔
    Bounded U c k ∧ Proper h c (conflictEdges G U h obsTarget) :=
  colorOn_iff ..

def Augmented : Prop :=
  Common.compatible (ReadOnly.system G ι h)
    (fun x (t : R × Nat) ↦ seen U obsTarget x t.1 ∧ c x = t.2)

private theorem missing {x y : Position α ι}
    (bad : ¬ Audit.Equiv (ReadOnly.system G ι h) x y) :
    ∃ p, pick G h .symmetric x y = some p := by
  rw [pick_symmetric]
  cases e : separate G x y h with
  | some p => exact ⟨p,rfl⟩
  | none => exact (bad ((ReadOnly.eqv G h x y).mpr ((Language.exact ..).mp e))).elim

/-- The bounds are checked as well as the decoder criterion. -/
theorem coloring_valid_iff :
    checkColoring G U h obsTarget c k = true ↔ Bounded U c k ∧ Augmented G U h obsTarget c := by
  rw [checkColoring_iff]
  apply and_congr_right
  intro _
  have dec : ∀ x q, Decidable ((ReadOnly.system G ι h).ans x q) :=
    fun x q ↦ inferInstanceAs (Decidable (run G x q.1 h q.2 = true))
  have criterion := Common.color (ReadOnly.system G ι h) (seen U obsTarget) c dec
  constructor
  · intro proper
    apply criterion.mpr
    rintro x y r ⟨hx,rx⟩ ⟨hy,ry⟩ bad
    obtain ⟨p,hp⟩ := missing G h bad
    exact proper ⟨x,y,p⟩ ((mem_conflictEdges_iff ..).mpr
      ⟨hx,hy,(overlap_iff ..).mpr ⟨r,rx,ry⟩,hp⟩)
  · intro ok e he
    obtain ⟨⟨r,hx,hy⟩,diff⟩ := conflictEdges_sound G U h obsTarget .symmetric he
    exact criterion.mp ok e.x e.y r hx hy fun same ↦
      diff ((ReadOnly.eqv G h e.x e.y).mp same e.probe.1 e.probe.2)

theorem bounded_coloring_iff (limit : Bounded U c k) :
    checkColoring G U h obsTarget c k = true ↔ Augmented G U h obsTarget c := by
  rw [coloring_valid_iff]
  exact ⟨And.right, fun a ↦ ⟨limit,a⟩⟩

/-- Constructive counting. Remove the selected occurrence by splitting at it. -/
private theorem countLabels {labels available : List Nat}
    (distinct : labels.Nodup) (fits : labels ⊆ available) : labels.length ≤ available.length := by
  induction labels generalizing available with
  | nil => exact Nat.zero_le _
  | cons n tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
    have here : n ∈ available := fits List.mem_cons_self
    obtain ⟨before,after,rfl⟩ := List.append_of_mem here
    have smaller : tail ⊆ before ++ after := by
      intro a ha
      rcases List.mem_append.mp (fits (List.mem_cons_of_mem n ha)) with l|r
      · exact List.mem_append.mpr (.inl l)
      rcases List.mem_cons.mp r with eq|h
      · exact (fresh (eq ▸ ha)).elim
      exact List.mem_append.mpr (.inr h)
    have step := ih rest smaller
    simp only [List.length_append,List.length_cons] at step ⊢
    omega

/-- An edge for every pair of *indices*. Repeating a vertex cannot inflate
    the bound since a self-edge would strictly separate a position from itself. -/
def Clique (edges : List (Edge α ι h)) (K : List (Position α ι)) : Prop :=
  K ⊆ U ∧ K.Pairwise (fun x y ↦ ∃ p, Edge.mk x y p ∈ edges)

omit [DecidableEq α] in
theorem clique_count {edges : List (Edge α ι h)} {K : List (Position α ι)}
    (clique : Clique U h edges K) (valid : colorOn U h c k edges = true) : K.length ≤ k := by
  obtain ⟨sub,pairs⟩ := clique
  obtain ⟨bound,proper⟩ := (colorOn_iff ..).mp valid
  have nd : (K.map c).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact pairs.imp fun ⟨p,hp⟩ ↦ proper ⟨_,_,p⟩ hp
  have below : K.map c ⊆ List.range k := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (bound x (sub hx))
  simpa only [List.length_map,List.length_range] using countLabels nd below

theorem clique_lower_bound {K : List (Position α ι)}
    (clique : Clique U h (conflictEdges G U h obsTarget) K)
    (valid : checkColoring G U h obsTarget c k = true) : K.length ≤ k :=
  clique_count U h c k clique valid

theorem clique_bits {K : List (Position α ι)} {bits : Nat}
    (clique : Clique U h (conflictEdges G U h obsTarget) K)
    (valid : checkColoring G U h obsTarget c (2 ^ bits) = true) : K.length ≤ 2 ^ bits :=
  clique_lower_bound G U h obsTarget c _ clique valid

#print axioms coloring_valid_iff
#print axioms clique_lower_bound
#print axioms clique_bits

/-- The endpoints of a single certified edge supply the size-two clique. -/
theorem two_lower_bound {e : Edge α ι h}
    (edge : e ∈ conflictEdges G U h obsTarget)
    (valid : checkColoring G U h obsTarget c k = true) : 2 ≤ k := by
  obtain ⟨hx,hy,_,_⟩ := (mem_conflictEdges_iff ..).mp edge
  have clique : Clique U h (conflictEdges G U h obsTarget) [e.x,e.y] := by
    constructor
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|last
      · exact hx
      rw [List.mem_singleton.mp last]
      exact hy
    · rw [List.pairwise_cons]
      constructor
      · intro y mem
        rw [List.mem_singleton.mp mem]
        exact ⟨e.probe,edge⟩
      · exact List.pairwise_singleton ..
  exact clique_lower_bound G U h obsTarget c k clique valid

#print axioms two_lower_bound

end Color

/-- Exact normalized reply multiplicities on all pool filings. Both filings
    must be legal. Zero counts outside the union require no extra assumptions. -/
theorem rootMatch_iff (g : Game Nat) (x y : Gaps.Pos) :
    Gaps.rootMatch g x y = true ↔ ∀ f ∈ g.P, legal g x f = true ∧ legal g y f = true ∧
      ∀ a, (obs g x f).count a * y.W.length = (obs g y f).count a * x.W.length := by
  simp only [Gaps.rootMatch, List.all_eq_true, List.mem_eraseDups, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro ok f hf
    obtain ⟨⟨lx,ly⟩,matchCounts⟩ := ok f hf
    refine ⟨lx,ly,?_⟩
    intro a
    by_cases inX : a ∈ obs g x f
    · exact matchCounts a (List.mem_append.mpr (.inl inX))
    by_cases inY : a ∈ obs g y f
    · exact matchCounts a (List.mem_append.mpr (.inr inY))
    rw [List.count_eq_zero_of_not_mem inX, List.count_eq_zero_of_not_mem inY,
      Nat.zero_mul, Nat.zero_mul]
  · intro ok f hf
    obtain ⟨lx,ly,counts⟩ := ok f hf
    exact ⟨⟨lx,ly⟩,fun a _ ↦ counts a⟩

#print axioms rootMatch_iff

end AuditEngine
