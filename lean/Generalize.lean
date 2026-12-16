import JsonAudit

/-! Four distinct two-round languages behind a shared observed root menu.
    Two replay bits certify the clique without enumerating the negative
    advice space. A separate support theorem handles the history update. -/
set_option warningAsError true

namespace Generalize
open PrecedentLean Language PrecedentGames CapturePolicy AuditEngine JsonAudit

variable (g : Game Nat) (base : Pos) (xs : List Pos) (u v : Advice Nat 2)

/-- A probe is a literal contingent plan. The color stores its two rejections. -/
def color (x : Pos) : Nat :=
  2 * bit (!run g x true 2 u) + bit (!run g x true 2 v)

def visible (x : Pos) : List Unit := if Gaps.rootMatch g base x then [()] else []

private def fresh : List Nat → Bool
  | [] => true
  | a::tail => !(tail.contains a) && fresh tail

private theorem fresh_iff (l : List Nat) : fresh l = true ↔ l.Pairwise (· ≠ ·) := by
  induction l with
  | nil => simp [fresh]
  | cons a t ih =>
    rw [fresh,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem,
      List.pairwise_cons,ih]
    exact and_congr_left fun _ ↦ ⟨fun h b hb eq ↦ h (eq ▸ hb),fun h ha ↦ h a ha rfl⟩

def separates (k : Nat) : Bool :=
  xs.length == k && xs.all (Gaps.rootMatch g base) && fresh (xs.map (color g u v))

theorem separates_iff (k : Nat) : separates g base xs u v k = true ↔
    xs.length = k ∧ (∀ x ∈ xs, Gaps.rootMatch g base x = true) ∧
    xs.Pairwise (fun x y ↦ color g u v x ≠ color g u v y) := by
  simp only [separates,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,fresh_iff,List.pairwise_map,
    and_assoc]

theorem formsClique {size : Nat} (ok : separates g base xs u v size = true) :
    Clique xs 2 (conflictEdges g xs 2 (visible g base)) xs := by
  obtain ⟨_,shared,diff⟩ := (separates_iff ..).mp ok
  refine ⟨fun _ h ↦ h,diff.imp_of_mem ?_⟩
  intro x y hx hy notEqual
  have meet : overlap (visible g base) x y = true :=
    (overlap_iff ..).mpr ⟨(),by simp [visible,shared x hx],by simp [visible,shared y hy]⟩
  cases hit : pick g 2 .symmetric x y with
  | some p => exact ⟨p,(mem_conflictEdges_iff ..).mpr ⟨hx,hy,meet,hit⟩⟩
  | none =>
    rw [pick_symmetric] at hit
    have same := (Language.exact ..).mp hit
    apply False.elim
    apply notEqual
    simp only [color,same true u,same true v]

private theorem noTie {T : Type} (c : T → Nat) {l : List T}
    (pairs : l.Pairwise fun x y ↦ c x ≠ c y)
    {x y : T} (hx : x ∈ l) (hy : y ∈ l) (tie : c x = c y) : x = y := by
  induction l with
  | nil => exact (List.not_mem_nil hx).elim
  | cons a rest ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp pairs
    rcases List.mem_cons.mp hx with rfl | mx <;> rcases List.mem_cons.mp hy with rfl | my
    · rfl
    · exact (first _ my tie).elim
    · exact (first _ mx tie.symm).elim
    · exact ih tail mx my

theorem auditedColor {size : Nat} (ok : separates g base xs u v size = true) :
    checkColoring g xs 2 (visible g base) (color g u v) 4 = true := by
  obtain ⟨_,_,diff⟩ := (separates_iff ..).mp ok
  apply (checkColoring_iff ..).mpr
  constructor
  · intro x _
    unfold color bit
    split <;> split <;> omega
  · intro e edge tie
    obtain ⟨hx,hy,_⟩ := (mem_conflictEdges_iff ..).mp edge
    have eq := noTie _ diff hx hy tie
    obtain ⟨_,bad⟩ := conflictEdges_sound g xs 2 (visible g base) .symmetric edge
    exact bad (by rw [eq])

private def rank (a : Nat) : List Nat → Nat
  | [] => 0
  | b::tail => if a = b then 0 else rank a tail + 1

private theorem ranking {a : Nat} {l : List Nat} (h : a ∈ l) :
    rank a l < l.length ∧ l[rank a l]? = some a := by
  induction l with
  | nil => exact (List.not_mem_nil h).elim
  | cons b t ih =>
    by_cases eq : a = b
    · simp [rank,eq]
    · have rest := ih ((List.mem_cons.mp h).resolve_left eq)
      simp only [rank,ite_eq_right eq,List.length_cons,Nat.succ_lt_succ_iff,
        List.getElem?_cons_succ,rest, and_self]

def compact (x : Pos) : Nat := rank (color g u v x) (xs.map (color g u v))

theorem optimal {size : Nat} (ok : separates g base xs u v size = true) :
    checkColoring g xs 2 (visible g base) (compact g xs u v) size = true := by
  obtain ⟨len,_,diff⟩ := (separates_iff ..).mp ok
  have idx (x) (mem : x ∈ xs) : color g u v x ∈ xs.map (color g u v) :=
    List.mem_map.mpr ⟨x,mem,rfl⟩
  apply (checkColoring_iff ..).mpr
  constructor
  · intro x mem
    simpa only [compact,List.length_map,len] using (ranking (idx x mem)).1
  · intro e edge tie
    obtain ⟨hx,hy,_⟩ := (mem_conflictEdges_iff ..).mp edge
    have key := (ranking (idx _ hx)).2
    unfold compact at tie
    rw [tie,(ranking (idx _ hy)).2] at key
    have eq := noTie _ diff hx hy (Option.some.inj key.symm)
    obtain ⟨_,bad⟩ := conflictEdges_sound g xs 2 (visible g base) .symmetric edge
    exact bad (by rw [eq])

theorem min_colors {size : Nat} (ok : separates g base xs u v size = true) (c : Pos → Nat) (k : Nat)
    (valid : checkColoring g xs 2 (visible g base) c k = true) : size ≤ k := by
  have low := clique_lower_bound g xs 2 (visible g base) c k (formsClique g base xs u v ok) valid
  rwa [((separates_iff ..).mp ok).1] at low

theorem min_bits {size : Nat} (ok : separates g base xs u v size = true) (enough : 3 ≤ size)
    (c : Pos → Nat) (bits : Nat)
    (valid : checkColoring g xs 2 (visible g base) c (2^bits) = true) : 2 ≤ bits := by
  have low := min_colors g base xs u v ok c _ valid
  cases bits with
  | zero => simp at low; omega
  | succ n =>
    cases n with
    | zero => simp at low; omega
    | succ n => omega

#print axioms formsClique
#print axioms auditedColor
#print axioms optimal
#print axioms min_colors
#print axioms min_bits

section Joint
variable {α ι : Type} [DecidableEq α]

private theorem thin {a b : CaseBase α} (sub : a ⊆ b) (ok : Consistent b) :
    Consistent a := by
  intro bad
  obtain ⟨i,hi,j,hj,e⟩ := (inconsistent_iff_pairwise_conflict a).mp bad
  exact ok ((inconsistent_iff_pairwise_conflict b).mpr ⟨i,sub hi,j,sub hj,e⟩)

private theorem extend (a b : Case α) (d : CaseBase α) :
    Consistent (b :: a :: d) ↔ Consistent (a :: d) ∧ Consistent (b :: d) ∧
      ¬ PairwiseConflict a b ∧ ¬ PairwiseConflict b a := by
  constructor
  · intro ok
    refine ⟨thin (fun _ mem ↦ List.mem_cons_of_mem _ mem) ok,thin ?_ ok,?_,?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | rest <;> simp [*]
    · intro bad
      exact ok ((inconsistent_iff_pairwise_conflict _).mpr ⟨a,by simp,b,by simp,bad⟩)
    · intro bad
      exact ok ((inconsistent_iff_pairwise_conflict _).mpr ⟨b,by simp,a,by simp,bad⟩)
  · rintro ⟨left,right,ab,ba⟩ fail
    obtain ⟨i,hi,j,hj,bad⟩ := (inconsistent_iff_pairwise_conflict _).mp fail
    simp only [List.mem_cons] at hi hj
    have L : ∀ i ∈ a::d, ∀ j ∈ a::d, ¬ PairwiseConflict i j :=
      fun i hi j hj h ↦ left ((inconsistent_iff_pairwise_conflict _).mpr ⟨i,hi,j,hj,h⟩)
    have R : ∀ i ∈ b::d, ∀ j ∈ b::d, ¬ PairwiseConflict i j :=
      fun i hi j hj h ↦ right ((inconsistent_iff_pairwise_conflict _).mpr ⟨i,hi,j,hj,h⟩)
    rcases hi with rfl | rfl | hi <;> rcases hj with rfl | rfl | hj
    · exact R _ (by simp) _ (by simp) bad
    · exact ba bad
    · exact R _ (by simp) _ (by simp [hj]) bad
    · exact ab bad
    · exact L _ (by simp) _ (by simp) bad
    · exact L _ (by simp) _ (by simp [hj]) bad
    · exact R _ (by simp [hi]) _ (by simp) bad
    · exact L _ (by simp [hi]) _ (by simp) bad
    · exact L _ (by simp [hi]) _ (by simp [hj]) bad

/-- Exact repair for raw second-step support. Use simultaneous legal feasibility
    in one original history AND compatibility of the two actual rulings.
    An absorbing stop (if terminal) is applied separately by the caller. -/
theorem joint_iff (game : Game α) (x : Position α ι) (f t : Filing α) (r s : Case α) :
    s ∈ obs game (step game x f r) t ↔
    ∃ i ∈ x.W, r ∈ BoundedSearch.replies game.k (x.D i) f ∧
      s ∈ BoundedSearch.replies game.k (x.D i) t ∧
      ¬ PairwiseConflict r s ∧ ¬ PairwiseConflict s r := by
  simp only [obs,step,reachable_exact,EpistemicGames.After,survivors_exact,
    BoundedSearch.replies_exact,BoundedWidthGames.LegalReplyBounded,LegalReply,
    Permissible,extend]
  constructor
  · rintro ⟨i,⟨mem,hr⟩,⟨matchS,_,ok,ab,ba⟩,width⟩
    exact ⟨i,mem,hr,⟨⟨matchS,ok⟩,width⟩,ab,ba⟩
  · rintro ⟨i,mem,hr,⟨⟨matchS,ok⟩,width⟩,ab,ba⟩
    have ⟨⟨_,consistent⟩,_⟩ := hr
    exact ⟨i,⟨mem,hr⟩,⟨matchS,consistent,ok,ab,ba⟩,width⟩

#print axioms joint_iff
end Joint

namespace CasePanel

/-! Three recorded findings on one four-review panel. The schema order is
    integrity, public conduct, pronouncement, relevance, direction. The four
    rows are oo+, o++, ++o, +oo, where o is explicit no ascription. -/
def integrity : Fact := ⟨0,.plaintiff⟩
def publicHearing : Fact := ⟨1,.plaintiff⟩
def pronounced : Fact := ⟨2,.plaintiff⟩
def relevance : Fact := ⟨3,.defendant⟩
def direction : Fact := ⟨4,.defendant⟩

def issue (a : Fact) : File := ⟨a.id.repr,[a,relevance,direction]⟩

def review : Game Nat :=
  ⟨1,[issue integrity,issue publicHearing,issue pronounced],
    [integrity,publicHearing,pronounced,relevance,direction],.plaintiff⟩

def confirmed (a : Fact) := [pin a relevance,pin a direction]
def outside (a : Fact) := [pin relevance a]

def books : Nat → CaseBase Nat
  | 0 => outside integrity ++ outside publicHearing ++ confirmed pronounced
  | 1 => outside integrity ++ confirmed publicHearing ++ confirmed pronounced
  | 2 => confirmed integrity ++ confirmed publicHearing ++ outside pronounced
  | _ => confirmed integrity ++ outside publicHearing ++ outside pronounced

def full : Pos := ⟨[0,1,2,3],books⟩
def left : Pos := ⟨[1,3],books⟩
def right : Pos := ⟨[0,2],books⟩
def panels := [full,left,right]

def result (a b : Fact) (h : b ∈ [a,relevance,direction]) : Case Nat :=
  ⟨a.id.repr,[a,relevance,direction],[b],b.side,by simp,by simpa [SubFactors] using h,by simp⟩

def plan (a b : Fact) : Advice Nat 2 :=
  let second : Advice Nat 1 := [(issue b,[(result b b (by simp),())])]
  [(issue a,[(result a relevance (by simp),second),
             (result a direction (by simp),second),(result a a (by simp),[])])]

def first := plan integrity publicHearing
def second := plan publicHearing pronounced
def fallback := plan integrity pronounced

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate : separates review full panels first second 3 = true := by
  decide

theorem lower (c : Pos → Nat) (k : Nat)
    (valid : checkColoring review panels 2 (visible review full) c k = true) :
    3 ≤ k := min_colors _ _ _ _ _ certificate c k valid

theorem twoBits (c : Pos → Nat) (bits : Nat)
    (valid : checkColoring review panels 2 (visible review full) c (2^bits) = true) :
    2 ≤ bits := min_bits _ _ _ _ _ certificate (by omega) c bits valid

theorem upper :
    checkColoring review panels 2 (visible review full) (compact review panels first second) 3 = true :=
  optimal _ _ _ _ _ certificate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem replay :
    panels.map (color review first second) = [3,1,2] ∧
    run review full true 2 fallback = true := by
  decide

/- All three positions agree on the full one-round language of either sign. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem oneRound : Same review full left 1 ∧ Same review full right 1 := by
  constructor
  · apply (equivalent_iff ..).mp
    decide
  · apply (equivalent_iff ..).mp
    decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem directional :
    ReadOnly.leak review 2 full left ≠ none ∧ ReadOnly.leak review 2 full right ≠ none := by
  have pairs : (run review full true 2 first = false ∧ run review left true 2 first = true) ∧
      (run review full true 2 second = false ∧ run review right true 2 second = true) := by
    decide
  obtain ⟨⟨ff,ly⟩,⟨fs,ry⟩⟩ := pairs
  constructor
  · intro none
    have all := (ReadOnly.directional ..).mp ((ReadOnly.safe_iff ..).mp none)
    simp [all first ly] at ff
  · intro none
    have all := (ReadOnly.directional ..).mp ((ReadOnly.safe_iff ..).mp none)
    simp [all second ry] at fs

#print axioms oneRound
#print axioms directional
#print axioms certificate
#print axioms lower
#print axioms twoBits
#print axioms upper
#print axioms replay

end CasePanel

/-- Bind the concrete three-position theorem to the decoded ruling records.
    Both label ordering and the human data loader are tested by the caller. -/
def checkPanel (req : Request) (rest : List Nat) : Option String := do
  let extra ← finish request rest
  for q in [req,extra] do
    guard (q.h = 2 ∧ q.g.P = CasePanel.review.P ∧ q.g.q = CasePanel.review.q ∧
      q.g.s = CasePanel.review.s ∧ q.g.k = CasePanel.review.k)
    guard (q.x.W = CasePanel.full.W ∧ q.x.W.map q.x.D = CasePanel.full.W.map CasePanel.books)
  guard (req.y.W = CasePanel.left.W ∧ extra.y.W = CasePanel.right.W)
  let g := CasePanel.review
  return array [numbers (CasePanel.panels.map (color g CasePanel.first CasePanel.second)),
    numbers (encode g 2 CasePanel.first),numbers (encode g 2 CasePanel.second),
    numbers (encode g 2 CasePanel.fallback)]

/-- A compact list of exact root and child multiplicities. A terminal
    root outcome is encoded with no continuation rows. -/
def transitions (x : Pos) : Option String := do
  guard (done g x = false)
  let roots ← g.P.mapM fun f ↦ do
    guard (legal g x f = true)
    let rs := obs g x f
    let entries ← rs.eraseDups.mapM fun r ↦ do
      let child := step g x f r
      let tails ← if done g child then pure [] else g.P.mapM fun b ↦ do
        guard (legal g child b = true)
        let vs := obs g child b
        pure (array (vs.eraseDups.map fun w ↦ numbers
          [resultId w,vs.count w,bit (done g (step g child b w))]))
      pure (array [(resultId r).repr,(rs.count r).repr,array tails])
    pure (array entries)
  return array roots

def decodeGroup (start : Request) : Parser (List Pos × Advice Nat 2 × Advice Nat 2) := do
  let others ← many 3 3 request
  let g := start.g
  for q in start::others do
    guard (q.h = 2 ∧ q.g.P = g.P ∧ q.g.q = g.q ∧ q.g.s = g.s ∧ q.g.k = g.k)
    guard (q.y.W.map q.y.D = start.y.W.map start.y.D)
  let a ← readPlan g 2 start.y
  let b ← readPlan g 2 start.y
  return ((start::others).map Request.x,a,b)

/-- Return colors only after a positive certificate for the hypotheses
    of min_colors and auditedColor on this exact game. -/
def group (start : Request) (rest : List Nat) : Option String := do
  let (vertices,a,b) ← finish (decodeGroup start) rest
  let game := start.g
  guard (separates game start.y vertices a b 4 = true)
  guard (run game start.y true 2 a = true ∧ run game start.y true 2 b = true)
  let common ← transitions game start.y
  let laws ← vertices.mapM (transitions game)
  return array [numbers (vertices.map (color game a b)),common,array laws]

#print axioms checkPanel
#print axioms transitions
#print axioms group

end Generalize
