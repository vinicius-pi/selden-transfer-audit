import PrecedentLean.QuantifiedCapture

namespace PrecedentLean.QuantifiedCapture
open QuantifiedCNF WidthOne

def occurrences (m : Matrix) := m.flatten.length

private theorem var_pivots (Q : Formula) (xs : List (Quant × Nat)) :
    ((xs.flatMap (fun (q,i) => variableFiles i q)).flatMap (options Q)).length ≤ 4*xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    obtain ⟨q,i⟩ := a
    rw [List.flatMap_cons,List.flatMap_append,List.length_append]
    have cap : ((variableFiles i q).flatMap (options Q)).length ≤ 4 := by
      cases q <;> by_cases z : i = 0 <;> simp [variableFiles,options,z]
    simp only [List.length_cons]; exact Nat.le_trans (Nat.add_le_add cap ih) (by omega)

private theorem clause_pivots (Q : Formula) :
    (((List.range (matrix Q).length).map File.clauseAt).flatMap (options Q)).length =
      (matrix Q).length + occurrences (matrix Q) := by
  let m := matrix Q
  rw [List.flatMap_map,List.length_flatMap]
  have indices : List.range m.length = m.zipIdx.map Prod.snd := by
    rw [List.zipIdx_map_snd,List.range_eq_range']
  change ((List.range m.length).map (fun j => (options Q (.clauseAt j)).length)).sum = _
  rw [indices,List.map_map]
  have same : m.zipIdx.map ((fun j => (options Q (.clauseAt j)).length) ∘ Prod.snd) =
      m.zipIdx.map ((fun (c : Clause) => c.length+1) ∘ Prod.fst) := by
    apply List.map_congr_left
    rintro ⟨c,j⟩ h
    have e : (matrix Q)[j]? = some c := List.mem_zipIdx_iff_getElem?.mp h
    simp [options,e]
  rw [same,←List.map_map,List.zipIdx_map_fst]
  change (m.map (fun c => c.length+1)).sum = m.length + occurrences m
  induction m with
  | nil => rfl
  | cons c m ih => simp [occurrences] at ih ⊢; omega

theorem pivot_bound (Q : Formula) : (allPivots Q).length ≤
    4*(paddedPrefix Q).length + (matrix Q).length + occurrences (matrix Q) + 4 := by
  have vars := var_pivots Q (paddedPrefix Q).zipIdx
  simp only [List.length_zipIdx] at vars
  simp only [allPivots,files,List.flatMap_append,List.length_append,clause_pivots]
  change _ + 2 + _ + 2 ≤ _
  omega

private theorem group_bound {β γ : Type} (f : β → List γ) (xs : List β) {i}
    (hi : i ∈ xs) : (f i).length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp hi with rfl | old
    · omega
    · have := ih old; omega

private theorem menu_bound (Q : Formula) (f : File) (hf : f ∈ files Q) :
    (menu Q f).facts.length ≤ 2*(allPivots Q).length+1 := by
  have offered : (options Q f).length ≤ (allPivots Q).length := group_bound _ _ hf
  have incomingSize := List.length_filter_le (incoming Q f) (allPivots Q)
  simp only [menu,List.length_map,List.length_append]
  split <;> simp only [List.length_cons,List.length_nil] <;> omega

/-- Bounds refer to physically listed factor occurrences. Repetition in a filing
    or guard therefore costs one entry each time it occurs. -/
theorem fact_bounds (Q : Formula) :
    (∀ f ∈ pool Q, f.scenario.length ≤ 2*(allPivots Q).length+5) ∧
    (∀ c ∈ initial Q, c.facts.length ≤ 2*(allPivots Q).length+3) := by
  constructor
  · intro f hf
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
    have b := menu_bound Q i hi
    simp only [filing,List.length_append,List.length_map,List.length_cons,List.length_nil]; omega
  · intro c hc
    obtain ⟨i,hi,b⟩ := guard_fact_bound (menu Q) (files Q) hc
    have := menu_bound Q i hi; omega

private theorem dedup_bound {α : Type} [BEq α] (l : List α) : l.eraseDups.length ≤ l.length := by
  match l with
  | [] => exact Nat.le_refl 0
  | a :: xs =>
    rw [List.eraseDups_cons]
    have b := dedup_bound (xs.filter (fun x => !(x == a)))
    have small := List.length_filter_le (fun x => !(x == a)) xs
    simp only [List.length_cons]; exact Nat.succ_le_succ (Nat.le_trans b small)
termination_by l.length
decreasing_by have := List.length_filter_le (fun x => !(x == a)) xs; simp; omega

theorem normalization_size (Q : Formula) :
    (paddedPrefix Q).length ≤ Q.quantifiers.length+1 ∧ (matrix Q).length ≤ Q.matrix.length ∧
    occurrences (matrix Q) ≤ occurrences Q.matrix := by
  have occ (m : Matrix) : occurrences (normalize m) ≤ occurrences m := by
    induction m with
    | nil => decide
    | cons c m ih =>
      have small := dedup_bound c
      by_cases drop : taut c = true <;> simp [occurrences,normalize,drop] at ih ⊢ <;> omega
  refine ⟨?_,?_,occ _⟩
  · unfold paddedPrefix; split <;> simp
  · simp only [matrix,normalize,List.length_map]; exact List.length_filter_le _ _


/-- Factor entries count repeated output occurrences, including every historical ratio. -/
def factorEntries (Q : Formula) : Nat :=
  ((pool Q).flatMap PrecedentGames.Filing.scenario).length +
  ((initial Q).flatMap Case.facts).length + ((initial Q).flatMap Case.ratio).length

private theorem flat_budget {α β : Type} (l : List α) (f : α → List β) (b : Nat)
    (budget : ∀ x ∈ l, (f x).length ≤ b) : (l.flatMap f).length ≤ l.length*b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*b) b]
    exact Nat.add_le_add (budget x List.mem_cons_self) (ih (fun _ hx => budget _ (List.mem_cons_of_mem _ hx)))

theorem entry_bound (Q : Formula) : factorEntries Q ≤
    (pool Q).length * (10*(allPivots Q).length+21) := by
  let V := (allPivots Q).length
  let F := (pool Q).length
  have ⟨file,old⟩ := fact_bounds Q
  have targets := boundary Q
  have guardCount : (initial Q).length = 4*F := targets.2.2.2.2.2.2
  have a := flat_budget (pool Q) _ _ file
  have b := flat_budget (initial Q) _ _ old
  have c := flat_budget (initial Q) Case.ratio 1 (fun x hx => Nat.le_of_eq (targets.2.2.2.2.1 x hx))
  rw [guardCount] at b c
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add a b) c)
  change F*(2*V+5) + 4*F*(2*V+3) + 4*F*1 ≤ F*(10*V+21)
  rw [Nat.mul_comm 4 F,Nat.mul_assoc,Nat.mul_one,←Nat.mul_add,←Nat.mul_add]
  apply Nat.mul_le_mul_left
  omega

/-- Counts the original syntax before removing tautologies or padding the prefix. -/
def sourceSize (Q : Formula) : Nat :=
  1 + Q.quantifiers.length + Q.matrix.length + occurrences Q.matrix

/-- Size of the emitted game with lists stored explicitly. File names have constant
    length. Each factor tag carries at most two source indices, so binary indices
    contribute at most a logarithmic factor to the bit encoding. -/
theorem compiler_size (Q : Formula) :
    (pool Q).length ≤ 2 * sourceSize Q + 2 ∧
    (initial Q).length ≤ 8 * sourceSize Q + 8 ∧
    factorEntries Q ≤ (2 * sourceSize Q + 2) * (40 * sourceSize Q + 61) := by
  obtain ⟨prefixSize, clauseCount, literalCount⟩ := normalization_size Q
  have files := file_bound Q
  have pivots := pivot_bound Q
  have guards := (boundary Q).2.2.2.2.2.2
  unfold sourceSize
  exact ⟨by omega, by omega, Nat.le_trans (entry_bound Q) (Nat.mul_le_mul (by omega) (by omega))⟩

end PrecedentLean.QuantifiedCapture
