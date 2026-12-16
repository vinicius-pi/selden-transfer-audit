namespace PrecedentLean

inductive Side where
  | plaintiff
  | defendant
  deriving DecidableEq, Repr

def Side.flip : Side → Side
  | .plaintiff => .defendant
  | .defendant => .plaintiff

@[simp] theorem Side.flip_flip (s : Side) : s.flip.flip = s := by
  cases s <;> rfl

/-- A legally salient fact tagged with the side it favors. -/
structure Factor (α : Type) where
  id   : α
  side : Side
  deriving DecidableEq, Repr

abbrev Scenario (α : Type) := List (Factor α)
abbrev Reason   (α : Type) := List (Factor α)

def Scenario.forSide {α : Type} (X : Scenario α) (s : Side) : Reason α :=
  X.filter (fun f => f.side == s)

/-- Extensional subset relation over finite factor lists. -/
def SubFactors {α : Type} (A B : List (Factor α)) : Prop :=
  ∀ f ∈ A, f ∈ B

instance {α : Type} [DecidableEq α] (A B : List (Factor α)) :
    Decidable (SubFactors A B) :=
  inferInstanceAs (Decidable (∀ f ∈ A, f ∈ B))

/--
  A precedent case c = ⟨X, R, s⟩ in Horty's Reason Model.
  Dependent fields enforce that the ratio R is non-empty, present in X,
  and strictly favors the winning outcome s.
-/
structure Case (α : Type) where
  name           : String
  facts          : Scenario α
  ratio          : Reason α
  outcome        : Side
  ratio_nonempty : ratio ≠ []
  ratio_in_facts : SubFactors ratio facts
  ratio_polarity : ∀ f ∈ ratio, f.side = outcome

abbrev CaseBase (α : Type) := List (Case α)

end PrecedentLean
