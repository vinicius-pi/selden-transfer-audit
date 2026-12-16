import PrecedentLean.ProceduralBounds
import PrecedentLean.Level1

/-! Invocable readings, correlative normative positions and authorized rule changes. -/
namespace PrecedentLean.EpistemicHohfeldian

universe u v

/-- An admissible domain carries a witness even when its merits are unresolved. -/
structure Invocable (Reading : Type u) where
  admits : Reading → Prop
  inhabited : ∃ r, admits r

def Invocable.join {Reading : Type u} (a b : Invocable Reading) : Invocable Reading where
  admits r := a.admits r ∨ b.admits r
  inhabited := by
    obtain ⟨r, hr⟩ := a.inhabited
    exact ⟨r, Or.inl hr⟩

def Determinate {Reading : Type u} {Outcome : Type v}
    (domain : Invocable Reading) (observe : Reading → Outcome) : Prop :=
  ∃ o, ∀ r, domain.admits r → observe r = o

/-- The boundary records two admissible readings and the observation that distinguishes them. -/
structure EpistemicIndeterminacy {Reading : Type u} {Outcome : Type v}
    (domain : Invocable Reading) (observe : Reading → Outcome) where
  left : Reading
  right : Reading
  left_admitted : domain.admits left
  right_admitted : domain.admits right
  distinct : observe left ≠ observe right

theorem EpistemicIndeterminacy.not_determinate
    {Reading : Type u} {Outcome : Type v} {d : Invocable Reading} {f : Reading → Outcome}
    (e : EpistemicIndeterminacy d f) : ¬ Determinate d f := by
  rintro ⟨o, ho⟩
  exact e.distinct ((ho e.left e.left_admitted).trans (ho e.right e.right_admitted).symm)

theorem rival_readings_survive_join {Reading : Type u} {Outcome : Type v}
    (a b : Invocable Reading) (observe : Reading → Outcome) (r s : Reading)
    (hr : a.admits r) (hs : b.admits s) (different : observe r ≠ observe s) :
    ¬ Determinate (a.join b) observe :=
  EpistemicIndeterminacy.not_determinate
    ⟨r, s, Or.inl hr, Or.inr hs, different⟩

inductive Permission where
  | unprohibited
  | affirmativelyPermitted
  | protectedPermission
  deriving DecidableEq, Repr

inductive FirstOrder where
  | claim
  | duty
  | privilege
  | noRight
  deriving DecidableEq, Repr

def FirstOrder.correlative : FirstOrder → FirstOrder
  | .claim => .duty
  | .duty => .claim
  | .privilege => .noRight
  | .noRight => .privilege

structure Position (Party : Type u) (Act : Type v) where
  holder : Party
  counterparty : Party
  act : Act
  kind : FirstOrder

def Position.correlative (p : Position Party Act) : Position Party Act :=
  ⟨p.counterparty, p.holder, p.act, p.kind.correlative⟩

theorem position_correlative_involutive (p : Position Party Act) :
    p.correlative.correlative = p := by
  cases p with
  | mk holder counterparty act kind => cases kind <;> rfl

inductive SecondOrder where
  | power
  | liability
  | immunity
  | disability
  deriving DecidableEq, Repr

def SecondOrder.correlative : SecondOrder → SecondOrder
  | .power => .liability
  | .liability => .power
  | .immunity => .disability
  | .disability => .immunity

structure PowerRelation (Party : Type u) (Scope : Type v) where
  actor : Party
  affected : Party
  scope : Scope
  kind : SecondOrder

def PowerRelation.correlative (p : PowerRelation Party Scope) : PowerRelation Party Scope :=
  ⟨p.affected, p.actor, p.scope, p.kind.correlative⟩

theorem power_correlative_involutive (p : PowerRelation Party Scope) :
    p.correlative.correlative = p := by
  cases p with
  | mk actor affected scope kind => cases kind <;> rfl

/-- A rule change carries competence in its own scope and evidence for the transition. -/
structure AuthorizedChange {Party : Type u} {Scope : Type v} {Rule : Type}
    (competent : Party → Scope → Prop) (permits : Scope → Rule → Rule → Prop)
    (actor : Party) (scope : Scope) (before after : Rule) : Prop where
  hasPower : competent actor scope
  permitted : permits scope before after

def Disabled (competent : Party → Scope → Prop) (actor : Party) (scope : Scope) : Prop :=
  ¬ competent actor scope

def Immune (competent : Party → Scope → Prop) (p : PowerRelation Party Scope) : Prop :=
  p.kind = .immunity ∧ Disabled competent p.affected p.scope

theorem disability_blocks_change
    {competent : Party → Scope → Prop} {permits : Scope → Rule → Rule → Prop}
    {actor : Party} {scope : Scope} {before after : Rule}
    (h : Disabled competent actor scope) :
    ¬ AuthorizedChange competent permits actor scope before after :=
  fun change => h change.hasPower

theorem immunity_blocks_correlative_change
    {competent : Party → Scope → Prop} {permits : Scope → Rule → Rule → Prop}
    {p : PowerRelation Party Scope} {before after : Rule} (h : Immune competent p) :
    ¬ AuthorizedChange competent permits p.correlative.actor p.scope before after :=
  disability_blocks_change h.2

/-- A procedural ruling can be unique in a specified posture while merits differ. -/
theorem procedural_determinacy_with_rival_merits
    {admissible : Nat → Prop} (bounds : ProceduralBounds.LiabilityBounds admissible)
    (distinct : bounds.lower ≠ bounds.upper) :
    ¬ ProceduralBounds.MeritsInvariant admissible ∧
      ProceduralBounds.ActionDeterminate bounds .noPriorSeizure :=
  ⟨fun h => distinct ((ProceduralBounds.merits_invariant_iff bounds).mp h),
    ⟨.collect bounds.lower, .ordinary, fun _ h =>
      ProceduralBounds.ruling_functional h .ordinary⟩⟩

/-- The clamp is uniquely nearest on the interval and can fall outside the merits domain. -/
theorem interval_action_outside_discrete_merits :
    (∀ q : Int, 0 ≤ q → q ≤ 2 →
      (Level1.distance 1 q = Level1.distance 1 (Level1.clamp 0 2 1) ↔
        q = Level1.clamp 0 2 1)) ∧
    ¬ (Level1.clamp 0 2 1 = 0 ∨ Level1.clamp 0 2 1 = 2) := by
  refine ⟨fun q hl hu => ((Level1.clamp_unique_minimizer (lo := 0) (hi := 2) (by decide) 1).2 q hl hu).2, ?_⟩
  exact fun h => h.elim Level1.nonconvex_clamp_counterexample.2.1
    Level1.nonconvex_clamp_counterexample.2.2.1

end PrecedentLean.EpistemicHohfeldian
