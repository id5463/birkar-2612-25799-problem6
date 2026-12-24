import Mathlib
import Aglib.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
import Aglib.AlgebraicGeometry.EllipticCurve.Weierstrass.SmoothLoci
import BirkarProblem6.Rules.CartierDivisorRuleInstance

/-!
# The zero section `σ` of the projective Weierstrass cubic as a Cartier divisor

Layer 2 of the section–discriminant rule: replacing the formal symbol `σ` of
`Core.WeierstrassSectionDiscriminantRule` by the actual zero section
`WeierstrassCurve.Projective.infinitySection W : Spec (R) ⟶ scheme W`.

Contents:
* `weierstrassInfinitySection_isClosedImmersion` — a **proved** statement: the zero
  section is a closed immersion.  Proof: `infinitySection W ≫ structureMap W = 𝟙`
  (`infinitySection_structure`), and a composite with a closed immersion is one is a
  closed immersion (`IsClosedImmersion.of_comp`).
* `InfinitySectionCartierInput` — the one remaining standard input, stated as an
  explicit `Prop` (no `axiom`): the ideal module of `σ` is locally free of rank one.
  Aglib's `EffectiveCartierDivisor/Relative/GraphIdeal.lean` supplies such a statement
  from `SmoothRelativeDivisorIdeal` (Stacks 0B9D) once the smooth chart
  `infinitySmoothChart W` (Aglib `Weierstrass/SmoothLoci.lean`) is inserted; that
  transport is not carried out here.
* `weierstrassInfinitySection_isRelativeEffectiveCartier` — the conditional relative
  effective Cartier statement: closed immersion + locally rank one from the input,
  and flatness for free because `infinitySection W ≫ structureMap W = 𝟙`.
* `weierstrassInfinitySectionDivisorObj` — conditional `CartierZeroDivisorObj` for `σ`.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Rules

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom
open WeierstrassCurve.Projective

universe u

variable {R : Type u} [CommRing R]

/-! ## The zero section is a closed immersion (proved) -/

/-- The zero section `σ` of the projective Weierstrass cubic is a closed immersion. -/
theorem weierstrassInfinitySection_isClosedImmersion (W : WeierstrassCurve R) :
    IsClosedImmersion (infinitySection W) := by
  haveI : IsClosedImmersion (infinitySection W ≫ structureMap W) := by
    rw [infinitySection_structure]
    infer_instance
  exact IsClosedImmersion.of_comp (infinitySection W) (structureMap W)

/-! ## The remaining standard input (an explicit `Prop`) -/

/-- **Input.** The ideal module of the zero section of a Weierstrass cubic is locally
free of rank one.  (Aglib's `SmoothRelativeDivisorIdeal` (Stacks 0B9D) via the smooth
chart `infinitySmoothChart` of `Weierstrass/SmoothLoci.lean` gives this.) -/
def InfinitySectionCartierInput : Prop :=
  ∀ (R : Type u) [CommRing R] (W : WeierstrassCurve R),
    Scheme.Modules.Invertible.IsLocallyRankOne (scheme W) (idealModule (infinitySection W))

/-- **Conditional.** Under the locally-rank-one input, the zero section is a relative
effective Cartier divisor over `Spec R` for the structure morphism. -/
theorem weierstrassInfinitySection_isRelativeEffectiveCartier
    (h : InfinitySectionCartierInput.{u}) (W : WeierstrassCurve R) :
    Scheme.Hom.IsRelativeEffectiveCartier (infinitySection W) (structureMap W) where
  isClosedImmersion := weierstrassInfinitySection_isClosedImmersion W
  isLocallyRankOne := h R W
  flat := by
    rw [infinitySection_structure]
    infer_instance

/-- **Conditional.** The zero section as a `CartierZeroDivisorObj` over `Spec R`. -/
noncomputable def weierstrassInfinitySectionDivisorObj
    (h : InfinitySectionCartierInput.{u}) (W : WeierstrassCurve R)
    [(idealModule (infinitySection W)).IsQuasicoherent] :
    CartierZeroDivisorObj (Spec (.of R)) :=
  CartierZeroDivisorObj.ofIsRelativeEffectiveCartier (structureMap W) (infinitySection W)
    (weierstrassInfinitySection_isRelativeEffectiveCartier h W)

end BirkarProblem6.Rules
