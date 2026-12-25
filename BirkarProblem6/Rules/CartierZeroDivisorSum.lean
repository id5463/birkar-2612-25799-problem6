import Mathlib
import Aglib.AlgebraicGeometry.IdealSheaf.Cartier.Product
import Aglib.AlgebraicGeometry.Modules.Invertible.Tensor
import Aglib.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
import BirkarProblem6.Rules.CartierZeroRule

/-!
# Sums of relative effective Cartier divisors

Let `i₁ : D₁ ⟶ X`, `i₂ : D₂ ⟶ X` be two closed immersions whose ideal modules are locally
free of rank one (effective Cartier divisors of `X`).  Their **sum** `D₁ + D₂` is the closed
subscheme cut out by the product of the kernel ideal-sheaf data, `i₁.ker * i₂.ker`.  Its ideal
module is locally free of rank one as well: Aglib's `Cartier.cartierIdealTensorProduct`
identifies it with `tensorSheaf X (idealModule i₁) (idealModule i₂)`, and
`tensorSheaf_locallyRankOne` gives rank one of the tensor product.

Consequently, if the sum is flat over a base `p : X ⟶ S`, then it is a *relative* effective
Cartier divisor over `p` (`isRelativeEffectiveCartier_ker_mul`).  This is the general
`CartierZeroDivisorObj`-level addition needed for the summands `σ` and `π^*Δ` of the
section–discriminant rule (`k σ + p π^* Δ`).
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Rules

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.Invertible
open AlgebraicGeometry.Scheme.Hom.Cartier
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

/-- **Rank one for the sum.** The ideal module of the sum `i₁.ker * i₂.ker` of two effective
Cartier closed immersions is locally free of rank one. -/
theorem idealModule_ker_mul_subschemeι_isLocallyRankOne {X D₁ D₂ : Scheme.{u}}
    (i₁ : D₁ ⟶ X) (i₂ : D₂ ⟶ X) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (h₁ : IsLocallyRankOne X (idealModule i₁)) (h₂ : IsLocallyRankOne X (idealModule i₂)) :
    IsLocallyRankOne X (idealModule (i₁.ker * i₂.ker).subschemeι) := by
  obtain ⟨e, _⟩ := cartierIdealTensorProduct.{u} X D₁ D₂ i₁ i₂
    (inferInstance : IsClosedImmersion i₁) (inferInstance : IsClosedImmersion i₂) h₁ h₂
  exact isLocallyRankOne_of_iso X e (tensorSheaf_locallyRankOne X _ _ h₁ h₂)

/-- **The sum of two relative effective Cartier divisors** is relative effective Cartier, once
it is flat over the base. -/
theorem isRelativeEffectiveCartier_ker_mul {X S D₁ D₂ : Scheme.{u}} (p : X ⟶ S)
    (i₁ : D₁ ⟶ X) (i₂ : D₂ ⟶ X) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (h₁ : IsLocallyRankOne X (idealModule i₁)) (h₂ : IsLocallyRankOne X (idealModule i₂))
    (hflat : Flat ((i₁.ker * i₂.ker).subschemeι ≫ p)) :
    IsRelativeEffectiveCartier (i₁.ker * i₂.ker).subschemeι p where
  isClosedImmersion := inferInstance
  isLocallyRankOne := idealModule_ker_mul_subschemeι_isLocallyRankOne i₁ i₂ h₁ h₂
  flat := hflat

/-- The sum closed immersion of two effective Cartier divisors. -/
abbrev kerMulI (X : Scheme.{u}) {D₁ D₂ : Scheme.{u}} (i₁ : D₁ ⟶ X) (i₂ : D₂ ⟶ X) :
    (i₁.ker * i₂.ker).subscheme ⟶ X :=
  (i₁.ker * i₂.ker).subschemeι

/-- The ideal module of the sum is locally free of rank one (restated for `kerMulI`). -/
theorem kerMulI_isLocallyRankOne {X D₁ D₂ : Scheme.{u}}
    (i₁ : D₁ ⟶ X) (i₂ : D₂ ⟶ X) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (h₁ : IsLocallyRankOne X (idealModule i₁)) (h₂ : IsLocallyRankOne X (idealModule i₂)) :
    IsLocallyRankOne X (idealModule (kerMulI X i₁ i₂)) :=
  idealModule_ker_mul_subschemeι_isLocallyRankOne i₁ i₂ h₁ h₂

/-- **The sum of two effective Cartier divisors is an effective Cartier divisor** (absolute
statement, no flatness hypothesis): the closed immersion i₁.ker * i₂.ker is a closed
immersion whose ideal module is locally free of rank one. -/
theorem isEffectiveCartier_ker_mul {X D₁ D₂ : Scheme.{u}}
    (i₁ : D₁ ⟶ X) (i₂ : D₂ ⟶ X) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (h₁ : IsLocallyRankOne X (idealModule i₁)) (h₂ : IsLocallyRankOne X (idealModule i₂)) :
    IsEffectiveCartier (i₁.ker * i₂.ker).subschemeι where
  isClosedImmersion := inferInstance
  isLocallyRankOne := idealModule_ker_mul_subschemeι_isLocallyRankOne i₁ i₂ h₁ h₂

end BirkarProblem6.Rules
