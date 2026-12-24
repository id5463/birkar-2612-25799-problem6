import Mathlib
import BirkarProblem6.Rules.CartierDivisorRuleInstance
import BirkarProblem6.Rules.WeierstrassInfinitySectionDivisor

/-!
# The scheme-level zero-section rule for the universal Weierstrass cubic

Mirror of `weierstrassCubicRule` / `weierstrassDiscriminantRuleScheme`, now with the
**zero section `σ`** of the projective Weierstrass cubic as the assigned divisor:

* `weierstrassUniversalCurve` — the universal short Weierstrass curve over the
  coefficient ring `ℤ[f, g] = weierstrassCoeffRing`, with `a₄ = f = X 0`, `a₆ = g = X 1`;
* `weierstrassInfinitySectionDivisorObjUniv h` — its zero section as a
  `CartierZeroDivisorObj weierstrassParamScheme` (conditional on the input `h` of
  `Rules.WeierstrassInfinitySectionDivisor`);
* `weierstrassInfinitySectionRule h` — the resulting scheme-level
  `PseudoFunctorialDivisorRule` with
  `F = yoneda.obj weierstrassParamScheme`, `S' = yoneda.obj discriminantParamScheme`,
  `Div = CartierZeroDivisorObj`, `assign S x = σ`-divisor pulled back along `x : S ⟶ S_W`,
  `toSMM = x ≫ weierstrassDiscriminantHom`, and `assign_baseChange` given by the
  canonical `pullbackCompIso`.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Rules

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom
open BirkarProblem6.Core
open WeierstrassCurve.Projective

universe u

/-! ## The universal short Weierstrass curve over `ℤ[f, g]` -/

/-- The universal short Weierstrass curve `y² = x³ + f x + g` over the coefficient ring
`ℤ[f, g]` (`seat weierstrassCoeffRing`), with `f = X 0` and `g = X 1`. -/
noncomputable def weierstrassUniversalCurve : WeierstrassCurve weierstrassCoeffRing.{u} where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := MvPolynomial.X 0
  a₆ := MvPolynomial.X 1

/-! ## The zero section divisor of the universal curve -/

/-- The zero-section divisor of the universal Weierstrass cubic, as a
`CartierZeroDivisorObj` over the parameter scheme `Spec ℤ[f, g]`. -/
noncomputable def weierstrassInfinitySectionDivisorObjUniv
    (h : InfinitySectionCartierInput.{u})
    [(idealModule (infinitySection weierstrassUniversalCurve)).IsQuasicoherent] :
    CartierZeroDivisorObj weierstrassParamScheme.{u} :=
  weierstrassInfinitySectionDivisorObj h
    (R := weierstrassCoeffRing.{u}) weierstrassUniversalCurve

/-! ## The scheme-level zero-section rule -/

/-- The scheme-level `PseudoFunctorialDivisorRule` assigning the zero-section divisor:
`assign S x` is the pullback of `weierstrassInfinitySectionDivisorObjUniv h` along
`x : S ⟶ Spec ℤ[f, g]`, and `toSMM` sends `x` to `x ≫ weierstrassDiscriminantHom`. -/
noncomputable def weierstrassInfinitySectionRule
    (h : InfinitySectionCartierInput.{u})
    [(idealModule (infinitySection weierstrassUniversalCurve)).IsQuasicoherent] :
    PseudoFunctorialDivisorRule.{u + 1, u, u, u + 1, u}
      (yoneda.obj weierstrassParamScheme.{u})
      (yoneda.obj discriminantParamScheme.{u})
      CartierZeroDivisorObj where
  DivIso := CartierZeroDivisorIso
  divIsoRefl := CartierZeroDivisorIso.refl
  divIsoSymm := CartierZeroDivisorIso.symm
  divIsoTrans := CartierZeroDivisorIso.trans
  divPullback g D := D.pullback g
  divPullbackId := CartierZeroDivisorObj.pullbackIdIso
  divPullbackComp := CartierZeroDivisorObj.pullbackCompIso
  divPullbackMapIso := by
    intro S T g D₁ D₂ α
    exact CartierZeroDivisorObj.pullbackMapIso g α
  smmObj x D :=
    Nonempty (CartierZeroDivisorIso D
      ((weierstrassInfinitySectionDivisorObjUniv h).pullback x))
  smmObj_of_iso := by
    intro S x D₁ D₂ α ⟨β⟩
    exact ⟨α.symm.trans β⟩
  toSMM x _ _ := x ≫ weierstrassDiscriminantHom.{u}
  toSMM_congr := by
    intro S x D₁ D₂ _ _ _
    rfl
  toSMM_map := by
    intro S T g x D _ _
    change g ≫ (x ≫ weierstrassDiscriminantHom.{u}) =
      (g ≫ x) ≫ weierstrassDiscriminantHom.{u}
    exact (Category.assoc _ _ _).symm
  assign S x := (weierstrassInfinitySectionDivisorObjUniv h).pullback x
  assign_smm S x :=
    ⟨CartierZeroDivisorIso.refl ((weierstrassInfinitySectionDivisorObjUniv h).pullback x)⟩
  assign_baseChange g x :=
    (weierstrassInfinitySectionDivisorObjUniv h).pullbackCompIso g x

/-- The induced natural transformation of the zero-section rule is
`yoneda.map weierstrassDiscriminantHom`. -/
theorem weierstrassInfinitySectionRule_toNatTrans
    (h : InfinitySectionCartierInput.{u})
    [(idealModule (infinitySection weierstrassUniversalCurve)).IsQuasicoherent] :
    (weierstrassInfinitySectionRule h).toNatTrans =
      yoneda.map weierstrassDiscriminantHom.{u} :=
  rfl

end BirkarProblem6.Rules
