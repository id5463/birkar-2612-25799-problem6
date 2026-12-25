import Mathlib
import BirkarProblem6.Rules.CartierDivisorRuleInstance
import BirkarProblem6.Rules.WeierstrassInfinitySectionCartier
import BirkarProblem6.Rules.WeierstrassInfinitySectionRule

/-!
# The full section–discriminant rule `k σ + p π^* Δ` (scheme level)

A single scheme-level `PseudoFunctorialDivisorRule` carrying both summands of the
section–discriminant rule `D_c = σ + c π^* Δ = (1/k)(k σ + p π^* Δ)`, `c = p / k`:

* the `σ` summand: the zero-section divisor object of the universal Weierstrass cubic
  (`weierstrassChartSectionDivisorObjUniv`, PR #36), pulled back along the Weierstrass data
  `x : S ⟶ Spec ℤ[f, g]`;
* the `π^* Δ` summand: the universal Weierstrass discriminant divisor
  `Z(4 f³ + 27 g²) ↪ Spec ℤ[f, g] ⟶ Spec ℤ` (`weierstrassDiscriminantDivisorObj`), pulled back
  along the composite `x ≫ weierstrassCoeffStructure : S ⟶ Spec ℤ`, where
  `weierstrassCoeffStructure = Spec.map (MvPolynomial.C)`.

The divisor object is the pair `(k, p, σ_S, Δ_S)` of integer weights and the two actual
relative effective Cartier divisor objects over `S`.  The actual divisor *sum* of two such
objects on a common ambient scheme is Aglib's `i₁.ker * i₂.ker` construction, which is
unconditionally a relative effective Cartier divisor over `p` by
`Rules.CartierZeroDivisorSum.isRelativeEffectiveCartier_ker_mul'` (flatness of the sum is
proved from flatness of the summands; `isRelativeEffectiveCartier_ker_mul` is the variant
that takes flatness of the sum as an explicit hypothesis).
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

/-! ## The structure morphism `Spec ℤ[f, g] ⟶ Spec ℤ` -/

/-- The structure morphism of the Weierstrass coefficient ring:
`Spec ℤ[f, g] ⟶ Spec ℤ` induced by `MvPolynomial.C`. -/
noncomputable def weierstrassCoeffStructure :
    weierstrassParamScheme.{u} ⟶ Spec (CommRingCat.of ZUniv.{u}) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.C : ZUniv.{u} →+* weierstrassCoeffRing.{u}))

/-! ## The pair divisor object and its isomorphisms -/

/-- A divisor object of the full section–discriminant rule: two integer weights (`k`, `p`)
and the two relative effective Cartier divisor objects over `S` (the `σ` summand and the
discriminant summand). -/
abbrev SecDiscPair (S : Scheme.{u}) : Type (u + 1) :=
  ℤ × ℤ × CartierZeroDivisorObj S × CartierZeroDivisorObj S

/-- Canonical isomorphism of pair divisor objects: equality of weights and isomorphism of the
two divisor parts. -/
structure SecDiscPairIso {S : Scheme.{u}} (D₁ D₂ : SecDiscPair S) : Type u where
  /-- Equality of the `k` weights. -/
  hk : D₁.1 = D₂.1
  /-- Equality of the `p` weights. -/
  hp : D₁.2.1 = D₂.2.1
  /-- Isomorphism of the `σ` summands. -/
  hσ : CartierZeroDivisorIso D₁.2.2.1 D₂.2.2.1
  /-- Isomorphism of the discriminant summands. -/
  hΔ : CartierZeroDivisorIso D₁.2.2.2 D₂.2.2.2

namespace SecDiscPairIso

/-- Reflexivity. -/
def refl {S : Scheme.{u}} (D : SecDiscPair S) : SecDiscPairIso D D :=
  ⟨rfl, rfl, CartierZeroDivisorIso.refl _, CartierZeroDivisorIso.refl _⟩

/-- Symmetry. -/
def symm {S : Scheme.{u}} {D₁ D₂ : SecDiscPair S} (α : SecDiscPairIso D₁ D₂) :
    SecDiscPairIso D₂ D₁ :=
  ⟨α.hk.symm, α.hp.symm, CartierZeroDivisorIso.symm α.hσ, CartierZeroDivisorIso.symm α.hΔ⟩

/-- Transitivity. -/
def trans {S : Scheme.{u}} {D₁ D₂ D₃ : SecDiscPair S}
    (α : SecDiscPairIso D₁ D₂) (β : SecDiscPairIso D₂ D₃) : SecDiscPairIso D₁ D₃ :=
  ⟨α.hk.trans β.hk, α.hp.trans β.hp, CartierZeroDivisorIso.trans α.hσ β.hσ,
    CartierZeroDivisorIso.trans α.hΔ β.hΔ⟩

end SecDiscPairIso

/-! ## The full rule -/

/-- **The full scheme-level section–discriminant rule** `k σ + p π^* Δ`: the
`PseudoFunctorialDivisorRule` assigning the pair of integer weights `(k, p)` together with the
pulled-back `σ` divisor object and the pulled-back discriminant divisor object. -/
noncomputable def weierstrassSectionDiscriminantRuleFull
    (hstd : Scheme.Hom.SmoothRelativeDivisorIdeal.{u}) (k p : ℤ)
    [(idealModule (infinitySmoothSection weierstrassUniversalCurve)).IsQuasicoherent] :
    PseudoFunctorialDivisorRule.{u + 1, u, u, u + 1, u}
      (yoneda.obj weierstrassParamScheme.{u})
      (yoneda.obj discriminantParamScheme.{u})
      SecDiscPair where
  DivIso := SecDiscPairIso
  divIsoRefl := SecDiscPairIso.refl
  divIsoSymm := SecDiscPairIso.symm
  divIsoTrans := SecDiscPairIso.trans
  divPullback g D := (D.1, D.2.1, D.2.2.1.pullback g, D.2.2.2.pullback g)
  divPullbackId D := ⟨rfl, rfl, D.2.2.1.pullbackIdIso, D.2.2.2.pullbackIdIso⟩
  divPullbackComp f g D := ⟨rfl, rfl, D.2.2.1.pullbackCompIso f g, D.2.2.2.pullbackCompIso f g⟩
  divPullbackMapIso := by
    intro S T g D₁ D₂ α
    exact ⟨α.hk, α.hp, CartierZeroDivisorObj.pullbackMapIso g α.hσ,
      CartierZeroDivisorObj.pullbackMapIso g α.hΔ⟩
  smmObj x D :=
    Nonempty (SecDiscPairIso D
      (k, p, (weierstrassChartSectionDivisorObjUniv hstd).pullback x,
        weierstrassDiscriminantDivisorObj.{u}.pullback (x ≫ weierstrassCoeffStructure.{u})))
  smmObj_of_iso := by
    intro S x D₁ D₂ α ⟨β⟩
    exact ⟨(SecDiscPairIso.symm α).trans β⟩
  toSMM x _ _ := x ≫ weierstrassDiscriminantHom.{u}
  toSMM_congr := by
    intro S x D₁ D₂ _ _ _
    rfl
  toSMM_map := by
    intro S T g x D _ _
    change g ≫ (x ≫ weierstrassDiscriminantHom.{u}) =
      (g ≫ x) ≫ weierstrassDiscriminantHom.{u}
    exact (Category.assoc _ _ _).symm
  assign S x :=
    (k, p, (weierstrassChartSectionDivisorObjUniv hstd).pullback x,
      weierstrassDiscriminantDivisorObj.{u}.pullback (x ≫ weierstrassCoeffStructure.{u}))
  assign_smm S x := ⟨SecDiscPairIso.refl _⟩
  assign_baseChange g x := by
    refine ⟨rfl, rfl, (weierstrassChartSectionDivisorObjUniv hstd).pullbackCompIso g x, ?_⟩
    have hfx : (yoneda.obj weierstrassParamScheme.{u}).map g.op x = g ≫ x := rfl
    rw [hfx, Category.assoc]
    exact weierstrassDiscriminantDivisorObj.{u}.pullbackCompIso g (x ≫ weierstrassCoeffStructure.{u})

/-- The induced natural transformation of the full rule is
`yoneda.map weierstrassDiscriminantHom`. -/
theorem weierstrassSectionDiscriminantRuleFull_toNatTrans
    (hstd : Scheme.Hom.SmoothRelativeDivisorIdeal.{u}) (k p : ℤ)
    [(idealModule (infinitySmoothSection weierstrassUniversalCurve)).IsQuasicoherent] :
    (weierstrassSectionDiscriminantRuleFull hstd k p).toNatTrans =
      yoneda.map weierstrassDiscriminantHom.{u} :=
  rfl

end BirkarProblem6.Rules
