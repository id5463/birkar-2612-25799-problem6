import Mathlib
import BirkarProblem6.Rules.CartierDivisorRuleInstance
import BirkarProblem6.Rules.WeierstrassInfinitySectionRule

/-!
# The scheme-level `k σ` divisor rule (weighted zero-section rule)

The last piece of layer 2: bundle the integer weight `k` (the formal multiple of the
zero section `σ`) with the actual scheme-level `CartierZeroDivisorObj` of `σ`.

* `SecDiscDiv S := ℤ × CartierZeroDivisorObj S` — a divisor object of the section–
  discriminant rule: an integer weight together with an actual relative effective Cartier
  divisor over `S` (the `σ` part of `k σ + p π^* Δ`);
* `SecDiscDivIso` — its canonical isomorphism type (weight equality × `CartierZeroDivisorIso`);
* `weierstrassWeightedSectionRule h` — the scheme-level `PseudoFunctorialDivisorRule`
  with `F = yoneda.obj weierstrassParamScheme`, `S' = yoneda.obj discriminantParamScheme`,
  `Div = SecDiscDiv`, `assign S x = (k, σ_S)` where `σ_S` is the pulled-back zero-section
  divisor of the universal Weierstrass cubic, and `toSMM x _ _ = x ≫ weierstrassDiscriminantHom`.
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

/-! ## The weighted divisor object and its isomorphisms -/

/-- A divisor object of the section–discriminant rule: an integer weight together with an
actual relative effective Cartier divisor object over `S`. -/
abbrev SecDiscDiv (S : Scheme.{u}) : Type (u + 1) :=
  ℤ × CartierZeroDivisorObj S

/-- Canonical isomorphism of weighted divisor objects: equality of weights and a
`CartierZeroDivisorIso` of the divisor parts. -/
structure SecDiscDivIso {S : Scheme.{u}} (D₁ D₂ : SecDiscDiv S) : Type u where
  /-- Equality of the integer weights. -/
  hn : D₁.1 = D₂.1
  /-- Isomorphism of the underlying Cartier zero-locus divisors. -/
  hD : CartierZeroDivisorIso D₁.2 D₂.2

namespace SecDiscDivIso

/-- Reflexivity. -/
def refl {S : Scheme.{u}} (D : SecDiscDiv S) : SecDiscDivIso D D :=
  ⟨rfl, CartierZeroDivisorIso.refl D.2⟩

/-- Symmetry. -/
def symm {S : Scheme.{u}} {D₁ D₂ : SecDiscDiv S} (α : SecDiscDivIso D₁ D₂) :
    SecDiscDivIso D₂ D₁ :=
  ⟨α.hn.symm, CartierZeroDivisorIso.symm α.hD⟩

/-- Transitivity. -/
def trans {S : Scheme.{u}} {D₁ D₂ D₃ : SecDiscDiv S}
    (α : SecDiscDivIso D₁ D₂) (β : SecDiscDivIso D₂ D₃) : SecDiscDivIso D₁ D₃ :=
  ⟨α.hn.trans β.hn, CartierZeroDivisorIso.trans α.hD β.hD⟩

end SecDiscDivIso

/-! ## The weighted zero-section rule -/

/-- The scheme-level `PseudoFunctorialDivisorRule` assigning `(k, σ)` where `σ` is the
zero-section divisor of the universal Weierstrass cubic pulled back along the Weierstrass
data `x : S ⟶ Spec ℤ[f, g]`. -/
noncomputable def weierstrassWeightedSectionRule
    (h : InfinitySectionCartierInput.{u}) (k : ℤ)
    [(idealModule (infinitySection weierstrassUniversalCurve)).IsQuasicoherent] :
    PseudoFunctorialDivisorRule.{u + 1, u, u, u + 1, u}
      (yoneda.obj weierstrassParamScheme.{u})
      (yoneda.obj discriminantParamScheme.{u})
      SecDiscDiv where
  DivIso := SecDiscDivIso
  divIsoRefl := SecDiscDivIso.refl
  divIsoSymm := SecDiscDivIso.symm
  divIsoTrans := SecDiscDivIso.trans
  divPullback g D := (D.1, D.2.pullback g)
  divPullbackId D := ⟨rfl, D.2.pullbackIdIso⟩
  divPullbackComp f g D := ⟨rfl, D.2.pullbackCompIso f g⟩
  divPullbackMapIso := by
    intro S T g D₁ D₂ α
    exact ⟨α.hn, CartierZeroDivisorObj.pullbackMapIso g α.hD⟩
  smmObj x D :=
    Nonempty (SecDiscDivIso D
      (k, (weierstrassInfinitySectionDivisorObjUniv h).pullback x))
  smmObj_of_iso := by
    intro S x D₁ D₂ α ⟨β⟩
    exact ⟨(SecDiscDivIso.symm α).trans β⟩
  toSMM x _ _ := x ≫ weierstrassDiscriminantHom.{u}
  toSMM_congr := by
    intro S x D₁ D₂ _ _ _
    rfl
  toSMM_map := by
    intro S T g x D _ _
    change g ≫ (x ≫ weierstrassDiscriminantHom.{u}) =
      (g ≫ x) ≫ weierstrassDiscriminantHom.{u}
    exact (Category.assoc _ _ _).symm
  assign S x := (k, (weierstrassInfinitySectionDivisorObjUniv h).pullback x)
  assign_smm S x :=
    ⟨SecDiscDivIso.refl ((k, (weierstrassInfinitySectionDivisorObjUniv h).pullback x))⟩
  assign_baseChange g x :=
    { hn := rfl
      hD := (weierstrassInfinitySectionDivisorObjUniv h).pullbackCompIso g x }

/-- The induced natural transformation of the weighted zero-section rule is
`yoneda.map weierstrassDiscriminantHom`. -/
theorem weierstrassWeightedSectionRule_toNatTrans
    (h : InfinitySectionCartierInput.{u}) (k : ℤ)
    [(idealModule (infinitySection weierstrassUniversalCurve)).IsQuasicoherent] :
    (weierstrassWeightedSectionRule h k).toNatTrans =
      yoneda.map weierstrassDiscriminantHom.{u} :=
  rfl

end BirkarProblem6.Rules
