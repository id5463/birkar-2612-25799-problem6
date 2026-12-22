import BirkarProblem6.StringTheory.WeierstrassFlexReducedQuotient
import BirkarProblem6.StringTheory.WeierstrassFlexProjective

/-!
# Reducedness of the projective Hessian–flex section ring on smooth Weierstrass curves

Master Plan P1.1. On a smooth short Weierstrass curve (`Δ ≠ 0`) over an algebraically closed
field `k` with `(12 : k) ≠ 0`, `WeierstrassFlexReducedQuotient.lean` (PR #14) proves that
the affine z-chart quotient algebra `Q_Z` is reduced, while `WeierstrassFlexProjective.lean`
already proved:
- `projectiveFlex_globalSections_algEquiv`: the global sections ring of the projective
  zero scheme `Γ(zeroScheme (flexSheafMap f g), ⊤)` is `k`-algebra isomorphic to `Q_Z × k`,
  where the second factor `k` is the local ring contribution of the infinity point
  (whose local quotient dimension is exactly 1);
- `projectiveFlex_globalSections_finrank_eq_nine`: `Module.finrank k Γ(D, ⊤) = 9`;
- local colength `1` at infinity (`infinityFlexLocal_finrank_eq_one`).

This file proves `IsReduced (Q_Z × k)` explicitly (componentwise), transports it back
along the `AlgEquiv` to the actual global-section ring `Γ(D, ⊤)`, and bundles the
reducedness, rank `9`, and 8 distinct affine maximal-ideal support points into one theorem.
Concrete non-vacuous model: `y² = x³ + 1` over `AlgebraicClosure ℚ`.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

open CategoryTheory AlgebraicGeometry MvPolynomial TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Modules.Hom
open AlgebraicGeometry.Scheme.Modules.Invertible
open _root_.WeierstrassCurve
open _root_.WeierstrassCurve.Projective

universe u

section ProjectiveReduced

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- On a smooth model (`12 ≠ 0`, `Δ ≠ 0`), the affine z-chart quotient ring `Q_Z` is reduced. -/
theorem affineFlexQZ_isReduced {f g : k} (h12 : (12 : k) ≠ 0)
    (hΔ : weierstrassDiscriminant f g ≠ 0) :
    IsReduced (curveCoordRing f g ⧸
      Ideal.span ({weierstrassFlexSection (shortWeierstrassCurve f g)} :
        Set (curveCoordRing f g))) :=
  isReduced_affineFlexQuotient_smooth h12 hΔ

/-- The product `Q_Z × k` is reduced (proven componentwise, no product instance lookup needed). -/
theorem affineFlexQZ_prod_k_isReduced {f g : k} (h12 : (12 : k) ≠ 0)
    (hΔ : weierstrassDiscriminant f g ≠ 0) :
    IsReduced ((curveCoordRing f g ⧸
      Ideal.span ({weierstrassFlexSection (shortWeierstrassCurve f g)} :
        Set (curveCoordRing f g))) × k) := by
  haveI hQZ : IsReduced (curveCoordRing f g ⧸
      Ideal.span ({weierstrassFlexSection (shortWeierstrassCurve f g)} :
        Set (curveCoordRing f g))) := affineFlexQZ_isReduced h12 hΔ
  refine { eq_zero := ?_ }
  intro x hx
  rcases hx with ⟨n, hxn⟩
  have hx1 : x.1 ^ n = 0 := by
    have h := congrArg (fun z => z.1) hxn
    simpa using h
  have hx2 : x.2 ^ n = 0 := by
    have h := congrArg (fun z => z.2) hxn
    simpa using h
  apply Prod.ext
  · exact IsReduced.eq_zero x.1 ⟨n, hx1⟩
  · exact IsReduced.eq_zero x.2 ⟨n, hx2⟩

/-- **Projective global-section ring reducedness on smooth models**: transport `Q_Z × k`
reducedness along `projectiveFlex_globalSections_algEquiv`. -/
theorem projectiveFlex_globalSections_isReduced {f g : k} (h12 : (12 : k) ≠ 0)
    (hΔ : weierstrassDiscriminant f g ≠ 0) :
    IsReduced (Γ(zeroScheme (flexSheafMap f g), ⊤)) := by
  have h3 : (3 : k) ≠ 0 := by
    intro h
    apply h12
    calc (12 : k) = 4 * (3 : k) := by norm_num
      _ = 0 := by rw [h, mul_zero]
  haveI hProd : IsReduced ((curveCoordRing f g ⧸
      Ideal.span ({weierstrassFlexSection (shortWeierstrassCurve f g)} :
        Set (curveCoordRing f g))) × k) := affineFlexQZ_prod_k_isReduced h12 hΔ
  letI : Algebra k Γ(zeroScheme (flexSheafMap f g), ⊤) := flexGlobalAlgebra f g
  let e := projectiveFlex_globalSections_algEquiv (f := f) (g := g) h3
  refine { eq_zero := ?_ }
  intro y hy
  rcases hy with ⟨n, hyn⟩
  apply e.injective
  have hepow : (e y) ^ n = 0 := by
    calc (e y) ^ n = e (y ^ n) := (map_pow e y n).symm
      _ = e 0 := congrArg (fun z => e z) hyn
      _ = 0 := map_zero e
  calc
    e y = 0 := IsReduced.eq_zero (e y) ⟨n, hepow⟩
    _ = e 0 := (map_zero e).symm

/-- Combined P1.1 smooth-model package: reduced global-section ring, `finrank = 9`,
and the 8 distinct affine maximal-ideal closed support points (so 9 distinct reduced
points on the projective smooth model together with infinity). -/
theorem projectiveFlex_smooth_reduced_rank_nine_and_support {f g : k}
    (h12 : (12 : k) ≠ 0) (hΔ : weierstrassDiscriminant f g ≠ 0) :
    letI : Algebra k Γ(zeroScheme (flexSheafMap f g), ⊤) := flexGlobalAlgebra f g
    IsReduced (Γ(zeroScheme (flexSheafMap f g), ⊤)) ∧
      Module.finrank k Γ(zeroScheme (flexSheafMap f g), ⊤) = 9 ∧
      Set.ncard ((fun p : k × k => pointIdeal f g p.1 p.2) '' affineFlexPoints f g) = 8 ∧
      (∀ I ∈ ((fun p : k × k => pointIdeal f g p.1 p.2) '' affineFlexPoints f g),
        I.IsMaximal ∧ weierstrassFlexSection (shortWeierstrassCurve f g) ∈ I) := by
  let : Algebra k Γ(zeroScheme (flexSheafMap f g), ⊤) := flexGlobalAlgebra f g
  refine ⟨projectiveFlex_globalSections_isReduced h12 hΔ, ?_, ncard_maximal_ideals_support_eq_eight h12 hΔ⟩
  exact projectiveFlex_globalSections_finrank_eq_nine (f := f) (g := g) (by
    intro h
    apply h12
    calc (12 : k) = 4 * (3 : k) := by norm_num
      _ = 0 := by rw [h, mul_zero])

/-- Concrete non-vacuous model on `y² = x³ + 1` over `AlgebraicClosure ℚ` (`Δ = 27 ≠ 0`). -/
theorem projectiveFlex_reduced_algebraicClosure_example :
    letI : Algebra (AlgebraicClosure ℚ) Γ(zeroScheme (flexSheafMap (0 : AlgebraicClosure ℚ) 1), ⊤) :=
      flexGlobalAlgebra (0 : AlgebraicClosure ℚ) 1
    IsReduced (Γ(zeroScheme (flexSheafMap (0 : AlgebraicClosure ℚ) 1), ⊤)) ∧
      Module.finrank (AlgebraicClosure ℚ)
        Γ(zeroScheme (flexSheafMap (0 : AlgebraicClosure ℚ) 1), ⊤) = 9 := by
  let : Algebra (AlgebraicClosure ℚ) Γ(zeroScheme (flexSheafMap (0 : AlgebraicClosure ℚ) 1), ⊤) :=
    flexGlobalAlgebra (0 : AlgebraicClosure ℚ) 1
  have h12 : (12 : AlgebraicClosure ℚ) ≠ 0 := by norm_num
  have hΔ : weierstrassDiscriminant (0 : AlgebraicClosure ℚ) 1 ≠ 0 := by
    norm_num [weierstrassDiscriminant]
  have hsum := projectiveFlex_smooth_reduced_rank_nine_and_support
    (f := (0 : AlgebraicClosure ℚ)) (g := (1 : AlgebraicClosure ℚ)) h12 hΔ
  exact ⟨hsum.1, hsum.2.1⟩

end ProjectiveReduced

end BirkarProblem6.StringTheory

end
