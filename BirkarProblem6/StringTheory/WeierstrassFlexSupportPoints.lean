import Mathlib
import BirkarProblem6.StringTheory.WeierstrassJetCartierBridge
import BirkarProblem6.StringTheory.WeierstrassFlexPointSet

/-!
# Eight distinct maximal-ideal closed points in the support of the flex Cartier section

For `W = shortWeierstrassCurve f g` and `A = W.toAffine.CoordinateRing`, we use Mathlib's
`XYIdeal W x (C y)` and `quotientXYIdealEquiv` to build an evaluation ring hom
`evalAtPoint : A →+* k` for each curve point. Its quotient equivalence to `k` is wrapped
in `pointIdealAlgEquiv` whose return type contains **no proof parameters**, so all ring-hom
algebra manipulations below stay on clean types.

We prove for algebraically closed `k` with `12 ≠ 0` and `Δ ≠ 0`:
1. `weierstrassFlexSection W` belongs to `pointIdeal` at every affine flex point (via
   `(X - C x) ∣ Ψ₃`);
2. `pointIdeal` is maximal (kernel of the surjective `evalAtPoint`);
3. `p ↦ pointIdeal p.1 p.2` is injective on `affineFlexPoints`, hence the set of point
   ideals has cardinality `8`, all maximal and all containing `weierstrassFlexSection`.

These are 8 distinct closed points of `Spec A` lying in the flex Cartier divisor support.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

open Polynomial

universe u

/-- The closed-point maximal ideal `⟨xA − x, yA − y⟩` (as Mathlib's `XYIdeal` with `C y`). -/
def pointIdeal {k : Type u} [Field k] (f g x y : k) :
    Ideal (curveCoordRing f g) :=
  WeierstrassCurve.Affine.CoordinateRing.XYIdeal (shortWeierstrassCurve f g) x (Polynomial.C y)

section Support

variable {k : Type u} [Field k]

/-- `XClass W x = xA − algebraMap k A x`. -/
theorem XClass_eq_curveX_sub (f g x : k) :
    WeierstrassCurve.Affine.CoordinateRing.XClass (shortWeierstrassCurve f g) x =
      curveX f g - algebraMap k (curveCoordRing f g) x := by
  change curveMk f g (Polynomial.C (Polynomial.X - Polynomial.C x)) =
    curveX f g - algebraMap k (curveCoordRing f g) x
  simp only [map_sub]
  rw [curveMk_scalar] <;> rfl

/-- `YClass W (C y) = yA − algebraMap k A y`. -/
theorem YClass_eq_curveY_sub (f g y : k) :
    WeierstrassCurve.Affine.CoordinateRing.YClass (shortWeierstrassCurve f g) (Polynomial.C y) =
      curveY f g - algebraMap k (curveCoordRing f g) y := by
  change curveMk f g
      ((Polynomial.X : Polynomial (Polynomial k)) - Polynomial.C (Polynomial.C y)) =
    curveY f g - algebraMap k (curveCoordRing f g) y
  simp only [map_sub]
  rw [curveMk_scalar] <;> rfl

theorem XClass_mem_pointIdeal (f g x y : k) :
    WeierstrassCurve.Affine.CoordinateRing.XClass (shortWeierstrassCurve f g) x ∈
      pointIdeal f g x y := by
  unfold pointIdeal WeierstrassCurve.Affine.CoordinateRing.XYIdeal
  exact Ideal.subset_span (by simp)

theorem YClass_mem_pointIdeal (f g x y : k) :
    WeierstrassCurve.Affine.CoordinateRing.YClass (shortWeierstrassCurve f g) (Polynomial.C y) ∈
      pointIdeal f g x y := by
  unfold pointIdeal WeierstrassCurve.Affine.CoordinateRing.XYIdeal
  exact Ideal.subset_span (by simp)

/-- Quotient ring algebra equivalence with return type free of proof arguments. -/
noncomputable def pointIdealAlgEquiv (f g x y : k) (hcurve : y ^ 2 = x ^ 3 + f * x + g) :
    (curveCoordRing f g ⧸ pointIdeal f g x y) ≃ₐ[k] k := by
  let hpoly : ((shortWeierstrassCurve f g).toAffine.polynomial.eval (Polynomial.C y)).eval x = 0 := by
    simpa [WeierstrassCurve.Affine.polynomial, shortWeierstrassCurve] using
      (sub_eq_zero.mpr hcurve)
  exact WeierstrassCurve.Affine.CoordinateRing.quotientXYIdealEquiv
    (W' := (shortWeierstrassCurve f g).toAffine) hpoly

/-- Evaluation ring hom at a curve point, with clean proof-free target codomain `k`. -/
noncomputable def evalAtPoint (f g x y : k) (hcurve : y ^ 2 = x ^ 3 + f * x + g) :
    curveCoordRing f g →+* k :=
  ((pointIdealAlgEquiv f g x y hcurve).toRingEquiv.toRingHom).comp
    (Ideal.Quotient.mk (pointIdeal f g x y))

theorem evalAtPoint_eq (f g x y : k) (hcurve : y ^ 2 = x ^ 3 + f * x + g)
    (a : curveCoordRing f g) :
    evalAtPoint f g x y hcurve a =
      pointIdealAlgEquiv f g x y hcurve (Ideal.Quotient.mk (pointIdeal f g x y) a) := rfl

theorem evalAtPoint_eq_zero_of_mem (f g x y : k) (hcurve : y ^ 2 = x ^ 3 + f * x + g)
    {a : curveCoordRing f g} (ha : a ∈ pointIdeal f g x y) :
    evalAtPoint f g x y hcurve a = 0 := by
  have hq : Ideal.Quotient.mk (pointIdeal f g x y) a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr ha
  let eA := pointIdealAlgEquiv f g x y hcurve
  calc
    evalAtPoint f g x y hcurve a = eA (Ideal.Quotient.mk (pointIdeal f g x y) a) := rfl
    _ = eA 0 := congrArg (fun u => eA u) hq
    _ = 0 := map_zero eA

theorem evalAtPoint_surjective (f g x y : k) (hcurve : y ^ 2 = x ^ 3 + f * x + g) :
    Function.Surjective (evalAtPoint f g x y hcurve) := by
  intro z
  let I := pointIdeal f g x y
  let eA := pointIdealAlgEquiv f g x y hcurve
  obtain ⟨u, hu⟩ := eA.surjective z
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := I) u
  refine ⟨a, ?_⟩
  calc
    evalAtPoint f g x y hcurve a = eA (Ideal.Quotient.mk I a) := rfl
    _ = eA u := congrArg (fun v => eA v) ha
    _ = z := hu

theorem evalAtPoint_algebraMap (f g x y : k) (hcurve : y ^ 2 = x ^ 3 + f * x + g) (c : k) :
    evalAtPoint f g x y hcurve (algebraMap k (curveCoordRing f g) c) = c := by
  let I := pointIdeal f g x y
  let eA := pointIdealAlgEquiv f g x y hcurve
  have hmk : Ideal.Quotient.mk I (algebraMap k (curveCoordRing f g) c) =
      algebraMap k (curveCoordRing f g ⧸ I) c :=
    (IsScalarTower.algebraMap_apply k (curveCoordRing f g) (curveCoordRing f g ⧸ I) c).symm
  calc
    evalAtPoint f g x y hcurve (algebraMap k (curveCoordRing f g) c) =
        eA (Ideal.Quotient.mk I (algebraMap k (curveCoordRing f g) c)) := rfl
    _ = eA (algebraMap k (curveCoordRing f g ⧸ I) c) := congrArg (fun u => eA u) hmk
    _ = algebraMap k k c := eA.commutes c
    _ = c := by simp

theorem evalAtPoint_curveX (f g x y : k) (hcurve : y ^ 2 = x ^ 3 + f * x + g) :
    evalAtPoint f g x y hcurve (curveX f g) = x := by
  let φ := evalAtPoint f g x y hcurve
  have h0 : φ (WeierstrassCurve.Affine.CoordinateRing.XClass (shortWeierstrassCurve f g) x) = 0 :=
    evalAtPoint_eq_zero_of_mem f g x y hcurve (XClass_mem_pointIdeal f g x y)
  rw [XClass_eq_curveX_sub, map_sub, evalAtPoint_algebraMap] at h0
  exact sub_eq_zero.mp h0

theorem evalAtPoint_curveY (f g x y : k) (hcurve : y ^ 2 = x ^ 3 + f * x + g) :
    evalAtPoint f g x y hcurve (curveY f g) = y := by
  let φ := evalAtPoint f g x y hcurve
  have h0 : φ (WeierstrassCurve.Affine.CoordinateRing.YClass (shortWeierstrassCurve f g)
      (Polynomial.C y)) = 0 :=
    evalAtPoint_eq_zero_of_mem f g x y hcurve (YClass_mem_pointIdeal f g x y)
  rw [YClass_eq_curveY_sub, map_sub, evalAtPoint_algebraMap] at h0
  exact sub_eq_zero.mp h0

/-- The point ideal is exactly the kernel of `evalAtPoint`. -/
theorem pointIdeal_eq_ker_evalAtPoint (f g x y : k) (hcurve : y ^ 2 = x ^ 3 + f * x + g) :
    pointIdeal f g x y = RingHom.ker (evalAtPoint f g x y hcurve) := by
  apply Ideal.ext
  intro a
  rw [RingHom.mem_ker]
  constructor
  · intro ha
    exact evalAtPoint_eq_zero_of_mem f g x y hcurve ha
  · intro ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    let eA := pointIdealAlgEquiv f g x y hcurve
    apply eA.injective
    calc
      eA (Ideal.Quotient.mk (pointIdeal f g x y) a) = evalAtPoint f g x y hcurve a := rfl
      _ = 0 := ha
      _ = eA 0 := (map_zero eA).symm

/-- `pointIdeal` is a maximal ideal of the coordinate ring (for a point on the curve). -/
theorem pointIdeal_isMaximal (f g x y : k) (hcurve : y ^ 2 = x ^ 3 + f * x + g) :
    (pointIdeal f g x y).IsMaximal := by
  rw [pointIdeal_eq_ker_evalAtPoint f g x y hcurve]
  exact RingHom.ker_isMaximal_of_surjective (evalAtPoint f g x y hcurve)
    (evalAtPoint_surjective f g x y hcurve)

/-- At any affine flex point, the flex Cartier section lies in the point ideal. -/
theorem flexSection_mem_pointIdeal {f g : k} {p : k × k} (hp : p ∈ affineFlexPoints f g) :
    weierstrassFlexSection (shortWeierstrassCurve f g) ∈ pointIdeal f g p.1 p.2 := by
  have hdvd : (Polynomial.X - Polynomial.C p.1) ∣ (shortWeierstrassCurve f g).Ψ₃ :=
    Polynomial.dvd_iff_isRoot.mpr hp.2
  obtain ⟨q, hq⟩ := hdvd
  let I := pointIdeal f g p.1 p.2
  have hXq : Ideal.Quotient.mk I
      (WeierstrassCurve.Affine.CoordinateRing.XClass (shortWeierstrassCurve f g) p.1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (XClass_mem_pointIdeal f g p.1 p.2)
  have hmul : weierstrassFlexSection (shortWeierstrassCurve f g) =
      WeierstrassCurve.Affine.CoordinateRing.XClass (shortWeierstrassCurve f g) p.1 *
        curveMk f g (Polynomial.C q) := by
    unfold weierstrassFlexSection
    rw [hq]
    simp [WeierstrassCurve.Affine.CoordinateRing.XClass]
  have hqzero : Ideal.Quotient.mk I (weierstrassFlexSection (shortWeierstrassCurve f g)) = 0 := by
    calc
      Ideal.Quotient.mk I (weierstrassFlexSection (shortWeierstrassCurve f g)) =
          Ideal.Quotient.mk I
            (WeierstrassCurve.Affine.CoordinateRing.XClass (shortWeierstrassCurve f g) p.1 *
              curveMk f g (Polynomial.C q)) := congrArg (Ideal.Quotient.mk I) hmul
      _ = Ideal.Quotient.mk I
            (WeierstrassCurve.Affine.CoordinateRing.XClass (shortWeierstrassCurve f g) p.1) *
              Ideal.Quotient.mk I (curveMk f g (Polynomial.C q)) := map_mul _ _ _
      _ = 0 := by rw [hXq, zero_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hqzero

/-- The point ideals associated to affine flex points are pairwise distinct. -/
theorem pointIdeal_injOn_affineFlexPoints {f g : k} (_h12 : (12 : k) ≠ 0)
    (_hΔ : weierstrassDiscriminant f g ≠ 0) :
    Set.InjOn (fun p : k × k => pointIdeal f g p.1 p.2) (affineFlexPoints f g) := by
  intro p hp q hq hEq
  change pointIdeal f g p.1 p.2 = pointIdeal f g q.1 q.2 at hEq
  have hxq := evalAtPoint_curveX f g q.1 q.2 hq.1
  have hyq := evalAtPoint_curveY f g q.1 q.2 hq.1
  have hXp_in : WeierstrassCurve.Affine.CoordinateRing.XClass
      (shortWeierstrassCurve f g) p.1 ∈ pointIdeal f g q.1 q.2 := by
    rw [← hEq]
    exact XClass_mem_pointIdeal f g p.1 p.2
  have hYp_in : WeierstrassCurve.Affine.CoordinateRing.YClass
      (shortWeierstrassCurve f g) (Polynomial.C p.2) ∈ pointIdeal f g q.1 q.2 := by
    rw [← hEq]
    exact YClass_mem_pointIdeal f g p.1 p.2
  have hXker : evalAtPoint f g q.1 q.2 hq.1
      (WeierstrassCurve.Affine.CoordinateRing.XClass (shortWeierstrassCurve f g) p.1) = 0 := by
    rw [pointIdeal_eq_ker_evalAtPoint f g q.1 q.2 hq.1] at hXp_in
    exact RingHom.mem_ker.mp hXp_in
  have hYker : evalAtPoint f g q.1 q.2 hq.1
      (WeierstrassCurve.Affine.CoordinateRing.YClass (shortWeierstrassCurve f g)
        (Polynomial.C p.2)) = 0 := by
    rw [pointIdeal_eq_ker_evalAtPoint f g q.1 q.2 hq.1] at hYp_in
    exact RingHom.mem_ker.mp hYp_in
  rw [XClass_eq_curveX_sub, map_sub, evalAtPoint_algebraMap, hxq] at hXker
  rw [YClass_eq_curveY_sub, map_sub, evalAtPoint_algebraMap, hyq] at hYker
  apply Prod.ext
  · exact (sub_eq_zero.mp hXker).symm
  · exact (sub_eq_zero.mp hYker).symm

/-- **Support closed-point count**: there are exactly `8` distinct maximal ideals of the curve
coordinate ring arising from affine flex points, all containing `weierstrassFlexSection`. -/
theorem ncard_maximal_ideals_support_eq_eight {f g : k} [IsAlgClosed k]
    (h12 : (12 : k) ≠ 0) (hΔ : weierstrassDiscriminant f g ≠ 0) :
    Set.ncard ((fun p : k × k => pointIdeal f g p.1 p.2) '' affineFlexPoints f g) = 8 ∧
      ∀ I ∈ ((fun p : k × k => pointIdeal f g p.1 p.2) '' affineFlexPoints f g),
        I.IsMaximal ∧ weierstrassFlexSection (shortWeierstrassCurve f g) ∈ I := by
  have hInj := pointIdeal_injOn_affineFlexPoints (f := f) (g := g) h12 hΔ
  constructor
  · rw [hInj.ncard_image, ncard_affineFlexPoints h12 hΔ]
  · intro I hI
    rcases hI with ⟨p, hp, rfl⟩
    exact ⟨pointIdeal_isMaximal f g p.1 p.2 hp.1, flexSection_mem_pointIdeal hp⟩

/-- Concrete non-vacuity instance on `y² = x³ + 1` over `AlgebraicClosure ℚ`. -/
theorem support_maximal_ideals_algebraicClosure_example :
    Set.ncard ((fun p : AlgebraicClosure ℚ × AlgebraicClosure ℚ =>
        pointIdeal (0 : AlgebraicClosure ℚ) 1 p.1 p.2) ''
          affineFlexPoints (0 : AlgebraicClosure ℚ) 1) = 8 ∧
      ∀ I ∈ ((fun p : AlgebraicClosure ℚ × AlgebraicClosure ℚ =>
          pointIdeal (0 : AlgebraicClosure ℚ) 1 p.1 p.2) ''
            affineFlexPoints (0 : AlgebraicClosure ℚ) 1),
        I.IsMaximal ∧ weierstrassFlexSection
          (shortWeierstrassCurve (0 : AlgebraicClosure ℚ) 1) ∈ I := by
  have h12 : (12 : AlgebraicClosure ℚ) ≠ 0 := by norm_num
  have hΔ : weierstrassDiscriminant (0 : AlgebraicClosure ℚ) 1 ≠ 0 := by
    norm_num [weierstrassDiscriminant]
  exact ncard_maximal_ideals_support_eq_eight h12 hΔ

end Support

end BirkarProblem6.StringTheory

end
