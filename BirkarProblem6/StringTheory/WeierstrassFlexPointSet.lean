import Mathlib
import BirkarProblem6.StringTheory.WeierstrassPsiSeparable

/-!
# The eight distinct affine flex points on a smooth short Weierstrass curve

For a field `k` with `(12 : k) ≠ 0` (i.e. characteristic different from `2` and `3`)
and `Δ(f,g) = 4f³+27g² ≠ 0` (smooth short Weierstrass curve `y² = x³+fx+g`), define

`affineFlexPoints f g = {p : k × k | p.2² = p.1³ + f*p.1 + g ∧ Ψ₃.eval p.1 = 0}`.

Over an algebraically closed `k`, we prove **`Set.ncard (affineFlexPoints f g) = 8`**, and
every point of the set has `y ≠ 0`.

The proof is completely explicit and elementary from our Bézout results:
1. `Ψ₃` is separable (`separable_short_psiThree`) of degree `4`
   (`natDegree_Ψ₃_shortWeierstrassCurve`) and splits over algebraically closed `k`
   (`IsAlgClosed.splits`), so its root multiset has `4` elements and no duplicates
   (`Polynomial.Separable.nodup_roots`); the root `toFinset` therefore has `card = 4`.
2. At every root `x` of `Ψ₃`, `P(x) = x³+fx+g ≠ 0` by
   `no_common_root_cubic_psiThree` (proved from the explicit Bézout identity).
   Choosing a square root `ys x` of `P(x)` from `IsAlgClosed.exists_pow_nat_eq` gives
   exactly two solutions `{ys x, -ys x}` to `y² = P(x)`, which are distinct because
   `2 ≠ 0` and `ys x ≠ 0`.
3. Fibers over distinct `x` lie in disjoint x-columns, so `Finset.card_biUnion` sums
   `4` disjoint pairs of `2` elements each, giving `4 * 2 = 8`.

Together with `WeierstrassFlexProjective.lean`'s infinity colength `1` (`8 + 1 = 9` for
multiplicities of the projective Hessian divisor), this supplies the **eight distinct
affine geometric points** above the flex `x`-roots, each simple at the polynomial level.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

open Polynomial

universe u

/-- The affine flex point set on the affine short Weierstrass curve. -/
def affineFlexPoints {k : Type u} [Field k] (f g : k) : Set (k × k) :=
  {p | p.2 ^ 2 = p.1 ^ 3 + f * p.1 + g ∧ (shortWeierstrassCurve f g).Ψ₃.eval p.1 = 0}

section PointCount

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Every flex point on a smooth curve has nonzero `y`. -/
theorem y_ne_zero_mem_affineFlexPoints {f g : k} (hΔ : weierstrassDiscriminant f g ≠ 0)
    {p : k × k} (hp : p ∈ affineFlexPoints f g) : p.2 ≠ 0 :=
  y_ne_zero_of_flex_on_smooth_curve f g p.1 p.2 hp.1 hp.2 hΔ

/-- Negation of the `y` coordinate is a fixed-point-free involution on the flex point set. -/
theorem negY_mem_affineFlexPoints {f g : k} (_h12 : (12 : k) ≠ 0)
    (_hΔ : weierstrassDiscriminant f g ≠ 0) {p : k × k} (hp : p ∈ affineFlexPoints f g) :
    (p.1, -p.2) ∈ affineFlexPoints f g := by
  exact ⟨by simpa using hp.1, hp.2⟩

theorem negY_fixed_point_free {f g : k} (h12 : (12 : k) ≠ 0)
    (hΔ : weierstrassDiscriminant f g ≠ 0) {p : k × k} (hp : p ∈ affineFlexPoints f g) :
    (p.1, -p.2) ≠ p := by
  have h2 : (2 : k) ≠ 0 := by
    intro h
    apply h12
    calc (12 : k) = 6 * (2 : k) := by norm_num
      _ = 0 := by rw [h, mul_zero]
  have hy := y_ne_zero_mem_affineFlexPoints hΔ hp
  intro hEq
  have h : -p.2 = p.2 := congrArg Prod.snd hEq
  apply hy
  have h2y : (2 : k) * p.2 = 0 := by linear_combination -h
  exact (mul_eq_zero.mp h2y).resolve_left h2

/-- **Main point-counting theorem**: on a smooth short Weierstrass curve over an algebraically
closed field of characteristic `≠ 2, 3`, there are exactly `8` distinct affine flex points. -/
theorem ncard_affineFlexPoints {f g : k} (h12 : (12 : k) ≠ 0)
    (hΔ : weierstrassDiscriminant f g ≠ 0) :
    Set.ncard (affineFlexPoints f g) = 8 := by
  classical
  let Q : Polynomial k := (shortWeierstrassCurve f g).Ψ₃
  have h2 : (2 : k) ≠ 0 := by
    intro h
    apply h12
    calc (12 : k) = 6 * (2 : k) := by norm_num
      _ = 0 := by rw [h, mul_zero]
  have h3 : (3 : k) ≠ 0 := by
    intro h
    apply h12
    calc (12 : k) = 4 * (3 : k) := by norm_num
      _ = 0 := by rw [h, mul_zero]
  have hQ0 : Q ≠ 0 := Ψ₃_shortWeierstrassCurve_ne_zero f g h3
  have hsep : Q.Separable := separable_short_psiThree f g h12 hΔ
  have hnd : Q.roots.Nodup := Polynomial.nodup_roots hsep
  have hdeg : Q.natDegree = 4 := natDegree_Ψ₃_shortWeierstrassCurve f g h3
  have hsp : Q.Splits := IsAlgClosed.splits Q
  have hrootsCard : Q.roots.card = 4 := by
    rw [← hsp.natDegree_eq_card_roots, hdeg]
  let S : Finset k := Q.roots.toFinset
  have hScard : S.card = 4 := by
    unfold S
    rw [Multiset.toFinset_card_of_nodup hnd, hrootsCard]
  have hxmem (x : k) : x ∈ S ↔ Q.eval x = 0 := by
    unfold S
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0]
    rfl
  have hPne (x : k) (hx : Q.eval x = 0) : x ^ 3 + f * x + g ≠ 0 := by
    intro hP
    exact no_common_root_cubic_psiThree f g x hΔ
      (by simpa [cubicRightPoly] using hP) hx
  let ys (x : k) : k :=
    Classical.choose (IsAlgClosed.exists_pow_nat_eq (x ^ 3 + f * x + g)
      (show 0 < 2 by decide))
  have ys_sq (x : k) : (ys x) ^ 2 = x ^ 3 + f * x + g :=
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (x ^ 3 + f * x + g)
      (show 0 < 2 by decide))
  have hys_ne (x : k) (hx : Q.eval x = 0) : ys x ≠ 0 := by
    intro h0
    apply hPne x hx
    simp [← ys_sq x, h0]
  have hy_ne_neg (x : k) (hx : Q.eval x = 0) : ys x ≠ -ys x := by
    intro hEq
    have h2y : (2 : k) * ys x = 0 := by linear_combination hEq
    rcases mul_eq_zero.mp h2y with h | h
    · exact h2 h
    · exact hys_ne x hx h
  let pairF (x : k) : Finset (k × k) := {(x, ys x), (x, -ys x)}
  let D : Finset (k × k) := S.biUnion pairF
  have hpair_card (x : k) (hx : x ∈ S) : (pairF x).card = 2 := by
    have hne : (x, ys x) ≠ (x, -ys x) := by
      intro hp
      exact hy_ne_neg x ((hxmem x).mp hx) (congrArg Prod.snd hp)
    simp [pairF, hne]
  have hdisj : (S : Set k).PairwiseDisjoint pairF := by
    intro x hxS y hyS hxy
    change Disjoint (pairF x) (pairF y)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [pairF, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2 <;>
      exact hxy (congrArg Prod.fst (h1.symm.trans h2))
  have hDcard : D.card = 8 := by
    unfold D
    rw [Finset.card_biUnion hdisj]
    have hsum : (∑ u ∈ S, (pairF u).card) = ∑ _u ∈ S, (2 : ℕ) := by
      apply Finset.sum_congr rfl
      intro u hu
      exact hpair_card u hu
    rw [hsum]
    simp [hScard]
  have hSet : (↑D : Set (k × k)) = affineFlexPoints f g := by
    apply Set.ext
    intro p
    simp only [Finset.mem_coe, affineFlexPoints, Set.mem_ofPred_eq]
    constructor
    · intro hpD
      simp only [D, pairF, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hpD
      rcases hpD with ⟨x, hxS, hp | hp⟩
      · have hxQ := (hxmem x).mp hxS
        rw [hp]
        exact ⟨ys_sq x, hxQ⟩
      · have hxQ := (hxmem x).mp hxS
        rw [hp]
        refine ⟨?_, hxQ⟩
        calc (-ys x) ^ 2 = (ys x) ^ 2 := by ring
          _ = x ^ 3 + f * x + g := ys_sq x
    · intro hp
      have hxS : p.1 ∈ S := (hxmem p.1).mpr hp.2
      have hy2 : p.2 ^ 2 = (ys p.1) ^ 2 := by
        rw [hp.1]
        exact (ys_sq p.1).symm
      have hfac : (p.2 - ys p.1) * (p.2 + ys p.1) = 0 := by
        calc (p.2 - ys p.1) * (p.2 + ys p.1) = p.2 ^ 2 - (ys p.1) ^ 2 := by ring
          _ = 0 := by rw [hy2]; ring
      have hmemD : p ∈ D := by
        simp only [D, pairF, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨p.1, hxS, ?_⟩
        rcases mul_eq_zero.mp hfac with h1 | h1
        · have e : p.2 = ys p.1 := by linear_combination h1
          exact Or.inl (Prod.ext rfl e)
        · have e : p.2 = -ys p.1 := by linear_combination h1
          exact Or.inr (Prod.ext rfl e)
      exact hmemD
  rw [← hSet, Set.ncard_coe_finset]
  exact hDcard

end PointCount

/-- Concrete non-vacuous model: on `y² = x³ + 1` over `AlgebraicClosure ℚ` (`Δ = 27`), the affine
flex set has exactly `8` elements and explicitly contains `(0,1)` (with `12 ≠ 0`, `Δ ≠ 0`). -/
theorem affineFlex_algebraicClosure_example :
    Set.ncard (affineFlexPoints (0 : AlgebraicClosure ℚ) 1) = 8 ∧
      (0, 1) ∈ affineFlexPoints (0 : AlgebraicClosure ℚ) 1 := by
  have h12 : (12 : AlgebraicClosure ℚ) ≠ 0 := by norm_num
  have hΔ : weierstrassDiscriminant (0 : AlgebraicClosure ℚ) 1 ≠ 0 := by
    norm_num [weierstrassDiscriminant]
  refine ⟨ncard_affineFlexPoints h12 hΔ, ?_⟩
  constructor
  · norm_num
  · rw [eval_Ψ₃_shortWeierstrassCurve]
    norm_num

end BirkarProblem6.StringTheory

end
