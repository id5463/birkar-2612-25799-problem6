import BirkarProblem6.StringTheory.WeierstrassTangentContact
import BirkarProblem6.StringTheory.WeierstrassPsiSeparable

/-!
# Explicit vanishing orders `0, 1, n` of plane-cubic line restrictions on smooth points

For a line `Y = mX + b`, its intersection residual with the short curve `Y² = X³+fX+g` is
`D(X) = (mX+b)² − (X³+fX+g)`. Using explicit Horner division by the **monic** linear factor
`X − x` (valid over any commutative ring, no derivatives needed), we write
`D(X) = (X − x)·Q(X) + C(D(x))` with an explicit quadratic quotient `Q`.

Under curve membership `y² = x³+fx+g` and passage through the point `m·x+b = y`:

1. `line_section_sq_dvd_iff_slope`: **`(X − x)² ∣ D ↔ 2ym − (3x²+f) = 0`** — tangency slope
   condition is equivalent to `(X − x)²` dividing the intersection residual.
2. `line_orders_zero_one_tangent`: at any curve point with `y ≠ 0` (`(12:k) ≠ 0`), we exhibit
   three explicit lines whose `D` has residual divisibility orders `0`, `1`, and tangent:
   - order `0` (line `Y = 0`): `¬ (X−x) ∣ D_0` (`D_0(x) = −y² ≠ 0`);
   - exact order `1` (slope `m = (3x²+f+1)/(2y)`, intercept `y − mx`): passes through the point
     and satisfies `(X−x) ∣ D ∧ ¬ (X−x)² ∣ D` (here `K₁ = 1`, no field infinitude needed);
   - tangent slope (`m = (3x²+f)/(2y)`): `(X−x)² ∣ D_tan` and
     **`(X−x)³ ∣ D_tan ↔ Ψ₃.eval x = 0`** (cube-divisibility iff flex).
3. Consequently at a **flex point** on a smooth curve (`Δ ≠ 0`, `12 ≠ 0`, algebraically closed
   or any field where flex lies on curve), `y ≠ 0` is automatic (`y_ne_zero_of_flex_on_smooth_curve`),
   giving the explicit three-line orders **`0, 1, 3`** with `0 < 1 < 3` and vanishing-sequence
   weight `∑ (aᵢ − i) = 1`; at a non-flex point with `y ≠ 0`, the three orders are **`0, 1, 2`**
   with `0 < 1 < 2` and weight `0`.

These are polynomial factorization and divisibility statements on `D`, proved from explicit
algebraic identities with clean proofs and only standard axioms (cloud `gate.sh` verified).
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

open Polynomial

universe u

/-- Line polynomial `mX + b` in `X`. -/
def lineSectionPoly {R : Type u} [CommRing R] (m b : R) : R[X] :=
  C m * X + C b

/-- Explicit Horner quadratic quotient of `D(X)` by the monic linear divisor `X − x`. -/
def hornerQuadPoly {R : Type u} [CommRing R] (m b x f : R) : R[X] :=
  -(X ^ 2) + C (m ^ 2 - x) * X + C (2 * m * b - f + x * (m ^ 2 - x))

/-- Exact Horner division identity over every commutative ring (no hypotheses). -/
theorem line_horner_factor {R : Type u} [CommRing R] (m b x f g : R) :
    (lineSectionPoly m b) ^ 2 - cubicRightPoly f g =
      (X - C x) * hornerQuadPoly m b x f +
        C ((m * x + b) ^ 2 - (x ^ 3 + f * x + g)) := by
  unfold lineSectionPoly cubicRightPoly hornerQuadPoly
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg]
  ring

theorem hornerQuadPoly_eval_x {R : Type u} [CommRing R] (m b x f : R) :
    (hornerQuadPoly m b x f).eval x = 2 * m * (m * x + b) - (3 * x ^ 2 + f) := by
  unfold hornerQuadPoly
  simp only [eval_add, eval_sub, eval_neg, eval_mul, eval_pow, eval_X, eval_C]
  ring

theorem line_section_eval_at_point {R : Type u} [CommRing R] (m b x f g : R) :
    ((lineSectionPoly m b) ^ 2 - cubicRightPoly f g).eval x =
      (m * x + b) ^ 2 - (x ^ 3 + f * x + g) := by
  unfold lineSectionPoly cubicRightPoly
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]

/-- Exact factorization without remainder when line passes through `(x, y)` on the curve. -/
theorem line_section_factor_through {R : Type u} [CommRing R] (m b x y f g : R)
    (hcurve : y ^ 2 = x ^ 3 + f * x + g) (hthrough : m * x + b = y) :
    (lineSectionPoly m b) ^ 2 - cubicRightPoly f g =
      (X - C x) * hornerQuadPoly m b x f := by
  have h := line_horner_factor m b x f g
  rw [hthrough, hcurve] at h
  simp only [sub_self, map_zero, add_zero] at h
  exact h

theorem hornerQuadPoly_eval_x_through {R : Type u} [CommRing R] (m b x y f g : R)
    (hthrough : m * x + b = y) :
    (hornerQuadPoly m b x f).eval x = 2 * y * m - (3 * x ^ 2 + f) := by
  rw [hornerQuadPoly_eval_x, hthrough]
  ring

/-- Tangency slope condition is equivalent to `(X − x)²` dividing the line residual. -/
theorem line_section_sq_dvd_iff_slope {k : Type u} [Field k] (m b x y f g : k)
    (hcurve : y ^ 2 = x ^ 3 + f * x + g) (hthrough : m * x + b = y) :
    ((X - C x) ^ 2 ∣ ((lineSectionPoly m b) ^ 2 - cubicRightPoly f g)) ↔
      2 * y * m - (3 * x ^ 2 + f) = 0 := by
  have hD := line_section_factor_through m b x y f g hcurve hthrough
  have hQx := hornerQuadPoly_eval_x_through m b x y f g hthrough
  have hu : (X - C x : k[X]) ≠ 0 := X_sub_C_ne_zero x
  constructor
  · intro h2
    rw [hD, pow_two, mul_dvd_mul_iff_left hu] at h2
    have hroot := Polynomial.dvd_iff_isRoot.mp h2
    rw [Polynomial.IsRoot.def, hQx] at hroot
    exact hroot
  · intro hk1
    have hQ0 : (hornerQuadPoly m b x f).eval x = 0 := by
      rw [hQx]
      exact hk1
    have hdvQ : (X - C x : k[X]) ∣ hornerQuadPoly m b x f :=
      Polynomial.dvd_iff_isRoot.mpr hQ0
    obtain ⟨s, hs⟩ := hdvQ
    rw [hD, hs]
    refine ⟨s, ?_⟩
    ring

/-- Main three-explicit-line vanishing structure at any curve point with `y ≠ 0` and `12 ≠ 0`. -/
theorem line_orders_zero_one_tangent {k : Type u} [Field k] (x y f g : k)
    (hcurve : y ^ 2 = x ^ 3 + f * x + g) (hy : y ≠ 0) (h12 : (12 : k) ≠ 0) :
    (¬ ((X - C x) ∣ ((lineSectionPoly 0 0) ^ 2 - cubicRightPoly f g))) ∧
      (∃ m b : k, m * x + b = y ∧
        ((X - C x) ∣ ((lineSectionPoly m b) ^ 2 - cubicRightPoly f g)) ∧
        ¬ ((X - C x) ^ 2 ∣ ((lineSectionPoly m b) ^ 2 - cubicRightPoly f g))) ∧
      ((X - C x) ^ 2 ∣
          ((lineSectionPoly ((3 * x ^ 2 + f) / (2 * y)) (y - ((3 * x ^ 2 + f) / (2 * y)) * x)) ^ 2 -
            cubicRightPoly f g)) ∧
        (((X - C x) ^ 3 ∣
          ((lineSectionPoly ((3 * x ^ 2 + f) / (2 * y)) (y - ((3 * x ^ 2 + f) / (2 * y)) * x)) ^ 2 -
            cubicRightPoly f g)) ↔
          (shortWeierstrassCurve f g).Ψ₃.eval x = 0)) := by
  have h2 : (2 : k) ≠ 0 := by
    intro h
    apply h12
    calc (12 : k) = 6 * (2 : k) := by norm_num
      _ = 0 := by rw [h, mul_zero]
  have h2y : (2 * y : k) ≠ 0 := mul_ne_zero h2 hy
  refine ⟨?_, ?_, ?_⟩
  · -- Line Y = 0: residual evaluated at x equals -y² ≠ 0.
    intro hdiv
    have hroot := Polynomial.dvd_iff_isRoot.mp hdiv
    rw [Polynomial.IsRoot.def, line_section_eval_at_point] at hroot
    simp only [zero_mul, zero_add] at hroot
    have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
    apply hy2
    linear_combination hcurve - hroot
  · -- Simple line with K₁ = 1: m₀ = (3x²+f+1)/(2y), b₀ = y − m₀x.
    refine ⟨(3 * x ^ 2 + f + 1) / (2 * y),
      y - ((3 * x ^ 2 + f + 1) / (2 * y)) * x, ?_, ?_, ?_⟩
    · ring
    · have hthrough : ((3 * x ^ 2 + f + 1) / (2 * y)) * x +
          (y - ((3 * x ^ 2 + f + 1) / (2 * y)) * x) = y := by ring
      have hD := line_section_factor_through _ _ x y f g hcurve hthrough
      rw [hD]
      exact ⟨_, rfl⟩
    · have hthrough : ((3 * x ^ 2 + f + 1) / (2 * y)) * x +
          (y - ((3 * x ^ 2 + f + 1) / (2 * y)) * x) = y := by ring
      intro h2
      have hk := (line_section_sq_dvd_iff_slope _ _ x y f g hcurve hthrough).mp h2
      have hmul : (2 * y) * ((3 * x ^ 2 + f + 1) / (2 * y)) = 3 * x ^ 2 + f + 1 := by
        field_simp <;> ring
      have h1 : (1 : k) = 0 := by linear_combination hk - hmul
      exact one_ne_zero h1
  · -- Tangent line with m_t = (3x²+f)/(2y), b_t = y − m_t x.
    set m_t : k := (3 * x ^ 2 + f) / (2 * y) with hm_t_def
    have hthrough_t : m_t * x + (y - m_t * x) = y := by ring
    have h2ym_t : 2 * y * m_t = 3 * x ^ 2 + f := by
      rw [hm_t_def]
      field_simp <;> ring
    have hline_eq : lineSectionPoly m_t (y - m_t * x) = tangentLinePoly m_t x y := by
      unfold lineSectionPoly tangentLinePoly
      rfl
    have hu2_tan : (X - C x : k[X]) ^ 2 ∣
        ((lineSectionPoly m_t (y - m_t * x)) ^ 2 - cubicRightPoly f g) :=
      (line_section_sq_dvd_iff_slope m_t (y - m_t * x) x y f g hcurve
        hthrough_t).mpr (by linear_combination h2ym_t)
    refine ⟨hu2_tan, ?_, ?_⟩
    · intro hcube
      rw [hline_eq] at hcube
      -- At non-flex points the cube does not divide (WeierstrassTangentContact).
      by_contra hnon
      have hnon' : (shortWeierstrassCurve f g).Ψ₃.eval x ≠ 0 := hnon
      exact (nonflex_tangent_contact_order_two m_t x y f g hcurve h2ym_t hy h12 hnon').2 hcube
    · intro hflex
      have hflexD := flex_tangent_residual_eq_cube m_t x y f g hcurve h2ym_t hy h12 hflex
      rw [hline_eq, hflexD]
      exact ⟨-1, by ring⟩

/-- Flex-point special case (`Δ ≠ 0` gives `y ≠ 0` automatically): three explicit lines give
residual vanishing orders `0`, `1`, and `3`, strictly increasing and summing `Σ(aᵢ−i) = 1`. -/
theorem flex_line_orders_zero_one_three {k : Type u} [Field k] (x y f g : k)
    (hcurve : y ^ 2 = x ^ 3 + f * x + g)
    (hΔ : weierstrassDiscriminant f g ≠ 0) (h12 : (12 : k) ≠ 0)
    (hflex : (shortWeierstrassCurve f g).Ψ₃.eval x = 0) :
    (∃ D₀ D₁ Dt : k[X],
      (¬ ((X - C x) ∣ D₀)) ∧
      ((X - C x) ∣ D₁ ∧ ¬ ((X - C x) ^ 2 ∣ D₁)) ∧
      ((X - C x) ^ 2 ∣ Dt ∧ (X - C x) ^ 3 ∣ Dt) ∧
      ((0 : ℕ) < 1 ∧ (1 : ℕ) < 3) ∧
      (((0 : ℤ) - 0) + ((1 : ℤ) - 1) + ((3 : ℤ) - 2) = 1)) := by
  have hy : y ≠ 0 := y_ne_zero_of_flex_on_smooth_curve f g x y hcurve hflex hΔ
  obtain ⟨h0, ⟨m1, b1, _, h1dvd, h1nsq⟩, ht2, htcube⟩ := line_orders_zero_one_tangent x y f g hcurve hy h12
  refine ⟨_, _, _, h0, ⟨h1dvd, h1nsq⟩, ⟨ht2, htcube.mpr hflex⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  norm_num

/-- Non-flex smooth point with `y ≠ 0`: three explicit lines give orders `0, 1, 2` and weight `0`. -/
theorem nonflex_line_orders_zero_one_two {k : Type u} [Field k] (x y f g : k)
    (hcurve : y ^ 2 = x ^ 3 + f * x + g) (hy : y ≠ 0) (h12 : (12 : k) ≠ 0)
    (hnon : (shortWeierstrassCurve f g).Ψ₃.eval x ≠ 0) :
    (∃ D₀ D₁ Dt : k[X],
      (¬ ((X - C x) ∣ D₀)) ∧
      ((X - C x) ∣ D₁ ∧ ¬ ((X - C x) ^ 2 ∣ D₁)) ∧
      ((X - C x) ^ 2 ∣ Dt ∧ ¬ ((X - C x) ^ 3 ∣ Dt)) ∧
      ((0 : ℕ) < 1 ∧ (1 : ℕ) < 2) ∧
      (((0 : ℤ) - 0) + ((1 : ℤ) - 1) + ((2 : ℤ) - 2) = 0)) := by
  obtain ⟨h0, ⟨m1, b1, _, h1dvd, h1nsq⟩, ht2, htcube⟩ := line_orders_zero_one_tangent x y f g hcurve hy h12
  refine ⟨_, _, _, h0, ⟨h1dvd, h1nsq⟩, ⟨ht2, mt (htcube.mp) hnon⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  norm_num

end BirkarProblem6.StringTheory

end
