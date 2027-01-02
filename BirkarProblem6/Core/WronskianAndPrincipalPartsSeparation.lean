import Mathlib
import BirkarProblem6.Core.VariableChangeAndJetSeparation
import BirkarProblem6.Rules.PrincipalPartsAndForms
import BirkarProblem6.StringTheory.WeierstrassJetWronskian

/-!
# Separation of Affine Base Rules from the Second-Jet Wronskian `R₂` and Higher Jet Determinants

Complements `BirkarProblem6.Core.VariableChangeAndJetSeparation` (which separated every nonzero
affine polynomial rule `affinePolyRule P` from the `m`-jet presentation ideal `Fitt₀ = ⊥`) with
two deeper structural separations:

1. **Second-jet Wronskian `R₂` (`scaledSecondJetMatrix` / `Ψ₃`) equivariance and universal
   separation (`Ψ₃_shortScale_equivariant`, `every_nonzero_affine_rule_separated_from_R2`)**:
   - Under Mathlib's `shortScale u = ⟨u⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange R`
     (`(x, y, f, g) ↦ (u² x, u³ y, u⁴ f, u⁶ g)`), both `Ψ₃` and `det (scaledSecondJetMatrix ...)`
     transform strictly equivariantly of weight `8`:
     `det (scaledSecondJetMatrix (u⁴ f) (u⁶ g) (u² x) (u³ y)) = u⁸ * det (scaledSecondJetMatrix f g x y)`.
   - Over `AlgebraicClosure ℚ`, **every** nonzero base-only polynomial rule `affinePolyRule P`
     (`P ∈ ℤ[X₀, X₁]`, `P ≠ 0`) is separated as a principal ideal from the second-jet Wronskian
     rule `R₂` on a **smooth** curve `(f, g) ∈ ℤ²` (`Δ(f, g) ≠ 0`) at a flex point `(x₀, y₀)` on
     the curve (`det M₂ = 2 Ψ₃(x₀) = 0` while `P(f, g) ≠ 0`).
   - Moreover, **every** nonzero base-only rule `P(f, g)` is fiberwise constant and therefore cannot
     match `R₂`'s non-constant principal ideal along a single smooth curve `y² = x³ + 1`
     (`(0, 1)` gives `⊥`, `(2, 3)` gives `⟨144⟩`).
2. **Pairwise distinctness of jet-order determinant weight pairs (`det_principalParts_rank1`)**:
   - On a smooth curve (`d = 1`), the closed forms `r 1 m = m + 1` and `c 1 m = m * (m + 1) / 2`
     yield `2 * c 1 m = m * r 1 m`, so the slope `c 1 m / r 1 m = m / 2` is strictly increasing in
     `m` and separates all jet orders `m₁ ≠ m₂` as well as separating every `m ≥ 1` from every
     `K_X`-free `(4, 6)`-equivariant scalar rule (whose `K_X`-weight is `0`).
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Core.WronskianAndPrincipalPartsSeparation

open BirkarProblem6.Rules
open BirkarProblem6.StringTheory
open BirkarProblem6.Core.AffineRuleFamily
open BirkarProblem6.Core.VariableChangeAndJetSeparation

/-! ## 1. Weight-`8` equivariance of `Ψ₃` and `det (scaledSecondJetMatrix)` -/

/-- The short-form third division polynomial `Ψ₃(x; f, g) = 3 x⁴ + 6 f x² + 12 g x - f²` is
`(2, 4, 6)`-weighted homogeneous of weight `8` under `shortScale u`. -/
theorem Ψ₃_shortScale_equivariant {R : Type*} [CommRing R] (u : Rˣ) (f g x : R) :
    (shortWeierstrassCurve ((u : R) ^ 4 * f) ((u : R) ^ 6 * g)).Ψ₃.eval ((u : R) ^ 2 * x) =
      (u : R) ^ 8 * (shortWeierstrassCurve f g).Ψ₃.eval x := by
  rw [eval_Ψ₃_shortWeierstrassCurve, eval_Ψ₃_shortWeierstrassCurve]
  ring

/-- The twice-scaled second-jet Wronskian determinant `det M₂` transforms with weight `8` under
`shortScale u` (`(x, y, f, g) ↦ (u² x, u³ y, u⁴ f, u⁶ g)`). -/
theorem det_scaledSecondJetMatrix_shortScale_equivariant {R : Type*} [CommRing R]
    (u : Rˣ) (f g x y : R) :
    (scaledSecondJetMatrix ((u : R) ^ 4 * f) ((u : R) ^ 6 * g)
      ((u : R) ^ 2 * x) ((u : R) ^ 3 * y)).det =
      (u : R) ^ 8 * (scaledSecondJetMatrix f g x y).det := by
  rw [det_scaledSecondJetMatrix, det_scaledSecondJetMatrix]
  ring

/-- Direct formulation via Mathlib's `WeierstrassCurve.VariableChange` action `shortScale u`. -/
theorem det_scaledSecondJetMatrix_variableChange {R : Type*} [CommRing R]
    (u : Rˣ) (f g x y : R) :
    let W := shortScale u • WeierstrassCurve.mk (0 : R) 0 0 f g
    (scaledSecondJetMatrix W.a₄ W.a₆ ((u : R) ^ 2 * x) ((u : R) ^ 3 * y)).det =
      (u : R) ^ 8 * (scaledSecondJetMatrix f g x y).det := by
  dsimp only
  rw [shortScale_smul_short]
  exact det_scaledSecondJetMatrix_shortScale_equivariant u f g x y

/-! ## 2. Universal separation of every nonzero base-only rule from `R₂` -/

/-- No constant principal ideal (in particular, no base-only rule evaluated on `(f, g) = (0, 1)`)
can simultaneously match `det (scaledSecondJetMatrix 0 1 x y)` at both `(0, 1)` and `(2, 3)`. -/
theorem not_const_ideal_eq_R2_on_unit_curve (c : ℤ) :
    ¬ (Ideal.span ({(scaledSecondJetMatrix (0 : ℤ) 1 0 1).det} : Set ℤ) = Ideal.span {c} ∧
       Ideal.span ({(scaledSecondJetMatrix (0 : ℤ) 1 2 3).det} : Set ℤ) = Ideal.span {c}) := by
  rintro ⟨h1, h2⟩
  have hd0 : (scaledSecondJetMatrix (0 : ℤ) 1 0 1).det = 0 := by
    rw [det_scaledSecondJetMatrix]; norm_num
  have hd1 : (scaledSecondJetMatrix (0 : ℤ) 1 2 3).det = 144 := by
    rw [det_scaledSecondJetMatrix]; norm_num
  rw [hd0] at h1
  rw [hd1] at h2
  have hc0 : c = 0 := by
    have hmem : c ∈ (⊥ : Ideal ℤ) := by
      rw [show (⊥ : Ideal ℤ) = Ideal.span {0} by simp, h1]
      exact Ideal.subset_span (Set.mem_singleton c)
    exact Ideal.mem_bot.mp hmem
  rw [hc0] at h2
  have hmem : (144 : ℤ) ∈ (⊥ : Ideal ℤ) := by
    rw [show (⊥ : Ideal ℤ) = Ideal.span {0} by simp, ← h2]
    exact Ideal.subset_span (Set.mem_singleton (144 : ℤ))
  rw [Ideal.mem_bot] at hmem
  norm_num at hmem

/-- **Universal separation of every nonzero affine polynomial rule from `R₂`**:
for every nonzero `P ∈ ℤ[X₀, X₁]`, there exists a smooth integer Weierstrass curve `(f, g) ∈ ℤ²`
(`Δ(f, g) ≠ 0`) and a flex point `(x₀, y₀)` on `y² = x³ + f x + g` over `AlgebraicClosure ℚ`
where `⟨det M₂⟩ = ⊥` while `⟨P(f, g)⟩ ≠ ⊥`. -/
theorem every_nonzero_affine_rule_separated_from_R2 {P : MvPolynomial (Fin 2) ℤ} (hP : P ≠ 0) :
    let K := AlgebraicClosure ℚ
    ∃ (f g : ℤ) (x₀ y₀ : K),
      weierstrassDiscriminant f g ≠ 0 ∧
      y₀ ^ 2 = x₀ ^ 3 + (f : K) * x₀ + (g : K) ∧
      Ideal.span ({(scaledSecondJetMatrix (f : K) (g : K) x₀ y₀).det} : Set K) ≠
        Ideal.span ({((MvPolynomial.eval₂ (Int.castRingHom ℤ) ![f, g] P : ℤ) : K)} : Set K) := by
  intro K
  obtain ⟨f, g, hΔ, hne⟩ := exists_smooth_int_eval_ne_zero hP
  let ψ : Polynomial K := (shortWeierstrassCurve (f : K) (g : K)).Ψ₃
  have hdeg : ψ.natDegree = 4 := by
    have hψ_eq : ψ = Polynomial.C (3 : K) * Polynomial.X ^ 4 +
        Polynomial.C (6 * (f : K)) * Polynomial.X ^ 2 +
        Polynomial.C (12 * (g : K)) * Polynomial.X - Polynomial.C ((f : K) ^ 2) := by
      rw [show ψ = (shortWeierstrassCurve (f : K) (g : K)).Ψ₃ from rfl,
        Ψ₃_shortWeierstrassCurve, ← map_ofNat Polynomial.C 3]
    rw [hψ_eq]
    have hlt1 : (Polynomial.C (6 * (f : K)) * Polynomial.X ^ 2 +
        Polynomial.C (12 * (g : K)) * Polynomial.X - Polynomial.C ((f : K) ^ 2)).natDegree < 4 := by
      refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ (by simp))
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (by simp)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (by simp)
    have h4 : (Polynomial.C (3 : K) * Polynomial.X ^ 4).natDegree = 4 := by
      rw [Polynomial.natDegree_C_mul (by norm_num : (3 : K) ≠ 0), Polynomial.natDegree_X_pow]
    rw [show Polynomial.C (3 : K) * Polynomial.X ^ 4 +
          Polynomial.C (6 * (f : K)) * Polynomial.X ^ 2 +
          Polynomial.C (12 * (g : K)) * Polynomial.X - Polynomial.C ((f : K) ^ 2) =
        Polynomial.C (3 : K) * Polynomial.X ^ 4 +
          (Polynomial.C (6 * (f : K)) * Polynomial.X ^ 2 +
            Polynomial.C (12 * (g : K)) * Polynomial.X - Polynomial.C ((f : K) ^ 2)) by ring]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h4]
  have hdeg_pos : 0 < ψ.degree := by
    rw [Polynomial.degree_eq_natDegree (by intro hz; rw [hz, Polynomial.natDegree_zero] at hdeg; omega),
      hdeg]
    decide
  obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root ψ (ne_of_gt hdeg_pos)
  let q : Polynomial K := Polynomial.X ^ 2 - Polynomial.C (x₀ ^ 3 + (f : K) * x₀ + (g : K))
  have hq_deg : q.degree ≠ 0 := by
    have : q.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C (by decide : 0 < 2) _
    rw [Polynomial.degree_eq_natDegree (by intro hz; rw [hz, Polynomial.natDegree_zero] at this; omega),
      this]
    decide
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root q hq_deg
  have hcurve : y₀ ^ 2 = x₀ ^ 3 + (f : K) * x₀ + (g : K) := by
    rw [Polynomial.IsRoot] at hy₀
    simp only [q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hy₀
    exact sub_eq_zero.mp hy₀
  have hdet0 : (scaledSecondJetMatrix (f : K) (g : K) x₀ y₀).det = 0 := by
    rw [det_scaledSecondJetMatrix_on_curve (f : K) (g : K) x₀ y₀ hcurve]
    change 2 * ψ.eval x₀ = 0
    rw [Polynomial.IsRoot.eq_zero hx₀, mul_zero]
  refine ⟨f, g, x₀, y₀, hΔ, hcurve, ?_⟩
  rw [hdet0]
  intro heq
  have hmem : ((MvPolynomial.eval₂ (Int.castRingHom ℤ) ![f, g] P : ℤ) : K) ∈ (⊥ : Ideal K) := by
    rw [show (⊥ : Ideal K) = Ideal.span {0} by simp, heq]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [Ideal.mem_bot] at hmem
  exact hne (Int.cast_eq_zero.mp hmem)

/-! ## 3. Pairwise distinctness of curve-level jet determinant weight pairs `P^m(L)` -/

/-- Exact closed form of the `L`-weight on a curve (`d = 1`): `r 1 m = m + 1`. -/
theorem r_one_dim (m : ℕ) : r 1 m = m + 1 := by
  rw [r, Nat.add_comm, Nat.choose_one_right]

/-- Exact closed form of the `K`-weight on a curve (`d = 1`): `2 * c 1 m = m * (m + 1)`. -/
theorem two_mul_c_one_dim (m : ℕ) : 2 * c 1 m = m * (m + 1) := by
  induction m with
  | zero => simp [c]
  | succ m ih =>
    rw [c_succ 1 m, mul_add, ih, Nat.choose_one_right]
    ring

/-- **Weight-slope identity for curve jet determinants**: `2 * c 1 m = m * r 1 m`. -/
theorem two_mul_c_eq_m_mul_r_one_dim (m : ℕ) : 2 * c 1 m = m * r 1 m := by
  rw [two_mul_c_one_dim, r_one_dim]

/-- **Pairwise distinctness of jet-order determinant weight pairs** on curves:
`(r 1 m₁, c 1 m₁) = (r 1 m₂, c 1 m₂) ↔ m₁ = m₂`. -/
theorem curve_jet_det_weights_injective {m₁ m₂ : ℕ}
    (h : (r 1 m₁, c 1 m₁) = (r 1 m₂, c 1 m₂)) : m₁ = m₂ := by
  have hr := congrArg Prod.fst h
  rw [r_one_dim, r_one_dim] at hr
  omega

/-- Every positive-order jet determinant `det P^m(L)` (`m ≥ 1`) has strictly positive
`K_X`-exponent `c 1 m > 0`, separating it from every `K_X`-free `(4, 6)`-equivariant scalar rule
(such as `discPoly`, `fTimesDiscPoly`, `gTimesDiscPoly`). -/
theorem curve_jet_det_K_weight_pos {m : ℕ} (hm : 1 ≤ m) : 0 < c 1 m := by
  have h := two_mul_c_one_dim m
  have : 0 < m * (m + 1) := Nat.mul_pos (by omega) (by omega)
  omega

/-- Even after rescaling to match slopes, distinct jet orders `m₁ ≠ m₂` have distinct
`K_X / L` slopes `c 1 m₁ / r 1 m₁ ≠ c 1 m₂ / r 1 m₂`. -/
theorem curve_jet_det_slope_injective {m₁ m₂ : ℕ}
    (h : (c 1 m₁ : ℚ) / (r 1 m₁ : ℚ) = (c 1 m₂ : ℚ) / (r 1 m₂ : ℚ)) : m₁ = m₂ := by
  have hr1 : (0 : ℚ) < (r 1 m₁ : ℚ) := by exact_mod_cast r_pos 1 m₁
  have hr2 : (0 : ℚ) < (r 1 m₂ : ℚ) := by exact_mod_cast r_pos 1 m₂
  have hs1 : (c 1 m₁ : ℚ) / (r 1 m₁ : ℚ) = (m₁ : ℚ) / 2 := by
    have hq : 2 * (c 1 m₁ : ℚ) = (m₁ : ℚ) * (r 1 m₁ : ℚ) := by
      exact_mod_cast two_mul_c_eq_m_mul_r_one_dim m₁
    field_simp [ne_of_gt hr1]
    linarith
  have hs2 : (c 1 m₂ : ℚ) / (r 1 m₂ : ℚ) = (m₂ : ℚ) / 2 := by
    have hq : 2 * (c 1 m₂ : ℚ) = (m₂ : ℚ) * (r 1 m₂ : ℚ) := by
      exact_mod_cast two_mul_c_eq_m_mul_r_one_dim m₂
    field_simp [ne_of_gt hr2]
    linarith
  rw [hs1, hs2] at h
  have : (m₁ : ℚ) = (m₂ : ℚ) := by linarith
  exact_mod_cast this

end BirkarProblem6.Core.WronskianAndPrincipalPartsSeparation
