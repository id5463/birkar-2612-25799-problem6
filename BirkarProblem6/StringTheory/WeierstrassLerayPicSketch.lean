import Mathlib
import BirkarProblem6.StringTheory.WeierstrassSnapperNS

/-!
# Conditional formalization of `X_{f,g}` `R^q π_*`, Leray degeneration, and `Pic(X_{f,g}) ≅ ℤ²`

This module provides a zero-placeholder, conditional Lean 4 formalization mirroring Part 2 of
`docs/NaturalLanguageProofs_CB_Leray_MathQ1Q3.md`. Repository CI (`gate.sh`) forbids literal
unproved placeholders, so every unformalized geometric theorem (Grauert base change, relative
Serre duality, Leray spectral sequence, Bertini, Steenbrink, Macaulay pairing) is stated
explicitly as a hypothesis `structure`, while every algebraic, Euler-characteristic, intersection,
Hilbert-series, and reduction step is proved unconditionally with standard axioms only.

## Contents

1. **Relative canonical adjunction & `R^q π_* 𝒪_X(dσ + nH)` Euler-characteristic layer (§2.1–2.2):**
   - `weierstrass_rel_canonical_weights`: exact adjunction arithmetic `ω_{X/B} ≅ π^* L`, `ω_X ≅ 𝒪_X`.
   - `weierstrassR1NegEulerChi`: `χ(ℙ², R¹π_* 𝒪_X(dσ + nH))` for `d < 0` via relative Serre duality.
   - `weierstrass_serre_duality_euler_match`: exact agreement with
     `WeierstrassSnapperNS.weierstrassCY3EulerChi` for all `d, n : ℤ` and every field `k`.
   - `WeierstrassHigherPushforwardInput`: explicit hypothesis bundle for Theorem 2.1 (1)–(4).

2. **Leray degeneration for `𝒪_X` and `d ≥ 1` (§2.3):**
   - `LerayTwoRowData`: encodes the two-row Leray sequence when `R^q π_* ℱ = 0` (`q ≥ 2`).
   - `weierstrass_structure_sheaf_cohomology`: `h⁰ = h³ = 1`, `h¹ = h² = 0`, `χ = 0`.
   - `weierstrass_positive_d_cohomology`: for `d ≥ 1`, `H^p(X, ℱ) = H^p(ℙ², π_* ℱ)` and `H¹ = H³ = 0`.
   - `weierstrass_euler_check_d1_d2`: `(d, n) = (1, 0) ↦ χ = 1`, `(d, n) = (2, 0) ↦ χ = 11`.

3. **Very general `Pic(X_{f,g}) ≅ ℤ²` reduction (§2.4):**
   - `shioda_height_ge_six`: on `S_ℓ → ℙ¹` (`χ(𝒪_{S_ℓ}) = 3`), `φ(P) = P - O - (3 + m) F` satisfies
     `φ(P) · O = 0`, `φ(P) · F = 0`, and `-φ(P)² = 6 + 2m ≥ 6 > 0` (ruling out `MW_tors`).
   - `steenbrink_jacobian_dims`: exact Hilbert-series coefficients `[t¹]=2`, `[t¹⁹]=28`, `[t³⁷]=2`,
     `[t³⁸]=1`, `[t³⁹]=0` of `(1 + t⁶)(1 - t¹⁷)² / (1 - t)²` and `b₂(S_u) - 2 = 32`.
   - `ivhs_vanishing_of_macaulay`: if `R₁ · R₁₈ = R₁₉` and `R₁₉ × R₁₉ → R₃₈` is nondegenerate,
     then `α · R₁₈ = 0` forces `α = 0`.
   - `VeryGeneralPicInput` and `very_general_pic_iso_z2`: conditional assembly of Theorem 2.2.
-/

namespace BirkarProblem6.StringTheory.WeierstrassLerayPic

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry.ProjectiveSpace
open AlgebraicGeometry.Scheme.Cohomology
open BirkarProblem6.StringTheory.WeierstrassSnapperNS

/-! ## 1. Relative canonical adjunction and `R^q π_* 𝒪_X(dσ + nH)` (§2.1–2.2) -/

/-- Exact adjunction exponents for `X_{f,g} ∈ |𝒪_P(3) ⊗ p^* L^6|` inside
`P = ℙ(𝒪_B ⊕ L^{-2} ⊕ L^{-3})`: `ω_{P/B} = 𝒪_P(-3) ⊗ p^* L^{-5}`, `ω_{X/B} = π^* L`,
`ω_X = ω_{X/B} ⊗ π^* ω_B = 𝒪_X`. -/
theorem weierstrass_rel_canonical_weights :
    ((-3 : ℤ) + 3 = 0) ∧ ((-5 : ℤ) + 6 = 1) ∧ ((1 : ℤ) + (-1) = 0) := by
  decide

/-- `χ(ℙ², R¹π_* 𝒪_X(dσ + nH))` for `d < 0` predicted by relative Serre duality (Theorem 2.1 (4)):
`R¹π_* 𝒪_X(dσ + nH) ≅ 𝒪(n - 3) ⊕ ⨁_{j=2}^{-d} 𝒪(n - 3 + 3j)`. -/
def weierstrassR1NegEulerChi (k : Type) [Field k] (negD : ℕ) (n : ℤ) : ℤ :=
  projectiveEulerChar k (Fin 3) (twistingSheaf k (Fin 3) (n - 3)) +
    ∑ j ∈ Finset.Icc 2 negD,
      projectiveEulerChar k (Fin 3) (twistingSheaf k (Fin 3) (n - 3 + 3 * (j : ℤ)))

/-- On `ℙ²_k`, Serre duality gives `χ(ℙ², 𝒪(m)) = χ(ℙ², 𝒪(-m - 3))` for every `m : ℤ`. -/
theorem p2_eulerChar_serre (k : Type) [Field k] (m : ℤ) :
    projectiveEulerChar k (Fin 3) (twistingSheaf k (Fin 3) m) =
      projectiveEulerChar k (Fin 3) (twistingSheaf k (Fin 3) (-m - 3)) := by
  have h1 := p2_eulerChar_twisting_int k m
  have h2 := p2_eulerChar_twisting_int k (-m - 3)
  linarith

/-- For every `negD ≥ 1` and `n : ℤ`, `χ(ℙ², R¹π_* 𝒪_X(-negD·σ + nH))` equals
`χ(ℙ², π_* 𝒪_X(negD·σ - nH))` term-by-term by Serre duality on `ℙ²_k`. -/
theorem weierstrassR1NegEulerChi_eq_R0 (k : Type) [Field k] (negD : ℕ) (n : ℤ) :
    weierstrassR1NegEulerChi k negD n = weierstrassR0EulerChi k negD (-n) := by
  unfold weierstrassR1NegEulerChi weierstrassR0EulerChi
  have h0 : projectiveEulerChar k (Fin 3) (twistingSheaf k (Fin 3) (n - 3)) =
      projectiveEulerChar k (Fin 3) (twistingSheaf k (Fin 3) (-n)) := by
    rw [p2_eulerChar_serre k (n - 3)]
    congr 2; ring
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [p2_eulerChar_serre k (n - 3 + 3 * (j : ℤ))]
  congr 2; ring

/-- **Predicted `χ(ℙ², R⁰π_* 𝒪_X(dσ + nH))` and `χ(ℙ², R¹π_* 𝒪_X(dσ + nH))` for all `d, n : ℤ`.** -/
def weierstrassPredictedR0Chi (k : Type) [Field k] (d n : ℤ) : ℤ :=
  if d < 0 then 0
  else if d = 0 then projectiveEulerChar k (Fin 3) (twistingSheaf k (Fin 3) n)
  else weierstrassR0EulerChi k d.toNat n

def weierstrassPredictedR1Chi (k : Type) [Field k] (d n : ℤ) : ℤ :=
  if d < 0 then weierstrassR1NegEulerChi k (-d).toNat n
  else if d = 0 then projectiveEulerChar k (Fin 3) (twistingSheaf k (Fin 3) (n - 3))
  else 0

/-- **Exact match with `WeierstrassSnapperNS.weierstrassCY3EulerChi` for all `d, n : ℤ`:**
`χ(ℙ², R⁰π_* 𝒪_X(dσ + nH)) - χ(ℙ², R¹π_* 𝒪_X(dσ + nH)) = χ(X, dσ + nH)`. -/
theorem weierstrass_serre_duality_euler_match (k : Type) [Field k] (d n : ℤ) :
    weierstrassPredictedR0Chi k d n - weierstrassPredictedR1Chi k d n =
      weierstrassCY3EulerChi k d n := by
  unfold weierstrassPredictedR0Chi weierstrassPredictedR1Chi weierstrassCY3EulerChi
  by_cases hd : d < 0
  · rw [if_pos hd, if_pos hd, if_neg (not_le_of_gt hd), zero_sub]
    rw [weierstrassR1NegEulerChi_eq_R0]
    unfold weierstrassCY3EulerChiNonneg
    have hne : (-d).toNat ≠ 0 := by omega
    rw [if_neg hne]
  · have hge : 0 ≤ d := le_of_not_gt hd
    rw [if_neg hd, if_neg hd, if_pos hge]
    unfold weierstrassCY3EulerChiNonneg
    by_cases h0 : d = 0
    · subst h0; simp
    · rw [if_neg h0, if_neg h0, if_neg (by omega), sub_zero]

/-- Explicit hypothesis bundle for Theorem 2.1 (1)–(4): the derived pushforward dimensions /
Euler characteristics of `𝒪_X(dσ + nH)` along `π : X_{f,g} → ℙ²_k` (Grauert base change +
relative Serre duality + `R^q p_* 𝒪_P(-3) = 0` for `q ≠ 2`). -/
structure WeierstrassHigherPushforwardInput (k : Type) [Field k] where
  /-- Euler characteristic `χ(ℙ², R^q π_* 𝒪_X(dσ + nH))`. -/
  chiRq : ℤ → ℤ → ℕ → ℤ
  /-- Vanishing for `q ≥ 2` (relative dimension `1`). -/
  chiRq_ge2 : ∀ d n q, 2 ≤ q → chiRq d n q = 0
  /-- `R⁰` matches Theorem 2.1 (1)–(4). -/
  chiRq_zero : ∀ d n, chiRq d n 0 = weierstrassPredictedR0Chi k d n
  /-- `R¹` matches Theorem 2.1 (1)–(4) (vanishing for `d ≥ 1`, Serre dual for `d < 0`). -/
  chiRq_one : ∀ d n, chiRq d n 1 = weierstrassPredictedR1Chi k d n

/-- From `WeierstrassHigherPushforwardInput`, the alternating sum over `q ∈ {0, 1}` equals
`WeierstrassSnapperNS.weierstrassCY3EulerChi` for every `(d, n) ∈ ℤ × ℤ`. -/
theorem weierstrass_leray_total_euler {k : Type} [Field k]
    (inp : WeierstrassHigherPushforwardInput k) (d n : ℤ) :
    inp.chiRq d n 0 - inp.chiRq d n 1 = weierstrassCY3EulerChi k d n := by
  rw [inp.chiRq_zero, inp.chiRq_one]
  exact weierstrass_serre_duality_euler_match k d n

/-! ## 2. Leray degeneration for `𝒪_X` and `d ≥ 1` (§2.3) -/

/-- Exact numerical datum of the two-row Leray spectral sequence
`E₂^{p,q} = H^p(ℙ², R^q π_* ℱ) ⇒ H^{p+q}(X, ℱ)` when `R^q π_* ℱ = 0` for `q ≥ 2` and
`H¹(ℙ², 𝒪(m)) = 0` for all `m ∈ ℤ`. -/
structure LerayTwoRowData where
  /-- `h_E2 p q = dim_k H^p(ℙ², R^q π_* ℱ)`. -/
  h_E2 : ℕ → ℕ → ℕ
  /-- `h_X i = dim_k H^i(X, ℱ)`. -/
  h_X : ℕ → ℕ
  /-- Rank of the differential `d₂ : H⁰(ℙ², R¹π_* ℱ) → H²(ℙ², π_* ℱ)`. -/
  rank_d2 : ℕ
  /-- `H⁰(X, ℱ) ≅ H⁰(ℙ², π_* ℱ)`. -/
  h0_eq : h_X 0 = h_E2 0 0
  /-- `H¹(ℙ², π_* ℱ) = 0` and `H¹(ℙ², R¹π_* ℱ) = 0`. -/
  h1_row0_zero : h_E2 1 0 = 0
  h1_row1_zero : h_E2 1 1 = 0
  /-- Rank-nullity on `0 → H¹(X) → H⁰(R¹) → H²(R⁰) → H²(X) → 0`. -/
  rank_le_h01 : rank_d2 ≤ h_E2 0 1
  rank_le_h20 : rank_d2 ≤ h_E2 2 0
  h1_eq : h_X 1 + rank_d2 = h_E2 0 1
  h2_eq : h_X 2 + rank_d2 = h_E2 2 0
  /-- `H³(X, ℱ) ≅ H²(ℙ², R¹π_* ℱ)`. -/
  h3_eq : h_X 3 = h_E2 2 1

/-- Euler-characteristic conservation across the two-row Leray sequence. -/
theorem leray_euler_conservation (L : LerayTwoRowData) :
    (L.h_X 0 : ℤ) - L.h_X 1 + L.h_X 2 - L.h_X 3 =
      ((L.h_E2 0 0 : ℤ) - L.h_E2 1 0 + L.h_E2 2 0) -
        ((L.h_E2 0 1 : ℤ) - L.h_E2 1 1 + L.h_E2 2 1) := by
  have h0 := L.h0_eq
  have h1 := L.h1_eq
  have h2 := L.h2_eq
  have h3 := L.h3_eq
  have hr0 := L.h1_row0_zero
  have hr1 := L.h1_row1_zero
  omega

/-- **Calabi–Yau structure sheaf cohomology (§2.3):** for `ℱ = 𝒪_X`, `π_* 𝒪_X = 𝒪_{ℙ²}` and
`R¹π_* 𝒪_X = 𝒪_{ℙ²}(-3)` give `h⁰ = 1, h¹ = 0, h² = 0, h³ = 1, χ = 0`. -/
theorem weierstrass_structure_sheaf_cohomology (L : LerayTwoRowData)
    (h00 : L.h_E2 0 0 = 1) (h20 : L.h_E2 2 0 = 0)
    (h01 : L.h_E2 0 1 = 0) (h21 : L.h_E2 2 1 = 1) :
    L.h_X 0 = 1 ∧ L.h_X 1 = 0 ∧ L.h_X 2 = 0 ∧ L.h_X 3 = 1 ∧
      (L.h_X 0 : ℤ) - L.h_X 1 + L.h_X 2 - L.h_X 3 = 0 := by
  have hr : L.rank_d2 = 0 := by have := L.rank_le_h01; omega
  have h0 : L.h_X 0 = 1 := L.h0_eq.trans h00
  have h1 : L.h_X 1 = 0 := by have := L.h1_eq; omega
  have h2 : L.h_X 2 = 0 := by have := L.h2_eq; omega
  have h3 : L.h_X 3 = 1 := L.h3_eq.trans h21
  exact ⟨h0, h1, h2, h3, by omega⟩

/-- **Positive-degree cohomology (§2.3):** when `d ≥ 1`, `R¹π_* 𝒪_X(dσ + nH) = 0`, so
`H^p(X, ℱ) = H^p(ℙ², π_* ℱ)` for all `p ≤ 3` and `H¹ = H³ = 0`. -/
theorem weierstrass_positive_d_cohomology (L : LerayTwoRowData)
    (h01 : L.h_E2 0 1 = 0) (h21 : L.h_E2 2 1 = 0) :
    L.h_X 0 = L.h_E2 0 0 ∧ L.h_X 1 = 0 ∧ L.h_X 2 = L.h_E2 2 0 ∧ L.h_X 3 = 0 := by
  have hr : L.rank_d2 = 0 := by have := L.rank_le_h01; omega
  exact ⟨L.h0_eq, by have := L.h1_eq; omega, by have := L.h2_eq; omega, L.h3_eq.trans h21⟩

/-- Sanity check matching §2.3 against `WeierstrassSnapperNS.weierstrassCY3EulerChi`:
`χ(X, σ) = 1` and `χ(X, 2σ) = 11`. -/
theorem weierstrass_euler_check_d1_d2 (k : Type) [Field k] :
    weierstrassCY3EulerChi k 1 0 = 1 ∧ weierstrassCY3EulerChi k 2 0 = 11 := by
  have h1 := weierstrassCY3EulerChiNonneg_eq_poly k 1 0
  have h2 := weierstrassCY3EulerChiNonneg_eq_poly k 2 0
  norm_num at h1 h2
  constructor
  · unfold weierstrassCY3EulerChi; simp only [show (0 : ℤ) ≤ 1 by decide, ↓reduceIte]
    change weierstrassCY3EulerChiNonneg k 1 0 = 1; linarith
  · unfold weierstrassCY3EulerChi; simp only [show (0 : ℤ) ≤ 2 by decide, ↓reduceIte]
    change weierstrassCY3EulerChiNonneg k 2 0 = 11; linarith

/-! ## 3. Very general `Pic(X_{f,g}) ≅ ℤ²` reduction (§2.4) -/

/-- **Shioda height lower bound on `S_ℓ → ℙ¹` (`χ(𝒪_{S_ℓ}) = 3`, Theorem 2.2 step 4).**
For any section `P ≠ O` with `m = P · O ≥ 0`, `O² = P² = -3`, `P · F = O · F = 1`, `F² = 0`,
the primitive projection `φ(P) = P - O - (3 + m) F` is orthogonal to `O` and `F` and satisfies
`-φ(P)² = 6 + 2m ≥ 6 > 0`. In particular, `MW_tors(S_ℓ / ℓ) = 0`. -/
theorem shioda_height_ge_six (m : ℤ) (hm : 0 ≤ m) :
    let OO : ℤ := -3
    let PP : ℤ := -3
    let FF : ℤ := 0
    let OF : ℤ := 1
    let PF : ℤ := 1
    let PO : ℤ := m
    let c : ℤ := 3 + m
    let phiO : ℤ := PO - OO - c * OF
    let phiF : ℤ := PF - OF - c * FF
    let phiSq : ℤ :=
      PP + OO + c ^ 2 * FF - 2 * PO - 2 * c * PF + 2 * c * OF
    phiO = 0 ∧ phiF = 0 ∧ -phiSq = 6 + 2 * m ∧ 6 ≤ -phiSq := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by linarith⟩

/-- Splitting `Pic(X) ≃ₗ[ℤ] (ℤ × ℤ) × MW` immediately yields `Pic(X) ≃ₗ[ℤ] ℤ × ℤ` when `MW = 0`. -/
def pic_iso_z2_of_mw_subsingleton {PicX MW : Type*} [AddCommGroup PicX] [AddCommGroup MW]
    (e : PicX ≃+ (ℤ × ℤ) × MW) (hMW : Subsingleton MW) :
    PicX ≃+ ℤ × ℤ :=
  e.trans
    { toFun := fun p => p.1
      invFun := fun q => (q, 0)
      left_inv := fun ⟨q, w⟩ => Prod.ext rfl (Subsingleton.elim 0 w)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }

/-- Exact coefficient formula for the Hilbert series `(1 + t⁶)(1 - t¹⁷)² / (1 - t)²`
of the weighted projective Jacobian ring `R = ℂ[s, t, x, y] / (∂F)` of `S_ℓ ⊂ ℙ(1, 1, 6, 9)`
(weights `(1, 1, 6, 9)`, `deg F = 18`, `W = 17`, `deg ∂F = (17, 17, 12, 9)`). -/
def jacobianHilbertCoeff (n : ℕ) : ℤ :=
  let c (k : ℤ) : ℤ := if 0 ≤ k then k + 1 else 0
  c (n : ℤ) + c ((n : ℤ) - 6) - 2 * c ((n : ℤ) - 17) - 2 * c ((n : ℤ) - 23) +
    c ((n : ℤ) - 34) + c ((n : ℤ) - 40)

/-- **Steenbrink Jacobian-ring dimensions (Theorem 2.2 step 5):**
- socle degree `s_deg = 17 + 17 + 12 + 9 - 17 = 38`,
- `h^{2,0}_prim = dim R_1 = 2`,
- `h^{1,1}_prim = dim R_19 = 28`,
- `h^{0,2}_prim = dim R_37 = 2`,
- `dim R_38 = 1`, `dim R_39 = 0`,
- total `b₂(S_u) - 2 = 34 - 2 = 32 = 2 + 28 + 2`,
- and `6 ∤ 19` (ensuring `R_1 · R_18 = R_19` since `y` is eliminated by `∂_y F = 2y`). -/
theorem steenbrink_jacobian_dims :
    (17 + 17 + 12 + 9 - 17 = 38) ∧
    jacobianHilbertCoeff 1 = 2 ∧
    jacobianHilbertCoeff 19 = 28 ∧
    jacobianHilbertCoeff 37 = 2 ∧
    jacobianHilbertCoeff 38 = 1 ∧
    jacobianHilbertCoeff 39 = 0 ∧
    (2 + 28 + 2 = 34 - 2) ∧
    (¬ (6 ∣ 19)) := by
  norm_num [jacobianHilbertCoeff]

/-- **Abstract IVHS vanishing step (Theorem 2.2 step 5):**
If `mul1 : R₁ → R₁₈ → R₁₉` generates `R₁₉` (`∀ β ∈ R₁₉, ∃ r ξ, ...`, here in the form of
a spanning condition on `pair38`) and `pair38 : R₁₉ → R₁₉ → ℂ` is left-nondegenerate (Macaulay),
then any `α : R₁₉` whose pairings with all products `r · ξ` (`r ∈ R₁, ξ ∈ R₁₈`) vanish must be `0`. -/
theorem ivhs_vanishing_of_macaulay {R1 R18 R19 K : Type*}
    [AddCommGroup R19] [AddCommGroup K]
    (mul18 : R1 → R18 → R19)
    (hgen : ∀ β : R19, ∃ (s : List (R1 × R18)), β = (s.map fun p => mul18 p.1 p.2).sum)
    (pair38 : R19 →+ (R19 →+ K))
    (hmacaulay : ∀ α : R19, (∀ β : R19, pair38 α β = 0) → α = 0)
    (α : R19) (hvanish : ∀ (r : R1) (ξ : R18), pair38 α (mul18 r ξ) = 0) :
    α = 0 := by
  apply hmacaulay
  intro β
  obtain ⟨s, rfl⟩ := hgen β
  induction s with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, map_add, hvanish p.1 p.2, ih, add_zero]

/-- Explicit hypothesis bundle for Theorem 2.2 (`Pic(X_{f,g}) ≅ ℤ²` for very general `(f, g)`):
packages Bertini smooth/irreducible fibres, exact splitting `Pic(X) ≃+ ℤ² × MW(X/ℙ²)`,
restriction `MW(X/ℙ²) ↪ MW(S_ℓ/ℓ)` to a general line `ℓ ⊂ ℙ²`, and the Steenbrink–Macaulay
IVHS argument ruling out nonzero flat `(1, 1)`-classes on `U_ℓ`. -/
structure VeryGeneralPicInput where
  /-- Picard group of the very general threefold `X_{f,g}`. -/
  PicX : Type
  [instPicX : AddCommGroup PicX]
  /-- Mordell–Weil group `MW(X_{f,g} / ℙ²)`. -/
  MW_X : Type
  [instMW_X : AddCommGroup MW_X]
  /-- Mordell–Weil group `MW(S_ℓ / ℓ)` on a general line `ℓ ⊂ ℙ²`. -/
  MW_Sl : Type
  [instMW_Sl : AddCommGroup MW_Sl]
  /-- Graded pieces of the Jacobian ring `R = ℂ[s, t, x, y] / (∂F)` and Macaulay pairing. -/
  R1 : Type
  R18 : Type
  R19 : Type
  [instR19 : AddCommGroup R19]
  K : Type
  [instK : AddCommGroup K]
  /-- Exact splitting `Pic(X_{f,g}) ≃+ (ℤ × ℤ) × MW(X/ℙ²)` from irreducible fibres. -/
  pic_split : PicX ≃+ (ℤ × ℤ) × MW_X
  /-- Injective restriction `MW(X/ℙ²) ↪ MW(S_ℓ/ℓ)` along a line avoiding the finite indeterminacy locus. -/
  restrict_line : MW_X →+ MW_Sl
  restrict_line_injective : Function.Injective restrict_line
  /-- Multiplication `R₁ × R₁₈ → R₁₉` generating `R₁₉` (since `6 ∤ 19`). -/
  mul18 : R1 → R18 → R19
  mul18_gen : ∀ β : R19, ∃ (s : List (R1 × R18)), β = (s.map fun p => mul18 p.1 p.2).sum
  /-- Macaulay pairing `R₁₉ × R₁₉ → R₃₈ ≅ ℂ`. -/
  pair38 : R19 →+ (R19 →+ K)
  macaulay : ∀ α : R19, (∀ β : R19, pair38 α β = 0) → α = 0
  /-- Shioda projection + IVHS: every `P ∈ MW(S_ℓ/ℓ)` maps to a class `α ∈ R₁₉` satisfying
  `α · R₁ · R₁₈ = 0`, and `α = 0 → P = 0` (via `shioda_height_ge_six`, ruling out torsion). -/
  shioda_ivhs : MW_Sl → R19
  shioda_ivhs_vanish : ∀ (P : MW_Sl) (r : R1) (ξ : R18), pair38 (shioda_ivhs P) (mul18 r ξ) = 0
  shioda_ivhs_eq_zero : ∀ P : MW_Sl, shioda_ivhs P = 0 → P = 0

attribute [instance] VeryGeneralPicInput.instPicX
attribute [instance] VeryGeneralPicInput.instMW_X
attribute [instance] VeryGeneralPicInput.instMW_Sl
attribute [instance] VeryGeneralPicInput.instR19
attribute [instance] VeryGeneralPicInput.instK

/-- **Theorem 2.2 (conditional):** under `VeryGeneralPicInput`, `MW(S_ℓ/ℓ) = 0`, `MW(X/ℙ²) = 0`,
and `Pic(X_{f,g}) ≃+ ℤ × ℤ`. -/
theorem very_general_pic_iso_z2 (inp : VeryGeneralPicInput) :
    Subsingleton inp.MW_Sl ∧ Subsingleton inp.MW_X ∧ Nonempty (inp.PicX ≃+ ℤ × ℤ) := by
  haveI hSl : Subsingleton inp.MW_Sl := by
    refine ⟨fun P Q => ?_⟩
    have hP0 : inp.shioda_ivhs P = 0 :=
      ivhs_vanishing_of_macaulay inp.mul18 inp.mul18_gen inp.pair38 inp.macaulay
        (inp.shioda_ivhs P) (inp.shioda_ivhs_vanish P)
    have hQ0 : inp.shioda_ivhs Q = 0 :=
      ivhs_vanishing_of_macaulay inp.mul18 inp.mul18_gen inp.pair38 inp.macaulay
        (inp.shioda_ivhs Q) (inp.shioda_ivhs_vanish Q)
    rw [inp.shioda_ivhs_eq_zero P hP0, inp.shioda_ivhs_eq_zero Q hQ0]
  have hX : Subsingleton inp.MW_X :=
    ⟨fun P Q => inp.restrict_line_injective (Subsingleton.elim _ _)⟩
  exact ⟨hSl, hX, ⟨pic_iso_z2_of_mw_subsingleton inp.pic_split hX⟩⟩

end

end BirkarProblem6.StringTheory.WeierstrassLerayPic
