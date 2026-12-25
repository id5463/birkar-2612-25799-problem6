import Mathlib
import BirkarProblem6.TensorGeometry.PlacedTensorPrice
import BirkarProblem6.TensorGeometry.PlacedTensor3D
import BirkarProblem6.TensorGeometry.MatrixAndHeightProof
import BirkarProblem6.UsageB.AdelicBoundsAndThresholds
import BirkarProblem6.UsageB.ExamplesAndSmithBridge
import BirkarProblem6.Rules.CokernelAndMinors
import BirkarProblem6.Rules.SmithNormalForm
import BirkarProblem6.Rules.FunctionFieldHeight
import BirkarProblem6.StringTheory.Weierstrass7Brane
import BirkarProblem6.StringTheory.WeierstrassDivisionPoly
import BirkarProblem6.StringTheory.WeierstrassHigherDimTangent
import BirkarProblem6.UsageB.BirkarProblem6Synthesis

/-!
# General DVR HMTC Bridge, Uniform Family Thresholds, Order-3 Tensors, and Codim-1 vs Codim-2 Separation (§8.5)

Formalizes the unconditionally provable components and honest hypothesis interfaces
for §8.5 ("一般（非 ℤ、非 k[t]）HMTC 桥、族上一致性与高余维推广") of
`birkar-problem6-paper/manuscript/main.tex` (lines 2118–2128):

1. **§1 — General DVR (including ramified DVRs, arbitrary residue characteristic) Smith/Fitting
   multiplicity & `diagLoss` derivative**:
   - `dvr_smith_maxMinorIdeal_and_mult`: for any `IsDiscreteValuationRing R`, uniformizer `ϖ`,
     and rectangular `q × (q + p)` matrix `M` admitting an explicit unit-scaled Smith presentation
     `U * M * V = diag(u_j) * smithRectMatrix ϖ a`, we have
     `maxMinorIdeal M = Ideal.span {ϖ ^ (∑ j, a j)}`, every generator `g` of `maxMinorIdeal M`
     has `emultiplicity ϖ g = ∑ j, a j`, and for every width `w > 0`,
     `HasDerivAt (diagLoss w (fun j => (a j : ℝ))) ((∑ j, (a j : ℝ)) / q) 0`.
   - `dvr_square_smith_det_mult_and_diagLoss_deriv`: square (`p = 0`) specialization tying
     `emultiplicity ϖ M.det` directly to `q * deriv (diagLoss w ...) 0`.
   - `dvr_exists_fitting_mult_and_diagLoss_deriv`: intrinsic version (no supplied Smith data!)
     for any `q × n` matrix over a DVR with a nonzero `q × q` minor, reusing
     `Rules.exists_snf_factors_of_nonzero_minor` and
     `IsDiscreteValuationRing.eq_unit_mul_pow_irreducible`.
   - `dvr_ramification_baseChange_compat`: under any ring homomorphism `φ : R →+* S` between DVRs
     with ramification index `e ≥ 1` (`φ ϖ_R = v * ϖ_S ^ e`, `v ∈ Sˣ`), Smith exponents transform
     by `a j ↦ e * a j`, `maxMinorIdeal (M.map φ) = Ideal.span {ϖ_S ^ (e * ∑ j, a j)}`, and the
     ramification-normalized multiplicity and `diagLoss` derivative are strictly preserved.
   - **Honest scope note**: this proves DVR-local Fitting multiplicity compatibility and
     `diagLoss` derivative equality; constructing a global relative Fitting sheaf whose zero
     scheme is a relative Mumford divisor over an arbitrary non-reduced base `S` remains open
     (current `CartierZeroDivisorObj` covers only relative effective Cartier divisors).

2. **§2 — Explicit `PriceInput` interface, uniform family threshold, & order-3 (`2×2×2`) tensor**:
   - **Transitive import audit of `openai/math` (`25d68c07`)**: a recursive import walk via
     `gh api` starting from `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Global`
     (`ColdPrice.exists_pf`) visited **60** `OAI.*` modules before hitting the 60-module cap
     (`0` fetch errors, with `≥ 10` additional unvisited `OAI.*` modules still queued, pulling in
     `Price.TensorHeight` with 21 direct `OAI.*` imports, `Transcendence.Tensor.Diagonal.*`,
     `Transcendence.Schanuel.*`, and `Transcendence.Arith.*`). Therefore this repository does
     **not** vendor `Price/Global.lean`; instead `PriceInput` and `UniformFamilyHeightBound` are
     defined as explicit, transparent `structure`/`Prop` interfaces (zero `sorry`, zero custom
     axioms), modeling `ColdPrice.exists_pf` / ATG Dec 14 Theorem 1.3 / Dec 11 Corollary 5.9.
   - `uniform_family_codim1_klt_threshold`: under `UniformFamilyHeightBound P H₀`, there is a
     **single** `t₀(q, b, β, H₀) > 0` valid simultaneously for the **entire family** (every
     member `x`, every place `p ∈ P.places x`, every `t ∈ [0, t₀)`). Note honestly that this
     controls codimension-1 multiplicities only — NOT full `klt`/`slc` or codimension-2 `δ₃ > 0`.
   - `sylvester_bounded_family_priceInput`: concrete inhabited `PriceInput` witness over
     bounded integer short Weierstrass cubics `|f|, |g| ≤ M`.
   - **Unconditional order-3 (`k = 3`) `2 × 2 × 2` tensor (`Fin 2 → Fin 2 → Fin 2 → R`)**:
     Cayley hyperdeterminant `cayleyHyperdet`, exact quadratic-discriminant identity
     `cayleyHyperdet_eq_disc`, full `S₃` permutation symmetry, full `GL₂(R)³` relative invariance
     (`(det g)^2`), sharp archimedean bound `2 * |cayleyHyperdet T| ≤ (frobSq3 T) ^ 2`,
     unconditional order-3 simultaneous comparison for every width `w > 0` and finite prime set `S`,
     the symmetric non-diagonal tensor `nondiagTensor3` (all three `2 × 4` flattenings have
     `maxMinorIdeal = ⊤`, yet `cayleyHyperdet = 5` detects `p = 5`!), and the diagonal tensor
     `diagTensor3 d₀ d₁` placed at unit equilateral triangle vertices (`W = 3/2` vs `W = 1`).

3. **§3 — Full finite-place coverage over `ℤ`, `rFoldIIstarG` Sylvester presentation, & `30H` vs `12H`**:
   - `mem_primeFactors_prod_of_exists_pos` & `int_matrix_all_primes_comparison` &
     `weierstrass_sylvester_all_primes_comparison`: proves `S₀ := (∏ j, d j).primeFactors` contains
     every prime of positive multiplicity, every prime outside `S₀` has `diagLoss = 0`, and the
     simultaneous-comparison bound holds for **every** finite set of primes `S : Finset ℕ`
     (closing the fixed-`S` vs all-codim-1-primes gap over `ℤ`).
   - `rFoldIIstarG_two_eq_map_iiStarTwoVarG`: links `WeierstrassHigherDimTangent.rFoldIIstarG 2 m`
     to `WeierstrassDivisionPoly.iiStarTwoVarG m`.
   - `iiStarSylvester`, `det_iiStarSylvester`, `maxMinorIdeal_iiStarSylvester`,
     `iiStarSylvester_slice_det` (reusing `WeierstrassDivisionPoly.weierstrass_rfold_IIstar_slice`),
     `iiStarSylvester_slice_poly_comparison` (reusing `BirkarProblem6Synthesis.weierstrass_sylvester_snf_comparison`
     and `Rules.functionField_snf_closed_point_comparison`), and
     `iiStar_threshold_vs_weighted_blowup` quantifying exact ratios between `12m + 10`, `12m + 12`,
     `30m + 25`, `30m + 30`, and the weighted-blowup denominator `72m + 60 = 12 * (6m + 5)`.
   - `presentation_slack_12H_vs_30H`: exact `12H` vs `30H` slack (`ratio = 2/5`), highlighting that
     comparison height `h(Φ)` is presentation-dependent rather than an intrinsic divisor height.

4. **§4 — Formal codimension-1 vs codimension-2 separation theorem**:
   - `iiStarTwoVar_irred_factors` & `emultiplicity_iiStarTwoVarDisc_le_ten`: in `ℚ[s, t]`,
     the discriminant `Δ_m = 27 s^{10} t^{10} (s + t^m)^2` has irreducible factors precisely
     (up to associates) `s` (mult `10`), `t` (mult `10`), and `s + t^m` (mult `2`) for **all** `m : ℕ`;
     hence every irreducible codimension-1 divisor has multiplicity `≤ 10` (independent of `m`!).
   - `codim1_cannot_imply_codim2_lct` & `codim1_lt_one_but_codim2_neg_at_one_twelfth`:
     for every `0 < t < 1/10` (e.g. `t = 1/12`), **all** codimension-1 coefficients `t * mult_p(Δ_m)`
     are strictly `< 1` uniformly for all `m : ℕ`, yet for every `t > 0` there exists `m ≥ 1` with
     weighted-blowup discrepancy `1 - (72m + 60) * t < 0` (reusing
     `WeierstrassHigherDimTangent.rFoldIIstar_weighted_and_discrepancy`).
     Thus codimension-1 HMTC multiplicity bounds **logically cannot** imply codimension-2
     `lct ≥ δ > 0` or full `klt`/`slc`.

All theorems are proved with zero `sorry`, zero `admit`, zero custom axioms (standard axioms only).
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.TensorGeometry

open scoped BigOperators Matrix Polynomial
open BirkarProblem6.Rules
open BirkarProblem6.UsageB
open BirkarProblem6.StringTheory

/-! ## §1. General DVR Smith / Fitting Multiplicity, `diagLoss` Derivative, and Ramification -/

/-- Lift a vector of ring units `u : Fin q → Rˣ` to a diagonal invertible matrix in `GL (Fin q) R`. -/
def diagGL {R : Type*} [CommRing R] {q : ℕ} (u : Fin q → Rˣ) : GL (Fin q) R where
  val := Matrix.diagonal fun i => (u i : R)
  inv := Matrix.diagonal fun i => ((u i)⁻¹ : Rˣ).val
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i : Fin q => (u i : R) * ((u i)⁻¹ : Rˣ).val) = fun _ => (1 : R) := by
      funext i; exact Units.mul_inv (u i)
    rw [h, Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i : Fin q => ((u i)⁻¹ : Rˣ).val * (u i : R)) = fun _ => (1 : R) := by
      funext i; exact Units.inv_mul (u i)
    rw [h, Matrix.diagonal_one]

/-- Map an invertible matrix `U ∈ GL (Fin q) R` along any ring homomorphism `φ : R →+* S`. -/
def mapGL {R S : Type*} [CommRing R] [CommRing S] {q : ℕ}
    (φ : R →+* S) (U : GL (Fin q) R) : GL (Fin q) S where
  val := U.val.map φ
  inv := U.inv.map φ
  val_inv := by
    rw [← Matrix.map_mul, U.val_inv]
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  inv_val := by
    rw [← Matrix.map_mul, U.inv_val]
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]

/-- Helper: associated elements have equal `emultiplicity` on the right. -/
private lemma emultiplicity_eq_of_associated_right {R : Type*} [CommRing R] {π x y : R}
    (h : Associated x y) : emultiplicity π x = emultiplicity π y :=
  emultiplicity_eq_emultiplicity_iff.mpr fun k => by
    constructor
    · intro hd
      obtain ⟨w, hw⟩ := h
      rw [← hw]
      exact dvd_mul_of_dvd_left hd _
    · intro hd
      obtain ⟨w, hw⟩ := h.symm
      rw [← hw]
      exact dvd_mul_of_dvd_left hd _

/-- Helper: in an integral domain, any generator of `Ideal.span {x}` has the same
`emultiplicity` as `x` with respect to any element `π`. -/
theorem emultiplicity_eq_of_span_eq {R : Type*} [CommRing R] [IsDomain R] {π g x : R}
    (hspan : Ideal.span ({g} : Set R) = Ideal.span ({x} : Set R)) :
    emultiplicity π g = emultiplicity π x :=
  emultiplicity_eq_of_associated_right (Ideal.span_singleton_eq_span_singleton.mp hspan)

/-- Helper: a product of unit-scaled uniformizer powers generates the ideal `⟨ϖ ^ ∑ a_j⟩`. -/
theorem span_prod_unit_mul_pow {R : Type*} [CommRing R] {q : ℕ}
    (ϖ : R) (u : Fin q → Rˣ) (a : Fin q → ℕ) :
    Ideal.span ({∏ j : Fin q, (u j : R) * ϖ ^ a j} : Set R) =
      Ideal.span ({ϖ ^ (∑ j : Fin q, a j)} : Set R) := by
  have hprod : ∏ j : Fin q, (u j : R) * ϖ ^ a j =
      ((∏ j : Fin q, u j : Rˣ) : R) * ϖ ^ (∑ j : Fin q, a j) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Units.coe_prod u Finset.univ]
  rw [hprod]
  exact Ideal.span_singleton_mul_left_unit (∏ j : Fin q, u j).isUnit _

/-- **General DVR rectangular Smith/Fitting multiplicity & `diagLoss` derivative theorem.**
Holds over any DVR `R` (including ramified DVRs and arbitrary residue characteristic `p ≥ 0`):
if `U * M * V = diag(u_j) * smithRectMatrix ϖ a`, then:
1. `maxMinorIdeal M = Ideal.span {ϖ ^ (∑ j, a j)}` (`Fitt₀(coker M)`);
2. every generator `g` of `maxMinorIdeal M` has `emultiplicity ϖ g = ∑ j, a j`;
3. for every positive width `w > 0`, `HasDerivAt (diagLoss w (fun j => (a j : ℝ))) ((∑ j, (a j : ℝ)) / q) 0`
   and `q * deriv (diagLoss w (fun j => (a j : ℝ))) 0 = ∑ j, a j` (exact width cancellation). -/
theorem dvr_smith_maxMinorIdeal_and_mult
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {q p : ℕ} (hq : 0 < q)
    {ϖ : R} (hϖ : Irreducible ϖ)
    (M : Matrix (Fin q) (Fin (q + p)) R)
    (U : GL (Fin q) R) (V : GL (Fin (q + p)) R)
    (u : Fin q → Rˣ) (a : Fin q → ℕ)
    (hUV : U.val * M * V.val = (diagGL u).val * smithRectMatrix (p := p) ϖ a) :
    maxMinorIdeal M = Ideal.span ({ϖ ^ (∑ j : Fin q, a j)} : Set R) ∧
    (∀ g : R, maxMinorIdeal M = Ideal.span ({g} : Set R) →
      emultiplicity ϖ g = ((∑ j : Fin q, a j : ℕ) : ℕ∞)) ∧
    (∀ w : ℝ, 0 < w →
      HasDerivAt (diagLoss w (fun j => (a j : ℝ))) ((∑ j : Fin q, (a j : ℝ)) / (q : ℝ)) 0 ∧
      (q : ℝ) * deriv (diagLoss w (fun j => (a j : ℝ))) 0 = ((∑ j : Fin q, a j : ℕ) : ℝ)) := by
  have hdiag_inv : (diagGL (fun i => (u i)⁻¹)).val * (diagGL u).val = 1 := by
    change Matrix.diagonal (fun i => ((u i)⁻¹ : Rˣ).val) *
      Matrix.diagonal (fun i => (u i : R)) = 1
    rw [Matrix.diagonal_mul_diagonal]
    have hf : (fun i : Fin q => ((u i)⁻¹ : Rˣ).val * (u i : R)) = fun _ => (1 : R) := by
      funext i; exact Units.inv_mul (u i)
    rw [hf, Matrix.diagonal_one]
  have h1 : (diagGL (fun i => (u i)⁻¹)).val * (U.val * M * V.val) =
      smithRectMatrix (p := p) ϖ a := by
    rw [hUV, ← Matrix.mul_assoc, hdiag_inv, Matrix.one_mul]
  have hcompat : (diagGL (fun i => (u i)⁻¹) * U).val * M =
      ((1 * 1 : Rˣ) : R) • (smithRectMatrix (p := p) ϖ a * V⁻¹.val) := by
    calc
      (diagGL (fun i => (u i)⁻¹) * U).val * M
          = ((diagGL (fun i => (u i)⁻¹)).val * (U.val * M)) * (V.val * V⁻¹.val) := by
              rw [Units.mul_inv, Matrix.mul_one, Units.val_mul, Matrix.mul_assoc]
      _ = ((diagGL (fun i => (u i)⁻¹)).val * (U.val * M * V.val)) * V⁻¹.val := by
              simp only [Matrix.mul_assoc]
      _ = smithRectMatrix (p := p) ϖ a * V⁻¹.val := by rw [h1]
      _ = ((1 * 1 : Rˣ) : R) • (smithRectMatrix (p := p) ϖ a * V⁻¹.val) := by simp
  have hmax : maxMinorIdeal M = Ideal.span ({ϖ ^ (∑ j : Fin q, a j)} : Set R) := by
    rw [maxMinorIdeal_eq_of_compat V⁻¹ (diagGL (fun i => (u i)⁻¹) * U) 1 1 hcompat,
        maxMinorIdeal_smithRectMatrix]
  refine ⟨hmax, ?_, ?_⟩
  · intro g hg
    rw [emultiplicity_eq_of_span_eq (hg.symm.trans hmax),
        emultiplicity_pow_self_of_prime hϖ.prime]
  · intro w hw
    have hd := diagLoss_hasDerivAt_zero hq hw (fun j => (a j : ℝ))
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    refine ⟨hd, ?_⟩
    rw [hd.deriv]
    field_simp [hq_pos.ne']
    push_cast
    rfl

/-- **Square DVR Smith presentation theorem**:
for `U * M * V = Matrix.diagonal (fun j => (u j : R) * ϖ ^ a j)` over any DVR `R`,
`maxMinorIdeal M = Ideal.span {ϖ ^ (∑ j, a j)}`, `emultiplicity ϖ M.det = ∑ j, a j`,
and `HasDerivAt (diagLoss w (fun j => (a j : ℝ))) (((emultiplicity ϖ M.det).toNat : ℝ) / q) 0`. -/
theorem dvr_square_smith_det_mult_and_diagLoss_deriv
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {q : ℕ} (hq : 0 < q)
    {ϖ : R} (hϖ : Irreducible ϖ)
    (M : Matrix (Fin q) (Fin q) R)
    (U V : GL (Fin q) R)
    (u : Fin q → Rˣ) (a : Fin q → ℕ)
    (hUV : U.val * M * V.val = Matrix.diagonal (fun j => (u j : R) * ϖ ^ a j)) :
    maxMinorIdeal M = Ideal.span ({ϖ ^ (∑ j : Fin q, a j)} : Set R) ∧
    emultiplicity ϖ M.det = ((∑ j : Fin q, a j : ℕ) : ℕ∞) ∧
    (∀ w : ℝ, 0 < w →
      HasDerivAt (diagLoss w (fun j => (a j : ℝ)))
        (((emultiplicity ϖ M.det).toNat : ℝ) / (q : ℝ)) 0) := by
  have hdiag : Matrix.diagonal (fun j : Fin q => (u j : R) * ϖ ^ a j) =
      (diagGL u).val * smithRectMatrix (p := 0) ϖ a := by
    ext i j
    simp only [diagGL, Matrix.diagonal_mul, Matrix.diagonal_apply, smithRectMatrix,
      show j.val < q by omega, ↓reduceDIte]
    by_cases hij : i = j
    · subst hij; simp
    · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, hv]
  have hmain := dvr_smith_maxMinorIdeal_and_mult (p := 0) hq hϖ M U V u a (hUV.trans hdiag)
  have hdet_mult : emultiplicity ϖ M.det = ((∑ j : Fin q, a j : ℕ) : ℕ∞) :=
    hmain.2.1 M.det (maxMinorIdeal_square M)
  refine ⟨hmain.1, hdet_mult, fun w hw => ?_⟩
  have hcast : ((emultiplicity ϖ M.det).toNat : ℝ) = ∑ j : Fin q, (a j : ℝ) := by
    rw [hdet_mult, ENat.toNat_natCast, Nat.cast_sum]
  rw [hcast]
  exact (hmain.2.2 w hw).1

/-- **Intrinsic DVR Fitting multiplicity & `diagLoss` derivative theorem (no supplied Smith data!)**:
for any DVR `R` (any residue characteristic, ramified or unramified), any uniformizer `ϖ : R`,
and any `q × n` matrix `M` (`q > 0`) admitting a nonzero `q × q` minor, there exist exponents
`a : Fin q → ℕ` such that:
1. `maxMinorIdeal M = Ideal.span {ϖ ^ (∑ j, a j)}`;
2. every generator `g` of `maxMinorIdeal M` has `emultiplicity ϖ g = ∑ j, a j`;
3. for every width `w > 0`, `HasDerivAt (diagLoss w (fun j => (a j : ℝ))) ((∑ j, (a j : ℝ)) / q) 0`. -/
theorem dvr_exists_fitting_mult_and_diagLoss_deriv
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {q n : ℕ} (hq : 0 < q)
    {ϖ : R} (hϖ : Irreducible ϖ)
    (M : Matrix (Fin q) (Fin n) R) (g : Fin q → Fin n)
    (hdet : (M.submatrix id g).det ≠ 0) :
    ∃ a : Fin q → ℕ,
      maxMinorIdeal M = Ideal.span ({ϖ ^ (∑ j : Fin q, a j)} : Set R) ∧
      (∀ gen : R, maxMinorIdeal M = Ideal.span ({gen} : Set R) →
        emultiplicity ϖ gen = ((∑ j : Fin q, a j : ℕ) : ℕ∞)) ∧
      (∀ w : ℝ, 0 < w →
        HasDerivAt (diagLoss w (fun j => (a j : ℝ))) ((∑ j : Fin q, (a j : ℝ)) / (q : ℝ)) 0) := by
  obtain ⟨f, hf_ne, hmax, _hdvd⟩ := exists_snf_factors_of_nonzero_minor M g hdet
  have hex : ∀ j : Fin q, ∃ (k : ℕ) (u : Rˣ), f j = (u : R) * ϖ ^ k :=
    fun j => IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hf_ne j) hϖ
  choose a u hua using hex
  have hf_eq : ∏ j : Fin q, f j = ∏ j : Fin q, (u j : R) * ϖ ^ a j :=
    Finset.prod_congr rfl fun j _ => hua j
  have hmax' : maxMinorIdeal M = Ideal.span ({ϖ ^ (∑ j : Fin q, a j)} : Set R) := by
    rw [hmax, hf_eq, span_prod_unit_mul_pow]
  refine ⟨a, hmax', ?_, fun w hw => diagLoss_hasDerivAt_zero hq hw (fun j => (a j : ℝ))⟩
  intro gen hgen
  rw [emultiplicity_eq_of_span_eq (hgen.symm.trans hmax'),
      emultiplicity_pow_self_of_prime hϖ.prime]

/-- **Ramification & base-change compatibility of DVR Smith/Fitting multiplicity and `diagLoss'(0)`.**
Let `φ : R →+* S` be a ring homomorphism between DVRs with uniformizers `ϖR`, `ϖS`,
ramification index `e ≥ 1`, and unit `v ∈ Sˣ` satisfying `φ ϖR = v * ϖS ^ e`.
Then:
1. `maxMinorIdeal (M.map φ) = Ideal.span {ϖS ^ (e * ∑ j, a j)}`;
2. every generator `genS` of `maxMinorIdeal (M.map φ)` has `emultiplicity ϖS genS = e * ∑ j, a j`;
3. the Smith presentation maps cleanly to `mapGL φ U * M.map φ * mapGL φ V = diag(u' j) * smithRectMatrix ϖS (e * a ·)`;
4. the ramification-normalized multiplicity `(e * ∑ a_j) / e = ∑ a_j` and normalized
   `diagLoss` derivative `deriv (diagLoss w (e * a)) 0 / e = deriv (diagLoss w a) 0` are
   strictly invariant! -/
theorem dvr_ramification_baseChange_compat
    {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    {q p : ℕ} (hq : 0 < q)
    (φ : R →+* S)
    {ϖR : R} (hϖR : Irreducible ϖR)
    {ϖS : S} (hϖS : Irreducible ϖS)
    {e : ℕ} (he : 1 ≤ e) (v : Sˣ)
    (hram : φ ϖR = (v : S) * ϖS ^ e)
    (M : Matrix (Fin q) (Fin (q + p)) R)
    (U : GL (Fin q) R) (V : GL (Fin (q + p)) R)
    (u : Fin q → Rˣ) (a : Fin q → ℕ)
    (hUV : U.val * M * V.val = (diagGL u).val * smithRectMatrix (p := p) ϖR a) :
    let uS : Fin q → Sˣ := fun j => Units.map φ.toMonoidHom (u j) * v ^ a j
    (mapGL φ U).val * M.map φ * (mapGL φ V).val =
        (diagGL uS).val * smithRectMatrix (p := p) ϖS (fun j => e * a j) ∧
    maxMinorIdeal (M.map φ) = Ideal.span ({ϖS ^ (e * ∑ j : Fin q, a j)} : Set S) ∧
    (∀ genS : S, maxMinorIdeal (M.map φ) = Ideal.span ({genS} : Set S) →
      emultiplicity ϖS genS = ((e * ∑ j : Fin q, a j : ℕ) : ℕ∞)) ∧
    (((e * ∑ j : Fin q, a j : ℕ) : ℝ) / (e : ℝ) = ((∑ j : Fin q, a j : ℕ) : ℝ)) ∧
    (∀ w : ℝ, 0 < w →
      deriv (diagLoss w (fun j => ((e * a j : ℕ) : ℝ))) 0 / (e : ℝ) =
        deriv (diagLoss w (fun j => (a j : ℝ))) 0) := by
  intro uS
  have he_pos : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
  have hUV_map : (mapGL φ U).val * M.map φ * (mapGL φ V).val =
      (diagGL uS).val * smithRectMatrix (p := p) ϖS (fun j => e * a j) := by
    have hLHS : (mapGL φ U).val * M.map φ * (mapGL φ V).val = (U.val * M * V.val).map φ := by
      change U.val.map φ * M.map φ * V.val.map φ = (U.val * M * V.val).map φ
      rw [← Matrix.map_mul, ← Matrix.map_mul]
    rw [hLHS, hUV]
    ext i j
    simp only [Matrix.map_apply, diagGL, Matrix.diagonal_mul, smithRectMatrix, uS]
    by_cases hj : j.val < q
    · simp only [hj, ↓reduceDIte]
      by_cases hij : i.val = j.val
      · simp only [hij, ↓reduceIte, map_mul, map_pow, hram, mul_pow, ← pow_mul,
          Units.val_mul, Units.coe_map, Units.val_pow_eq_pow_val]
        change φ (u i : R) * ((v : S) ^ a i * ϖS ^ (e * a i)) =
          φ (u i : R) * (v : S) ^ a i * ϖS ^ (e * a i)
        ring
      · simp [hij]
    · simp [hj]
  have hmainR := dvr_smith_maxMinorIdeal_and_mult hq hϖR M U V u a hUV
  have hmax_map : maxMinorIdeal (M.map φ) = Ideal.span ({ϖS ^ (e * ∑ j : Fin q, a j)} : Set S) := by
    rw [← maxMinorIdeal_map, hmainR.1, Ideal.map_span, Set.image_singleton, map_pow, hram,
        mul_pow, ← pow_mul]
    exact Ideal.span_singleton_mul_left_unit (v.isUnit.pow (∑ j : Fin q, a j)) _
  refine ⟨hUV_map, hmax_map, ?_, ?_, ?_⟩
  · intro genS hgenS
    rw [emultiplicity_eq_of_span_eq (hgenS.symm.trans hmax_map),
        emultiplicity_pow_self_of_prime hϖS.prime]
  · push_cast
    exact mul_div_cancel_left₀ _ he_pos.ne'
  · intro w hw
    rw [(diagLoss_hasDerivAt_zero hq hw (fun j => ((e * a j : ℕ) : ℝ))).deriv,
        (diagLoss_hasDerivAt_zero hq hw (fun j => (a j : ℝ))).deriv]
    have hsum : ∑ j : Fin q, ((e * a j : ℕ) : ℝ) = (e : ℝ) * ∑ j : Fin q, (a j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by push_cast; rfl
    rw [hsum]
    field_simp [he_pos.ne']

/-! ## §2. Explicit `PriceInput` Interface, Uniform Family Threshold, & Order-3 (`2×2×2`) Tensor

### Audit Note on `openai/math` (`25d68c07`) `Price/Global.lean`
A recursive BFS import walk via `gh api` starting from
`OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Global` (`ColdPrice.exists_pf`) visited **60**
transitive `OAI.*` modules (cap reached with `0` fetch errors and `≥ 10` unvisited `OAI.*` modules
still queued, pulling in `Price.TensorHeight` with 21 direct `OAI.*` imports,
`Transcendence.Tensor.Diagonal.*`, `Transcendence.Schanuel.*`, and `Transcendence.Arith.*`).
To avoid inflating CI build time with unrelated ERH/Schanuel code, this module models the
comparison input as an explicit Lean `structure` (`PriceInput`, zero `sorry`, zero custom axioms).
-/

/-- Explicit hypothesis interface capturing the simultaneous adelic / geometric comparison output
of `ColdPrice.exists_pf` (OpenAI `openai/math`), Dec 14 ATG Theorem 1.3, Dec 11 Corollary 5.9,
or a curve-base degree/height pairing across a family `Family` of presentations of rank `q`.

This is a **hypothesis bundle (`structure`)**, not an asserted axiom and not a proof of full
higher-codimension `klt`/`slc`. -/
structure PriceInput (Family Place : Type*) (q : ℕ) where
  /-- Finite set of places (codimension-1 divisors / primes) tracked for member `x`. -/
  places : Family → Finset Place
  /-- Nonnegative Smith / valuation exponents at each place `p ∈ places x`. -/
  exp : Family → Place → Fin q → ℝ
  exp_nonneg : ∀ x p, p ∈ places x → ∀ j, 0 ≤ exp x p j
  /-- Presentation-dependent comparison height `h(Φ_x) ≥ 0`. -/
  height : Family → ℝ
  height_nonneg : ∀ x, 0 ≤ height x
  /-- Geometric site width `w = W(S) > 0` (`1` for matrices, `3/2` for unit equilateral triangles). -/
  width : ℝ
  width_pos : 0 < width
  /-- Simultaneous comparison inequality across all `p ∈ places x` and all scales `λ > 0`. -/
  comparison : ∀ x (lam : ℝ), 0 < lam →
    ∑ p ∈ places x, diagLoss width (exp x p) lam ≤ lam * height x

/-- Extract `AdelicBoundsAndThresholds.SimultaneousComparisonBound` for any family member `x`. -/
def PriceInput.toSimultaneousComparisonBound {Family Place : Type*} {q : ℕ}
    (hq : 0 < q) (P : PriceInput Family Place q) (x : Family) :
    SimultaneousComparisonBound Place where
  places := P.places x
  loss := fun p lam => diagLoss P.width (P.exp x p) lam
  height := P.height x
  height_nonneg := P.height_nonneg x
  loss_nonneg := fun p hp _lam hlam =>
    diagLoss_nonneg hq P.width_pos (P.exp_nonneg x p hp) hlam.le
  sum_le := fun lam hlam => P.comparison x lam hlam

/-- Uniform family height bound depending only on fixed numerical data `Ξ` (`h(Φ_x) ≤ H₀`
for **every** member `x` of the family, not pointwise). -/
def UniformFamilyHeightBound {Family Place : Type*} {q : ℕ}
    (P : PriceInput Family Place q) (H₀ : ℝ) : Prop :=
  0 ≤ H₀ ∧ ∀ x : Family, P.height x ≤ H₀

/-- **Uniform family codimension-1 threshold theorem.**
Under `UniformFamilyHeightBound P H₀`, there exists a **single** threshold `t₀ > 0` depending
only on `(q, b, β, H₀)` such that for **every** member `x : Family`, **every** tracked place
`p ∈ P.places x`, and **every** `t ∈ [0, t₀)`:
- `multB x p + t * ((∑ j, P.exp x p j) + b * multB x p) < 1` (codimension-1 `< 1` bound), and
- the number of degenerating places (`1 ≤ ∑ j, P.exp x p j`) is at most `q * H₀`.

**Epistemic scope**: codimension-1 multiplicity control ONLY — does **not** prove full
`klt`/`slc` or codimension-2 `δ₃ > 0` (see §4 for a formal separation theorem). -/
theorem uniform_family_codim1_klt_threshold {Family Place : Type*} {q : ℕ}
    (hq : 0 < q) (P : PriceInput Family Place q) {H₀ b β : ℝ}
    (hU : UniformFamilyHeightBound P H₀)
    (hb : 0 ≤ b) (_hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hdenom : 0 < b * β + (q : ℝ) * H₀)
    (multB : Family → Place → ℝ)
    (hB_le : ∀ x p, p ∈ P.places x → multB x p ≤ β) :
    ∃ t₀ : ℝ,
      t₀ = (1 - β) / (b * β + (q : ℝ) * H₀) ∧
      0 < t₀ ∧
      (∀ x : Family, ∀ p ∈ P.places x, ∀ t : ℝ, 0 ≤ t → t < t₀ →
        multB x p + t * ((∑ j : Fin q, P.exp x p j) + b * multB x p) < 1) ∧
      (∀ x : Family,
        (((P.places x).filter fun p => (1 : ℝ) ≤ ∑ j : Fin q, P.exp x p j).card : ℝ) ≤
          (q : ℝ) * H₀) := by
  let t₀ : ℝ := (1 - β) / (b * β + (q : ℝ) * H₀)
  have ht₀_pos : 0 < t₀ := div_pos (sub_pos.mpr hβ1) hdenom
  have htot : ∀ x : Family, ∑ p ∈ P.places x, ∑ j : Fin q, P.exp x p j ≤ (q : ℝ) * H₀ := by
    intro x
    exact total_mult_le_of_width_comparison hq P.width_pos (P.places x) (P.exp x) H₀
      fun lam hlam => (P.comparison x lam hlam).trans (mul_le_mul_of_nonneg_left (hU.2 x) hlam.le)
  refine ⟨t₀, rfl, ht₀_pos, ?_, ?_⟩
  · intro x p hp t ht0 ht_lt
    have hD_le : ∑ j : Fin q, P.exp x p j ≤ (q : ℝ) * H₀ :=
      (Finset.single_le_sum
        (fun p' hp' => Finset.sum_nonneg fun j _ => P.exp_nonneg x p' hp' j) hp).trans (htot x)
    have hBp : multB x p ≤ β := hB_le x p hp
    have hstep : multB x p + t * ((∑ j : Fin q, P.exp x p j) + b * multB x p) ≤
        β + t * (b * β + (q : ℝ) * H₀) := by
      have htb : 0 ≤ t * b := mul_nonneg ht0 hb
      nlinarith
    have hmul : t * (b * β + (q : ℝ) * H₀) < 1 - β := (lt_div_iff₀ hdenom).mp ht_lt
    linarith
  · intro x
    let bad := (P.places x).filter fun p => (1 : ℝ) ≤ ∑ j : Fin q, P.exp x p j
    calc
      (bad.card : ℝ) = ∑ _p ∈ bad, (1 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ bad, ∑ j : Fin q, P.exp x p j :=
          Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
      _ ≤ ∑ p ∈ P.places x, ∑ j : Fin q, P.exp x p j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
            Finset.sum_nonneg fun j _ => P.exp_nonneg x p hp j
      _ ≤ (q : ℝ) * H₀ := htot x

/-- **Inhabitedness witness for `PriceInput` & `UniformFamilyHeightBound`**:
the family of all short Weierstrass cubics `y² = x³ + f x + g` over `ℤ` with `Δ(f, g) ≠ 0`
and bounded coefficients `|f| ≤ M`, `|g| ≤ M` (`M : ℕ`), with explicit height upper bound
`H₀ = Real.log (Real.sqrt (29 + 7 * M ^ 2))`. -/
theorem exists_bounded_weierstrass_priceInput (M : ℕ) :
    let Fam := { fg : ℤ × ℤ //
      weierstrassDiscriminant fg.1 fg.2 ≠ 0 ∧ |fg.1| ≤ (M : ℤ) ∧ |fg.2| ≤ (M : ℤ) }
    ∃ (P : PriceInput Fam ℕ 5),
      P.width = 1 ∧
      UniformFamilyHeightBound P (Real.log (Real.sqrt (29 + 7 * (M : ℝ) ^ 2))) := by
  intro Fam
  have hspec : ∀ x : Fam,
      ∃ d : Fin 5 → ℕ, (∀ j, 0 < d j) ∧
        (∏ j : Fin 5, d j) ∣ (sylvesterCubic x.1.1 x.1.2).det.natAbs := by
    intro x
    obtain ⟨d, hd, _hmax, hdvd⟩ :=
      exists_snf_factors_of_nonzero_minor (sylvesterCubic x.1.1 x.1.2) id
        (by rw [Matrix.submatrix_id_id, det_sylvesterCubic]; exact x.2.1)
    refine ⟨fun j => (d j).natAbs, fun j => Int.natAbs_pos.mpr (hd j), ?_⟩
    have hprod_eq : (∏ j : Fin 5, (d j).natAbs) = (∏ j : Fin 5, d j).natAbs := by
      induction (Finset.univ : Finset (Fin 5)) using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi, Int.natAbs_mul, ih]
    rw [hprod_eq]
    simpa [Matrix.submatrix_id_id] using Int.natAbs_dvd_natAbs.mpr (hdvd id)
  choose d hd_pos hdvd using hspec
  let H₀ : ℝ := Real.log (Real.sqrt (29 + 7 * (M : ℝ) ^ 2))
  have hH₀_nn : 0 ≤ H₀ := by
    apply Real.log_nonneg
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg (M : ℝ)])
  have hfrob_eq : ∀ x : Fam,
      frobeniusNormSq ((sylvesterCubic x.1.1 x.1.2).map (Int.castRingHom ℝ)) =
        29 + 5 * (x.1.1 : ℝ) ^ 2 + 2 * (x.1.2 : ℝ) ^ 2 := by
    intro x
    change ∑ i : Fin 5, ∑ j : Fin 5, ((sylvesterCubic x.1.1 x.1.2 i j : ℤ) : ℝ) ^ 2 = _
    simp [Fin.sum_univ_five, sylvesterCubic]
    ring
  have hfrob_le : ∀ x : Fam,
      frobeniusNormSq ((sylvesterCubic x.1.1 x.1.2).map (Int.castRingHom ℝ)) ≤
        29 + 7 * (M : ℝ) ^ 2 := by
    intro x
    have hf_sq : (x.1.1 : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
      have : |(x.1.1 : ℝ)| ≤ (M : ℝ) := by exact_mod_cast x.2.2.1
      nlinarith [abs_le.mp this]
    have hg_sq : (x.1.2 : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
      have : |(x.1.2 : ℝ)| ≤ (M : ℝ) := by exact_mod_cast x.2.2.2
      nlinarith [abs_le.mp this]
    rw [hfrob_eq x]
    linarith
  have hnorm_ge_one : ∀ x : Fam,
      (1 : ℝ) ≤ frobeniusNorm ((sylvesterCubic x.1.1 x.1.2).map (Int.castRingHom ℝ)) := by
    intro x
    unfold frobeniusNorm
    apply (Real.le_sqrt (by norm_num) (frobeniusNormSq_nonneg _)).mpr
    rw [hfrob_eq x]
    nlinarith [sq_nonneg (x.1.1 : ℝ), sq_nonneg (x.1.2 : ℝ)]
  let P : PriceInput Fam ℕ 5 := {
    places := fun x => (∏ j : Fin 5, d x j).primeFactors
    exp := fun x p j => ((d x j).factorization p : ℝ) * Real.log p
    exp_nonneg := fun x p hp j =>
      mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
    height := fun x => Real.log (frobeniusNorm ((sylvesterCubic x.1.1 x.1.2).map (Int.castRingHom ℝ)))
    height_nonneg := fun x => Real.log_nonneg (hnorm_ge_one x)
    width := 1
    width_pos := zero_lt_one
    comparison := fun x lam hlam => by
      have hdet : ((sylvesterCubic x.1.1 x.1.2).submatrix id id).det ≠ 0 := by
        rw [Matrix.submatrix_id_id, det_sylvesterCubic]; exact x.2.1
      have hdvd' : (∏ j : Fin 5, d x j) ∣ ((sylvesterCubic x.1.1 x.1.2).submatrix id id).det.natAbs := by
        simpa [Matrix.submatrix_id_id] using hdvd x
      have hc := int_matrix_simultaneous_comparison (q := 5) (n := 5) (by decide)
        (sylvesterCubic x.1.1 x.1.2) id Function.injective_id hdet (d x) (hd_pos x) hdvd'
        (∏ j : Fin 5, d x j).primeFactors hlam
      exact hc.1.trans hc.2
  }
  refine ⟨P, rfl, hH₀_nn, fun x => ?_⟩
  apply Real.log_le_log (lt_of_lt_of_le zero_lt_one (hnorm_ge_one x))
  exact Real.sqrt_le_sqrt (hfrob_le x)

/-! ### Unconditional Order-3 (`k = 3`) `2 × 2 × 2` Tensor & Cayley Hyperdeterminant -/

/-- A `2 × 2 × 2` order-3 tensor over a ring `R`. -/
abbrev Tensor222 (R : Type*) := Fin 2 → Fin 2 → Fin 2 → R

/-- **Cayley's `2 × 2 × 2` hyperdeterminant** (degree-4 `SL₂³`-invariant, strictly beyond
2-order matrix determinants!). -/
def cayleyHyperdet {R : Type*} [CommRing R] (T : Tensor222 R) : R :=
  let a000 := T 0 0 0; let a001 := T 0 0 1; let a010 := T 0 1 0; let a011 := T 0 1 1
  let a100 := T 1 0 0; let a101 := T 1 0 1; let a110 := T 1 1 0; let a111 := T 1 1 1
  (a000 ^ 2 * a111 ^ 2 + a001 ^ 2 * a110 ^ 2 + a010 ^ 2 * a101 ^ 2 + a100 ^ 2 * a011 ^ 2)
    - 2 * (a000 * a001 * a110 * a111 + a000 * a010 * a101 * a111 + a000 * a100 * a011 * a111
           + a001 * a010 * a101 * a110 + a001 * a100 * a011 * a110 + a010 * a100 * a011 * a101)
    + 4 * (a000 * a011 * a101 * a110 + a111 * a100 * a010 * a001)

/-- The discriminant identity: `cayleyHyperdet T = B² - 4 A C`, where `det (x T₀ + y T₁) = A x² + B x y + C y²`. -/
theorem cayleyHyperdet_eq_disc {R : Type*} [CommRing R] (T : Tensor222 R) :
    let A := T 0 0 0 * T 0 1 1 - T 0 0 1 * T 0 1 0
    let C := T 1 0 0 * T 1 1 1 - T 1 0 1 * T 1 1 0
    let B := T 0 0 0 * T 1 1 1 + T 0 1 1 * T 1 0 0 - T 0 0 1 * T 1 1 0 - T 0 1 0 * T 1 0 1
    cayleyHyperdet T = B ^ 2 - 4 * A * C := by
  dsimp [cayleyHyperdet]; ring

/-- Swap modes `0` and `1` of a `2 × 2 × 2` tensor. -/
def swap01 {R : Type*} (T : Tensor222 R) : Tensor222 R := fun i j k => T j i k

/-- Swap modes `1` and `2` of a `2 × 2 × 2` tensor. -/
def swap12 {R : Type*} (T : Tensor222 R) : Tensor222 R := fun i j k => T i k j

theorem cayleyHyperdet_swap01 {R : Type*} [CommRing R] (T : Tensor222 R) :
    cayleyHyperdet (swap01 T) = cayleyHyperdet T := by
  dsimp [cayleyHyperdet, swap01]; ring

theorem cayleyHyperdet_swap12 {R : Type*} [CommRing R] (T : Tensor222 R) :
    cayleyHyperdet (swap12 T) = cayleyHyperdet T := by
  dsimp [cayleyHyperdet, swap12]; ring

/-- Action of a `2 × 2` matrix `g` on modes `0`, `1`, and `2` of a `2 × 2 × 2` tensor. -/
def actMode0 {R : Type*} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) (T : Tensor222 R) : Tensor222 R :=
  fun i j k => ∑ i' : Fin 2, g i i' * T i' j k

def actMode1 {R : Type*} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) (T : Tensor222 R) : Tensor222 R :=
  fun i j k => ∑ j' : Fin 2, g j j' * T i j' k

def actMode2 {R : Type*} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) (T : Tensor222 R) : Tensor222 R :=
  fun i j k => ∑ k' : Fin 2, g k k' * T i j k'

/-- **Mode-0 `GL₂` relative invariance**: `cayleyHyperdet (actMode0 g T) = g.det ^ 2 * cayleyHyperdet T`. -/
theorem cayleyHyperdet_actMode0 {R : Type*} [CommRing R]
    (g : Matrix (Fin 2) (Fin 2) R) (T : Tensor222 R) :
    cayleyHyperdet (actMode0 g T) = g.det ^ 2 * cayleyHyperdet T := by
  rw [cayleyHyperdet_eq_disc, cayleyHyperdet_eq_disc, Matrix.det_fin_two]
  set A := T 0 0 0 * T 0 1 1 - T 0 0 1 * T 0 1 0
  set C := T 1 0 0 * T 1 1 1 - T 1 0 1 * T 1 1 0
  set B := T 0 0 0 * T 1 1 1 + T 0 1 1 * T 1 0 0 - T 0 0 1 * T 1 1 0 - T 0 1 0 * T 1 0 1
  have hA' : actMode0 g T 0 0 0 * actMode0 g T 0 1 1 - actMode0 g T 0 0 1 * actMode0 g T 0 1 0 =
      g 0 0 ^ 2 * A + g 0 0 * g 0 1 * B + g 0 1 ^ 2 * C := by
    simp only [actMode0, Fin.sum_univ_two, A, B, C]; ring
  have hC' : actMode0 g T 1 0 0 * actMode0 g T 1 1 1 - actMode0 g T 1 0 1 * actMode0 g T 1 1 0 =
      g 1 0 ^ 2 * A + g 1 0 * g 1 1 * B + g 1 1 ^ 2 * C := by
    simp only [actMode0, Fin.sum_univ_two, A, B, C]; ring
  have hB' : actMode0 g T 0 0 0 * actMode0 g T 1 1 1 + actMode0 g T 0 1 1 * actMode0 g T 1 0 0 -
      actMode0 g T 0 0 1 * actMode0 g T 1 1 0 - actMode0 g T 0 1 0 * actMode0 g T 1 0 1 =
      2 * g 0 0 * g 1 0 * A + (g 0 0 * g 1 1 + g 0 1 * g 1 0) * B + 2 * g 0 1 * g 1 1 * C := by
    simp only [actMode0, Fin.sum_univ_two, A, B, C]; ring
  rw [hA', hC', hB']
  ring

/-- **Full `GL₂(R)³` relative invariance** of Cayley's `2 × 2 × 2` hyperdeterminant:
acting by `g₀, g₁, g₂` on modes `0, 1, 2` multiplies `cayleyHyperdet` by `(det g₀ * det g₁ * det g₂)^2`. -/
theorem cayleyHyperdet_gl2_cube {R : Type*} [CommRing R]
    (g0 g1 g2 : Matrix (Fin 2) (Fin 2) R) (T : Tensor222 R) :
    cayleyHyperdet (actMode0 g0 (actMode1 g1 (actMode2 g2 T))) =
      (g0.det * g1.det * g2.det) ^ 2 * cayleyHyperdet T := by
  have hm1 : ∀ (g : Matrix (Fin 2) (Fin 2) R) (U : Tensor222 R),
      cayleyHyperdet (actMode1 g U) = g.det ^ 2 * cayleyHyperdet U := by
    intro g U
    rw [← cayleyHyperdet_swap01 (actMode1 g U)]
    have h : swap01 (actMode1 g U) = actMode0 g (swap01 U) := rfl
    rw [h, cayleyHyperdet_actMode0, cayleyHyperdet_swap01]
  have hm2 : ∀ U : Tensor222 R, cayleyHyperdet (actMode2 g2 U) = g2.det ^ 2 * cayleyHyperdet U := by
    intro U
    rw [← cayleyHyperdet_swap12 (actMode2 g2 U)]
    have h : swap12 (actMode2 g2 U) = actMode1 g2 (swap12 U) := rfl
    rw [h, hm1 g2, cayleyHyperdet_swap12]
  rw [cayleyHyperdet_actMode0, hm1 g1, hm2]
  ring

/-- Squared Frobenius norm of a real `2 × 2 × 2` tensor. -/
def frobSq3 (T : Tensor222 ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, (T i j k) ^ 2

noncomputable def frobNorm3 (T : Tensor222 ℝ) : ℝ :=
  Real.sqrt (frobSq3 T)

theorem frobSq3_nonneg (T : Tensor222 ℝ) : 0 ≤ frobSq3 T :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Sharp archimedean bound for Cayley's hyperdeterminant**:
`2 * |cayleyHyperdet T| ≤ (frobSq3 T) ^ 2` (i.e., `|Det(T)| ≤ (1/2) * ‖T‖_F⁴`). -/
theorem two_mul_abs_cayleyHyperdet_le_frobSq3_sq (T : Tensor222 ℝ) :
    2 * |cayleyHyperdet T| ≤ (frobSq3 T) ^ 2 := by
  rw [cayleyHyperdet_eq_disc]
  set a000 := T 0 0 0; set a001 := T 0 0 1; set a010 := T 0 1 0; set a011 := T 0 1 1
  set a100 := T 1 0 0; set a101 := T 1 0 1; set a110 := T 1 1 0; set a111 := T 1 1 1
  set s0 : ℝ := a000 ^ 2 + a001 ^ 2 + a010 ^ 2 + a011 ^ 2
  set s1 : ℝ := a100 ^ 2 + a101 ^ 2 + a110 ^ 2 + a111 ^ 2
  have hfrob : frobSq3 T = s0 + s1 := by
    simp only [frobSq3, Fin.sum_univ_two, s0, s1]; ring
  set A : ℝ := a000 * a011 - a001 * a010
  set C : ℝ := a100 * a111 - a101 * a110
  set B : ℝ := a000 * a111 + a011 * a100 - a001 * a110 - a010 * a101
  have hB_sq : B ^ 2 ≤ s0 * s1 := by
    have hlag : s0 * s1 - B ^ 2 =
        (a000 * a100 - a011 * a111) ^ 2 + (a000 * a110 + a001 * a111) ^ 2 +
        (a000 * a101 + a010 * a111) ^ 2 + (a001 * a100 + a011 * a110) ^ 2 +
        (a010 * a100 + a011 * a101) ^ 2 + (a001 * a101 - a010 * a110) ^ 2 := by
      dsimp [s0, s1, B]; ring
    linarith [sq_nonneg (a000 * a100 - a011 * a111), sq_nonneg (a000 * a110 + a001 * a111),
      sq_nonneg (a000 * a101 + a010 * a111), sq_nonneg (a001 * a100 + a011 * a110),
      sq_nonneg (a010 * a100 + a011 * a101), sq_nonneg (a001 * a101 - a010 * a110)]
  have hA_bound : 2 * |A| ≤ s0 := by
    have h : |2 * A| ≤ s0 := abs_le.mpr
      ⟨by dsimp [A, s0]; linarith [sq_nonneg (a000 + a011), sq_nonneg (a001 - a010)],
       by dsimp [A, s0]; linarith [sq_nonneg (a000 - a011), sq_nonneg (a001 + a010)]⟩
    rwa [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hC_bound : 2 * |C| ≤ s1 := by
    have h : |2 * C| ≤ s1 := abs_le.mpr
      ⟨by dsimp [C, s1]; linarith [sq_nonneg (a100 + a111), sq_nonneg (a101 - a110)],
       by dsimp [C, s1]; linarith [sq_nonneg (a100 - a111), sq_nonneg (a101 + a110)]⟩
    rwa [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hAC : 4 * |A * C| ≤ s0 * s1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg A, abs_nonneg C, hA_bound, hC_bound]
  have hdisc : |B ^ 2 - 4 * A * C| ≤ 2 * s0 * s1 := by
    have htri : |B ^ 2 - 4 * A * C| ≤ |B ^ 2| + |4 * A * C| := by
      calc |B ^ 2 - 4 * A * C|
          = |B ^ 2 + (-(4 * A * C))| := by rw [sub_eq_add_neg]
        _ ≤ |B ^ 2| + |-(4 * A * C)| := abs_add_le _ _
        _ = |B ^ 2| + |4 * A * C| := by rw [abs_neg]
    rw [abs_of_nonneg (sq_nonneg B)] at htri
    have h4 : |4 * A * C| = 4 * |A * C| := by
      rw [mul_assoc, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    linarith
  rw [hfrob]
  nlinarith [sq_nonneg (s0 - s1), hdisc]

/-- **Unconditional order-3 simultaneous comparison for any `2 × 2 × 2` integer tensor**:
holds for **every** positive width `w > 0` (including equilateral-triangle width `w = 3/2`)
and **every** finite set of primes `S : Finset ℕ`. -/
theorem tensor222_hyperdet_simultaneous_comparison (T : Tensor222 ℤ)
    (hDet : cayleyHyperdet T ≠ 0) (S : Finset ℕ) {w lam : ℝ} (hw : 0 < w) (hlam : 0 < lam) :
    let TR : Tensor222 ℝ := fun i j k => (T i j k : ℝ)
    let N : ℕ := (cayleyHyperdet T).natAbs
    ∑ p ∈ S, diagLoss w (fun _ : Fin 1 => (N.factorization p : ℝ) * Real.log p) lam ≤
      lam * (4 * Real.log (frobNorm3 TR) - Real.log 2) := by
  intro TR N
  have hN_pos : 0 < N := Int.natAbs_pos.mpr hDet
  have hDet_eq : cayleyHyperdet TR = ((cayleyHyperdet T : ℤ) : ℝ) := by
    dsimp [cayleyHyperdet, TR]; push_cast; rfl
  have hN_eq : (N : ℝ) = |cayleyHyperdet TR| := by
    rw [hDet_eq, ← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
  have hbound : 2 * (N : ℝ) ≤ (frobSq3 TR) ^ 2 := by
    rw [hN_eq]; exact two_mul_abs_cayleyHyperdet_le_frobSq3_sq TR
  have hF_pos : 0 < frobSq3 TR := by
    by_contra hle
    push Not at hle
    have hz : frobSq3 TR = 0 := le_antisymm hle (frobSq3_nonneg TR)
    rw [hz] at hbound
    have : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    linarith
  have hlog : Real.log 2 + Real.log N ≤ 2 * Real.log (frobSq3 TR) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < 2 * N) hbound
    rw [Real.log_mul (by norm_num) (Nat.cast_pos.mpr hN_pos).ne', Real.log_pow] at h
    push_cast at h
    exact h
  have hlog_norm : Real.log (frobNorm3 TR) = Real.log (frobSq3 TR) / 2 :=
    Real.log_sqrt hF_pos.le
  have hlog_N_le : Real.log N ≤ 4 * Real.log (frobNorm3 TR) - Real.log 2 := by linarith
  calc
    ∑ p ∈ S, diagLoss w (fun _ : Fin 1 => (N.factorization p : ℝ) * Real.log p) lam
        = ∑ p ∈ S, lam * ((N.factorization p : ℝ) * Real.log p) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          unfold diagLoss softR
          simp only [Nat.cast_one, Real.log_one, mul_zero, zero_sub, Fin.sum_univ_one,
            Real.log_exp]
          field_simp [hw.ne']
    _ = lam * ∑ p ∈ S, (N.factorization p : ℝ) * Real.log p := (Finset.mul_sum _ _ _).symm
    _ ≤ lam * Real.log N :=
          mul_le_mul_of_nonneg_left (sum_finset_factorization_mul_log_le hN_pos S) hlam.le
    _ ≤ lam * (4 * Real.log (frobNorm3 TR) - Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog_N_le hlam.le

/-- The three `2 × 4` matrix flattenings of a `2 × 2 × 2` tensor. -/
def flatten0 {R : Type*} (T : Tensor222 R) : Matrix (Fin 2) (Fin 4) R :=
  fun i jk => T i ⟨jk.val / 2, by omega⟩ ⟨jk.val % 2, by omega⟩

def flatten1 {R : Type*} (T : Tensor222 R) : Matrix (Fin 2) (Fin 4) R :=
  fun j ik => T ⟨ik.val / 2, by omega⟩ j ⟨ik.val % 2, by omega⟩

def flatten2 {R : Type*} (T : Tensor222 R) : Matrix (Fin 2) (Fin 4) R :=
  fun k ij => T ⟨ij.val / 2, by omega⟩ ⟨ij.val % 2, by omega⟩ k

/-- Symmetric non-diagonal `2 × 2 × 2` integer tensor `e₀₀₀ + e₁₁₁ + e₀₀₁ + e₀₁₀ + e₁₀₀`. -/
def nondiagTensor3 : Tensor222 ℤ :=
  fun i j k =>
    if i = 0 ∧ j = 0 ∧ k = 0 then 1
    else if i = 1 ∧ j = 1 ∧ k = 1 then 1
    else if i = 0 ∧ j = 0 ∧ k = 1 then 1
    else if i = 0 ∧ j = 1 ∧ k = 0 then 1
    else if i = 1 ∧ j = 0 ∧ k = 0 then 1
    else 0

/-- **Genuine order-3 phenomenon**: for `nondiagTensor3`, **all three** `2 × 4` flattenings have
`maxMinorIdeal = ⊤` (cannot detect any prime!), yet `cayleyHyperdet nondiagTensor3 = 5`, so the
order-3 hyperdeterminant detects degeneracy at `p = 5`! -/
theorem nondiagTensor3_beyond_flattenings :
    cayleyHyperdet nondiagTensor3 = 5 ∧
    maxMinorIdeal (flatten0 nondiagTensor3) = ⊤ ∧
    maxMinorIdeal (flatten1 nondiagTensor3) = ⊤ ∧
    maxMinorIdeal (flatten2 nondiagTensor3) = ⊤ ∧
    (5 : ℕ).Prime ∧ (5 : ℕ) ∣ (cayleyHyperdet nondiagTensor3).natAbs := by
  have hdet : cayleyHyperdet nondiagTensor3 = 5 := by
    simp [cayleyHyperdet, nondiagTensor3]
  have hminor0 : ((flatten0 nondiagTensor3).submatrix id ![0, 3]).det = 1 := by
    rw [Matrix.det_fin_two]; simp [flatten0, nondiagTensor3]
  have hminor1 : ((flatten1 nondiagTensor3).submatrix id ![0, 3]).det = 1 := by
    rw [Matrix.det_fin_two]; simp [flatten1, nondiagTensor3]
  have hminor2 : ((flatten2 nondiagTensor3).submatrix id ![0, 3]).det = 1 := by
    rw [Matrix.det_fin_two]; simp [flatten2, nondiagTensor3]
  have htop : ∀ M : Matrix (Fin 2) (Fin 4) ℤ,
      (M.submatrix id ![0, 3]).det = 1 → maxMinorIdeal M = ⊤ := fun M hM =>
    eq_top_iff.mpr <| by
      rw [← Ideal.span_singleton_one, Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨![0, 3], hM⟩
  exact ⟨hdet, htop _ hminor0, htop _ hminor1, htop _ hminor2, Nat.prime_five, by rw [hdet]; simp⟩

/-- Diagonal `2 × 2 × 2` integer tensor `d₀ · e₀₀₀ + d₁ · e₁₁₁`. -/
def diagTensor3 (d0 d1 : ℕ) : Tensor222 ℤ :=
  fun i j k =>
    if i = 0 ∧ j = 0 ∧ k = 0 then (d0 : ℤ)
    else if i = 1 ∧ j = 1 ∧ k = 1 then (d1 : ℤ)
    else 0

/-- **Order-3 diagonal tensor width-comparison & simultaneous comparison**:
for `d₀, d₁ > 0`, `diagTensor3 d₀ d₁` has:
1. `cayleyHyperdet = (d₀ * d₁) ^ 2`;
2. flattening `maxMinorIdeal (flatten0 (diagTensor3 d₀ d₁)) = Ideal.span {d₀ * d₁}`;
3. exact equilateral-triangle (`W = 3/2`) vs flattening (`W = 1`) sandwich & derivative equality
   (reusing `PlacedTensor3D.unit_triangle_vs_flattening`);
4. simultaneous comparison at width `W = 3/2` across **all** finite sets of primes `S` with
   **no** `+(1/2) log 2` penalty! -/
theorem diagTensor3_triangle_comparison (d0 d1 : ℕ) (hd0 : 0 < d0) (hd1 : 0 < d1)
    (S : Finset ℕ) {lam : ℝ} (hlam : 0 < lam) :
    let d : Fin 2 → ℕ := ![d0, d1]
    let TR : Matrix (Fin 2) (Fin 4) ℝ := (flatten0 (diagTensor3 d0 d1)).map (Int.castRingHom ℝ)
    cayleyHyperdet (diagTensor3 d0 d1) = ((d0 * d1 : ℕ) : ℤ) ^ 2 ∧
    maxMinorIdeal (flatten0 (diagTensor3 d0 d1)) = Ideal.span ({((d0 * d1 : ℕ) : ℤ)} : Set ℤ) ∧
    (∀ p : ℕ,
      let a : Fin 2 → ℝ := fun j => ((d j).factorization p : ℝ) * Real.log p
      diagLoss 1 a lam ≤ diagLoss (3 / 2) a lam ∧
      diagLoss (3 / 2) a lam ≤ diagLoss 1 a lam + (1 / 2) * Real.log 2 ∧
      deriv (diagLoss (3 / 2) a) 0 = deriv (diagLoss 1 a) 0) ∧
    ∑ p ∈ S, diagLoss (3 / 2) (fun j => ((d j).factorization p : ℝ) * Real.log p) lam ≤
      lam * (Real.log (frobeniusNorm TR) - Real.log 2 / 2) := by
  intro d TR
  have hDet : cayleyHyperdet (diagTensor3 d0 d1) = ((d0 * d1 : ℕ) : ℤ) ^ 2 := by
    dsimp [cayleyHyperdet, diagTensor3]; push_cast; ring
  have hminor03 : ((flatten0 (diagTensor3 d0 d1)).submatrix id ![0, 3]).det = ((d0 * d1 : ℕ) : ℤ) := by
    rw [Matrix.det_fin_two]
    simp [flatten0, diagTensor3]
  have hmax : maxMinorIdeal (flatten0 (diagTensor3 d0 d1)) =
      Ideal.span ({((d0 * d1 : ℕ) : ℤ)} : Set ℤ) := by
    apply le_antisymm
    · rw [maxMinorIdeal, Ideal.span_le]
      rintro _ ⟨f, rfl⟩
      change ((flatten0 (diagTensor3 d0 d1)).submatrix id f).det ∈ Ideal.span ({((d0 * d1 : ℕ) : ℤ)} : Set ℤ)
      rw [Ideal.mem_span_singleton, Matrix.det_fin_two]
      dsimp only [Matrix.submatrix_apply, id_eq]
      generalize f 0 = c0
      generalize f 1 = c1
      fin_cases c0 <;> fin_cases c1 <;> simp [flatten0, diagTensor3]
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨![0, 3], hminor03⟩
  have hd_pos : ∀ j : Fin 2, 0 < d j := fun j => by fin_cases j <;> assumption
  have hP_pos : 0 < d0 * d1 := Nat.mul_pos hd0 hd1
  have hdet_TR : (TR.submatrix id ![0, 3]).det = ((d0 * d1 : ℕ) : ℝ) := by
    rw [Matrix.det_fin_two]
    simp [TR, flatten0, diagTensor3]
  have hdet_TR_ne : (TR.submatrix id ![0, 3]).det ≠ 0 := by
    rw [hdet_TR]; exact_mod_cast hP_pos.ne'
  have hinj03 : Function.Injective (![(0 : Fin 4), 3] : Fin 2 → Fin 4) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hhad := log_submatrix_det_div_le (q := 2) (n := 4) (by decide) TR ![0, 3] hinj03 hdet_TR_ne
  rw [hdet_TR, abs_of_pos (by exact_mod_cast hP_pos : (0 : ℝ) < (d0 * d1 : ℕ))] at hhad
  refine ⟨hDet, hmax, fun p => unit_triangle_vs_flattening (by decide : 0 < 2) _ lam, ?_⟩
  calc
    ∑ p ∈ S, diagLoss (3 / 2) (fun j => ((d j).factorization p : ℝ) * Real.log p) lam
        ≤ ∑ p ∈ S, lam * ((∑ j : Fin 2, ((d j).factorization p : ℝ) * Real.log p) / (2 : ℝ)) :=
          Finset.sum_le_sum fun p _ =>
            diagLoss_le_mean_mul_lam (by decide : 0 < 2) (by norm_num : (0 : ℝ) < 3 / 2) _ lam
    _ = (lam / 2) * ∑ p ∈ S, ((d0 * d1).factorization p : ℝ) * Real.log p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          have hfac : (d0 * d1).factorization p = ∑ j : Fin 2, (d j).factorization p := by
            have hprod : ∏ j : Fin 2, d j = d0 * d1 := by simp [d, Fin.prod_univ_two]
            rw [← hprod, Nat.factorization_prod_apply (fun j _ => (hd_pos j).ne')]
          rw [hfac, Nat.cast_sum, Finset.sum_mul]
          ring
    _ ≤ (lam / 2) * Real.log (d0 * d1 : ℕ) :=
          mul_le_mul_of_nonneg_left (sum_finset_factorization_mul_log_le hP_pos S)
            (div_nonneg hlam.le (by norm_num))
    _ = lam * (Real.log (d0 * d1 : ℕ) / 2) := by ring
    _ ≤ lam * (Real.log (frobeniusNorm TR) - Real.log 2 / 2) :=
          mul_le_mul_of_nonneg_left (by simpa using hhad) hlam.le

/-! ## §3. Full Finite-Place Coverage over `ℤ`, `rFoldIIstarG` Sylvester Presentation, & `30H` vs `12H` -/

/-- Any prime dividing at least one positive factor `d j` belongs to `S₀ = (∏ j, d j).primeFactors`. -/
theorem mem_primeFactors_prod_of_exists_pos {q : ℕ} {d : Fin q → ℕ}
    (hd_pos : ∀ j, 0 < d j) {p : ℕ} (hpos : ∃ j : Fin q, 0 < (d j).factorization p) :
    p ∈ (∏ j : Fin q, d j).primeFactors := by
  obtain ⟨j, hj⟩ := hpos
  have hP_ne : (∏ i : Fin q, d i) ≠ 0 :=
    (Finset.prod_pos fun i _ => hd_pos i).ne'
  have hdj_pos : p ∈ (d j).primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (by omega)
  exact Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hdj_pos,
     (Nat.dvd_of_mem_primeFactors hdj_pos).trans (Finset.dvd_prod_of_mem d (Finset.mem_univ j)),
     hP_ne⟩

/-- Outside `S₀ = (∏ j, d j).primeFactors`, every factor has zero `p`-adic exponent and
`diagLoss` vanishes identically. -/
theorem diagLoss_eq_zero_of_not_mem_primeFactors_prod {q : ℕ} (hq : 0 < q)
    {d : Fin q → ℕ} (hd_pos : ∀ j, 0 < d j) {p : ℕ}
    (hnot : p ∉ (∏ j : Fin q, d j).primeFactors) {w : ℝ} (hw : 0 < w) (lam : ℝ) :
    (∀ j : Fin q, (d j).factorization p = 0) ∧
    diagLoss w (fun j => ((d j).factorization p : ℝ) * Real.log p) lam = 0 := by
  have hz : ∀ j : Fin q, (d j).factorization p = 0 := by
    intro j
    by_contra hne
    exact hnot (mem_primeFactors_prod_of_exists_pos hd_pos ⟨j, Nat.pos_of_ne_zero hne⟩)
  refine ⟨hz, ?_⟩
  have hfun : (fun j : Fin q => ((d j).factorization p : ℝ) * Real.log p) = fun _ => (0 : ℝ) := by
    funext j; simp [hz j]
  rw [hfun]
  unfold diagLoss
  simp [softR_const hq hw 0]

/-- **Full finite-place coverage over `ℤ`** (closes the fixed-`S` vs all-primes gap over `ℤ`):
for any `q × n` integer matrix `T` (`q > 0`) with a nonzero `q × q` minor, there exist positive
Smith factors `d : Fin q → ℕ` and the finite support `S₀ := (∏ j, d j).primeFactors` such that:
1. `maxMinorIdeal T = Ideal.span {∏ j, (d j : ℤ)}`;
2. every prime `p ∉ S₀` has good reduction (`∀ j, (d j).factorization p = 0` and `diagLoss = 0`);
3. for **every** finite set of primes `S : Finset ℕ` (no fixed-`S` assumption!) and every `λ > 0`:
   `∑ p ∈ S, diagLoss 1 ... λ = ∑ p ∈ S ∩ S₀, diagLoss 1 ... λ ≤ λ * (log ‖T‖_F - log q / 2)`;
4. total multiplicity summed over **all** bad primes `S₀` satisfies
   `∑ p ∈ S₀, ∑ j, (d j).factorization p ≤ q * (log ‖T‖_F - log q / 2) / log 2`. -/
theorem int_matrix_all_primes_comparison {q n : ℕ} (hq : 0 < q)
    (T : Matrix (Fin q) (Fin n) ℤ) (f : Fin q → Fin n) (hfinj : Function.Injective f)
    (hdet : (T.submatrix id f).det ≠ 0) :
    let TR : Matrix (Fin q) (Fin n) ℝ := T.map (Int.castRingHom ℝ)
    let hT : ℝ := Real.log (frobeniusNorm TR) - Real.log q / 2
    ∃ d : Fin q → ℕ,
      let S₀ : Finset ℕ := (∏ j : Fin q, d j).primeFactors
      (∀ j, 0 < d j) ∧
      maxMinorIdeal T = Ideal.span ({∏ j : Fin q, (d j : ℤ)} : Set ℤ) ∧
      (∀ p : ℕ, p ∉ S₀ → ∀ j : Fin q, (d j).factorization p = 0) ∧
      (∀ (S : Finset ℕ) {lam : ℝ}, 0 < lam →
        ∑ p ∈ S, diagLoss 1 (fun j => ((d j).factorization p : ℝ) * Real.log p) lam =
          ∑ p ∈ S ∩ S₀, diagLoss 1 (fun j => ((d j).factorization p : ℝ) * Real.log p) lam ∧
        ∑ p ∈ S, diagLoss 1 (fun j => ((d j).factorization p : ℝ) * Real.log p) lam ≤
          lam * hT) ∧
      (∑ p ∈ S₀, ∑ j : Fin q, ((d j).factorization p : ℝ) ≤ (q : ℝ) * hT / Real.log 2) := by
  intro TR hT
  obtain ⟨d, hd_pos, hmax, hcmp, _hklt⟩ :=
    int_matrix_snf_simultaneous_comparison hq T f hfinj hdet
  let S₀ : Finset ℕ := (∏ j : Fin q, d j).primeFactors
  refine ⟨d, hd_pos, hmax, ?_, ?_, ?_⟩
  · intro p hp
    exact (diagLoss_eq_zero_of_not_mem_primeFactors_prod hq hd_pos hp zero_lt_one 1).1
  · intro S lam hlam
    constructor
    · symm
      refine Finset.sum_subset Finset.inter_subset_left fun p hp hnot => ?_
      have hnp : p ∉ S₀ := fun hp0 => hnot (Finset.mem_inter.mpr ⟨hp, hp0⟩)
      exact (diagLoss_eq_zero_of_not_mem_primeFactors_prod hq hd_pos hnp zero_lt_one lam).2
    · exact hcmp S hlam
  · have htot : ∑ p ∈ S₀, ∑ j : Fin q, ((d j).factorization p : ℝ) * Real.log p ≤ (q : ℝ) * hT :=
      total_mult_le_of_simultaneous_comparison hq S₀
        (fun p j => ((d j).factorization p : ℝ) * Real.log p) hT (fun lam hlam => hcmp S₀ hlam)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hmul : (∑ p ∈ S₀, ∑ j : Fin q, ((d j).factorization p : ℝ)) * Real.log 2 ≤
        ∑ p ∈ S₀, ∑ j : Fin q, ((d j).factorization p : ℝ) * Real.log p := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact Real.log_le_log (by norm_num)
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
    rw [le_div_iff₀ hlog2_pos]
    exact hmul.trans htot

/-- **Full finite-place coverage for the `5 × 5` Weierstrass Sylvester presentation over `ℤ`.** -/
theorem weierstrass_sylvester_all_primes_comparison {f g : ℤ}
    (hΔ : weierstrassDiscriminant f g ≠ 0) :
    let TR : Matrix (Fin 5) (Fin 5) ℝ := (sylvesterCubic f g).map (Int.castRingHom ℝ)
    let hT : ℝ := Real.log (frobeniusNorm TR) - Real.log 5 / 2
    ∃ d : Fin 5 → ℕ,
      let S₀ : Finset ℕ := (∏ j : Fin 5, d j).primeFactors
      (∀ j, 0 < d j) ∧
      maxMinorIdeal (sylvesterCubic f g) = Ideal.span ({∏ j : Fin 5, (d j : ℤ)} : Set ℤ) ∧
      (∀ p : ℕ, p ∉ S₀ → ∀ j : Fin 5, (d j).factorization p = 0) ∧
      (∀ (S : Finset ℕ) {lam : ℝ}, 0 < lam →
        ∑ p ∈ S, diagLoss 1 (fun j => ((d j).factorization p : ℝ) * Real.log p) lam =
          ∑ p ∈ S ∩ S₀, diagLoss 1 (fun j => ((d j).factorization p : ℝ) * Real.log p) lam ∧
        ∑ p ∈ S, diagLoss 1 (fun j => ((d j).factorization p : ℝ) * Real.log p) lam ≤
          lam * hT) ∧
      (∑ p ∈ S₀, ∑ j : Fin 5, ((d j).factorization p : ℝ) ≤ (5 : ℝ) * hT / Real.log 2) :=
  int_matrix_all_primes_comparison (q := 5) (n := 5) (by decide)
    (sylvesterCubic f g) id Function.injective_id
    (by rw [Matrix.submatrix_id_id, det_sylvesterCubic]; exact hΔ)

/-- Exact identification between `WeierstrassHigherDimTangent.rFoldIIstarG 2 m` (over `ℚ`)
and `WeierstrassDivisionPoly.iiStarTwoVarG m` (over `ℤ`). -/
theorem rFoldIIstarG_two_eq_map_iiStarTwoVarG (m : ℕ) :
    rFoldIIstarG 2 m (by decide) =
      MvPolynomial.map (Int.castRingHom ℚ) (iiStarTwoVarG m) := by
  have herase : (Finset.univ : Finset (Fin 2)).erase ⟨2 - 1, by omega⟩ = {0} := by
    ext i; fin_cases i <;> simp
  simp only [rFoldIIstarG, iiStarTwoVarG, Fin.prod_univ_two, herase, Finset.prod_singleton,
    map_mul, map_pow, map_add, MvPolynomial.map_X]
  rfl

/-- Explicit `5 × 5` Sylvester presentation matrix `Φ_{2, m}` over `ℤ[s, t]` for the `r = 2`
tangent `II*` collision family (`f = 0`, `g_m = s⁵ t⁵ (s + t^m)`). -/
def iiStarSylvester (m : ℕ) : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 2) ℤ) :=
  sylvesterCubic 0 (iiStarTwoVarG m)

/-- Exact determinant & `Fitt₀` ideal of `iiStarSylvester m` over `ℤ[s, t]`:
`det Φ_{2,m} = 27 s¹⁰ t¹⁰ (s + t^m)²`. -/
theorem det_iiStarSylvester (m : ℕ) :
    (iiStarSylvester m).det =
      27 * MvPolynomial.X (0 : Fin 2) ^ 10 * MvPolynomial.X (1 : Fin 2) ^ 10 *
        (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) ^ m) ^ 2 := by
  rw [iiStarSylvester, det_sylvesterCubic, weierstrassDiscriminant_zero_f, iiStarTwoVarG]
  ring

theorem maxMinorIdeal_iiStarSylvester (m : ℕ) :
    maxMinorIdeal (iiStarSylvester m) =
      Ideal.span ({27 * MvPolynomial.X (0 : Fin 2) ^ 10 * MvPolynomial.X (1 : Fin 2) ^ 10 *
        (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) ^ m) ^ 2} :
        Set (MvPolynomial (Fin 2) ℤ)) := by
  rw [maxMinorIdeal_square, det_iiStarSylvester]

/-- Pullback of `iiStarSylvester m` along the tangent slice `s = t^m` has determinant
`108 * t^(12m + 10)` (reusing `WeierstrassDivisionPoly.weierstrass_rfold_IIstar_slice`). -/
theorem iiStarSylvester_slice_det (m : ℕ) :
    let σ : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) ℤ :=
      MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 1 ^ m, MvPolynomial.X 1]
    ((iiStarSylvester m).map σ).det =
      108 * (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ (12 * m + 10) := by
  intro σ
  have hmap : (iiStarSylvester m).map σ = RingHom.mapMatrix σ (iiStarSylvester m) := rfl
  rw [hmap, ← RingHom.map_det, iiStarSylvester, det_sylvesterCubic]
  simpa [σ] using weierstrass_rfold_IIstar_slice m

/-- **Slice `k[t]` Sylvester presentation comparison for `f = 0, g = 2 t^{6m + 5}`**:
over any field `k` with `(108 : k) ≠ 0`:
1. `det (sylvesterCubic 0 (2 t^{6m+5})) = 108 t^{12m+10}` with `t`-multiplicity `12m + 10`;
2. every entry has degree `≤ H_entry := 6m + 5`, giving an intrinsic SNF comparison bound
   `5 * (6m + 5) = 30m + 25` via `Rules.functionField_snf_closed_point_comparison`;
3. at standard Weierstrass height `H_std := m + 1`, `BirkarProblem6Synthesis.weierstrass_sylvester_snf_comparison`
   gives sharp `12(m + 1) = 12m + 12` vs Sylvester `30(m + 1) = 30m + 30`. -/
theorem iiStarSylvester_slice_poly_comparison {k : Type*} [Field k] [DecidableEq k[X]]
    (h108 : (108 : k) ≠ 0) (m : ℕ) :
    let Φ : Matrix (Fin 5) (Fin 5) k[X] := sylvesterCubic 0 (2 * Polynomial.X ^ (6 * m + 5))
    Φ.det = 108 * Polynomial.X ^ (12 * m + 10) ∧
    emultiplicity Polynomial.X Φ.det = ((12 * m + 10 : ℕ) : ℕ∞) ∧
    (∀ i j : Fin 5, (Φ i j).natDegree ≤ 6 * m + 5) ∧
    (12 * (m + 1) ≤ 30 * (m + 1) ∧ 12 * (m + 1) < 30 * (m + 1)) ∧
    (∀ S : Finset k[X],
      (∀ p ∈ S, Irreducible p) →
      Set.Pairwise (S : Set k[X]) (fun p q => ¬ Associated p q) →
      ∃ d : Fin 5 → k[X],
        (∀ j, d j ≠ 0) ∧
        maxMinorIdeal Φ = Ideal.span ({∏ j : Fin 5, d j} : Set k[X]) ∧
        (∀ lam : ℝ, 0 < lam →
          ∑ p ∈ S, diagLoss 1 (fun j => ((emultiplicity p (d j)).toNat * p.natDegree : ℝ)) lam ≤
            lam * (6 * (m + 1) : ℝ)) ∧
        (∑ p ∈ S.filter (fun p => (1 : ℝ) ≤ ∑ j : Fin 5, ((emultiplicity p (d j)).toNat : ℝ)),
            (p.natDegree : ℝ)) ≤ 30 * ((m + 1 : ℕ) : ℝ)) ∧
    (∃ d : Fin 5 → k[X],
      (∀ j, d j ≠ 0) ∧
      maxMinorIdeal Φ = Ideal.span ({∏ j : Fin 5, d j} : Set k[X]) ∧
      (∀ S : Finset k[X],
        (∀ p ∈ S, Irreducible p) →
        Set.Pairwise (S : Set k[X]) (fun p q => ¬ Associated p q) →
        (∀ lam : ℝ, 0 < lam →
          ∑ p ∈ S, diagLoss 1 (fun j => ((emultiplicity p (d j)).toNat * p.natDegree : ℝ)) lam ≤
            lam * ((6 * m + 5 : ℕ) : ℝ)) ∧
        (∑ p ∈ S.filter (fun p => (1 : ℝ) ≤ ∑ j : Fin 5, ((emultiplicity p (d j)).toNat : ℝ)),
            (p.natDegree : ℝ)) ≤ (30 * m + 25 : ℝ))) := by
  intro Φ
  have hdet : Φ.det = 108 * Polynomial.X ^ (12 * m + 10) := by
    rw [show Φ = sylvesterCubic (0 : k[X]) (2 * Polynomial.X ^ (6 * m + 5)) from rfl,
        det_sylvesterCubic, weierstrassDiscriminant_zero_f]
    exact monomial_disc_slice_identity (Polynomial.X : k[X]) m
  have h108C : (108 : k[X]) = Polynomial.C (108 : k) := by
    rw [← map_ofNat Polynomial.C 108]
  have hdet_ne : Φ.det ≠ 0 := by
    rw [hdet, h108C]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr h108) (pow_ne_zero _ Polynomial.X_ne_zero)
  have hΔ_ne : weierstrassDiscriminant (0 : k[X]) (2 * Polynomial.X ^ (6 * m + 5)) ≠ 0 := by
    rwa [← det_sylvesterCubic]
  have hmult : emultiplicity Polynomial.X Φ.det = ((12 * m + 10 : ℕ) : ℕ∞) := by
    rw [hdet, h108C, emultiplicity_mul Polynomial.prime_X]
    have h0 : emultiplicity Polynomial.X (Polynomial.C (108 : k)) = 0 := by
      apply emultiplicity_eq_zero.mpr
      intro hdvd
      exact Polynomial.irreducible_X.not_isUnit
        (isUnit_of_dvd_unit hdvd (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr h108)))
    rw [h0, zero_add, emultiplicity_pow_self_of_prime Polynomial.prime_X]
  have hdeg_g : (2 * Polynomial.X ^ (6 * m + 5) : k[X]).natDegree ≤ 6 * m + 5 := by
    have h2 : (2 : k[X]) = Polynomial.C (2 : k) := by rw [← map_ofNat Polynomial.C 2]
    rw [h2]
    exact (Polynomial.natDegree_C_mul_le (2 : k) _).trans (by simp)
  have hentry : ∀ i j : Fin 5, (Φ i j).natDegree ≤ 6 * m + 5 := by
    intro i j
    have h0 : (0 : k[X]).natDegree ≤ 6 * m + 5 := by simp
    have h1 : (1 : k[X]).natDegree ≤ 6 * m + 5 := by simp
    have h3 : (3 : k[X]).natDegree ≤ 6 * m + 5 :=
      (by compute_degree! : (3 : k[X]).natDegree ≤ 0).trans (Nat.zero_le _)
    fin_cases i <;> fin_cases j
    all_goals first | exact h0 | exact h1 | exact h3 | exact hdeg_g
  have hdet_sub : (Φ.submatrix id id).det ≠ 0 := by simpa [Matrix.submatrix_id_id] using hdet_ne
  obtain ⟨d, hd, hmax, hspec⟩ :=
    functionField_snf_closed_point_comparison (by decide : 0 < 5) Φ id (6 * m + 5) hentry hdet_sub
  refine ⟨hdet, hmult, hentry, ⟨by omega, by omega⟩, ?_, d, hd, hmax, ?_⟩
  · intro S hirr hpair
    have hsyn := BirkarProblem6.UsageB.BirkarProblem6Synthesis.weierstrass_sylvester_snf_comparison
      (0 : k[X]) (2 * Polynomial.X ^ (6 * m + 5)) (m + 1) (by simp)
      (hdeg_g.trans (by omega)) hΔ_ne S hirr hpair
    simpa [Φ] using hsyn.2.2.2
  · intro S hirr hpair
    obtain ⟨hcmp, hbad⟩ := hspec S hirr hpair
    refine ⟨hcmp, ?_⟩
    convert hbad using 1
    push_cast
    ring

/-- **Exact order and ratio comparison between slice codim-1 bounds and the weighted-blowup
codim-2 threshold `1 / (72m + 60)`**:
1. `12 * (6m + 5) = 72m + 60` (so weighted height `H_w = 6m + 5` matches `1/(72m+60)` exactly);
2. `1/(72m+60) < 1/(30m+30) < 1/(30m+25) < 1/(12m+12) < 1/(12m+10)` for ALL `m : ℕ`;
3. exact ratios: `(72m+60)/(12m+10) = 6` and `(72m+60)/(30m+25) = 12/5` (all `Θ(1/m)`);
4. the explicit `t = 1/(48m+40)` satisfies the slice Sylvester bound `t < 1/(30m+30)` yet
   **violates** the codim-2 weighted-blowup bound (`1 - (72m+60) * t < 0`)! -/
theorem iiStar_threshold_vs_weighted_blowup (m : ℕ) :
    12 * (6 * m + 5) = 72 * m + 60 ∧
    (1 : ℚ) / (72 * m + 60) < 1 / (30 * m + 30) ∧
    (1 : ℚ) / (30 * m + 30) < 1 / (30 * m + 25) ∧
    (1 : ℚ) / (30 * m + 25) < 1 / (12 * m + 12) ∧
    (1 : ℚ) / (12 * m + 12) < 1 / (12 * m + 10) ∧
    ((72 * m + 60 : ℚ) / (12 * m + 10 : ℚ) = 6) ∧
    ((72 * m + 60 : ℚ) / (30 * m + 25 : ℚ) = 12 / 5) ∧
    (let t : ℚ := 1 / (48 * m + 40); 0 < t ∧ t < 1 / (30 * m + 30) ∧ 1 - (72 * m + 60 : ℚ) * t < 0) := by
  have hm_nn : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  refine ⟨by ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  · exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  · exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  · exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  · have hne : (12 * m + 10 : ℚ) ≠ 0 := by linarith
    field_simp [hne]; ring
  · have hne : (30 * m + 25 : ℚ) ≠ 0 := by linarith
    field_simp [hne]; ring
  · dsimp only
    refine ⟨by positivity,
      one_div_lt_one_div_of_lt (by linarith) (by linarith), ?_⟩
    have hpos : (0 : ℚ) < 48 * m + 40 := by linarith
    have : (72 * m + 60 : ℚ) * (1 / (48 * m + 40)) = 3 / 2 := by
      field_simp [hpos.ne']; ring
    linarith

/-- **Presentation-height vs intrinsic-degree slack (`30H` vs `12H`, ratio `2/5`)**:
quantifies concretely why the `5 × 5` Sylvester comparison height (`5 * 6H = 30H`) is strictly
weaker than the intrinsic discriminant degree (`12H`) for every `H > 0`. -/
theorem presentation_slack_12H_vs_30H (H : ℕ) :
    12 * H ≤ 30 * H ∧
    (0 < H → 12 * H < 30 * H) ∧
    (0 < H → (12 * H : ℚ) / (30 * H : ℚ) = 2 / 5) ∧
    (0 < H → (1 : ℚ) / (30 * H : ℚ) = (2 / 5 : ℚ) * (1 / (12 * H : ℚ))) := by
  refine ⟨by omega, fun h => by omega, ?_, ?_⟩
  · intro h
    have hH : (0 : ℚ) < H := Nat.cast_pos.mpr h
    field_simp [hH.ne']; ring
  · intro h
    have hH : (0 : ℚ) < H := Nat.cast_pos.mpr h
    field_simp [hH.ne']; ring

/-! ## §4. Formal Codimension-1 vs Codimension-2 Separation Theorem -/

/-- Any monic degree-1 polynomial `X + C c` over an integral domain is irreducible. -/
private lemma irreducible_X_add_C_of_isDomain {R : Type*} [CommRing R] [IsDomain R] (c : R) :
    Irreducible (Polynomial.X + Polynomial.C c) := by
  have hmon : (Polynomial.X + Polynomial.C c).Monic := Polynomial.monic_X_add_C c
  have hdeg : (Polynomial.X + Polynomial.C c).natDegree = 1 := Polynomial.natDegree_X_add_C c
  refine ⟨?_, ?_⟩
  · intro hu
    have hd0 : (Polynomial.X + Polynomial.C c).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab]; exact hmon.leadingCoeff
    have ha_ne : a ≠ 0 := by rintro rfl; exact hmon.ne_zero (by simpa using hab)
    have hb_ne : b ≠ 0 := by rintro rfl; exact hmon.ne_zero (by simpa using hab)
    have hsum : a.natDegree + b.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hdeg]
    rcases (show a.natDegree = 0 ∨ b.natDegree = 0 by omega) with ha0 | hb0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0, Polynomial.isUnit_C]
      have h0 : a.coeff 0 = a.leadingCoeff := by simp [Polynomial.leadingCoeff, ha0]
      rw [h0]
      exact IsUnit.of_mul_eq_one b.leadingCoeff hlc
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb0, Polynomial.isUnit_C]
      have h0 : b.coeff 0 = b.leadingCoeff := by simp [Polynomial.leadingCoeff, hb0]
      rw [h0]
      exact IsUnit.of_mul_eq_one a.leadingCoeff (by rwa [mul_comm])

/-- Transport irreducibility back along a ring equivalence. -/
private lemma irreducible_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {x : R} (hx : Irreducible (e x)) : Irreducible x := by
  refine ⟨fun hu => hx.not_isUnit (hu.map e.toRingHom), fun a b hab => ?_⟩
  have hmul : e x = e a * e b := by rw [hab, map_mul]
  rcases hx.isUnit_or_isUnit hmul with ha | hb
  · left
    simpa [e.symm_apply_apply] using ha.map e.symm.toRingHom
  · right
    simpa [e.symm_apply_apply] using hb.map e.symm.toRingHom

/-- Associated elements give equal `emultiplicity` on the left. -/
private lemma emultiplicity_eq_of_associated_left {R : Type*} [CommRing R] {p q x : R}
    (h : Associated p q) : emultiplicity p x = emultiplicity q x :=
  emultiplicity_eq_emultiplicity_iff.mpr fun n => by
    obtain ⟨u, hu⟩ := h
    have hpow : p ^ n * ((u ^ n : Rˣ) : R) = q ^ n := by
      rw [← hu, mul_pow, Units.val_pow_eq_pow_val]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨(((u⁻¹ : Rˣ) ^ n : Rˣ) : R) * c, ?_⟩
      calc
        x = p ^ n * c := hc
        _ = p ^ n * (((u ^ n * (u⁻¹) ^ n : Rˣ) : R)) * c := by
              have h1 : ((u ^ n * (u⁻¹) ^ n : Rˣ) : R) = 1 := by
                rw [← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
              rw [h1, mul_one]
        _ = (p ^ n * ((u ^ n : Rˣ) : R)) * ((((u⁻¹ : Rˣ) ^ n : Rˣ) : R) * c) := by
              simp only [Units.val_mul]; ring
        _ = q ^ n * ((((u⁻¹ : Rˣ) ^ n : Rˣ) : R) * c) := by rw [hpow]
    · rintro ⟨c, hc⟩
      refine ⟨((u ^ n : Rˣ) : R) * c, ?_⟩
      rw [hc, ← hpow]; ring

/-- In `ℚ[s, t]`, all three factors `s`, `t`, and `s + t^m` are irreducible and pairwise
non-associated for **every** `m : ℕ`. -/
theorem iiStarTwoVar_irred_factors (m : ℕ) :
    let s : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let t : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    let u : MvPolynomial (Fin 2) ℚ := s + t ^ m
    Irreducible s ∧ Irreducible t ∧ Irreducible u ∧
    ¬ Associated s t ∧ ¬ Associated s u ∧ ¬ Associated t u := by
  intro s t u
  let e : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 1) ℚ) :=
    MvPolynomial.finSuccEquiv ℚ 1
  have hs_irr : Irreducible s :=
    irreducible_of_ringEquiv e.toRingEquiv <| by
      have : e s = Polynomial.X + Polynomial.C 0 := by
        simp [e, s, MvPolynomial.finSuccEquiv_X_zero]
      change Irreducible (e s)
      rw [this]
      exact irreducible_X_add_C_of_isDomain 0
  have ht_irr : Irreducible t := by
    let sw : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)
    exact irreducible_of_ringEquiv (sw.trans e).toRingEquiv <| by
      have hsw : sw t = s := by simp [sw, s, t]
      have : e (sw t) = Polynomial.X + Polynomial.C 0 := by
        rw [hsw]; simp [e, s, MvPolynomial.finSuccEquiv_X_zero]
      change Irreducible (e (sw t))
      rw [this]
      exact irreducible_X_add_C_of_isDomain 0
  have hu_irr : Irreducible u :=
    irreducible_of_ringEquiv e.toRingEquiv <| by
      have hX1 : e t = Polynomial.C (MvPolynomial.X 0) :=
        MvPolynomial.finSuccEquiv_X_succ (R := ℚ) (n := 1) (j := 0)
      have hmap : e u = Polynomial.X + Polynomial.C (MvPolynomial.X 0 ^ m) := by
        change e (s + t ^ m) = _
        rw [map_add, map_pow, hX1, ← map_pow]
        simp [e, s, MvPolynomial.finSuccEquiv_X_zero]
      change Irreducible (e u)
      rw [hmap]
      exact irreducible_X_add_C_of_isDomain (MvPolynomial.X 0 ^ m)
  have hst : ¬ Associated s t := by
    intro h
    obtain ⟨c, hc⟩ := h.dvd
    have hev := congrArg (MvPolynomial.eval₂Hom (RingHom.id ℚ) ![0, 1]) hc
    simp [s, t] at hev
  have hsu : ¬ Associated s u := by
    intro h
    obtain ⟨c, hc⟩ := h.dvd
    have hev := congrArg (MvPolynomial.eval₂Hom (RingHom.id ℚ) ![0, 1]) hc
    simp [s, t, u] at hev
  have htu : ¬ Associated t u := by
    intro h
    obtain ⟨c, hc⟩ := h.dvd
    have hev := congrArg (MvPolynomial.eval₂Hom (RingHom.id ℚ) ![1, 0]) hc
    simp only [map_mul, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
      map_add, map_pow, zero_mul, u, s, t] at hev
    cases m with
    | zero => norm_num at hev
    | succ k => norm_num [zero_pow (Nat.succ_ne_zero k)] at hev
  exact ⟨hs_irr, ht_irr, hu_irr, hst, hsu, htu⟩

/-- **Exact codimension-1 multiplicity bound for `Δ_m = 27 s¹⁰ t¹⁰ (s + t^m)²` in `ℚ[s, t]`**:
for **every** `m : ℕ` and **every** irreducible polynomial `p : MvPolynomial (Fin 2) ℚ`,
`emultiplicity p Δ_m ≤ 10` (uniformly independent of `m`!).
Moreover, `emultiplicity s Δ_m = 10`, `emultiplicity t Δ_m = 10`, and `emultiplicity (s + t^m) Δ_m = 2`. -/
theorem emultiplicity_iiStarTwoVarDisc_exact_and_le_ten (m : ℕ) :
    let s : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let t : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    let u : MvPolynomial (Fin 2) ℚ := s + t ^ m
    let Δ : MvPolynomial (Fin 2) ℚ := weierstrassDiscriminant 0 (rFoldIIstarG 2 m (by decide))
    emultiplicity s Δ = 10 ∧
    emultiplicity t Δ = 10 ∧
    emultiplicity u Δ = 2 ∧
    (∀ p : MvPolynomial (Fin 2) ℚ, Irreducible p →
      emultiplicity p Δ ≤ 10 ∧ (emultiplicity p Δ).toNat ≤ 10) := by
  intro s t u Δ
  have hΔ_eq : Δ = (27 : MvPolynomial (Fin 2) ℚ) * s ^ 10 * t ^ 10 * u ^ 2 := by
    dsimp only [Δ]
    rw [rFoldIIstarG_two_eq_map_iiStarTwoVarG, weierstrassDiscriminant_zero_f, iiStarTwoVarG]
    simp only [map_mul, map_pow, map_add, MvPolynomial.map_X, s, t, u]
    ring
  obtain ⟨hs_irr, ht_irr, hu_irr, hst, hsu, htu⟩ := iiStarTwoVar_irred_factors m
  have h27_unit : IsUnit (27 : MvPolynomial (Fin 2) ℚ) := by
    have h : (27 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C (27 : ℚ) := by
      rw [← map_ofNat MvPolynomial.C 27]
    rw [h]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (27 : ℚ) ≠ 0)).map MvPolynomial.C
  have hem_unit : ∀ p : MvPolynomial (Fin 2) ℚ, Irreducible p →
      emultiplicity p (27 : MvPolynomial (Fin 2) ℚ) = 0 := fun p hp =>
    emultiplicity_eq_zero.mpr fun hdvd => hp.not_isUnit (isUnit_of_dvd_unit hdvd h27_unit)
  have hem_pow_zero : ∀ (p q : MvPolynomial (Fin 2) ℚ) (k : ℕ),
      Irreducible p → Irreducible q → ¬ Associated p q → emultiplicity p (q ^ k) = 0 := by
    intro p q k hp hq hna
    have hprime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
    exact emultiplicity_eq_zero.mpr fun hdvd =>
      hna ((hp.dvd_irreducible_iff_associated hq).mp (hprime.dvd_of_dvd_pow hdvd))
  have hem_s : emultiplicity s Δ = 10 := by
    have hpr : Prime s := UniqueFactorizationMonoid.irreducible_iff_prime.mp hs_irr
    rw [hΔ_eq, emultiplicity_mul hpr, emultiplicity_mul hpr, emultiplicity_mul hpr,
        hem_unit s hs_irr, emultiplicity_pow_self_of_prime hpr 10,
        hem_pow_zero s t 10 hs_irr ht_irr hst, hem_pow_zero s u 2 hs_irr hu_irr hsu]
    simp
  have hem_t : emultiplicity t Δ = 10 := by
    have hpr : Prime t := UniqueFactorizationMonoid.irreducible_iff_prime.mp ht_irr
    rw [hΔ_eq, emultiplicity_mul hpr, emultiplicity_mul hpr, emultiplicity_mul hpr,
        hem_unit t ht_irr, hem_pow_zero t s 10 ht_irr hs_irr (fun h => hst h.symm),
        emultiplicity_pow_self_of_prime hpr 10, hem_pow_zero t u 2 ht_irr hu_irr htu]
    simp
  have hem_u : emultiplicity u Δ = 2 := by
    have hpr : Prime u := UniqueFactorizationMonoid.irreducible_iff_prime.mp hu_irr
    rw [hΔ_eq, emultiplicity_mul hpr, emultiplicity_mul hpr, emultiplicity_mul hpr,
        hem_unit u hu_irr, hem_pow_zero u s 10 hu_irr hs_irr (fun h => hsu h.symm),
        hem_pow_zero u t 10 hu_irr ht_irr (fun h => htu h.symm),
        emultiplicity_pow_self_of_prime hpr 2]
    simp
  refine ⟨hem_s, hem_t, hem_u, fun p hp => ?_⟩
  have hle : emultiplicity p Δ ≤ 10 := by
    by_cases hps : Associated p s
    · rw [emultiplicity_eq_of_associated_left hps, hem_s]
    · by_cases hpt : Associated p t
      · rw [emultiplicity_eq_of_associated_left hpt, hem_t]
      · by_cases hpu : Associated p u
        · rw [emultiplicity_eq_of_associated_left hpu, hem_u]
          exact_mod_cast (by decide : 2 ≤ 10)
        · have hpr : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
          rw [hΔ_eq, emultiplicity_mul hpr, emultiplicity_mul hpr, emultiplicity_mul hpr,
              hem_unit p hp, hem_pow_zero p s 10 hp hs_irr hps,
              hem_pow_zero p t 10 hp ht_irr hpt, hem_pow_zero p u 2 hp hu_irr hpu]
          simp
  refine ⟨hle, ?_⟩
  have h10 : ((10 : ℕ) : ℕ∞) = 10 := rfl
  rw [← h10] at hle
  have := ENat.toNat_le_toNat hle (ENat.natCast_ne_top 10)
  simpa using this

/-- **Formal codimension-1 vs codimension-2 separation theorem**:
for the `r = 2` `II*` tangent collision family `f = 0, g_m = s⁵ t⁵ (s + t^m)`:
1. For **every** `0 < t < 1/10`, **every** `m : ℕ`, and **every** irreducible codimension-1 divisor
   `p ∈ ℚ[s, t]`, `t * mult_p(Δ_m) < 1` uniformly!
2. Yet for **every** `t > 0`, there exists `m ≥ 1` such that the codimension-2 weighted-blowup
   discrepancy (reusing `WeierstrassHigherDimTangent.rFoldIIstar_weighted_and_discrepancy`) is
   strictly negative (`1 - (72m + 60) * t < 0`)!

**Consequence**: no codimension-1 HMTC multiplicity bound can logically imply codimension-2
`lct(X, π^* Δ) ≥ δ > 0` or full `klt`/`slc`. -/
theorem codim1_cannot_imply_codim2_lct :
    (∀ t : ℚ, 0 < t → t < 1 / 10 →
      ∀ m : ℕ, ∀ p : MvPolynomial (Fin 2) ℚ, Irreducible p →
        t * ((emultiplicity p (weierstrassDiscriminant 0 (rFoldIIstarG 2 m (by decide)))).toNat : ℚ) < 1) ∧
    (∀ t : ℚ, 0 < t →
      ∃ m : ℕ, 1 ≤ m ∧
        ((∑ i : Fin 4, rFoldIIstarWeight 2 m i : ℕ) : ℚ) -
          (6 * (6 * m + 5) : ℚ) - t * (72 * m + 60 : ℚ) < 0) := by
  constructor
  · intro t ht0 ht10 m p hp
    have hle10 : (emultiplicity p (weierstrassDiscriminant 0 (rFoldIIstarG 2 m (by decide)))).toNat ≤ 10 :=
      ((emultiplicity_iiStarTwoVarDisc_exact_and_le_ten m).2.2.2 p hp).2
    have hle10Q : ((emultiplicity p (weierstrassDiscriminant 0 (rFoldIIstarG 2 m (by decide)))).toNat : ℚ) ≤ 10 := by
      exact_mod_cast hle10
    nlinarith
  · intro t ht
    obtain ⟨m, hm, hlt⟩ := rFoldIIstar_no_uniform_lct_bound 2 t ht
    have hwd := rFoldIIstar_weighted_and_discrepancy 2 m (by decide) hm
    refine ⟨m, by omega, ?_⟩
    rw [hwd.2.2.2.1 t]
    have hpos : (0 : ℚ) < 72 * m + 60 := by positivity
    have hmul : 1 < t * (72 * m + 60 : ℚ) := (div_lt_iff₀ hpos).mp hlt
    linarith

/-- Concrete specialization at `t = 1/12`: every codimension-1 coefficient across **all** `m : ℕ`
is at most `5/6 < 1`, yet at `m = 1` the codimension-2 weighted-blowup discrepancy is `-10 < 0`. -/
theorem codim1_lt_one_but_codim2_neg_at_one_twelfth :
    (∀ m : ℕ, ∀ p : MvPolynomial (Fin 2) ℚ, Irreducible p →
      (1 / 12 : ℚ) *
        ((emultiplicity p (weierstrassDiscriminant 0 (rFoldIIstarG 2 m (by decide)))).toNat : ℚ) ≤ 5 / 6 ∧
      (1 / 12 : ℚ) *
        ((emultiplicity p (weierstrassDiscriminant 0 (rFoldIIstarG 2 m (by decide)))).toNat : ℚ) < 1) ∧
    (((∑ i : Fin 4, rFoldIIstarWeight 2 1 i : ℕ) : ℚ) -
      (6 * (6 * 1 + 5) : ℚ) - (1 / 12 : ℚ) * (72 * 1 + 60 : ℚ) = -10) := by
  constructor
  · intro m p hp
    have hle10 : ((emultiplicity p (weierstrassDiscriminant 0 (rFoldIIstarG 2 m (by decide)))).toNat : ℚ) ≤ 10 := by
      exact_mod_cast ((emultiplicity_iiStarTwoVarDisc_exact_and_le_ten m).2.2.2 p hp).2
    exact ⟨by linarith, by linarith⟩
  · have hwd := rFoldIIstar_weighted_and_discrepancy 2 1 (by decide) (by decide)
    have hdis := hwd.2.2.2.1 (1 / 12 : ℚ)
    push_cast at hdis ⊢
    rw [hdis]
    norm_num

end BirkarProblem6.TensorGeometry

end
