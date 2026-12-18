import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Multiplicity
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic
import BirkarProblem6.Core.NumericalData

/-!
# Cokernel Rules, Twist/Unit Cancellation, and Maximal Minors (`Fitt_0`)

Formalizes Birkar `arXiv:2612.25799v1` Section 4.4 (`thm-cokernel-functorial-div-rules`)
and Problem (6)'s non-square maximal-minor ideal `Fitt_0(coker Φ)`:
1. Exact determinant invariance under `β ∘ Φ' = u (ℓ • Φ) ∘ α` with `α, β ∈ GL(n, R)`
   and units `u, ℓ ∈ Rˣ` (simultaneous line-bundle twist & unit cancellation).
2. Ideal & DVR multiplicity invariance (`emultiplicity π (det Φ') = emultiplicity π (det Φ)`).
3. Maximal minor ideal `maxMinorIdeal Φ` (`Fitt_0(coker Φ)`):
   - equals `Ideal.span {Φ.det}` in the square case (`m = n`);
   - strictly invariant under `GL(m, R) × GL(n, R)` and unit scaling;
   - commutes with **arbitrary** ring base change `φ : R →+* S`;
   - **counterexample**: taking the codimension-1 (divisorial) part of `Z(Fitt_0(coker Φ))`
     does **NOT** commute with arbitrary base change (`Φ = [X₀, X₁]` under `X₁ ↦ 0`).
-/

namespace BirkarProblem6.Rules

open Matrix

/-! ## 1. Determinant Cancellation (§4.4 `thm-cokernel-functorial-div-rules`) -/

private theorem gl_det_isUnit {R : Type*} [CommRing R] {n : ℕ} (M : GL (Fin n) R) :
    IsUnit M.val.det := by
  have h1 : M.val.det * M⁻¹.val.det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  have h2 : M⁻¹.val.det * M.val.det = 1 := by
    rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  exact ⟨⟨M.val.det, M⁻¹.val.det, h1, h2⟩, rfl⟩

/-- Exact algebraic determinant cancellation for a square compatibility diagram
`B * Φ' = u • (ℓ • Φ) * A` with `A, B ∈ GL(n, R)` and `u, ℓ ∈ Rˣ`. -/
theorem det_associated_of_compat {R : Type*} [CommRing R] {n : ℕ}
    {Φ Φ' : Matrix (Fin n) (Fin n) R}
    (A B : GL (Fin n) R) (u ℓ : Rˣ)
    (hcompat : B.val * Φ' = ((u * ℓ : Rˣ) : R) • (Φ * A.val)) :
    Associated Φ'.det Φ.det := by
  have hdet := congrArg Matrix.det hcompat
  rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul] at hdet
  rcases gl_det_isUnit B with ⟨uB, huB⟩
  rcases gl_det_isUnit A with ⟨uA, huA⟩
  rcases (u * ℓ).isUnit.pow n with ⟨uS, huS⟩
  have h1 : (uB : R) * Φ'.det = (uS : R) * (Φ.det * (uA : R)) := by
    simpa [huB, huA, huS] using hdet
  have hrel : Φ.det * ((uB⁻¹ * (uS * uA) : Rˣ) : R) = Φ'.det := by
    calc
      Φ.det * ((uB⁻¹ * (uS * uA) : Rˣ) : R)
          = (uB⁻¹ : Rˣ).val * ((uS : R) * (Φ.det * (uA : R))) := by
              simp only [Units.val_mul]; ring
      _ = (uB⁻¹ : Rˣ).val * ((uB : R) * Φ'.det) := by rw [← h1]
      _ = ((uB⁻¹ * uB : Rˣ) : R) * Φ'.det := by simp only [Units.val_mul]; ring
      _ = Φ'.det := by simp
  exact (show Associated Φ.det Φ'.det from ⟨uB⁻¹ * (uS * uA), hrel⟩).symm

/-- Associated determinants generate the exact same principal ideal (same zero divisor). -/
theorem span_det_eq_of_compat {R : Type*} [CommRing R] {n : ℕ}
    {Φ Φ' : Matrix (Fin n) (Fin n) R}
    (A B : GL (Fin n) R) (u ℓ : Rˣ)
    (hcompat : B.val * Φ' = ((u * ℓ : Rˣ) : R) • (Φ * A.val)) :
    Ideal.span ({Φ'.det} : Set R) = Ideal.span ({Φ.det} : Set R) := by
  obtain ⟨w, hw⟩ := det_associated_of_compat A B u ℓ hcompat
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    refine ⟨(w⁻¹ : Rˣ).val, ?_⟩
    rw [← hw, mul_assoc, ← Units.val_mul]
    simp
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨w.val, hw.symm⟩

/-- Over a DVR (such as `O_{X,E}` at a prime divisor `E`), the compatibility diagram
preserves the exact divisor multiplicity `emultiplicity π (det Φ)`. -/
theorem emultiplicity_det_eq_of_compat {R : Type*} [CommRing R] {n : ℕ}
    {Φ Φ' : Matrix (Fin n) (Fin n) R}
    (π : R) (A B : GL (Fin n) R) (u ℓ : Rˣ)
    (hcompat : B.val * Φ' = ((u * ℓ : Rˣ) : R) • (Φ * A.val)) :
    emultiplicity π Φ'.det = emultiplicity π Φ.det := by
  have hassoc := det_associated_of_compat A B u ℓ hcompat
  exact (emultiplicity_eq_emultiplicity_iff.mpr fun k => by
    constructor
    · intro hd
      obtain ⟨w, hw⟩ := hassoc
      rw [← hw]
      exact dvd_mul_of_dvd_left hd _
    · intro hd
      obtain ⟨w, hw⟩ := hassoc.symm
      rw [← hw]
      exact dvd_mul_of_dvd_left hd _)

/-- Class-group cancellation of the simultaneous line-bundle twist `L`:
`[det(F ⊗ L)] - [det(E ⊗ L)] = [det F] - [det E]` for any common rank `r`. -/
theorem det_class_twist_cancel {G : Type*} [AddCommGroup G]
    (detE detF L : G) (r : ℕ) :
    (detF + r • L) - (detE + r • L) = detF - detE := by
  abel

/-! ## 2. Maximal Minors & `Fitt_0(coker Φ)` (Problem 6) -/

/-- The `0`-th Fitting ideal `Fitt_0(coker Φ)` of a presentation
`Φ : R^n → R^m` (`m ≤ n`), defined as the ideal generated by all `m × m`
maximal minors of `Φ`. -/
def maxMinorIdeal {R : Type*} [CommRing R] {m n : ℕ}
    (Φ : Matrix (Fin m) (Fin n) R) : Ideal R :=
  Ideal.span (Set.range fun f : Fin m → Fin n => (Φ.submatrix id f).det)

/-- **Obligation 2A (upgraded to ideals)**:
For a square matrix (`m = n`), `maxMinorIdeal Φ = Ideal.span {Φ.det}`. -/
theorem maxMinorIdeal_square {R : Type*} [CommRing R] {m : ℕ}
    (Φ : Matrix (Fin m) (Fin m) R) :
    maxMinorIdeal Φ = Ideal.span ({Φ.det} : Set R) := by
  apply le_antisymm
  · rw [maxMinorIdeal, Ideal.span_le]
    rintro _ ⟨f, rfl⟩
    change (Φ.submatrix id f).det ∈ Ideal.span {Φ.det}
    rw [Ideal.mem_span_singleton]
    by_cases hbij : Function.Bijective f
    · let e : Equiv.Perm (Fin m) := Equiv.ofBijective f hbij
      have hsub : Φ.submatrix id f = Φ.submatrix id e := rfl
      rw [hsub, Matrix.det_permute']
      exact dvd_mul_left Φ.det _
    · have hnotinj : ¬ Function.Injective f := fun hinj =>
        hbij (Finite.injective_iff_bijective.mp hinj)
      obtain ⟨i, j, hfeq, hij⟩ := Function.not_injective_iff.mp hnotinj
      have hzero : (Φ.submatrix id f).det = 0 := by
        apply Matrix.det_zero_of_column_eq hij
        intro r
        simp [hfeq]
      rw [hzero]
      exact dvd_zero _
  · rw [Ideal.span_singleton_le_iff_mem]
    refine Ideal.subset_span ⟨id, ?_⟩
    show (Φ.submatrix id id).det = Φ.det
    rw [Matrix.submatrix_id_id]

/-- **Arbitrary base change commutes with `Fitt_0(coker Φ)`**:
for every ring homomorphism `φ : R →+* S`, `φ(maxMinorIdeal Φ) S = maxMinorIdeal (Φ.map φ)`. -/
theorem maxMinorIdeal_map {R S : Type*} [CommRing R] [CommRing S] {m n : ℕ}
    (φ : R →+* S) (Φ : Matrix (Fin m) (Fin n) R) :
    Ideal.map φ (maxMinorIdeal Φ) = maxMinorIdeal (Φ.map φ) := by
  rw [maxMinorIdeal, maxMinorIdeal, Ideal.map_span, ← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext f
  change φ (Φ.submatrix id f).det = ((Φ.map φ).submatrix id f).det
  rw [RingHom.map_det]
  rfl

/-- Cauchy–Binet expansion proving `((Φ * A).submatrix id g).det ∈ maxMinorIdeal Φ`:
summing over `σ` inside each `f : Fin m → Fin n` extracts `(Φ.submatrix id f).det`! -/
theorem det_mul_mem_maxMinorIdeal_right {R : Type*} [CommRing R] {m n p : ℕ}
    (Φ : Matrix (Fin m) (Fin n) R) (A : Matrix (Fin n) (Fin p) R)
    (g : Fin m → Fin p) :
    ((Φ * A).submatrix id g).det ∈ maxMinorIdeal Φ := by
  have hsum :
      ((Φ * A).submatrix id g).det =
        ∑ f : Fin m → Fin n,
          (∏ i : Fin m, A (f i) (g i)) * (Φ.submatrix id f).det := by
    rw [Matrix.det_apply]
    trans (∑ σ : Equiv.Perm (Fin m),
        ∑ f : Fin m → Fin n,
          Equiv.Perm.sign σ • ((∏ i : Fin m, A (f i) (g i)) * (∏ i : Fin m, Φ (σ i) (f i))))
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.smul_sum]
      congr 1
      change ∏ i : Fin m, (∑ k : Fin n, Φ (σ i) k * A k (g i)) = _
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, mul_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Matrix.det_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Units.smul_def, zsmul_eq_mul]
      ring
  rw [hsum]
  exact Ideal.sum_mem _ fun f _ =>
    Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨f, rfl⟩)

/-- Left multiplication by any matrix `B : m × m` maps `maxMinorIdeal (B * Φ) ≤ maxMinorIdeal Φ`. -/
theorem maxMinorIdeal_mul_left_le {R : Type*} [CommRing R] {m n : ℕ}
    (B : Matrix (Fin m) (Fin m) R) (Φ : Matrix (Fin m) (Fin n) R) :
    maxMinorIdeal (B * Φ) ≤ maxMinorIdeal Φ := by
  rw [maxMinorIdeal, Ideal.span_le]
  rintro _ ⟨f, rfl⟩
  change ((B * Φ).submatrix id f).det ∈ maxMinorIdeal Φ
  have hsub : (B * Φ).submatrix id f = B * Φ.submatrix id f := by
    ext i j; simp [Matrix.mul_apply]
  rw [hsub, Matrix.det_mul]
  exact Ideal.mul_mem_left _ B.det (Ideal.subset_span ⟨f, rfl⟩)

/-- Right multiplication by any matrix `A : n × p` maps `maxMinorIdeal (Φ * A) ≤ maxMinorIdeal Φ`. -/
theorem maxMinorIdeal_mul_right_le {R : Type*} [CommRing R] {m n p : ℕ}
    (Φ : Matrix (Fin m) (Fin n) R) (A : Matrix (Fin n) (Fin p) R) :
    maxMinorIdeal (Φ * A) ≤ maxMinorIdeal Φ := by
  rw [maxMinorIdeal, Ideal.span_le]
  rintro _ ⟨g, rfl⟩
  exact det_mul_mem_maxMinorIdeal_right Φ A g

/-- Unit scaling preserves `maxMinorIdeal`. -/
theorem maxMinorIdeal_unit_smul {R : Type*} [CommRing R] {m n : ℕ}
    (u : Rˣ) (Φ : Matrix (Fin m) (Fin n) R) :
    maxMinorIdeal ((u : R) • Φ) = maxMinorIdeal Φ := by
  apply le_antisymm
  · rw [maxMinorIdeal, Ideal.span_le]
    rintro _ ⟨f, rfl⟩
    change (((u : R) • Φ).submatrix id f).det ∈ maxMinorIdeal Φ
    have hsm : ((u : R) • Φ).submatrix id f = (u : R) • (Φ.submatrix id f) := rfl
    rw [hsm, Matrix.det_smul, Fintype.card_fin]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨f, rfl⟩)
  · rw [maxMinorIdeal, Ideal.span_le]
    rintro _ ⟨f, rfl⟩
    have hsm : ((u : R) • Φ).submatrix id f = (u : R) • (Φ.submatrix id f) := rfl
    have hmem : (((u : R) • Φ).submatrix id f).det ∈ maxMinorIdeal ((u : R) • Φ) :=
      Ideal.subset_span ⟨f, rfl⟩
    rw [hsm, Matrix.det_smul, Fintype.card_fin] at hmem
    have hinv := Ideal.mul_mem_left _ ((u⁻¹ : Rˣ) ^ m : R) hmem
    have hcancel : (((u⁻¹ : Rˣ) ^ m : R)) * ((u : R) ^ m * (Φ.submatrix id f).det) =
        (Φ.submatrix id f).det := by
      rw [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
    rwa [hcancel] at hinv

/-- **Exact `GL(m, R) × GL(n, R)` + twist/unit invariance of `Fitt_0(coker Φ)`**:
This is the non-square generalization of Birkar §4.4's compatibility lemma! -/
theorem maxMinorIdeal_eq_of_compat {R : Type*} [CommRing R] {m n : ℕ}
    {Φ Φ' : Matrix (Fin m) (Fin n) R}
    (A : GL (Fin n) R) (B : GL (Fin m) R) (u ℓ : Rˣ)
    (hcompat : B.val * Φ' = ((u * ℓ : Rˣ) : R) • (Φ * A.val)) :
    maxMinorIdeal Φ' = maxMinorIdeal Φ := by
  have h1 : maxMinorIdeal (B.val * Φ') = maxMinorIdeal Φ' := by
    apply le_antisymm
    · exact maxMinorIdeal_mul_left_le _ _
    · calc
        maxMinorIdeal Φ' = maxMinorIdeal ((B⁻¹.val * B.val) * Φ') := by
          simp
        _ = maxMinorIdeal (B⁻¹.val * (B.val * Φ')) := by
          rw [Matrix.mul_assoc]
        _ ≤ maxMinorIdeal (B.val * Φ') := maxMinorIdeal_mul_left_le _ _
  have h2 : maxMinorIdeal (Φ * A.val) = maxMinorIdeal Φ := by
    apply le_antisymm
    · exact maxMinorIdeal_mul_right_le _ _
    · calc
        maxMinorIdeal Φ = maxMinorIdeal (Φ * (A.val * A⁻¹.val)) := by
          simp
        _ = maxMinorIdeal ((Φ * A.val) * A⁻¹.val) := by
          rw [Matrix.mul_assoc]
        _ ≤ maxMinorIdeal (Φ * A.val) := maxMinorIdeal_mul_right_le _ _
  rw [← h1, hcompat, maxMinorIdeal_unit_smul (u * ℓ), h2]

/-! ## 3. Counterexample: Divisorial Part of `Z(Fitt_0)` Fails Base Change -/

/-- The `1 × 2` morphism `[X₀, X₁] : R² → R` over `R = ℚ[X₀, X₁]`. -/
noncomputable def exampleNonSquare : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin 2) ℚ) :=
  fun _ j => MvPolynomial.X j

/-- Helper: if `q ∈ ℚ[X₀, X₁]` vanishes under `X₀ ↦ 0, X₁ ↦ X`, then `X₀ ∣ q`.
Proved cleanly via `MvPolynomial.finSuccEquiv ℚ 1 : ℚ[X₀, X₁] ≃ₐ[ℚ] (ℚ[X₁])[X₀]`! -/
private theorem dvd_X0_of_eval_zero {q : MvPolynomial (Fin 2) ℚ}
    (hq : MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X] q = 0) :
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ∣ q := by
  let e : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 1) ℚ) :=
    MvPolynomial.finSuccEquiv ℚ 1
  let ψ : MvPolynomial (Fin 1) ℚ ≃ₐ[ℚ] Polynomial ℚ :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X))
      (Polynomial.aeval (MvPolynomial.X 0))
      (by ext; simp)
      (by ext i; fin_cases i; simp)
  have heq : ∀ q' : MvPolynomial (Fin 2) ℚ,
      ψ ((e q').coeff 0) = MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X] q' := by
    intro q'
    induction q' using MvPolynomial.induction_on with
    | C a =>
      simp [e, ψ, MvPolynomial.finSuccEquiv_apply]
    | add p r ihp ihr =>
      simp only [map_add, Polynomial.coeff_add, ihp, ihr]
    | mul_X p i ihp =>
      fin_cases i
      · simp [e, MvPolynomial.finSuccEquiv_X_zero]
      · have hX1 : e (MvPolynomial.X (1 : Fin 2)) = Polynomial.C (MvPolynomial.X 0) :=
          MvPolynomial.finSuccEquiv_X_succ (R := ℚ) (n := 1) (j := 0)
        rw [map_mul, show (fun i : Fin 2 => i) ⟨1, by decide⟩ = (1 : Fin 2) from rfl,
          hX1, Polynomial.coeff_mul_C, map_mul, ihp]
        simp [ψ]
  have hc0 : (e q).coeff 0 = 0 := ψ.injective (by rw [heq q, hq, map_zero])
  have hdvd : (Polynomial.X : Polynomial (MvPolynomial (Fin 1) ℚ)) ∣ e q :=
    Polynomial.X_dvd_iff.mpr hc0
  rcases hdvd with ⟨r, hr⟩
  refine ⟨e.symm r, ?_⟩
  have hsym := congrArg e.symm hr
  rw [AlgEquiv.symm_apply_apply, map_mul] at hsym
  have hX : e.symm Polynomial.X = MvPolynomial.X (0 : Fin 2) := by
    apply e.injective
    simp [e, MvPolynomial.finSuccEquiv_X_zero]
  rwa [hX] at hsym

/-- On the total space `𝔸²_ℚ`, `Fitt_0(coker [X₀, X₁]) = ⟨X₀, X₁⟩`, which is NOT contained
in any proper principal ideal `⟨g⟩` — i.e., its divisorial part is zero! -/
theorem exampleNonSquare_no_proper_principal_divisor :
    ∀ g : MvPolynomial (Fin 2) ℚ,
      maxMinorIdeal exampleNonSquare ≤ Ideal.span {g} → IsUnit g := by
  intro g hg
  have hmem : ∀ j : Fin 2, MvPolynomial.X j ∈ maxMinorIdeal exampleNonSquare := fun j =>
    Ideal.subset_span ⟨fun _ => j, by simp [exampleNonSquare]⟩
  obtain ⟨q0, hq0⟩ := Ideal.mem_span_singleton.mp (hg (hmem 0))
  obtain ⟨q1, hq1⟩ := Ideal.mem_span_singleton.mp (hg (hmem 1))
  let φ : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
    MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X]
  have h1 : φ g * φ q1 = Polynomial.X := by
    simpa [φ] using (congrArg φ hq1).symm
  have h0 : φ g * φ q0 = 0 := by
    simpa [φ] using (congrArg φ hq0).symm
  have hφg_ne : φ g ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h1
    exact Polynomial.X_ne_zero h1.symm
  have hφq0 : φ q0 = 0 := (mul_eq_zero.mp h0).resolve_left hφg_ne
  obtain ⟨r0, hr0⟩ := dvd_X0_of_eval_zero hφq0
  have hX0_eq : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * (g * r0) =
      MvPolynomial.X 0 * 1 := by
    calc
      MvPolynomial.X 0 * (g * r0) = g * (MvPolynomial.X 0 * r0) := by ring
      _ = g * q0 := by rw [← hr0]
      _ = MvPolynomial.X 0 := hq0.symm
      _ = MvPolynomial.X 0 * 1 := (mul_one _).symm
  have hX0_ne : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ≠ 0 :=
    MvPolynomial.X_ne_zero 0
  have hinv : g * r0 = 1 := mul_left_cancel₀ hX0_ne hX0_eq
  exact ⟨⟨g, r0, hinv, by rw [mul_comm]; exact hinv⟩, rfl⟩

/-- After base change `X₁ ↦ 0` to `𝔸¹_ℚ = Spec ℚ[X]`, `Fitt_0` becomes the **proper**
principal divisor ideal `⟨X⟩` (height 1, non-unit)! Thus taking the divisorial part
does **not** commute with arbitrary base change. -/
theorem exampleNonSquare_baseChange_has_divisor :
    let φ : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
      MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0]
    maxMinorIdeal (exampleNonSquare.map φ) = Ideal.span {Polynomial.X} ∧
      ¬ IsUnit (Polynomial.X : Polynomial ℚ) := by
  intro φ
  constructor
  · rw [← maxMinorIdeal_map]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap, maxMinorIdeal, Ideal.span_le]
      rintro _ ⟨f, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton,
        exampleNonSquare, Matrix.submatrix_apply, Matrix.det_fin_one]
      generalize f 0 = j
      fin_cases j <;> simp [φ]
    · rw [Ideal.span_singleton_le_iff_mem]
      have hmem : MvPolynomial.X (0 : Fin 2) ∈ maxMinorIdeal exampleNonSquare :=
        Ideal.subset_span ⟨fun _ => 0, by simp [exampleNonSquare]⟩
      have := Ideal.mem_map_of_mem φ hmem
      simpa [φ] using this
  · exact Polynomial.not_isUnit_X

end BirkarProblem6.Rules
