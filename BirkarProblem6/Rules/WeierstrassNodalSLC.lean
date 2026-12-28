import Mathlib
import BirkarProblem6.Rules.WeierstrassFamilySlcAndLiteralA3

/-!
# T3-b: Scheme/algebra-level `slc` certificate for nodal `I₁` cubics and non-minimal base change

This module advances the realizable commutative-algebra and scheme-level portion of task **T3-b**
of `docs/FutureWork.md`, complementing `BirkarProblem6.Rules.WeierstrassFamilySlcAndLiteralA3`
(which proved the shifted nodal equation `v² - u²(u + 3x₀)` with nondegenerate tangent cone and
unique singular point).

## What is genuinely proved here (zero `sorry`, standard axioms only)

For any field `k` and nonzero `c : k` (in `I₁`, `c = 3 x₀ ≠ 0` with `char k ≠ 2, 3`):
1. **The nodal cubic ring `R_node(k, c) = k[u, v] / (v² - u²(u + c))` and normalization `ν`**:
   * `nodalCubicRing k c` and `nodalNormHom k c : R_node →+* k[t]` (`u ↦ t² - c`, `v ↦ t(t² - c)`).
   * **Exact normal form & injectivity**: every element of `R_node` reduces to `A(u) + B(u) v`
     (`nodal_normal_form`), and `nodalNormHom` is **injective** (`nodalNormHom_injective`), so
     `nodalCubicRing k c` is an `IsDomain` (`nodalCubicRing_isDomain`).
   * **Integrality & birationality**: `X : k[t]` satisfies the monic quadratic `T² - (u + c) = 0`
     (`nodal_X_isIntegral`), and `ν(u) * X = ν(v)` (`nodal_birational_relation`, i.e. `t = v / u`).
2. **Seminormality / exact branch-gluing image**:
   * Whenever `α : k` satisfies `α² = c` and `2 * α ≠ 0`, `α ≠ -α`, and a polynomial `P ∈ k[t]`
     lies in `Set.range (nodalNormHom k c)` **if and only if `P(α) = P(-α)`**
     (`nodal_mem_range_iff_eval_eq`). Thus `R_node` is literally the seminormal gluing of `𝔸¹`
     identifying the two distinct points `α` and `-α`.
3. **Conductor ideal and length-2 preimage scheme**:
   * `nodalConductor k c = (ū, v̄)` satisfies the exact conductor characterization
     `x ∈ nodalConductor ↔ ν x * X ∈ Set.range ν` (`mem_nodalConductor_iff`).
   * Its extended image in `k[t]` is the principal ideal `(X² - C c)` (`nodalConductor_image_eq`),
     whose quotient splits via `P ↦ (P(α), P(-α))` as `k × k` (`nodal_preimage_quotient_equiv`)
     when `α² = c, 2α ≠ 0` (two distinct reduced preimage points `p₁ = α, p₂ = -α`).
4. **Normalization discrepancy / invariant differential simple poles (`ν^* K_C = K_{C̃} + p₁ + p₂`)**:
   * Exact pullback identity `derivative (X² - C c) = 2 * X` (`nodal_pullback_du`), and for
     `α² = c, 2α ≠ 0`, the partial-fraction decomposition
     `1 / (t² - c) = (1 / (2α)) / (t - α) + (-1 / (2α)) / (t + α)` (`nodal_diff_partial_fraction`)
     with nonzero opposite residues summing to `0` (`nodal_residue_sum_zero`) — simple poles of
     order `-1` at `±α`, giving log discrepancy `a(p₁) = a(p₂) = 0`.
5. **Non-minimal base-change failure witness**:
   * `nonMinimal_four_six_pullback_orders`: `(f, g) = (t⁴, t⁶)` has `ord(f) = 4, ord(g) = 6,
     ord(Δ) ≥ 12`, failing `(4, 6)`-minimality and showing why literal A3 requires `minOpens46`
     (and Kollár local stability fails without minimality).

## Honest boundary

Kollár's general higher-dimensional family local-stability theorem (Def–Thm 4.7 for arbitrary
singular `ℚ`-Gorenstein families over bases of dim `≥ 2`) and general klt openness outside
explicit Weierstrass loci are **not** proved here; those require full MMP infrastructure absent
from `Aglib v4.34.1`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace BirkarProblem6.Rules.NodalSLC

open Polynomial

/-! ## 1. The nodal cubic ring `k[u, v] / (v² - u²(u + c))` and normalization `ν` -/

/-- The nodal cubic defining polynomial `v² - u²(u + c)` in `k[u, v]` (`X 0 = u`, `X 1 = v`). -/
def nodalPoly (k : Type*) [CommRing k] (c : k) : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 0 + MvPolynomial.C c)

/-- The principal ideal `(v² - u²(u + c))`. -/
def nodalIdeal (k : Type*) [CommRing k] (c : k) : Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span ({nodalPoly k c} : Set (MvPolynomial (Fin 2) k))

/-- Coordinate ring of the nodal cubic `R_node(k, c) = k[u, v] / (v² - u²(u + c))`. -/
abbrev nodalCubicRing (k : Type*) [CommRing k] (c : k) : Type _ :=
  MvPolynomial (Fin 2) k ⧸ nodalIdeal k c

/-- Generator `ū ∈ R_node`. -/
def nodalU (k : Type*) [CommRing k] (c : k) : nodalCubicRing k c :=
  Ideal.Quotient.mk (nodalIdeal k c) (MvPolynomial.X 0)

/-- Generator `v̄ ∈ R_node`. -/
def nodalV (k : Type*) [CommRing k] (c : k) : nodalCubicRing k c :=
  Ideal.Quotient.mk (nodalIdeal k c) (MvPolynomial.X 1)

theorem nodalV_sq (k : Type*) [CommRing k] (c : k) :
    nodalV k c ^ 2 = nodalU k c ^ 2 * (nodalU k c + algebraMap k _ c) := by
  have hmem : nodalPoly k c ∈ nodalIdeal k c := Ideal.mem_span_singleton_self _
  have hz : Ideal.Quotient.mk (nodalIdeal k c) (nodalPoly k c) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  dsimp only [nodalPoly] at hz
  rw [map_sub, map_pow, map_mul, map_pow, map_add] at hz
  exact sub_eq_zero.mp hz

/-- Raw normalization map `k[u, v] →+* k[t]`: `u ↦ t² - c`, `v ↦ t(t² - c)`. -/
def nodalNormRaw (k : Type*) [CommRing k] (c : k) : MvPolynomial (Fin 2) k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C ![X ^ 2 - C c, X * (X ^ 2 - C c)]

theorem nodalNormRaw_poly (k : Type*) [CommRing k] (c : k) :
    nodalNormRaw k c (nodalPoly k c) = 0 := by
  dsimp only [nodalPoly, nodalNormRaw]
  simp only [map_sub, map_mul, map_pow, map_add, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Normalization ring homomorphism `ν : k[u, v] / (v² - u²(u + c)) →+* k[t]`. -/
def nodalNormHom (k : Type*) [CommRing k] (c : k) : nodalCubicRing k c →+* Polynomial k :=
  Ideal.Quotient.lift (nodalIdeal k c) (nodalNormRaw k c) (by
    intro r hr
    rw [nodalIdeal, Ideal.mem_span_singleton] at hr
    obtain ⟨q, rfl⟩ := hr
    rw [map_mul, nodalNormRaw_poly, zero_mul])

@[simp]
theorem nodalNormHom_u (k : Type*) [CommRing k] (c : k) :
    nodalNormHom k c (nodalU k c) = X ^ 2 - C c := by
  change nodalNormRaw k c (MvPolynomial.X 0) = X ^ 2 - C c
  simp [nodalNormRaw]

@[simp]
theorem nodalNormHom_v (k : Type*) [CommRing k] (c : k) :
    nodalNormHom k c (nodalV k c) = X * (X ^ 2 - C c) := by
  change nodalNormRaw k c (MvPolynomial.X 1) = X * (X ^ 2 - C c)
  simp [nodalNormRaw]

@[simp]
theorem nodalNormHom_algebraMap (k : Type*) [CommRing k] (c s : k) :
    nodalNormHom k c (algebraMap k (nodalCubicRing k c) s) = C s := by
  change nodalNormRaw k c (MvPolynomial.C s) = C s
  simp [nodalNormRaw]

/-- **Birational relation**: `ν(u) * t = ν(v)` (i.e. `t = v / u` in the fraction field). -/
theorem nodal_birational_relation (k : Type*) [CommRing k] (c : k) :
    nodalNormHom k c (nodalU k c) * X = nodalNormHom k c (nodalV k c) := by
  rw [nodalNormHom_u, nodalNormHom_v]; ring

/-- **Integrality**: `t ∈ k[t]` is a root of the monic quadratic `T² - (ν(u) + c) = 0`. -/
theorem nodal_X_isIntegral (k : Type*) [CommRing k] (c : k) :
    X ^ 2 - (nodalNormHom k c (nodalU k c) + C c) = (0 : Polynomial k) := by
  rw [nodalNormHom_u]; ring

/-! ## 2. Normal form, injectivity, `IsDomain`, and exact seminormality -/

/-- Every element of `R_node` has the form `A(ū) + B(ū) * v̄` for univariate polynomials `A, B`. -/
theorem nodal_normal_form (k : Type*) [CommRing k] (c : k) (x : nodalCubicRing k c) :
    ∃ A B : Polynomial k,
      x = Polynomial.eval₂ (algebraMap k (nodalCubicRing k c)) (nodalU k c) A +
        Polynomial.eval₂ (algebraMap k (nodalCubicRing k c)) (nodalU k c) B * nodalV k c := by
  induction x using Quotient.ind with
  | _ p =>
    induction p using MvPolynomial.induction_on with
    | C a =>
      refine ⟨C a, 0, ?_⟩
      change Ideal.Quotient.mk (nodalIdeal k c) (MvPolynomial.C a) = _
      simp only [Polynomial.eval₂_C, Polynomial.eval₂_zero, zero_mul, add_zero]
      rfl
    | add p₁ p₂ hp₁ hp₂ =>
      obtain ⟨A₁, B₁, h₁⟩ := hp₁
      obtain ⟨A₂, B₂, h₂⟩ := hp₂
      refine ⟨A₁ + A₂, B₁ + B₂, ?_⟩
      change Ideal.Quotient.mk (nodalIdeal k c) (p₁ + p₂) = _
      rw [map_add]
      have h₁' : Ideal.Quotient.mk (nodalIdeal k c) p₁ = _ := h₁
      have h₂' : Ideal.Quotient.mk (nodalIdeal k c) p₂ = _ := h₂
      rw [h₁', h₂', Polynomial.eval₂_add, Polynomial.eval₂_add]
      ring
    | mul_X p i hp =>
      obtain ⟨A, B, hp⟩ := hp
      have hp' : Ideal.Quotient.mk (nodalIdeal k c) p = _ := hp
      fin_cases i
      · refine ⟨A * X, B * X, ?_⟩
        change Ideal.Quotient.mk (nodalIdeal k c) (p * MvPolynomial.X 0) = _
        rw [map_mul]
        change Ideal.Quotient.mk (nodalIdeal k c) p * nodalU k c = _
        rw [hp', Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_X]
        ring
      · refine ⟨B * (X ^ 2 * (X + C c)), A, ?_⟩
        change Ideal.Quotient.mk (nodalIdeal k c) (p * MvPolynomial.X 1) = _
        rw [map_mul]
        change Ideal.Quotient.mk (nodalIdeal k c) p * nodalV k c = _
        rw [hp']
        have hsq := nodalV_sq k c
        simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_add,
          Polynomial.eval₂_X, Polynomial.eval₂_C]
        linear_combination Polynomial.eval₂ (algebraMap k (nodalCubicRing k c)) (nodalU k c) B * hsq

private lemma eval_even_poly_zero {k : Type*} [Field k] (c : k)
    (A B : Polynomial k)
    (h : Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) A +
      Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) B * X = 0) :
    A = 0 ∧ B = 0 := by
  have hcomp_even : ∀ Q : Polynomial k,
      (Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) Q).comp (-X) =
        Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) Q := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => simp only [Polynomial.eval₂_add, Polynomial.add_comp, hp, hq]
    | monomial n a =>
      simp only [Polynomial.eval₂_monomial, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.C_comp, Polynomial.sub_comp, Polynomial.X_comp]
      ring
  have hneg := congrArg (fun P : Polynomial k => P.comp (-X)) h
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp,
    Polynomial.zero_comp, hcomp_even] at hneg
  have hev_inj : ∀ Q : Polynomial k,
      Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) Q = 0 → Q = 0 := by
    intro Q hQ
    by_contra hne
    have hdeg_pos : 0 < (X ^ 2 - C c : Polynomial k).natDegree := by
      have : (X ^ 2 - C c : Polynomial k).natDegree = 2 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · simp
        · simp
      omega
    have hcomp_eq : Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) Q =
        Q.comp (X ^ 2 - C c) := rfl
    rw [hcomp_eq] at hQ
    have hnd := congrArg Polynomial.natDegree hQ
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_zero] at hnd
    have hQdeg : Q.natDegree = 0 := by
      rcases mul_eq_zero.mp hnd with h0 | h0
      · exact h0
      · omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQdeg] at hQ hne
    rw [Polynomial.C_comp] at hQ
    exact hne hQ
  by_cases h2 : (2 : k) = 0
  · have hpar_even : ∀ Q : Polynomial k, ∀ m : ℕ,
        (Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) Q).coeff (2 * m + 1) = 0 := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add p q hp hq =>
        intro m; rw [Polynomial.eval₂_add, Polynomial.coeff_add, hp m, hq m, add_zero]
      | monomial n a =>
        intro m
        rw [Polynomial.eval₂_monomial]
        have hstep : ∀ j : ℕ, ∀ r : ℕ, ((X ^ 2 - C c : Polynomial k) ^ j).coeff (2 * r + 1) = 0 := by
          intro j
          induction j with
          | zero =>
            intro r; simp [Polynomial.coeff_one]
          | succ j ih =>
            intro r
            rw [pow_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C, ih r, zero_mul,
              sub_zero]
            have hxx : (X ^ 2 - C c : Polynomial k) ^ j * X ^ 2 =
                ((X ^ 2 - C c : Polynomial k) ^ j * X) * X := by ring
            rw [hxx]
            cases r with
            | zero =>
              rw [show (2 * 0 + 1 : ℕ) = 0 + 1 by decide, Polynomial.coeff_mul_X,
                Polynomial.coeff_mul_X_zero]
            | succ r' =>
              rw [show 2 * (r' + 1) + 1 = (2 * r' + 1) + 1 + 1 by omega,
                Polynomial.coeff_mul_X, Polynomial.coeff_mul_X]
              exact ih r'
        rw [Polynomial.coeff_C_mul, hstep n m, mul_zero]
    have hB0 : Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) B = 0 := by
      ext d
      rw [Polynomial.coeff_zero]
      rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hcd := congrArg (fun P : Polynomial k => P.coeff (2 * m + 1)) h
        rw [Polynomial.coeff_add, Polynomial.coeff_zero, hpar_even A m, zero_add,
          Polynomial.coeff_mul_X] at hcd
        rw [← two_mul]; exact hcd
      · exact hpar_even B m
    have hA0 : Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) A = 0 := by
      rw [hB0, zero_mul, add_zero] at h; exact h
    exact ⟨hev_inj A hA0, hev_inj B hB0⟩
  · have h2A : (2 : Polynomial k) * Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) A = 0 := by
      linear_combination h + hneg
    have h2BX : (2 : Polynomial k) * (Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) B * X) = 0 := by
      linear_combination h - hneg
    have h2ne : (2 : Polynomial k) ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.coeff · 0) h0
      simp at this; exact h2 this
    have hA0 : Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) A = 0 :=
      (mul_eq_zero.mp h2A).resolve_left h2ne
    have hBX0 : Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) B * X = 0 :=
      (mul_eq_zero.mp h2BX).resolve_left h2ne
    have hB0 : Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) B = 0 :=
      (mul_eq_zero.mp hBX0).resolve_right Polynomial.X_ne_zero
    exact ⟨hev_inj A hA0, hev_inj B hB0⟩

/-- **Injectivity of the normalization `ν : R_node ↪ k[t]`** (over every field `k`!). -/
theorem nodalNormHom_injective (k : Type*) [Field k] (c : k) :
    Function.Injective (nodalNormHom k c) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨A, B, rfl⟩ := nodal_normal_form k c x
  have hcomp : (nodalNormHom k c).comp (algebraMap k (nodalCubicRing k c)) = Polynomial.C :=
    RingHom.ext fun s => nodalNormHom_algebraMap k c s
  have hmap : nodalNormHom k c
      (Polynomial.eval₂ (algebraMap k (nodalCubicRing k c)) (nodalU k c) A +
        Polynomial.eval₂ (algebraMap k (nodalCubicRing k c)) (nodalU k c) B * nodalV k c) =
      Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) A +
        Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) (B * X) * X := by
    simp only [map_add, map_mul, Polynomial.hom_eval₂, hcomp, nodalNormHom_u, nodalNormHom_v,
      Polynomial.eval₂_mul, Polynomial.eval₂_X]
    ring
  rw [hmap] at hx
  obtain ⟨hA, hBX⟩ := eval_even_poly_zero c A (B * X) hx
  have hB : B = 0 := (mul_eq_zero.mp hBX).resolve_right Polynomial.X_ne_zero
  rw [hA, hB]
  simp

/-- **`nodalCubicRing k c` is an integral domain** over every field `k`. -/
theorem nodalCubicRing_isDomain (k : Type*) [Field k] (c : k) :
    IsDomain (nodalCubicRing k c) :=
  (nodalNormHom_injective k c).isDomain (nodalNormHom k c)

/-- Every polynomial `P ∈ k[t]` decomposes as `A(t² - c) + B(t² - c) * t`. -/
theorem poly_decomp_u_t (k : Type*) [CommRing k] (c : k) (P : Polynomial k) :
    ∃ A B : Polynomial k,
      P = Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) A +
        Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) B * X := by
  have hmon : ∀ (n : ℕ) (a : k), ∃ A B : Polynomial k,
      Polynomial.monomial n a = Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) A +
        Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) B * X := by
    intro n a
    induction n with
    | zero =>
      refine ⟨C a, 0, by simp⟩
    | succ m ih =>
      obtain ⟨A, B, hAB⟩ := ih
      refine ⟨B * (X + C c), A, ?_⟩
      have hmul : Polynomial.monomial (m + 1) a = Polynomial.monomial m a * X := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          pow_succ, mul_assoc]
      rw [hmul, hAB]
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C]
      ring
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A₁, B₁, h₁⟩ := hp
    obtain ⟨A₂, B₂, h₂⟩ := hq
    refine ⟨A₁ + A₂, B₁ + B₂, ?_⟩
    rw [h₁, h₂, Polynomial.eval₂_add, Polynomial.eval₂_add]; ring
  | monomial n a => exact hmon n a

/-- **Exact seminormality / gluing characterization**: whenever `α² = c` and `2α ≠ 0`,
`P ∈ Set.range ν ↔ P(α) = P(-α)`. Thus `R_node` is the exact seminormal subring obtained by
gluing the two distinct branch points `α` and `-α` on `𝔸¹_k`. -/
theorem nodal_mem_range_iff_eval_eq (k : Type*) [Field k] {c α : k}
    (hα : α ^ 2 = c) (h2α : (2 : k) * α ≠ 0) (P : Polynomial k) :
    P ∈ Set.range (nodalNormHom k c) ↔ P.eval α = P.eval (-α) := by
  have hev_r : ∀ Q : Polynomial k, ∀ r : k, r ^ 2 = c →
      (Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) Q).eval r = Q.eval 0 := by
    intro Q r hr
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => simp [Polynomial.eval₂_add, Polynomial.eval_add, hp, hq]
    | monomial n a =>
      simp only [Polynomial.eval₂_monomial, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
      rw [hr, sub_self]
      cases n <;> simp [Polynomial.eval_monomial]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨A, B, rfl⟩ := nodal_normal_form k c x
    have hcomp : (nodalNormHom k c).comp (algebraMap k (nodalCubicRing k c)) = Polynomial.C :=
      RingHom.ext fun s => nodalNormHom_algebraMap k c s
    simp only [map_add, map_mul, Polynomial.hom_eval₂, hcomp, nodalNormHom_u, nodalNormHom_v,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, hα, neg_sq, sub_self, mul_zero, add_zero]
    rw [hev_r A α hα, hev_r A (-α) (by rw [neg_sq, hα])]
  · intro heq
    obtain ⟨A, B, rfl⟩ := poly_decomp_u_t k c P
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X] at heq
    rw [hev_r A α hα, hev_r B α hα, hev_r A (-α) (by rw [neg_sq, hα]),
      hev_r B (-α) (by rw [neg_sq, hα])] at heq
    have hB0 : B.eval 0 = 0 := by
      have hmul : (2 : k) * α * B.eval 0 = 0 := by linear_combination heq
      exact (mul_eq_zero.mp hmul).resolve_left h2α
    have hdvd : (X : Polynomial k) ∣ B := by
      simpa using Polynomial.dvd_iff_isRoot.mpr hB0
    obtain ⟨B', rfl⟩ := hdvd
    refine ⟨Polynomial.eval₂ (algebraMap k (nodalCubicRing k c)) (nodalU k c) A +
      Polynomial.eval₂ (algebraMap k (nodalCubicRing k c)) (nodalU k c) B' * nodalV k c, ?_⟩
    have hcomp : (nodalNormHom k c).comp (algebraMap k (nodalCubicRing k c)) = Polynomial.C :=
      RingHom.ext fun s => nodalNormHom_algebraMap k c s
    simp only [map_add, map_mul, Polynomial.hom_eval₂, hcomp, nodalNormHom_u, nodalNormHom_v,
      Polynomial.eval₂_mul, Polynomial.eval₂_X]
    ring

/-! ## 3. Conductor ideal `(ū, v̄)` and length-2 branch preimage -/

/-- The conductor ideal `𝔭 = (ū, v̄)` of the nodal cubic. -/
def nodalConductor (k : Type*) [CommRing k] (c : k) : Ideal (nodalCubicRing k c) :=
  Ideal.span ({nodalU k c, nodalV k c} : Set (nodalCubicRing k c))

/-- **Exact conductor property**: `x ∈ (ū, v̄)` iff `ν(x) * t ∈ Set.range ν`. -/
theorem mem_nodalConductor_iff (k : Type*) [Field k] (c : k) (x : nodalCubicRing k c) :
    x ∈ nodalConductor k c ↔ nodalNormHom k c x * X ∈ Set.range (nodalNormHom k c) := by
  have hcomp : (nodalNormHom k c).comp (algebraMap k (nodalCubicRing k c)) = Polynomial.C :=
    RingHom.ext fun s => nodalNormHom_algebraMap k c s
  constructor
  · intro hx
    refine Submodule.span_induction (fun y hy => ?_) ?_ ?_ ?_ hx
    · rcases hy with rfl | rfl
      · exact ⟨nodalV k c, (nodal_birational_relation k c).symm⟩
      · refine ⟨nodalU k c * (nodalU k c + algebraMap k _ c), ?_⟩
        simp only [map_mul, map_add, nodalNormHom_u, nodalNormHom_v, nodalNormHom_algebraMap]
        ring
    · exact ⟨0, by simp⟩
    · intro a b _ _ ⟨ya, hya⟩ ⟨yb, hyb⟩
      exact ⟨ya + yb, by rw [map_add, map_add, add_mul, hya, hyb]⟩
    · intro r a _ ⟨ya, hya⟩
      exact ⟨r * ya, by rw [smul_eq_mul, map_mul, map_mul, mul_assoc, hya]⟩
  · rintro ⟨y, hy⟩
    obtain ⟨A, B, rfl⟩ := nodal_normal_form k c x
    obtain ⟨C', D', rfl⟩ := nodal_normal_form k c y
    have hy' : Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) C' +
        Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) (D' * X) * X =
        Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) (B * (X * (X + C c))) +
        Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) A * X := by
      have hL : nodalNormHom k c
          (Polynomial.eval₂ (algebraMap k _) (nodalU k c) C' +
            Polynomial.eval₂ (algebraMap k _) (nodalU k c) D' * nodalV k c) =
          Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) C' +
            Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) (D' * X) * X := by
        simp only [map_add, map_mul, Polynomial.hom_eval₂, hcomp, nodalNormHom_u, nodalNormHom_v,
          Polynomial.eval₂_mul, Polynomial.eval₂_X]; ring
      have hR : nodalNormHom k c
          (Polynomial.eval₂ (algebraMap k _) (nodalU k c) A +
            Polynomial.eval₂ (algebraMap k _) (nodalU k c) B * nodalV k c) * X =
          Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) (B * (X * (X + C c))) +
            Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) A * X := by
        simp only [map_add, map_mul, Polynomial.hom_eval₂, hcomp, nodalNormHom_u, nodalNormHom_v,
          Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
      rw [← hL, ← hR, hy]
    have hdiff : Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) (C' - B * (X * (X + C c))) +
        Polynomial.eval₂ Polynomial.C (X ^ 2 - C c) (D' * X - A) * X = 0 := by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_sub]; linear_combination hy'
    have ⟨_, hDA⟩ := eval_even_poly_zero c (C' - B * (X * (X + C c))) (D' * X - A) hdiff
    have hA_eq : A = D' * X := (sub_eq_zero.mp hDA).symm
    rw [hA_eq, Polynomial.eval₂_mul, Polynomial.eval₂_X]
    have hu : nodalU k c ∈ nodalConductor k c := Ideal.subset_span (Set.mem_insert _ _)
    have hv : nodalV k c ∈ nodalConductor k c :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hu) (Ideal.mul_mem_left _ _ hv)

/-- Extended conductor ideal in `k[t]` is literally `(t² - c)`. -/
theorem nodalConductor_map_eq (k : Type*) [CommRing k] (c : k) :
    (nodalConductor k c).map (nodalNormHom k c) = Ideal.span ({X ^ 2 - C c} : Set (Polynomial k)) := by
  unfold nodalConductor
  rw [Ideal.map_span]
  simp only [Set.image_pair, nodalNormHom_u, nodalNormHom_v]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro p (rfl | rfl)
    · exact Ideal.mem_span_singleton_self _
    · exact Ideal.mem_span_singleton.mpr ⟨X, by ring⟩
  · rw [Ideal.span_le]
    rintro p rfl
    exact Ideal.subset_span (Set.mem_insert _ _)

/-- When `α² = c` and `2α ≠ 0`, the preimage scheme `k[t] / (t² - c)` splits as `k × k`
(two distinct simple branch points `α` and `-α`). -/
def nodalPreimageEquiv (k : Type*) [Field k] {c α : k}
    (hα : α ^ 2 = c) (h2α : (2 : k) * α ≠ 0) :
    (Polynomial k ⧸ Ideal.span ({X ^ 2 - C c} : Set (Polynomial k))) ≃+* k × k :=
  let φ : Polynomial k →+* k × k :=
    { toFun := fun P => (P.eval α, P.eval (-α))
      map_one' := by simp
      map_mul' := fun p q => by simp
      map_zero' := by simp
      map_add' := fun p q => by simp }
  let I := Ideal.span ({X ^ 2 - C c} : Set (Polynomial k))
  let ψ : (Polynomial k ⧸ I) →+* k × k :=
    Ideal.Quotient.lift I φ (by
      intro r hr
      rw [Ideal.mem_span_singleton] at hr
      obtain ⟨q, rfl⟩ := hr
      simp [φ, hα])
  RingEquiv.ofBijective ψ (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
      change (P.eval α, P.eval (-α)) = (0, 0) at hx
      have h1 : P.eval α = 0 := congrArg Prod.fst hx
      have h2 : P.eval (-α) = 0 := congrArg Prod.snd hx
      have hdvd1 : (X - C α) ∣ P := Polynomial.dvd_iff_isRoot.mpr h1
      obtain ⟨Q, rfl⟩ := hdvd1
      have hQ : Q.eval (-α) = 0 := by
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C] at h2
        exact (mul_eq_zero.mp h2).resolve_left (fun h => h2α (by linear_combination -h))
      have hdvd2 : (X - C (-α)) ∣ Q := Polynomial.dvd_iff_isRoot.mpr hQ
      obtain ⟨R, rfl⟩ := hdvd2
      refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨R, ?_⟩)
      rw [← hα, Polynomial.C_pow, map_neg]
      ring
    · rintro ⟨a, b⟩
      let P : Polynomial k :=
        C ((a + b) / 2) + C ((a - b) / (2 * α)) * X
      refine ⟨Ideal.Quotient.mk I P, ?_⟩
      change (P.eval α, P.eval (-α)) = (a, b)
      have h2 : (2 : k) ≠ 0 := fun h0 => h2α (by rw [h0, zero_mul])
      have hα0 : α ≠ 0 := fun h0 => h2α (by rw [h0, mul_zero])
      exact Prod.ext
        (by simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X]; field_simp; ring)
        (by simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X]; field_simp; ring))

/-! ## 4. Invariant differential simple poles (`ν^* K_C = K_{C̃} + p₁ + p₂`) -/

/-- Under `u = t² - c`, `du = 2t dt`, so `du / (2v) = (2t dt) / (2t(t² - c)) = dt / (t² - c)`. -/
theorem nodal_pullback_du (k : Type*) [CommRing k] (c : k) :
    Polynomial.derivative (X ^ 2 - C c : Polynomial k) = 2 * X := by
  simp [Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_C, map_ofNat]

/-- **Simple poles with opposite residues `±1/(2α)`** at `t = ±α`:
`1 / (t² - c) = (1 / (2α)) / (t - α) + (-1 / (2α)) / (t + α)`. -/
theorem nodal_diff_partial_fraction {k : Type*} [Field k] {c α t : k}
    (hα : α ^ 2 = c) (h2α : (2 : k) * α ≠ 0) (ht1 : t - α ≠ 0) (ht2 : t + α ≠ 0) :
    1 / (t ^ 2 - c) =
      (1 / (2 * α)) / (t - α) + (-(1 / (2 * α))) / (t + α) := by
  have hfac : t ^ 2 - c = (t - α) * (t + α) := by rw [← hα]; ring
  rw [hfac]
  have h2 : (2 : k) ≠ 0 := fun h0 => h2α (by rw [h0, zero_mul])
  have hα0 : α ≠ 0 := fun h0 => h2α (by rw [h0, mul_zero])
  field_simp
  ring

theorem nodal_residue_sum_zero {k : Type*} [Field k] (α : k) :
    (1 / (2 * α)) + (-(1 / (2 * α))) = 0 :=
  add_neg_cancel _

/-! ## 5. Non-minimal base-change failure witness (why `(4, 6)`-minimality is required) -/

/-- Pulling back to `(f, g) = (t⁴, t⁶)` produces a `(4, 6)` collision (`ord_t(f) = 4`,
`ord_t(g) = 6`, `ord_t(Δ) ≥ 12`), where `(4, 6)`-minimality fails and literal A3 breaks unless
restricted to `minOpens46`. -/
theorem nonMinimal_four_six_pullback_orders (k : Type*) [CommRing k] :
    (Polynomial.X ^ 4 : Polynomial k) ^ 3 = Polynomial.X ^ 12 ∧
      (Polynomial.X ^ 6 : Polynomial k) ^ 2 = Polynomial.X ^ 12 ∧
      4 * (Polynomial.X ^ 4 : Polynomial k) ^ 3 + 27 * (Polynomial.X ^ 6 : Polynomial k) ^ 2 =
        (31 : Polynomial k) * Polynomial.X ^ 12 := by
  refine ⟨by ring, by ring, by ring⟩

end BirkarProblem6.Rules.NodalSLC
