import Mathlib
import BirkarProblem6.Core.AffineRuleFamily
import BirkarProblem6.Core.DiscriminantVsJet

/-!
# Complete classification of affine Weierstrass divisor rules over `ℤ`

Extends `Core.AffineRuleYoneda`, `Core.AffineRuleFamily`, and `Core.AffineRuleRigidity` to a
complete classification of functorial divisor rules on the affine Weierstrass class
(`BaseCat = (CommRingCat.{0})ᵒᵖ`, `affDiv S = ringAt S`) with the canonical principal-divisor
pullback `divPullback g D = g.unop.hom D`:

1. **Full Yoneda bijection** (`rule_assign_eq_affinePolyRule`, `classifyingPoly_affinePolyRule`,
   `affineRuleAssignEquiv`): every affine rule `r` with canonical pullback is uniquely determined
   by its universal value `classifyingPoly r = r.assign (ℤ[X₀, X₁]) (X₀, X₁) ∈ ℤ[X₀, X₁]`, and
   `r.assign = (affinePolyRule (classifyingPoly r)).assign`.
2. **Weierstrass isomorphism equivariance = `(4, 6)`-weighted homogeneity**
   (`affinePolyRule_equivariant_iff`): under the curve rescaling `(f, g) ↦ (u⁴ f, u⁶ g)`
   (`u ∈ Rˣ`), a rule has weight `d` (`assign (u⁴f, u⁶g) = u^d * assign (f, g)`) **if and only if**
   its classifying polynomial is `(4, 6)`-weighted homogeneous of degree `d`
   (`∀ m ∈ P.support, 4 * m 0 + 6 * m 1 = d`).
3. **Exact discriminant ideal theorem over `ℤ`** (`nodalEval_eq_zero_iff_discPoly_dvd`):
   `P ∈ ℤ[X₀, X₁]` vanishes on the universal nodal family `(f, g) = (-3t², 2t³)` over `ℤ[t]`
   **if and only if** `discPoly ∣ P` in `ℤ[X₀, X₁]`.
   (Proved elementarily by monic division by `X₀³ + (27/4) X₁²` in `ℚ[X₁][X₀]`, mod-3 degree
   separation on `(-3t², 2t³)`, denominator clearing, and prime-by-prime descent using
   `discPoly mod p ≠ 0` in `𝔽_p[X₀, X₁]` for every prime `p`.)
4. **Consequences for Birkar Problem (6)**:
   * `weight_lt_twelve_vanishing_on_nodal_eq_zero`: no nonzero equivariant rule of weight `< 12`
     vanishes on the nodal family;
   * `weight_twelve_classification`: every weight-`12` equivariant rule is `a X₀³ + b X₁²`;
   * `discPoly_unique_in_weight_twelve`: any weight-`12` equivariant rule vanishing on the single
     nodal cubic `(-3, 2)` over `ℤ` is uniquely `k • discPoly` (`k ∈ ℤ`);
   * concrete non-`Δ` equivariant rules (`fΔ` weight `16`, `gΔ` weight `18`, `f³Δ` and `g²Δ`
     weight `24`, plus `f³` weight `12` non-vanishing on `Δ = 0`), formally separated from both
     `affinePolyRule discPoly` and all `m`-jet `Fitt₀` ideals (`⊥`).

## Honest scope

Affine ring model (`Div S = ringAt S`) with canonical principal-divisor pullback
`divPullback g D = g.unop.hom D`. Scheme-level rules valued in `CartierZeroDivisorObj` and
factorization through `principal parts` / `Wronskian` bundles are not classified here.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Core.AffineRuleClassification

open CategoryTheory
open BirkarProblem6.Problem6Instance
open BirkarProblem6.StringTheory
open BirkarProblem6.Rules
open BirkarProblem6.Core.AffineRuleYoneda
open BirkarProblem6.Core.AffineRuleFamily
open BirkarProblem6.Core.DiscriminantVsJet

/-! ## 1. Full Yoneda bijection for affine rules with canonical pullback -/

/-- Type of affine Weierstrass functorial divisor rules. -/
abbrev AffineWeierstrassRule : Type 1 :=
  FunctorialDivisorRule (Base := BaseCat) weierstrassDataFunctor discriminantTarget affDiv

/-- Canonical principal-divisor pullback condition: `divPullback g D = g.unop.hom D`. -/
def HasCanonicalPullback (r : AffineWeierstrassRule) : Prop :=
  ∀ {S T : BaseCat} (g : T ⟶ S) (D : affDiv S), r.divPullback g D = g.unop.hom D

/-- The universal polynomial extracted from any affine rule by evaluating at `(X₀, X₁)` over
`ℤ[X₀, X₁]`. -/
def classifyingPoly (r : AffineWeierstrassRule) : MvPolynomial (Fin 2) ℤ :=
  r.assign (Opposite.op (CommRingCat.of (MvPolynomial (Fin 2) ℤ)))
    (MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2))

/-- **Yoneda surjectivity**: every affine rule with canonical principal-divisor pullback evaluates
its classifying polynomial at every base ring `S` and every pair `x = (f, g)`. -/
theorem rule_assign_eq_eval₂ (r : AffineWeierstrassRule) (hpb : HasCanonicalPullback r)
    (S : BaseCat) (x : weierstrassDataFunctor.obj (Opposite.op S)) :
    r.assign S x =
      MvPolynomial.eval₂ (Int.castRingHom (ringAt S)) ![x.1, x.2] (classifyingPoly r) := by
  let U : BaseCat := Opposite.op (CommRingCat.of (MvPolynomial (Fin 2) ℤ))
  let φ : MvPolynomial (Fin 2) ℤ →+* ringAt S :=
    MvPolynomial.eval₂Hom (Int.castRingHom (ringAt S)) ![x.1, x.2]
  let g : S ⟶ U := (CommRingCat.ofHom φ).op
  let xu : weierstrassDataFunctor.obj (Opposite.op U) :=
    (MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2))
  have hmap : weierstrassDataFunctor.map g.op xu = x := by
    apply Prod.ext
    · change φ (MvPolynomial.X (0 : Fin 2)) = x.1
      simp [φ, MvPolynomial.eval₂Hom_X']
    · change φ (MvPolynomial.X (1 : Fin 2)) = x.2
      simp [φ, MvPolynomial.eval₂Hom_X']
  have hbc := r.assign_baseChange g xu
  rw [hmap, hpb g (r.assign U xu)] at hbc
  exact hbc

/-- Every affine rule with canonical pullback has the same assignment as
`affinePolyRule (classifyingPoly r)`. -/
theorem rule_assign_eq_affinePolyRule (r : AffineWeierstrassRule) (hpb : HasCanonicalPullback r)
    (S : BaseCat) (x : weierstrassDataFunctor.obj (Opposite.op S)) :
    r.assign S x = (affinePolyRule (classifyingPoly r)).assign S x :=
  rule_assign_eq_eval₂ r hpb S x

/-- `affinePolyRule P` satisfies `HasCanonicalPullback`. -/
theorem affinePolyRule_hasCanonicalPullback (P : MvPolynomial (Fin 2) ℤ) :
    HasCanonicalPullback (affinePolyRule P) :=
  fun _ _ => rfl

/-- Left inverse: extracting the classifying polynomial of `affinePolyRule P` recovers `P`. -/
theorem classifyingPoly_affinePolyRule (P : MvPolynomial (Fin 2) ℤ) :
    classifyingPoly (affinePolyRule P) = P :=
  vars_eval₂_eq_self P

/-- Type of assignments realized by affine rules with canonical pullback. -/
abbrev RealizableAssign : Type 1 :=
  { a : ∀ (S : BaseCat), weierstrassDataFunctor.obj (Opposite.op S) → affDiv S //
      ∃ r : AffineWeierstrassRule, HasCanonicalPullback r ∧ r.assign = a }

/-- **Full classification bijection**: realizable affine rule assignments are in bijection with
`ℤ[X₀, X₁]`. -/
def affineRuleAssignEquiv : RealizableAssign ≃ MvPolynomial (Fin 2) ℤ where
  toFun := fun a =>
    a.val (Opposite.op (CommRingCat.of (MvPolynomial (Fin 2) ℤ)))
      (MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2))
  invFun := fun P =>
    ⟨(affinePolyRule P).assign, affinePolyRule P, affinePolyRule_hasCanonicalPullback P, rfl⟩
  left_inv := by
    rintro ⟨a, r, hpb, rfl⟩
    apply Subtype.ext
    funext S x
    exact (rule_assign_eq_affinePolyRule r hpb S x).symm
  right_inv := fun P => classifyingPoly_affinePolyRule P

/-! ## 2. Weierstrass rescaling equivariance and `(4, 6)`-weighted homogeneity -/

/-- A polynomial `P ∈ ℤ[X₀, X₁]` is `(4, 6)`-weighted homogeneous of degree `d`. -/
def IsWeightedHomog46 (d : ℕ) (P : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ m ∈ P.support, 4 * m 0 + 6 * m 1 = d

/-- An affine rule is Weierstrass-isomorphism equivariant of weight `d` if scaling
`(f, g) ↦ (u⁴ f, u⁶ g)` by any unit `u ∈ Rˣ` scales the assigned divisor by `u^d`. -/
def IsEquivariantRule (d : ℕ) (r : AffineWeierstrassRule) : Prop :=
  ∀ (S : BaseCat) (u : (ringAt S)ˣ) (f g : ringAt S),
    r.assign S ((u : ringAt S) ^ 4 * f, (u : ringAt S) ^ 6 * g) =
      (u : ringAt S) ^ d * r.assign S (f, g)

private theorem eval₂_fin2_eq_sum {R : Type*} [CommRing R] (P : MvPolynomial (Fin 2) ℤ)
    (f g : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![f, g] P =
      ∑ m ∈ P.support, (P.coeff m : R) * f ^ (m 0) * g ^ (m 1) := by
  rw [MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fin.prod_univ_two]
  simp [mul_assoc]

/-- **`(4, 6)`-weighted homogeneity implies equivariance of weight `d`.** -/
theorem equivariant_of_isWeightedHomog46 {d : ℕ} {P : MvPolynomial (Fin 2) ℤ}
    (hP : IsWeightedHomog46 d P) :
    IsEquivariantRule d (affinePolyRule P) := by
  intro S u f g
  change MvPolynomial.eval₂ (Int.castRingHom (ringAt S))
      ![(u : ringAt S) ^ 4 * f, (u : ringAt S) ^ 6 * g] P =
    (u : ringAt S) ^ d * MvPolynomial.eval₂ (Int.castRingHom (ringAt S)) ![f, g] P
  rw [eval₂_fin2_eq_sum, eval₂_fin2_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP m hm
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← hw, pow_add]
  ring

/-- **Equivariance of weight `d` implies `(4, 6)`-weighted homogeneity.** -/
theorem isWeightedHomog46_of_equivariant {d : ℕ} {P : MvPolynomial (Fin 2) ℤ}
    (h : IsEquivariantRule d (affinePolyRule P)) :
    IsWeightedHomog46 d P := by
  intro m hm
  let Q2 : Type := MvPolynomial (Fin 2) ℚ
  let u0 : Q2 := MvPolynomial.C (2 : ℚ)
  let u : Q2ˣ :=
    ⟨u0, MvPolynomial.C (1 / 2 : ℚ),
      by simp only [u0, ← map_mul]; norm_num,
      by simp only [u0, ← map_mul]; norm_num⟩
  have heq := h (Opposite.op (CommRingCat.of Q2)) u (MvPolynomial.X 0) (MvPolynomial.X 1)
  change MvPolynomial.eval₂ (Int.castRingHom Q2) ![u0 ^ 4 * MvPolynomial.X 0, u0 ^ 6 * MvPolynomial.X 1] P =
    u0 ^ d * MvPolynomial.eval₂ (Int.castRingHom Q2) ![MvPolynomial.X 0, MvPolynomial.X 1] P at heq
  have hcoeff := congrArg (fun p : Q2 => p.coeff m) heq
  -- compute both coefficients cleanly
  have hL : (MvPolynomial.eval₂ (Int.castRingHom Q2)
      ![u0 ^ 4 * MvPolynomial.X 0, u0 ^ 6 * MvPolynomial.X 1] P).coeff m =
      (P.coeff m : ℚ) * (2 : ℚ) ^ (4 * m 0 + 6 * m 1) := by
    have hterm_eq : ∀ k : Fin 2 →₀ ℕ,
        (P.coeff k : Q2) * (u0 ^ 4 * MvPolynomial.X 0) ^ k 0 *
            (u0 ^ 6 * MvPolynomial.X 1) ^ k 1 =
          MvPolynomial.monomial k ((P.coeff k : ℚ) * (2 : ℚ) ^ (4 * k 0 + 6 * k 1)) := by
      intro k
      have hX : (MvPolynomial.X (0 : Fin 2) : Q2) ^ k 0 * MvPolynomial.X (1 : Fin 2) ^ k 1 =
          MvPolynomial.monomial k 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one]
        exact congrArg (fun s => MvPolynomial.monomial s (1 : ℚ)) (by ext i; fin_cases i <;> simp)
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      calc (P.coeff k : Q2) * (u0 ^ (4 * k 0) * MvPolynomial.X 0 ^ k 0) *
              (u0 ^ (6 * k 1) * MvPolynomial.X 1 ^ k 1)
          = MvPolynomial.C ((P.coeff k : ℚ) * (2 : ℚ) ^ (4 * k 0 + 6 * k 1)) *
              (MvPolynomial.X 0 ^ k 0 * MvPolynomial.X 1 ^ k 1) := by
            simp only [u0, map_mul, map_pow, map_intCast, pow_add]; ring
        _ = MvPolynomial.C ((P.coeff k : ℚ) * (2 : ℚ) ^ (4 * k 0 + 6 * k 1)) *
              MvPolynomial.monomial k 1 := by rw [hX]
        _ = MvPolynomial.monomial k ((P.coeff k : ℚ) * (2 : ℚ) ^ (4 * k 0 + 6 * k 1)) := by
            rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [eval₂_fin2_eq_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single m]
    · rw [hterm_eq m, MvPolynomial.coeff_monomial, if_pos rfl]
    · intro k _ hkm
      rw [hterm_eq k, MvPolynomial.coeff_monomial, if_neg hkm]
    · intro hnot; exact (hnot hm).elim
  have hR : (u0 ^ d * MvPolynomial.eval₂ (Int.castRingHom Q2)
      ![MvPolynomial.X 0, MvPolynomial.X 1] P).coeff m =
      (P.coeff m : ℚ) * (2 : ℚ) ^ d := by
    rw [show u0 ^ d = MvPolynomial.C ((2 : ℚ) ^ d) by simp [u0]]
    rw [MvPolynomial.coeff_C_mul]
    have hmap : ∀ q : MvPolynomial (Fin 2) ℤ,
        MvPolynomial.eval₂ (Int.castRingHom Q2) ![MvPolynomial.X 0, MvPolynomial.X 1] q =
        MvPolynomial.map (Int.castRingHom ℚ) q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a =>
        change MvPolynomial.eval₂Hom (Int.castRingHom Q2) ![MvPolynomial.X 0, MvPolynomial.X 1]
          (MvPolynomial.C a) = MvPolynomial.map (Int.castRingHom ℚ) (MvPolynomial.C a)
        rw [MvPolynomial.eval₂Hom_C, MvPolynomial.map_C]
        exact (map_intCast (MvPolynomial.C : ℚ →+* Q2) a).symm
      | add p r ihp ihr => simp [map_add, ihp, ihr]
      | mul_X p i ihp => fin_cases i <;> simp [map_mul, ihp]
    rw [hmap P, MvPolynomial.coeff_map]
    simp [mul_comm]
  rw [hL, hR] at hcoeff
  have hne : (P.coeff m : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hm)
  have hpow : (2 : ℚ) ^ (4 * m 0 + 6 * m 1) = (2 : ℚ) ^ d :=
    mul_left_cancel₀ hne hcoeff
  exact pow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1) hpow

/-- **Exact equivalence**: `affinePolyRule P` is Weierstrass-isomorphism equivariant of weight `d`
iff `P` is `(4, 6)`-weighted homogeneous of degree `d`. -/
theorem affinePolyRule_equivariant_iff (d : ℕ) (P : MvPolynomial (Fin 2) ℤ) :
    IsEquivariantRule d (affinePolyRule P) ↔ IsWeightedHomog46 d P :=
  ⟨isWeightedHomog46_of_equivariant, equivariant_of_isWeightedHomog46⟩

/-- `discPoly = 4 X₀³ + 27 X₁²` is `(4, 6)`-weighted homogeneous of degree `12`. -/
theorem discPoly_isWeightedHomog46 : IsWeightedHomog46 12 discPoly := by
  intro m hm
  rw [discPoly] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h0 | h1
  · have := MvPolynomial.support_monomial_subset h0
    simp only [Finset.mem_singleton] at this
    subst this; simp
  · have := MvPolynomial.support_monomial_subset h1
    simp only [Finset.mem_singleton] at this
    subst this; simp

/-! ## 3. Exact discriminant ideal theorem over `ℤ` (`nodalEval P = 0 ↔ discPoly ∣ P`) -/

/-- Evaluation at the universal nodal Weierstrass family `(f, g) = (-3t², 2t³)` over `ℤ[t]`. -/
def nodalEval : MvPolynomial (Fin 2) ℤ →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial ℤ))
    ![-3 * Polynomial.X ^ 2, 2 * Polynomial.X ^ 3]

/-- The discriminant vanishes identically on the universal nodal family `(-3t², 2t³)`. -/
theorem nodalEval_discPoly : nodalEval discPoly = 0 := by
  rw [discPoly_eq_C_mul]
  simp only [nodalEval, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

private theorem coeff_comp_two_X_cubed (a : Polynomial ℚ) (n : ℕ) :
    (a.comp (2 * Polynomial.X ^ 3)).coeff n =
      if 3 ∣ n then a.coeff (n / 3) * (2 : ℚ) ^ (n / 3) else 0 := by
  induction a using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq]
    split_ifs <;> ring
  | monomial k c =>
    rw [Polynomial.monomial_comp, mul_pow, ← pow_mul]
    rw [show Polynomial.C c * ((2 : Polynomial ℚ) ^ k * Polynomial.X ^ (3 * k)) =
          Polynomial.C (c * (2 : ℚ) ^ k) * Polynomial.X ^ (3 * k) by
        rw [show (2 : Polynomial ℚ) ^ k = Polynomial.C ((2 : ℚ) ^ k) by
          rw [map_pow]; exact congrArg (· ^ k) (map_ofNat Polynomial.C 2).symm]
        rw [map_mul]; ring]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases h3 : 3 ∣ n
    · rw [if_pos h3]
      by_cases hk : k = n / 3
      · subst hk
        rw [if_pos (by omega : n = 3 * (n / 3)), if_pos rfl, mul_one]
      · rw [if_neg (by omega : n ≠ 3 * k), if_neg hk]
        simp
    · rw [if_neg h3, if_neg (by omega : n ≠ 3 * k)]
      simp

private theorem coeff_eq_zero_of_mod3_combo {a b c : Polynomial ℚ}
    (h : a.comp (2 * Polynomial.X ^ 3) +
        Polynomial.C (-3 : ℚ) * (Polynomial.X ^ 2 * b.comp (2 * Polynomial.X ^ 3)) +
        Polynomial.C (9 : ℚ) * (Polynomial.X ^ 4 * c.comp (2 * Polynomial.X ^ 3)) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha : a = 0 := by
    ext k
    have hc := congrArg (fun p : Polynomial ℚ => p.coeff (3 * k)) h
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
      Polynomial.coeff_zero, coeff_comp_two_X_cubed] at hc
    have h1 : 3 ∣ 3 * k := dvd_mul_right 3 k
    rw [if_pos h1] at hc
    have ht2 : (if 2 ≤ 3 * k then if 3 ∣ 3 * k - 2 then b.coeff ((3 * k - 2) / 3) * (2 : ℚ) ^ ((3 * k - 2) / 3) else 0 else 0) = 0 := by
      by_cases hle : 2 ≤ 3 * k
      · have h2 : ¬ (3 ∣ 3 * k - 2) := by rintro ⟨q, hq⟩; omega
        rw [if_pos hle, if_neg h2]
      · rw [if_neg hle]
    have ht3 : (if 4 ≤ 3 * k then if 3 ∣ 3 * k - 4 then c.coeff ((3 * k - 4) / 3) * (2 : ℚ) ^ ((3 * k - 4) / 3) else 0 else 0) = 0 := by
      by_cases hle : 4 ≤ 3 * k
      · have h3 : ¬ (3 ∣ 3 * k - 4) := by rintro ⟨q, hq⟩; omega
        rw [if_pos hle, if_neg h3]
      · rw [if_neg hle]
    rw [ht2, ht3, mul_zero, mul_zero, add_zero, add_zero] at hc
    have hdiv : 3 * k / 3 = k := Nat.mul_div_cancel_left k (by decide : 0 < 3)
    rw [hdiv] at hc
    exact (mul_eq_zero.mp hc).resolve_right (pow_ne_zero k (by norm_num))
  have hb : b = 0 := by
    ext k
    have hc := congrArg (fun p : Polynomial ℚ => p.coeff (3 * k + 2)) h
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
      Polynomial.coeff_zero, coeff_comp_two_X_cubed] at hc
    rw [if_neg (by omega : ¬ 3 ∣ 3 * k + 2), if_pos (by omega : 2 ≤ 3 * k + 2)] at hc
    have hs2 : 3 * k + 2 - 2 = 3 * k := by omega
    rw [hs2, if_pos (dvd_mul_right 3 k), Nat.mul_div_cancel_left k (by decide : 0 < 3)] at hc
    have ht3 : (if 4 ≤ 3 * k + 2 then if 3 ∣ 3 * k + 2 - 4 then c.coeff ((3 * k + 2 - 4) / 3) * (2 : ℚ) ^ ((3 * k + 2 - 4) / 3) else 0 else 0) = 0 := by
      split_ifs with hle hd
      · omega
      · rfl
      · rfl
    rw [ht3, zero_add, mul_zero, add_zero] at hc
    have := (mul_eq_zero.mp hc).resolve_left (by norm_num : (-3 : ℚ) ≠ 0)
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero k (by norm_num))
  have hc0 : c = 0 := by
    ext k
    have hc := congrArg (fun p : Polynomial ℚ => p.coeff (3 * k + 4)) h
    simp only [ha, hb, Polynomial.zero_comp, mul_zero, zero_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_zero,
      coeff_comp_two_X_cubed] at hc
    rw [if_pos (by omega : 4 ≤ 3 * k + 4)] at hc
    have hs4 : 3 * k + 4 - 4 = 3 * k := by omega
    rw [hs4, if_pos (dvd_mul_right 3 k), Nat.mul_div_cancel_left k (by decide : 0 < 3)] at hc
    have := (mul_eq_zero.mp hc).resolve_left (by norm_num : (9 : ℚ) ≠ 0)
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero k (by norm_num))
  exact ⟨ha, hb, hc0⟩

private theorem discPoly_mapQ_dvd_of_nodalEval_zero (P : MvPolynomial (Fin 2) ℤ)
    (h : nodalEval P = 0) :
    MvPolynomial.map (Int.castRingHom ℚ) discPoly ∣ MvPolynomial.map (Int.castRingHom ℚ) P := by
  let e : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 1) ℚ) :=
    MvPolynomial.finSuccEquiv ℚ 1
  let ψ : MvPolynomial (Fin 1) ℚ ≃ₐ[ℚ] Polynomial ℚ :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X))
      (Polynomial.aeval (MvPolynomial.X 0))
      (by ext; simp)
      (by ext i; fin_cases i; simp)
  let ev1 : MvPolynomial (Fin 1) ℚ →+* Polynomial ℚ :=
    MvPolynomial.eval₂Hom Polynomial.C ![2 * Polynomial.X ^ 3]
  let evT : Polynomial (MvPolynomial (Fin 1) ℚ) →+* Polynomial ℚ :=
    Polynomial.eval₂RingHom ev1 (-3 * Polynomial.X ^ 2)
  have hev1_comp : ∀ r : MvPolynomial (Fin 1) ℚ, ev1 r = (ψ r).comp (2 * Polynomial.X ^ 3) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C a => simp [ev1, ψ]
    | add p q ihp ihq => simp [map_add, Polynomial.add_comp, ihp, ihq]
    | mul_X p i ihp =>
      fin_cases i
      simp [ev1, ψ, map_mul, Polynomial.mul_comp, ihp]
  have hevT_C : ∀ c : MvPolynomial (Fin 1) ℚ, evT (Polynomial.C c) = ev1 c := fun c => by
    simp [evT, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  have hevT_X : evT Polynomial.X = -3 * Polynomial.X ^ 2 := by
    simp [evT, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hevT_eq : ∀ q : MvPolynomial (Fin 2) ℚ,
      evT (e q) = MvPolynomial.eval₂Hom Polynomial.C ![-3 * Polynomial.X ^ 2, 2 * Polynomial.X ^ 3] q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      rw [show e (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) by
        simp [e, MvPolynomial.finSuccEquiv_apply]]
      rw [hevT_C]
      simp [ev1]
    | add p r ihp ihr => simp only [map_add, ihp, ihr]
    | mul_X p i ihp =>
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rw [map_mul, map_mul,
          show e (MvPolynomial.X (0 : Fin 2)) = Polynomial.X from MvPolynomial.finSuccEquiv_X_zero,
          ihp, hevT_X]
        simp
      · have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        have hX1 : e (MvPolynomial.X (1 : Fin 2)) = Polynomial.C (MvPolynomial.X 0) :=
          MvPolynomial.finSuccEquiv_X_succ (R := ℚ) (n := 1) (j := 0)
        rw [Fin.succ_zero_eq_one, map_mul, map_mul, hX1, ihp, hevT_C]
        simp [ev1]
  have hPQ_van : evT (e (MvPolynomial.map (Int.castRingHom ℚ) P)) = 0 := by
    rw [hevT_eq]
    have hcomm : ∀ q : MvPolynomial (Fin 2) ℤ,
        MvPolynomial.eval₂Hom Polynomial.C ![-3 * Polynomial.X ^ 2, 2 * Polynomial.X ^ 3]
            (MvPolynomial.map (Int.castRingHom ℚ) q) =
          Polynomial.map (Int.castRingHom ℚ) (nodalEval q) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a => simp [nodalEval]
      | add p r ihp ihr => simp only [map_add, Polynomial.map_add, ihp, ihr]
      | mul_X p i ihp =>
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · simp only [map_mul, ihp, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X',
            Matrix.cons_val_zero, nodalEval, Polynomial.map_mul, Polynomial.map_neg,
            Polynomial.map_ofNat, Polynomial.map_pow, Polynomial.map_X]
        · have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          simp only [map_mul, ihp, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X',
            Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero,
            nodalEval, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_pow, Polynomial.map_X]
    rw [hcomm P, h, Polynomial.map_zero]
  let D : Polynomial (MvPolynomial (Fin 1) ℚ) :=
    Polynomial.X ^ 3 + Polynomial.C (MvPolynomial.C (27 / 4 : ℚ) * MvPolynomial.X 0 ^ 2)
  have hD_monic : D.Monic := Polynomial.monic_X_pow_add_C _ (by decide : (3 : ℕ) ≠ 0)
  have hD_deg : D.natDegree = 3 := Polynomial.natDegree_X_pow_add_C
  have hevT_D : evT D = 0 := by
    simp only [D, map_add, map_pow, hevT_X, hevT_C, ev1, map_mul,
      MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]
    have hcoeff27 : (Polynomial.C (27 / 4 : ℚ)) * (2 * Polynomial.X ^ 3) ^ 2 =
        (27 : Polynomial ℚ) * Polynomial.X ^ 6 := by
      rw [(map_ofNat Polynomial.C 27).symm]
      rw [mul_pow, ← pow_mul]
      rw [show (2 : Polynomial ℚ) ^ 2 = Polynomial.C (4 : ℚ) by
        rw [(map_ofNat Polynomial.C 2).symm, ← map_pow]; norm_num]
      rw [← mul_assoc, ← map_mul]
      norm_num
    rw [hcoeff27]
    ring
  let f := e (MvPolynomial.map (Int.castRingHom ℚ) P)
  let rem := f %ₘ D
  let quot := f /ₘ D
  have hdiv : rem + D * quot = f := Polynomial.modByMonic_add_div f D
  have hrem_ev : evT rem = 0 := by
    have := congrArg evT hdiv
    rw [map_add, map_mul, hevT_D, zero_mul, add_zero, hPQ_van] at this
    exact this
  have hrem_deg : rem.natDegree < 3 := by
    rw [← hD_deg]
    exact Polynomial.natDegree_modByMonic_lt f hD_monic (by
      intro h1; have := congrArg Polynomial.natDegree h1; rw [hD_deg] at this; simp at this)
  have hrem_expand : rem =
      Polynomial.C (rem.coeff 0) +
      Polynomial.C (rem.coeff 1) * Polynomial.X +
      Polynomial.C (rem.coeff 2) * Polynomial.X ^ 2 := by
    ext n
    match n with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | n + 3 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : rem.natDegree < n + 3)]
      simp [Polynomial.coeff_X_pow]
  have hcombo :
      (ψ (rem.coeff 0)).comp (2 * Polynomial.X ^ 3) +
      Polynomial.C (-3 : ℚ) * (Polynomial.X ^ 2 * (ψ (rem.coeff 1)).comp (2 * Polynomial.X ^ 3)) +
      Polynomial.C (9 : ℚ) * (Polynomial.X ^ 4 * (ψ (rem.coeff 2)).comp (2 * Polynomial.X ^ 3)) = 0 := by
    rw [hrem_expand] at hrem_ev
    simp only [map_add, map_mul, map_pow, hevT_C, hevT_X, hev1_comp] at hrem_ev
    calc (ψ (rem.coeff 0)).comp (2 * Polynomial.X ^ 3) +
          Polynomial.C (-3 : ℚ) * (Polynomial.X ^ 2 * (ψ (rem.coeff 1)).comp (2 * Polynomial.X ^ 3)) +
          Polynomial.C (9 : ℚ) * (Polynomial.X ^ 4 * (ψ (rem.coeff 2)).comp (2 * Polynomial.X ^ 3))
        = (ψ (rem.coeff 0)).comp (2 * Polynomial.X ^ 3) +
          (ψ (rem.coeff 1)).comp (2 * Polynomial.X ^ 3) * (-3 * Polynomial.X ^ 2) +
          (ψ (rem.coeff 2)).comp (2 * Polynomial.X ^ 3) * (-3 * Polynomial.X ^ 2) ^ 2 := by
            simp only [map_neg, map_ofNat]; ring
      _ = 0 := hrem_ev
  obtain ⟨h0, h1, h2⟩ := coeff_eq_zero_of_mod3_combo hcombo
  have hc0 : rem.coeff 0 = 0 := ψ.injective (by simpa using h0)
  have hc1 : rem.coeff 1 = 0 := ψ.injective (by simpa using h1)
  have hc2 : rem.coeff 2 = 0 := ψ.injective (by simpa using h2)
  have hrem0 : rem = 0 := by rw [hrem_expand, hc0, hc1, hc2]; simp
  rw [hrem0, zero_add] at hdiv
  have he_disc : e (MvPolynomial.map (Int.castRingHom ℚ) discPoly) =
      Polynomial.C (MvPolynomial.C (4 : ℚ)) * D := by
    rw [discPoly_eq_C_mul]
    have hX1 : e (MvPolynomial.X (1 : Fin 2)) = Polynomial.C (MvPolynomial.X 0) :=
      MvPolynomial.finSuccEquiv_X_succ (R := ℚ) (n := 1) (j := 0)
    have hmapD : MvPolynomial.map (Int.castRingHom ℚ)
        ((4 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 0 ^ 3 + 27 * MvPolynomial.X 1 ^ 2) =
        MvPolynomial.C (4 : ℚ) * MvPolynomial.X 0 ^ 3 +
          MvPolynomial.C (27 : ℚ) * MvPolynomial.X 1 ^ 2 := by
      simp only [map_add, map_mul, map_pow, MvPolynomial.map_X, map_ofNat]
    rw [hmapD]
    simp only [e, D, map_add, map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero]
    rw [show (MvPolynomial.finSuccEquiv ℚ 1) (MvPolynomial.C (4 : ℚ)) =
          Polynomial.C (MvPolynomial.C (4 : ℚ)) by simp [MvPolynomial.finSuccEquiv_apply]]
    rw [show (MvPolynomial.finSuccEquiv ℚ 1) (MvPolynomial.C (27 : ℚ)) =
          Polynomial.C (MvPolynomial.C (27 : ℚ)) by simp [MvPolynomial.finSuccEquiv_apply]]
    rw [show (MvPolynomial.finSuccEquiv ℚ 1) (MvPolynomial.X (1 : Fin 2)) =
          Polynomial.C (MvPolynomial.X 0) from hX1]
    simp only [mul_add, ← map_mul, ← mul_assoc]
    congr 2
    norm_num
  refine ⟨e.symm (Polynomial.C (MvPolynomial.C (1 / 4 : ℚ)) * quot), ?_⟩
  apply e.injective
  rw [map_mul, AlgEquiv.apply_symm_apply, he_disc]
  have h4 : (Polynomial.C (MvPolynomial.C (4 : ℚ)) : Polynomial (MvPolynomial (Fin 1) ℚ)) *
      Polynomial.C (MvPolynomial.C (1 / 4 : ℚ)) = 1 := by
    rw [← map_mul, ← map_mul]; norm_num
  calc f = D * quot := hdiv.symm
    _ = 1 * (D * quot) := (one_mul _).symm
    _ = (Polynomial.C (MvPolynomial.C (4 : ℚ)) * Polynomial.C (MvPolynomial.C (1 / 4 : ℚ))) *
          (D * quot) := by rw [h4]
    _ = Polynomial.C (MvPolynomial.C (4 : ℚ)) * D *
          (Polynomial.C (MvPolynomial.C (1 / 4 : ℚ)) * quot) := by ring

private theorem finset_lcm_pos {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hf : ∀ a ∈ s, 0 < f a) : 0 < s.lcm f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.lcm_insert]
    exact Nat.lcm_pos (hf a (Finset.mem_insert_self a s))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

private theorem clear_denom_mul (q : MvPolynomial (Fin 2) ℚ) :
    ∃ (d : ℕ) (qZ : MvPolynomial (Fin 2) ℤ), 0 < d ∧
      MvPolynomial.map (Int.castRingHom ℚ) qZ = MvPolynomial.C (d : ℚ) * q := by
  let d : ℕ := q.support.lcm (fun m => (q.coeff m).den)
  have hd : 0 < d := finset_lcm_pos q.support (fun m => (q.coeff m).den) (fun m _ => (q.coeff m).den_pos)
  let qZ : MvPolynomial (Fin 2) ℤ :=
    ∑ m ∈ q.support, MvPolynomial.monomial m (((d / (q.coeff m).den : ℕ) : ℤ) * (q.coeff m).num)
  refine ⟨d, qZ, hd, ?_⟩
  ext m
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
  have hcoeff_qZ : qZ.coeff m =
      ∑ k ∈ q.support, (MvPolynomial.monomial k
        (((d / (q.coeff k).den : ℕ) : ℤ) * (q.coeff k).num)).coeff m :=
    MvPolynomial.coeff_sum q.support _ m
  change (qZ.coeff m : ℚ) = (d : ℚ) * q.coeff m
  rw [hcoeff_qZ]
  by_cases hm : m ∈ q.support
  · rw [Finset.sum_eq_single m]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl]
      have hdvd : (q.coeff m).den ∣ d := Finset.dvd_lcm hm
      have hmul : (q.coeff m).den * (d / (q.coeff m).den) = d := Nat.mul_div_cancel' hdvd
      have hden_ne : ((q.coeff m).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (q.coeff m).den_pos)
      have hmulQ : (d : ℚ) = ((q.coeff m).den : ℚ) * ((d / (q.coeff m).den : ℕ) : ℚ) := by
        exact_mod_cast hmul.symm
      calc ((((d / (q.coeff m).den : ℕ) : ℤ) * (q.coeff m).num : ℤ) : ℚ)
          = ((d / (q.coeff m).den : ℕ) : ℚ) * ((q.coeff m).num : ℚ) := by push_cast; rfl
        _ = ((q.coeff m).den : ℚ) * ((d / (q.coeff m).den : ℕ) : ℚ) *
              (((q.coeff m).num : ℚ) / ((q.coeff m).den : ℚ)) := by
              field_simp [hden_ne]
        _ = (d : ℚ) * q.coeff m := by
              rw [← hmulQ, Rat.num_div_den]
    · intro k _ hkm; rw [MvPolynomial.coeff_monomial, if_neg hkm]
    · intro hnot; exact (hnot hm).elim
  · rw [Finset.sum_eq_zero]
    · have h0 : q.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
      simp [h0]
    · intro k hk
      rw [MvPolynomial.coeff_monomial, if_neg (by intro heq; subst heq; exact hm hk)]

private theorem discPoly_map_zmod_ne_zero (p : ℕ) (hp : p.Prime) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) discPoly ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  by_cases h2 : p = 2
  · subst h2
    have he := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ZMod 2)) h
    rw [discPoly_eq_C_mul] at he
    simp [map_add, map_mul, map_pow] at he
    have hdvd : 2 ∣ 27 := (ZMod.natCast_eq_zero_iff 27 2).mp (by simpa using he)
    omega
  · have he := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ZMod p)) h
    rw [discPoly_eq_C_mul] at he
    simp [map_add, map_mul, map_pow] at he
    have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using he)
    have hdvd2 : p ∣ 2 := hp.dvd_of_dvd_pow (by simpa using hdvd : p ∣ 2 ^ 2)
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd2
    exact h2 this

private theorem discPoly_dvd_of_pos_nat_mul_eq :
    ∀ (d : ℕ), 0 < d → ∀ (P q : MvPolynomial (Fin 2) ℤ),
      discPoly * q = MvPolynomial.C (d : ℤ) * P → discPoly ∣ P := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd P q hq
    by_cases h1 : d = 1
    · subst h1
      exact ⟨q, by simpa using hq.symm⟩
    · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd h1
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨m, hm⟩ := hpdvd
      have hm_pos : 0 < m := by nlinarith
      have hm_lt : m < d := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hmul_mod : MvPolynomial.map (Int.castRingHom (ZMod p)) (discPoly * q) = 0 := by
        rw [hq, hm]
        rw [map_mul (MvPolynomial.map (Int.castRingHom (ZMod p)))]
        have hp0 : MvPolynomial.map (Int.castRingHom (ZMod p))
            (MvPolynomial.C ((p * m : ℕ) : ℤ) : MvPolynomial (Fin 2) ℤ) = 0 := by
          simp
        rw [hp0, zero_mul]
      rw [map_mul] at hmul_mod
      have hq0 : MvPolynomial.map (Int.castRingHom (ZMod p)) q = 0 :=
        (mul_eq_zero.mp hmul_mod).resolve_left (discPoly_map_zmod_ne_zero p hp)
      have hdvd_coeff : ∀ s : Fin 2 →₀ ℕ, (p : ℤ) ∣ q.coeff s := by
        intro s
        have hs := congrArg (fun r : MvPolynomial (Fin 2) (ZMod p) => r.coeff s) hq0
        rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at hs
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (q.coeff s) p).mp hs
      let q' : MvPolynomial (Fin 2) ℤ :=
        ∑ s ∈ q.support, MvPolynomial.monomial s (q.coeff s / (p : ℤ))
      have hqq' : q = MvPolynomial.C (p : ℤ) * q' := by
        ext s
        rw [MvPolynomial.coeff_C_mul]
        have hcs : q'.coeff s =
            ∑ t ∈ q.support, (MvPolynomial.monomial t (q.coeff t / (p : ℤ))).coeff s :=
          MvPolynomial.coeff_sum q.support _ s
        change q.coeff s = (p : ℤ) * q'.coeff s
        rw [hcs]
        by_cases hs : s ∈ q.support
        · rw [Finset.sum_eq_single s]
          · rw [MvPolynomial.coeff_monomial, if_pos rfl]
            exact (Int.mul_ediv_cancel' (hdvd_coeff s)).symm
          · intro t _ hts; rw [MvPolynomial.coeff_monomial, if_neg hts]
          · intro hnot; exact (hnot hs).elim
        · rw [Finset.sum_eq_zero]
          · have h0 : q.coeff s = 0 := by simpa [MvPolynomial.mem_support_iff] using hs
            simp [h0]
          · intro t ht
            rw [MvPolynomial.coeff_monomial, if_neg (by intro heq; subst heq; exact hs ht)]
      have hred : discPoly * q' = MvPolynomial.C (m : ℤ) * P := by
        have hp_ne : (MvPolynomial.C (p : ℤ) : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
          intro hz
          have := congrArg (MvPolynomial.eval 0) hz
          simp at this
          exact hp.ne_zero this
        apply mul_left_cancel₀ hp_ne
        calc MvPolynomial.C (p : ℤ) * (discPoly * q')
            = discPoly * (MvPolynomial.C (p : ℤ) * q') := by ring
          _ = discPoly * q := by rw [← hqq']
          _ = MvPolynomial.C (d : ℤ) * P := hq
          _ = MvPolynomial.C (p : ℤ) * (MvPolynomial.C (m : ℤ) * P) := by
              rw [hm, Nat.cast_mul, map_mul, mul_assoc]
      exact ih m hm_lt hm_pos P q' hred

/-- **Exact discriminant ideal theorem over `ℤ`**: a polynomial `P ∈ ℤ[X₀, X₁]` vanishes on the
universal nodal family `(f, g) = (-3t², 2t³)` over `ℤ[t]` if and only if `discPoly ∣ P` in
`ℤ[X₀, X₁]`. -/
theorem nodalEval_eq_zero_iff_discPoly_dvd (P : MvPolynomial (Fin 2) ℤ) :
    nodalEval P = 0 ↔ discPoly ∣ P := by
  constructor
  · intro h
    obtain ⟨qQ, hqQ⟩ := discPoly_mapQ_dvd_of_nodalEval_zero P h
    obtain ⟨d, qZ, hd, hqZ⟩ := clear_denom_mul qQ
    have hmap_eq : MvPolynomial.map (Int.castRingHom ℚ) (discPoly * qZ) =
        MvPolynomial.map (Int.castRingHom ℚ) (MvPolynomial.C (d : ℤ) * P) := by
      rw [map_mul, map_mul, hqZ]
      have hmapC : MvPolynomial.map (Int.castRingHom ℚ)
          (MvPolynomial.C (d : ℤ) : MvPolynomial (Fin 2) ℤ) =
          (MvPolynomial.C (d : ℚ) : MvPolynomial (Fin 2) ℚ) := by
        simp [MvPolynomial.map_C]
      rw [hmapC, hqQ]; ring
    have hZ : discPoly * qZ = MvPolynomial.C (d : ℤ) * P :=
      MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hmap_eq
    exact discPoly_dvd_of_pos_nat_mul_eq d hd P qZ hZ
  · rintro ⟨Q, rfl⟩
    rw [map_mul, nodalEval_discPoly, zero_mul]

/-! ## 4. Weight `< 12` impossibility, weight-`12` uniqueness of `Δ`, and new rules -/

/-- No non-zero `(4, 6)`-weighted homogeneous polynomial of weight `< 12` is divisible by
`discPoly` (since evaluating a factor at `(X₀, X₁)` gives total weighted degree `≥ 12`). -/
theorem weight_lt_twelve_vanishing_on_nodal_eq_zero {d : ℕ} (hd : d < 12)
    {P : MvPolynomial (Fin 2) ℤ} (hw : IsWeightedHomog46 d P) (hn : nodalEval P = 0) :
    P = 0 := by
  obtain ⟨Q, hQ⟩ := (nodalEval_eq_zero_iff_discPoly_dvd P).mp hn
  by_contra hP
  have hQ0 : Q ≠ 0 := by intro hz; apply hP; rw [hQ, hz, mul_zero]
  have hneS : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ0
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image Q.support (fun k : Fin 2 →₀ ℕ => k 0) hneS
  let m0 : Fin 2 →₀ ℕ := m + Finsupp.single (0 : Fin 2) 3
  have hm0_coeff : P.coeff m0 = 4 * Q.coeff m := by
    rw [hQ, discPoly_eq_C_mul, add_mul, MvPolynomial.coeff_add]
    have hL : ((4 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 0 ^ 3 * Q).coeff m0 = 4 * Q.coeff m := by
      rw [show (4 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 0 ^ 3 =
            MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 3) 4 by
              rw [show (4 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.C 4 from rfl,
                MvPolynomial.C_mul_X_pow_eq_monomial]]
      rw [MvPolynomial.coeff_monomial_mul']
      have hle : Finsupp.single (0 : Fin 2) 3 ≤ m0 := by
        intro i; fin_cases i <;> simp [m0]
      have hsub : m0 - Finsupp.single (0 : Fin 2) 3 = m := by
        ext i; fin_cases i <;> simp [m0]
      rw [if_pos hle, hsub]
    have hR : ((27 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1 ^ 2 * Q).coeff m0 = 0 := by
      rw [show (27 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1 ^ 2 =
            MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 2) 27 by
              rw [show (27 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.C 27 from rfl,
                MvPolynomial.C_mul_X_pow_eq_monomial]]
      rw [MvPolynomial.coeff_monomial_mul']
      split_ifs with hle
      · have hnot : m0 - Finsupp.single (1 : Fin 2) 2 ∉ Q.support := by
          intro hmem
          have hle_max := hmax _ hmem
          have : ((m0 - Finsupp.single (1 : Fin 2) 2 : Fin 2 →₀ ℕ)) 0 = m 0 + 3 := by
            simp [m0, Finsupp.tsub_apply]
          omega
        have hc0 : Q.coeff (m0 - Finsupp.single (1 : Fin 2) 2) = 0 := by
          simpa [MvPolynomial.mem_support_iff] using hnot
        rw [hc0, mul_zero]
      · rfl
    rw [hL, hR, add_zero]
  have hm0_ne : P.coeff m0 ≠ 0 := by
    rw [hm0_coeff]
    exact mul_ne_zero (by norm_num) (MvPolynomial.mem_support_iff.mp hm)
  have hm0_mem : m0 ∈ P.support := MvPolynomial.mem_support_iff.mpr hm0_ne
  have hwt := hw m0 hm0_mem
  have hm0_0 : m0 0 = m 0 + 3 := by simp [m0]
  omega

/-- Every `(4, 6)`-weighted homogeneous polynomial of degree `12` is `a X₀³ + b X₁²`. -/
theorem weight_twelve_classification (P : MvPolynomial (Fin 2) ℤ) :
    IsWeightedHomog46 12 P ↔
      ∃ a b : ℤ, P = MvPolynomial.C a * MvPolynomial.X 0 ^ 3 +
        MvPolynomial.C b * MvPolynomial.X 1 ^ 2 := by
  constructor
  · intro hw
    let e0 : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) 3
    let e1 : Fin 2 →₀ ℕ := Finsupp.single (1 : Fin 2) 2
    refine ⟨P.coeff e0, P.coeff e1, ?_⟩
    ext m
    rw [MvPolynomial.coeff_add, MvPolynomial.C_mul_X_pow_eq_monomial,
      MvPolynomial.C_mul_X_pow_eq_monomial,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
      show Finsupp.single (0 : Fin 2) 3 = e0 from rfl,
      show Finsupp.single (1 : Fin 2) 2 = e1 from rfl]
    have hne01 : e0 ≠ e1 := by intro h; have := congrArg (fun f => f 0) h; simp [e0, e1] at this
    by_cases hm : m ∈ P.support
    · have h12 := hw m hm
      have hcases : m = e0 ∨ m = e1 := by
        have hval : (m 0 = 3 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 2) := by omega
        rcases hval with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · left; ext i; fin_cases i <;> simp [e0, ha, hb]
        · right; ext i; fin_cases i <;> simp [e1, ha, hb]
      rcases hcases with rfl | rfl
      · simp [hne01.symm]
      · simp [hne01]
    · have h0 : P.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
      rw [h0]
      by_cases ha : e0 = m
      · subst ha
        simp [h0, hne01.symm]
      · by_cases hb : e1 = m
        · subst hb
          simp [h0, hne01]
        · simp [ha, hb]
  · rintro ⟨a, b, rfl⟩ m hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h0 | h1
    · rw [MvPolynomial.C_mul_X_pow_eq_monomial] at h0
      have := MvPolynomial.support_monomial_subset h0
      simp only [Finset.mem_singleton] at this
      subst this; simp
    · rw [MvPolynomial.C_mul_X_pow_eq_monomial] at h1
      have := MvPolynomial.support_monomial_subset h1
      simp only [Finset.mem_singleton] at this
      subst this; simp

/-- **Uniqueness of the discriminant rule in weight `12`**: any `(4, 6)`-weighted homogeneous
polynomial of weight `12` vanishing at the single nodal cubic `(-3, 2)` over `ℤ` is uniquely an
integer multiple of `discPoly = 4 X₀³ + 27 X₁²`. -/
theorem discPoly_unique_in_weight_twelve (P : MvPolynomial (Fin 2) ℤ)
    (hw : IsWeightedHomog46 12 P)
    (hnode : MvPolynomial.eval₂ (Int.castRingHom ℤ) ![(-3 : ℤ), 2] P = 0) :
    ∃ k : ℤ, P = MvPolynomial.C k * discPoly := by
  obtain ⟨a, b, rfl⟩ := (weight_twelve_classification P).mp hw
  rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_pow, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_C, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_X] at hnode
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eq_intCast, Int.cast_id] at hnode
  have hab : 4 * b = 27 * a := by norm_num at hnode; linarith
  have h4a : (4 : ℤ) ∣ a := by
    have : (4 : ℤ) ∣ 27 * a := ⟨b, hab.symm⟩
    omega
  obtain ⟨k, rfl⟩ := h4a
  have hb : b = 27 * k := by linarith
  subst hb
  refine ⟨k, ?_⟩
  rw [discPoly_eq_C_mul]
  simp only [map_mul, map_ofNat]
  ring

/-- Concrete new equivariant singular-vanishing rules strictly distinct from `discPoly` and from
every `m`-jet `Fitt₀` ideal (`⊥`). -/
def fTimesDiscPoly : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0 * discPoly
def gTimesDiscPoly : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1 * discPoly

theorem fTimesDiscPoly_isWeightedHomog46 : IsWeightedHomog46 16 fTimesDiscPoly := by
  intro m hm
  rw [fTimesDiscPoly, show MvPolynomial.X (0 : Fin 2) =
    MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) (1 : ℤ) from rfl,
    discPoly, mul_add, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h0 | h1
  · have := MvPolynomial.support_monomial_subset h0
    simp only [Finset.mem_singleton] at this
    subst this; simp
  · have := MvPolynomial.support_monomial_subset h1
    simp only [Finset.mem_singleton] at this
    subst this; simp

theorem gTimesDiscPoly_isWeightedHomog46 : IsWeightedHomog46 18 gTimesDiscPoly := by
  intro m hm
  rw [gTimesDiscPoly, show MvPolynomial.X (1 : Fin 2) =
    MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) (1 : ℤ) from rfl,
    discPoly, mul_add, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h0 | h1
  · have := MvPolynomial.support_monomial_subset h0
    simp only [Finset.mem_singleton] at this
    subst this; simp
  · have := MvPolynomial.support_monomial_subset h1
    simp only [Finset.mem_singleton] at this
    subst this; simp

theorem fTimesDiscPoly_vanishes_on_nodal : nodalEval fTimesDiscPoly = 0 :=
  (nodalEval_eq_zero_iff_discPoly_dvd fTimesDiscPoly).mpr ⟨MvPolynomial.X 0, by rw [fTimesDiscPoly, mul_comm]⟩

theorem gTimesDiscPoly_vanishes_on_nodal : nodalEval gTimesDiscPoly = 0 :=
  (nodalEval_eq_zero_iff_discPoly_dvd gTimesDiscPoly).mpr ⟨MvPolynomial.X 1, by rw [gTimesDiscPoly, mul_comm]⟩

theorem fTimesDiscPoly_rule_ne_discPoly_rule :
    affinePolyRule fTimesDiscPoly ≠ affinePolyRule discPoly := by
  intro h
  have hp := affinePolyRule_injective h
  have he := congrArg (MvPolynomial.eval₂ (Int.castRingHom ℤ) ![(2 : ℤ), 0]) hp
  rw [fTimesDiscPoly, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, eval_discPoly] at he
  simp only [Matrix.cons_val_zero, weierstrassDiscriminant] at he
  norm_num at he

theorem fTimesDiscPoly_ne_jet_fitt0 (m : ℕ) (Φ : Matrix (Fin (r 1 m)) (Fin m) ℤ) :
    maxMinorIdeal Φ ≠
      Ideal.span {MvPolynomial.eval₂ (Int.castRingHom ℤ) ![(1 : ℤ), 0] fTimesDiscPoly} := by
  have he : MvPolynomial.eval₂ (Int.castRingHom ℤ) ![(1 : ℤ), 0] fTimesDiscPoly = 4 := by
    rw [fTimesDiscPoly, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, eval_discPoly]
    simp only [Matrix.cons_val_zero, weierstrassDiscriminant]
    norm_num
  rw [he, BirkarProblem6.StringTheory.JetRankDefect.jetMatrix_fitt0_eq_bot]
  intro hbot
  have hmem : (4 : ℤ) ∈ (⊥ : Ideal ℤ) := by
    rw [hbot]
    exact Ideal.subset_span (Set.mem_singleton (4 : ℤ))
  rw [Ideal.mem_bot] at hmem
  norm_num at hmem

end BirkarProblem6.Core.AffineRuleClassification
