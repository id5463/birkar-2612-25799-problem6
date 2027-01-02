import Mathlib
import BirkarProblem6.Core.AffineRuleClassification

/-!
# `WeierstrassCurve.VariableChange`, Universal Non-Jet Separation, and Complete Low-Weight Classification

Strengthens `BirkarProblem6.Core.AffineRuleClassification` in four directions:

1. **Direct link to Mathlib's `WeierstrassCurve.VariableChange` (`shortScale_smul_short`,
   `shortScale_smul_Δ`, `equivariant_rule_iff_variableChange`)**:
   the `(4, 6)` scaling `(f, g) ↦ (u⁴ f, u⁶ g)` is literally the action of
   `shortScale u = ⟨u⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange R` on short Weierstrass
   curves `mk 0 0 0 f g`, sending `Δ` to `u¹² * Δ`.
2. **Combinatorial Zariski density of `ℤ × ℤ` and universal non-jet separation
   (`exists_int_eval_ne_zero`, `exists_smooth_int_eval_ne_zero`,
   `every_nonzero_affine_rule_separated_from_jets`)**:
   generalizes `Core.DiscriminantVsJet` from `discPoly` at `(1, 0)` to **every** non-zero
   polynomial rule `affinePolyRule P` (`P ≠ 0`), finding a smooth integer Weierstrass curve
   `(f, g) ∈ ℤ × ℤ` (`Δ(f, g) ≠ 0`) where `⟨assign (f, g)⟩ ≠ ⊥ = maxMinorIdeal Φ` for every
   order `m` and every `m`-jet presentation matrix `Φ`.
3. **Complete low-weight classification (`d ≤ 10`) and weight preservation under `discPoly`
   division (`isWeightedHomog46_quot_of_mul_discPoly`)**:
   odd weights and weight `2` are identically `0`; weights `0, 4, 6, 8, 10` are each spanned by a
   single monomial; and if `discPoly * Q` is `(4, 6)`-weighted homogeneous of degree `d` with
   `Q ≠ 0`, then `12 ≤ d` and `Q` is `(4, 6)`-weighted homogeneous of degree `d - 12`.
4. **Singular-vanishing classification in weights `16, 18, 24` and `j`-numerator separation**:
   every weight-`16` (resp. `18`) rule vanishing on the universal nodal family is `k · fΔ`
   (resp. `k · gΔ`), every weight-`24` such rule is `(a f³ + b g²) · Δ`, and `jNum = X₀³`
   (weight `12`) is not divisible by `discPoly` and separates the `j = 0` CM locus `f = 0` from
   generic smooth curves.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Core.VariableChangeAndJetSeparation

open CategoryTheory
open BirkarProblem6.Problem6Instance
open BirkarProblem6.StringTheory
open BirkarProblem6.Rules
open BirkarProblem6.Core.AffineRuleYoneda
open BirkarProblem6.Core.AffineRuleFamily
open BirkarProblem6.Core.AffineRuleClassification

/-! ## 1. Direct link to Mathlib's `WeierstrassCurve.VariableChange` -/

/-- The pure rescaling change of variables `(x, y) ↦ (u⁻² x, u⁻³ y)` in Mathlib's
`WeierstrassCurve.VariableChange`, which multiplies `(f, g)` by `(u⁴, u⁶)` on short models. -/
def shortScale {R : Type*} [CommRing R] (u : Rˣ) : WeierstrassCurve.VariableChange R :=
  ⟨u⁻¹, 0, 0, 0⟩

/-- Action of `shortScale u` on a short Weierstrass model `y² = x³ + f x + g`. -/
theorem shortScale_smul_short {R : Type*} [CommRing R] (u : Rˣ) (f g : R) :
    shortScale u • WeierstrassCurve.mk (0 : R) 0 0 f g =
      WeierstrassCurve.mk 0 0 0 ((u : R) ^ 4 * f) ((u : R) ^ 6 * g) := by
  ext <;> simp [shortScale, WeierstrassCurve.variableChange_def]

/-- Action of `shortScale u` multiplies Mathlib's Weierstrass discriminant by `u¹²`. -/
theorem shortScale_smul_Δ {R : Type*} [CommRing R] (u : Rˣ) (f g : R) :
    (shortScale u • WeierstrassCurve.mk (0 : R) 0 0 f g).Δ =
      (u : R) ^ 12 * (WeierstrassCurve.mk (0 : R) 0 0 f g).Δ := by
  rw [WeierstrassCurve.variableChange_Δ]
  simp [shortScale]

/-- `IsEquivariantRule d` expressed directly via Mathlib's `WeierstrassCurve.VariableChange`
action on short Weierstrass curves. -/
theorem equivariant_rule_iff_variableChange (d : ℕ) (r : AffineWeierstrassRule) :
    IsEquivariantRule d r ↔
      ∀ (S : BaseCat) (u : (ringAt S)ˣ) (f g : ringAt S),
        let W := shortScale u • WeierstrassCurve.mk (0 : ringAt S) 0 0 f g
        r.assign S (W.a₄, W.a₆) = (u : ringAt S) ^ d * r.assign S (f, g) := by
  simp only [IsEquivariantRule, shortScale_smul_short]

/-! ## 2. Zariski density of `ℤ × ℤ` and universal non-jet separation -/

/-- Every non-zero integer polynomial is non-zero at some integer. -/
theorem exists_int_eval_ne_zero_poly {p : Polynomial ℤ} (hp : p ≠ 0) :
    ∃ x : ℤ, p.eval x ≠ 0 := by
  by_contra h
  push Not at h
  have hsub : Set.univ ⊆ (p.roots.toFinset : Set ℤ) := by
    intro x _
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hp).mpr (h x)
  exact Set.infinite_univ ((p.roots.toFinset.finite_toSet).subset hsub)

/-- Every non-zero polynomial `P ∈ ℤ[X₀, X₁]` evaluates to a non-zero integer at some
`(f, g) ∈ ℤ × ℤ`. -/
theorem exists_int_eval_ne_zero {P : MvPolynomial (Fin 2) ℤ} (hP : P ≠ 0) :
    ∃ f g : ℤ, MvPolynomial.eval₂ (Int.castRingHom ℤ) ![f, g] P ≠ 0 := by
  let e : MvPolynomial (Fin 2) ℤ ≃ₐ[ℤ] Polynomial (MvPolynomial (Fin 1) ℤ) :=
    MvPolynomial.finSuccEquiv ℤ 1
  let ψ : MvPolynomial (Fin 1) ℤ ≃ₐ[ℤ] Polynomial ℤ :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X))
      (Polynomial.aeval (MvPolynomial.X 0))
      (by ext; simp)
      (by ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi; simp)
  have heP : e P ≠ 0 := fun hz => hP (e.injective (by simpa using hz))
  have hlead_ne : (e P).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr heP
  have hψ_ne : ψ (e P).leadingCoeff ≠ 0 := fun hz => hlead_ne (ψ.injective (by simpa using hz))
  obtain ⟨g, hg⟩ := exists_int_eval_ne_zero_poly hψ_ne
  let ev1 : MvPolynomial (Fin 1) ℤ →+* ℤ := MvPolynomial.eval₂Hom (Int.castRingHom ℤ) ![g]
  have hev1_eq : ∀ r : MvPolynomial (Fin 1) ℤ, ev1 r = (ψ r).eval g := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C a => simp [ev1, ψ]
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p i ihp =>
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [map_mul, map_mul, Polynomial.eval_mul, ihp]
      congr 1
      simp [ev1, ψ]
  let pg : Polynomial ℤ := (e P).map ev1
  have hpg_ne : pg ≠ 0 := by
    intro hz
    have hc := congrArg (fun q : Polynomial ℤ => q.coeff (e P).natDegree) hz
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, ← Polynomial.leadingCoeff, hev1_eq] at hc
    exact hg hc
  obtain ⟨f, hf⟩ := exists_int_eval_ne_zero_poly hpg_ne
  refine ⟨f, g, ?_⟩
  have heval : ∀ q : MvPolynomial (Fin 2) ℤ,
      ((e q).map ev1).eval f = MvPolynomial.eval₂ (Int.castRingHom ℤ) ![f, g] q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      rw [show e (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) by simp [e]]
      simp [ev1]
    | add p r ihp ihr =>
      simp only [map_add, Polynomial.map_add, Polynomial.eval_add, ihp, ihr, MvPolynomial.eval₂_add]
    | mul_X p i ihp =>
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rw [map_mul,
          show e (MvPolynomial.X (0 : Fin 2)) = Polynomial.X from MvPolynomial.finSuccEquiv_X_zero,
          Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X,
          ihp, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
        simp
      · have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        have hX1 : e (MvPolynomial.X (1 : Fin 2)) = Polynomial.C (MvPolynomial.X 0) :=
          MvPolynomial.finSuccEquiv_X_succ (R := ℤ) (n := 1) (j := 0)
        rw [Fin.succ_zero_eq_one, map_mul, hX1, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.eval_mul, Polynomial.eval_C, ihp, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
        simp [ev1]
  rw [← heval P]
  exact hf

/-- Every non-zero `P ∈ ℤ[X₀, X₁]` is non-zero at some **smooth** integer Weierstrass curve
(`Δ(f, g) ≠ 0`). -/
theorem exists_smooth_int_eval_ne_zero {P : MvPolynomial (Fin 2) ℤ} (hP : P ≠ 0) :
    ∃ f g : ℤ, weierstrassDiscriminant f g ≠ 0 ∧
      MvPolynomial.eval₂ (Int.castRingHom ℤ) ![f, g] P ≠ 0 := by
  have hmul_ne : P * discPoly ≠ 0 := mul_ne_zero hP discPoly_ne_zero
  obtain ⟨f, g, hne⟩ := exists_int_eval_ne_zero hmul_ne
  rw [MvPolynomial.eval₂_mul, eval_discPoly] at hne
  exact ⟨f, g, (mul_ne_zero_iff.mp hne).2, (mul_ne_zero_iff.mp hne).1⟩

/-- **Universal non-jet separation**: for **every** non-zero polynomial rule `affinePolyRule P`,
there exists a smooth Weierstrass curve `(f, g) ∈ ℤ × ℤ` (`Δ(f, g) ≠ 0`) on which its principal
ideal is non-zero and therefore distinct from `Fitt₀(coker Φ) = ⊥` of **every** `m`-jet
presentation matrix `Φ` on a `(1, b)`-polarised fibre. -/
theorem every_nonzero_affine_rule_separated_from_jets {P : MvPolynomial (Fin 2) ℤ} (hP : P ≠ 0) :
    ∃ f g : ℤ, weierstrassDiscriminant f g ≠ 0 ∧
      ∀ (m : ℕ) (Φ : Matrix (Fin (r 1 m)) (Fin m) ℤ),
        maxMinorIdeal Φ ≠
          Ideal.span {(affinePolyRule P).assign (Opposite.op (CommRingCat.of ℤ)) (f, g)} := by
  obtain ⟨f, g, hΔ, hne⟩ := exists_smooth_int_eval_ne_zero hP
  refine ⟨f, g, hΔ, fun m Φ => ?_⟩
  rw [BirkarProblem6.StringTheory.JetRankDefect.jetMatrix_fitt0_eq_bot]
  intro hbot
  have hmem : (affinePolyRule P).assign (Opposite.op (CommRingCat.of ℤ)) (f, g) ∈ (⊥ : Ideal ℤ) := by
    rw [hbot]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [Ideal.mem_bot] at hmem
  exact hne hmem

/-! ## 3. Complete low-weight classification and weight preservation under `discPoly` division -/

/-- No non-zero odd-weight `(4, 6)`-weighted homogeneous polynomial exists over `ℤ`. -/
theorem isWeightedHomog46_eq_zero_of_odd {d : ℕ} (hodd : Odd d)
    {P : MvPolynomial (Fin 2) ℤ} (hw : IsWeightedHomog46 d P) : P = 0 := by
  by_contra hP
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hP
  have h := hw m hm
  obtain ⟨k, hk⟩ := hodd
  omega

/-- No non-zero weight-`2` `(4, 6)`-weighted homogeneous polynomial exists over `ℤ`. -/
theorem isWeightedHomog46_two_eq_zero {P : MvPolynomial (Fin 2) ℤ}
    (hw : IsWeightedHomog46 2 P) : P = 0 := by
  by_contra hP
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hP
  have h := hw m hm
  omega

private theorem eq_monomial_of_unique_weight {d : ℕ} {e : Fin 2 →₀ ℕ}
    (he : 4 * e 0 + 6 * e 1 = d)
    (huniq : ∀ m : Fin 2 →₀ ℕ, 4 * m 0 + 6 * m 1 = d → m = e)
    (P : MvPolynomial (Fin 2) ℤ) :
    IsWeightedHomog46 d P ↔ ∃ a : ℤ, P = MvPolynomial.monomial e a := by
  constructor
  · intro hw
    refine ⟨P.coeff e, ?_⟩
    ext m
    rw [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ P.support
    · have hme : m = e := huniq m (hw m hm)
      subst hme
      simp
    · have h0 : P.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
      rw [h0]
      by_cases heq : e = m
      · subst heq; simp [h0]
      · simp [heq]
  · rintro ⟨a, rfl⟩ m hm
    have := MvPolynomial.support_monomial_subset hm
    simp only [Finset.mem_singleton] at this
    subst this; exact he

theorem isWeightedHomog46_zero_iff (P : MvPolynomial (Fin 2) ℤ) :
    IsWeightedHomog46 0 P ↔ ∃ c : ℤ, P = MvPolynomial.C c := by
  have h := eq_monomial_of_unique_weight (d := 0) (e := 0) (by simp)
    (fun m hm => by ext i; fin_cases i <;> simp <;> omega) P
  refine h.trans (exists_congr fun c => ?_)
  have hc : (MvPolynomial.monomial (0 : Fin 2 →₀ ℕ) c : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.C c := by
    ext m; simp [MvPolynomial.coeff_monomial, MvPolynomial.coeff_C, eq_comm]
  simp only [hc]

theorem isWeightedHomog46_four_iff (P : MvPolynomial (Fin 2) ℤ) :
    IsWeightedHomog46 4 P ↔ ∃ a : ℤ, P = MvPolynomial.C a * MvPolynomial.X 0 := by
  have h := eq_monomial_of_unique_weight (d := 4) (e := Finsupp.single (0 : Fin 2) 1)
    (by simp)
    (fun m hm => by ext i; fin_cases i <;> simp <;> omega) P
  refine h.trans (exists_congr fun a => ?_)
  have heq : (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) a := by
    rw [show MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) =
      MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 1 by simp,
      MvPolynomial.C_mul_X_pow_eq_monomial]
  simp only [heq]

theorem isWeightedHomog46_six_iff (P : MvPolynomial (Fin 2) ℤ) :
    IsWeightedHomog46 6 P ↔ ∃ a : ℤ, P = MvPolynomial.C a * MvPolynomial.X 1 := by
  have h := eq_monomial_of_unique_weight (d := 6) (e := Finsupp.single (1 : Fin 2) 1)
    (by simp)
    (fun m hm => by ext i; fin_cases i <;> simp <;> omega) P
  refine h.trans (exists_congr fun a => ?_)
  have heq : (MvPolynomial.C a * MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) a := by
    rw [show MvPolynomial.C a * MvPolynomial.X (1 : Fin 2) =
      MvPolynomial.C a * MvPolynomial.X (1 : Fin 2) ^ 1 by simp,
      MvPolynomial.C_mul_X_pow_eq_monomial]
  simp only [heq]

theorem isWeightedHomog46_eight_iff (P : MvPolynomial (Fin 2) ℤ) :
    IsWeightedHomog46 8 P ↔ ∃ a : ℤ, P = MvPolynomial.C a * MvPolynomial.X 0 ^ 2 := by
  have h := eq_monomial_of_unique_weight (d := 8) (e := Finsupp.single (0 : Fin 2) 2)
    (by simp)
    (fun m hm => by ext i; fin_cases i <;> simp <;> omega) P
  refine h.trans (exists_congr fun a => ?_)
  have heq : (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 2) a :=
    MvPolynomial.C_mul_X_pow_eq_monomial
  simp only [heq]

theorem isWeightedHomog46_ten_iff (P : MvPolynomial (Fin 2) ℤ) :
    IsWeightedHomog46 10 P ↔ ∃ a : ℤ, P = MvPolynomial.C a * (MvPolynomial.X 0 * MvPolynomial.X 1) := by
  let e : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1
  have h := eq_monomial_of_unique_weight (d := 10) (e := e)
    (by simp [e])
    (fun m hm => by ext i; fin_cases i <;> simp [e] <;> omega) P
  refine h.trans (exists_congr fun a => ?_)
  have heq : (MvPolynomial.C a * (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) :
      MvPolynomial (Fin 2) ℤ) = MvPolynomial.monomial e a := by
    rw [show (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1 =
      MvPolynomial.monomial e 1 by
        change MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) 1 *
          MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) 1 = MvPolynomial.monomial e 1
        rw [MvPolynomial.monomial_mul_monomial, mul_one],
      MvPolynomial.C_mul_monomial, mul_one]
  simp only [heq]

/-- **Weight preservation under `discPoly` division**: if `discPoly * Q` is `(4, 6)`-weighted
homogeneous of degree `d` and `Q ≠ 0`, then `12 ≤ d` and `Q` is `(4, 6)`-weighted homogeneous
of degree `d - 12`. -/
theorem isWeightedHomog46_quot_of_mul_discPoly {d : ℕ} {Q : MvPolynomial (Fin 2) ℤ}
    (hw : IsWeightedHomog46 d (discPoly * Q)) (hQ : Q ≠ 0) :
    12 ≤ d ∧ IsWeightedHomog46 (d - 12) Q := by
  let bad : Finset (Fin 2 →₀ ℕ) :=
    Q.support.filter (fun k => 4 * k 0 + 6 * k 1 + 12 ≠ d)
  have hbad_empty : bad = ∅ := by
    by_contra hne
    have hnon : bad.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨m, hm_bad, hmax⟩ := Finset.exists_max_image bad (fun k : Fin 2 →₀ ℕ => k 0) hnon
    have hm_supp : m ∈ Q.support := (Finset.mem_filter.mp hm_bad).1
    have hm_wt : 4 * m 0 + 6 * m 1 + 12 ≠ d := (Finset.mem_filter.mp hm_bad).2
    let m0 : Fin 2 →₀ ℕ := m + Finsupp.single (0 : Fin 2) 3
    have hm0_coeff : (discPoly * Q).coeff m0 = 4 * Q.coeff m := by
      rw [discPoly_eq_C_mul, add_mul, MvPolynomial.coeff_add]
      have hL : ((4 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 0 ^ 3 * Q).coeff m0 = 4 * Q.coeff m := by
        rw [show (4 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 0 ^ 3 =
              MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 3) 4 by
                rw [show (4 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.C 4 from
                    (map_ofNat MvPolynomial.C 4).symm,
                  MvPolynomial.C_mul_X_pow_eq_monomial]]
        rw [MvPolynomial.coeff_monomial_mul']
        have hle : Finsupp.single (0 : Fin 2) 3 ≤ m0 := by
          intro i; fin_cases i <;> simp [m0]
        have hsub : m0 - Finsupp.single (0 : Fin 2) 3 = m := by
          ext i; fin_cases i <;> simp [m0]
        simp [hle, hsub]
      have hR : ((27 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1 ^ 2 * Q).coeff m0 = 0 := by
        rw [show (27 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1 ^ 2 =
              MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 2) 27 by
                rw [show (27 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.C 27 from
                    (map_ofNat MvPolynomial.C 27).symm,
                  MvPolynomial.C_mul_X_pow_eq_monomial]]
        rw [MvPolynomial.coeff_monomial_mul']
        split_ifs with hle
        · let m' : Fin 2 →₀ ℕ := m0 - Finsupp.single (1 : Fin 2) 2
          have hm'_0 : m' 0 = m 0 + 3 := by simp [m', m0, Finsupp.tsub_apply]
          have hm'_1 : m' 1 = m 1 - 2 := by simp [m', m0, Finsupp.tsub_apply]
          have hm1_ge : 2 ≤ m 1 := by
            have := hle (1 : Fin 2); simp [m0] at this; exact this
          have hm'_wt : 4 * m' 0 + 6 * m' 1 + 12 ≠ d := by omega
          have hm'_not : m' ∉ Q.support := by
            intro hmem
            have hmb : m' ∈ bad := Finset.mem_filter.mpr ⟨hmem, hm'_wt⟩
            have hle_m := hmax m' hmb
            omega
          have hc0 : Q.coeff m' = 0 := by simpa [MvPolynomial.mem_support_iff] using hm'_not
          change 27 * Q.coeff m' = 0
          rw [hc0, mul_zero]
        · rfl
      rw [hL, hR, add_zero]
    have hm0_ne : (discPoly * Q).coeff m0 ≠ 0 := by
      rw [hm0_coeff]
      exact mul_ne_zero (by norm_num) (MvPolynomial.mem_support_iff.mp hm_supp)
    have hwt0 := hw m0 (MvPolynomial.mem_support_iff.mpr hm0_ne)
    have hm0_0 : m0 0 = m 0 + 3 := by simp [m0]
    have hm0_1 : m0 1 = m 1 := by simp [m0]
    omega
  have hall : ∀ m ∈ Q.support, 4 * m 0 + 6 * m 1 + 12 = d := by
    intro m hm
    by_contra hne
    have hmem : m ∈ bad := Finset.mem_filter.mpr ⟨hm, hne⟩
    rw [hbad_empty] at hmem
    exact (Finset.notMem_empty m hmem).elim
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hQ
  have h12 : 12 ≤ d := by have := hall m hm; omega
  exact ⟨h12, fun k hk => by have := hall k hk; omega⟩

/-! ## 4. Singular-vanishing classification in weights `16`, `18`, `24` and `j`-numerator -/

theorem weight_sixteen_nodal_classification {P : MvPolynomial (Fin 2) ℤ}
    (hw : IsWeightedHomog46 16 P) (hn : nodalEval P = 0) :
    ∃ k : ℤ, P = MvPolynomial.C k * fTimesDiscPoly := by
  by_cases hP : P = 0
  · exact ⟨0, by simp [hP]⟩
  obtain ⟨Q, hQ⟩ := (nodalEval_eq_zero_iff_discPoly_dvd P).mp hn
  have hQ_ne : Q ≠ 0 := fun hz => hP (by rw [hQ, hz, mul_zero])
  have hwQ := (isWeightedHomog46_quot_of_mul_discPoly (hQ ▸ hw) hQ_ne).2
  obtain ⟨k, rfl⟩ := (isWeightedHomog46_four_iff Q).mp hwQ
  exact ⟨k, by rw [hQ, fTimesDiscPoly]; ring⟩

theorem weight_eighteen_nodal_classification {P : MvPolynomial (Fin 2) ℤ}
    (hw : IsWeightedHomog46 18 P) (hn : nodalEval P = 0) :
    ∃ k : ℤ, P = MvPolynomial.C k * gTimesDiscPoly := by
  by_cases hP : P = 0
  · exact ⟨0, by simp [hP]⟩
  obtain ⟨Q, hQ⟩ := (nodalEval_eq_zero_iff_discPoly_dvd P).mp hn
  have hQ_ne : Q ≠ 0 := fun hz => hP (by rw [hQ, hz, mul_zero])
  have hwQ := (isWeightedHomog46_quot_of_mul_discPoly (hQ ▸ hw) hQ_ne).2
  obtain ⟨k, rfl⟩ := (isWeightedHomog46_six_iff Q).mp hwQ
  exact ⟨k, by rw [hQ, gTimesDiscPoly]; ring⟩

theorem weight_twentyfour_nodal_classification {P : MvPolynomial (Fin 2) ℤ}
    (hw : IsWeightedHomog46 24 P) (hn : nodalEval P = 0) :
    ∃ a b : ℤ, P = (MvPolynomial.C a * MvPolynomial.X 0 ^ 3 +
      MvPolynomial.C b * MvPolynomial.X 1 ^ 2) * discPoly := by
  by_cases hP : P = 0
  · exact ⟨0, 0, by simp [hP]⟩
  obtain ⟨Q, hQ⟩ := (nodalEval_eq_zero_iff_discPoly_dvd P).mp hn
  have hQ_ne : Q ≠ 0 := fun hz => hP (by rw [hQ, hz, mul_zero])
  have hwQ := (isWeightedHomog46_quot_of_mul_discPoly (hQ ▸ hw) hQ_ne).2
  obtain ⟨a, b, rfl⟩ := (weight_twelve_classification Q).mp hwQ
  exact ⟨a, b, by rw [hQ]; ring⟩

/-- The weight-`12` `j`-invariant numerator `X₀³` (vanishing on the `j = 0` CM locus `f = 0`). -/
def jNumPoly : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0 ^ 3

theorem jNumPoly_isWeightedHomog46 : IsWeightedHomog46 12 jNumPoly :=
  (weight_twelve_classification jNumPoly).mpr ⟨1, 0, by simp [jNumPoly]⟩

/-- `jNumPoly = X₀³` is not divisible by `discPoly`: it sees smooth `j = 0` CM curves rather than
the singular locus. -/
theorem not_discPoly_dvd_jNumPoly : ¬ discPoly ∣ jNumPoly := by
  intro hdvd
  have h0 := (nodalEval_eq_zero_iff_discPoly_dvd jNumPoly).mpr hdvd
  have he := congrArg (Polynomial.eval (1 : ℤ)) h0
  simp only [jNumPoly, nodalEval, map_pow, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_neg, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_zero] at he
  norm_num at he

end BirkarProblem6.Core.VariableChangeAndJetSeparation
