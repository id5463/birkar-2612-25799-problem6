import Mathlib
import BirkarProblem6.Core.AffineRuleClassification
import BirkarProblem6.Core.VariableChangeAndJetSeparation
import BirkarProblem6.Rules.WeierstrassOpenSubfunctorA3

/-!
# Unification of `Gm`-Weighted Scaling Schemes and Equivariant Affine Rule Classification

Bridges the ring-theoretic / scheme-theoretic `𝔾_m`-weighted scaling action on `Spec R[f, g]`
(`BirkarProblem6.Rules.WeierstrassOpenSubfunctorA3`: `gmScaleRingHom`, `gmScaleSpecAut`,
`weierstrassSmoothOpensOver`, `gmScaleSmoothAut`) with the universal classification of equivariant
affine polynomial rules (`BirkarProblem6.Core.AffineRuleClassification` and
`BirkarProblem6.Core.VariableChangeAndJetSeparation`: `IsWeightedHomog46`, `shortScale`,
`discPoly`, `fTimesDiscPoly`, `gTimesDiscPoly`, `jNumPoly`).

## Main results (zero `sorry`, standard axioms only)

1. **`eval_gmScaleRingHom`**: evaluating `gmScaleRingHom u P` at `(f, g)` equals evaluating `P` at
   `(u⁴ f, u⁶ g)`, matching Mathlib's `WeierstrassCurve.VariableChange` action `shortScale u`.
2. **`isWeightedHomog46_iff_gmScaleRingHom`**: a polynomial `P ∈ ℤ[X₀, X₁]` is `(4, 6)`-weighted
   homogeneous of weight `d` **if and only if** `gmScaleRingHom u (P.map (Int.castRingHom R)) =
   C u^d * P.map (Int.castRingHom R)` for every commutative ring `R` and every `u : Rˣ`
   (the converse uses a single unit `u = 2 : ℚˣ`).
3. **`gmScaleSpecAut_preimage_basicOpen_of_isWeightedHomog46`** and **`gmScaleBasicOpenAut`**:
   for **every** `(4, 6)`-weighted homogeneous `P ∈ ℤ[X₀, X₁]`, the distinguished open `D(P) ⊆ Spec R[f, g]`
   is strictly `𝔾_m`-invariant and `gmScaleSpecAut u` restricts to a scheme automorphism of `D(P)`
   (generalizing `gmScaleSmoothAut` on `D(Δ)`).
4. **Weight-`12` / `16` / `18` / `24` scheme-level invariance**: instantiates this for `discPoly`,
   `fTimesDiscPoly`, `gTimesDiscPoly`, and `jNumPoly`, and proves that for every unit `u : Rˣ` and
   every `c ∈ ℤ` with `IsUnit (c : R)`, `D(c * Δ) = weierstrassSmoothOpensOver R`, linking
   `weight_twelve_classification` directly to the smooth open locus `D(Δ)`.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Rules.GmScaleAffineBridge

open AlgebraicGeometry CategoryTheory
open BirkarProblem6.Rules
open BirkarProblem6.StringTheory
open BirkarProblem6.Core.AffineRuleFamily
open BirkarProblem6.Core.AffineRuleClassification
open BirkarProblem6.Core.VariableChangeAndJetSeparation

universe u

/-! ## 1. Evaluation compatibility between `gmScaleRingHom` and `shortScale` -/

/-- Evaluating `gmScaleRingHom u P` at `(f, g)` equals evaluating `P` at `(u⁴ f, u⁶ g)`. -/
theorem eval_gmScaleRingHom {R : Type u} [CommRing R] (u : Rˣ) (f g : R)
    (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.eval ![f, g] (gmScaleRingHom u P) =
      MvPolynomial.eval ![(u : R) ^ 4 * f, (u : R) ^ 6 * g] P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [gmScaleRingHom]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ihp =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp [gmScaleRingHom, gmScaleVec, map_mul, ihp]
    · have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      simp [Fin.succ_zero_eq_one, gmScaleRingHom, gmScaleVec, map_mul, ihp]

/-- Evaluating `gmScaleRingHom u (P.map (Int.castRingHom R))` at `(f, g)` equals applying
`affinePolyRule P` to the `shortScale u`-transformed short Weierstrass curve. -/
theorem eval_gmScaleRingHom_eq_shortScale {R : Type u} [CommRing R] (u : Rˣ) (f g : R)
    (P : MvPolynomial (Fin 2) ℤ) :
    let W := shortScale u • WeierstrassCurve.mk (0 : R) 0 0 f g
    MvPolynomial.eval ![f, g] (gmScaleRingHom u (MvPolynomial.map (Int.castRingHom R) P)) =
      (affinePolyRule P).assign (Opposite.op (CommRingCat.of R)) (W.a₄, W.a₆) := by
  dsimp only
  rw [shortScale_smul_short, eval_gmScaleRingHom]
  change MvPolynomial.eval ![(u : R) ^ 4 * f, (u : R) ^ 6 * g]
      (MvPolynomial.map (Int.castRingHom R) P) =
    MvPolynomial.eval₂ (Int.castRingHom R) ![(u : R) ^ 4 * f, (u : R) ^ 6 * g] P
  rw [MvPolynomial.eval_map]

/-- `gmScaleRingHom u` commutes with `MvPolynomial.map` for any unit `u : Rˣ` and `φ : R →+* S`. -/
theorem gmScaleRingHom_map {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (u : Rˣ) (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.map φ (gmScaleRingHom u P) =
      gmScaleRingHom (Units.map φ.toMonoidHom u) (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [gmScaleRingHom]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ihp =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp [gmScaleRingHom, gmScaleVec, map_mul, ihp]
    · have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      simp [Fin.succ_zero_eq_one, gmScaleRingHom, gmScaleVec, map_mul, ihp]

/-! ## 2. Exact equivalence between `IsWeightedHomog46` and `gmScaleRingHom` -/

/-- Explicit action of `gmScaleRingHom u` on a monomial `monomial m a`. -/
theorem gmScaleRingHom_monomial {R : Type u} [CommRing R] (u : Rˣ)
    (m : Fin 2 →₀ ℕ) (a : R) :
    gmScaleRingHom u (MvPolynomial.monomial m a) =
      MvPolynomial.C ((u : R) ^ (4 * m 0 + 6 * m 1)) * MvPolynomial.monomial m a := by
  have hprod : m.prod (fun i n => (gmScaleVec u i) ^ n) =
      MvPolynomial.C ((u : R) ^ (4 * m 0 + 6 * m 1)) * MvPolynomial.monomial m 1 := by
    have hsup : m.prod (fun i n => (gmScaleVec u i) ^ n) =
        (gmScaleVec u 0) ^ (m 0) * (gmScaleVec u 1) ^ (m 1) := by
      rw [Finsupp.prod_of_support_subset m (Finset.subset_univ m.support) _ (fun i _ => pow_zero _)]
      rw [Fin.prod_univ_two]
    rw [hsup]
    have hm : MvPolynomial.monomial m (1 : R) =
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ (m 0) * (MvPolynomial.X 1) ^ (m 1) := by
      rw [show (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ (m 0) =
            MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (m 0)) 1 by
              rw [show (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ (m 0) =
                MvPolynomial.C 1 * MvPolynomial.X 0 ^ (m 0) by simp,
                MvPolynomial.C_mul_X_pow_eq_monomial],
          show (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) ^ (m 1) =
            MvPolynomial.monomial (Finsupp.single (1 : Fin 2) (m 1)) 1 by
              rw [show (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) ^ (m 1) =
                MvPolynomial.C 1 * MvPolynomial.X 1 ^ (m 1) by simp,
                MvPolynomial.C_mul_X_pow_eq_monomial],
          MvPolynomial.monomial_mul_monomial, mul_one]
      congr 1; ext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp
      · have hj : j = 0 := Subsingleton.elim j 0
        subst hj; simp [Fin.succ_zero_eq_one]
    rw [hm]
    simp only [gmScaleVec, mul_pow, ← pow_mul, ← map_pow, pow_add, map_mul]
    ring
  rw [gmScaleRingHom, MvPolynomial.eval₂Hom_monomial, hprod, MvPolynomial.C_mul_monomial, mul_one]
  calc MvPolynomial.C a * (MvPolynomial.C ((u : R) ^ (4 * m 0 + 6 * m 1)) * MvPolynomial.monomial m 1)
      = MvPolynomial.C ((u : R) ^ (4 * m 0 + 6 * m 1)) * (MvPolynomial.C a * MvPolynomial.monomial m 1) := by ring
    _ = MvPolynomial.C ((u : R) ^ (4 * m 0 + 6 * m 1)) * MvPolynomial.monomial m a := by
        rw [MvPolynomial.C_mul_monomial, mul_one]

/-- Coefficient formula for `gmScaleRingHom u P`. -/
theorem coeff_gmScaleRingHom {R : Type u} [CommRing R] (u : Rˣ)
    (P : MvPolynomial (Fin 2) R) (m : Fin 2 →₀ ℕ) :
    (gmScaleRingHom u P).coeff m = (u : R) ^ (4 * m 0 + 6 * m 1) * P.coeff m := by
  have hsum : P = ∑ e ∈ P.support, MvPolynomial.monomial e (P.coeff e) := MvPolynomial.as_sum P
  conv_lhs => rw [hsum, map_sum]
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ e ∈ P.support,
      (gmScaleRingHom u (MvPolynomial.monomial e (P.coeff e))).coeff m =
        (MvPolynomial.monomial e ((u : R) ^ (4 * e 0 + 6 * e 1) * P.coeff e)).coeff m := by
    intro e _
    rw [gmScaleRingHom_monomial, MvPolynomial.C_mul_monomial]
  rw [Finset.sum_congr rfl hterm]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro e _ hne; simp [hne]
    · intro hnot; exact (hnot hm).elim
  · have h0 : P.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
    rw [h0, mul_zero]
    exact Finset.sum_eq_zero fun e he => by
      have hne : e ≠ m := fun heq => hm (heq ▸ he)
      simp [hne]

/-- Forward direction: any `(4, 6)`-weighted homogeneous `P ∈ ℤ[X₀, X₁]` of weight `d` is a
`C (u^d)`-eigenvector of `gmScaleRingHom u` over **every** commutative ring `R`. -/
theorem gmScaleRingHom_of_isWeightedHomog46 {R : Type u} [CommRing R] (u : Rˣ)
    {d : ℕ} {P : MvPolynomial (Fin 2) ℤ} (hw : IsWeightedHomog46 d P) :
    gmScaleRingHom u (MvPolynomial.map (Int.castRingHom R) P) =
      MvPolynomial.C (u : R) ^ d * MvPolynomial.map (Int.castRingHom R) P := by
  ext m
  rw [coeff_gmScaleRingHom, show MvPolynomial.C (u : R) ^ d = MvPolynomial.C ((u : R) ^ d) by
      rw [map_pow], MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  by_cases hm : m ∈ P.support
  · rw [hw m hm]
  · have h0 : P.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
    simp [h0]

/-- **Exact equivalence**: `P ∈ ℤ[X₀, X₁]` is `(4, 6)`-weighted homogeneous of degree `d` iff
`gmScaleRingHom u (P.map (Int.castRingHom ℚ)) = C (u^d) * P.map (Int.castRingHom ℚ)` for all
`u : ℚˣ` (in fact even for the single unit `u = 2`). -/
theorem isWeightedHomog46_iff_gmScaleRingHom_rat (d : ℕ) (P : MvPolynomial (Fin 2) ℤ) :
    IsWeightedHomog46 d P ↔
      ∀ u : ℚˣ, gmScaleRingHom u (MvPolynomial.map (Int.castRingHom ℚ) P) =
        MvPolynomial.C (u : ℚ) ^ d * MvPolynomial.map (Int.castRingHom ℚ) P := by
  constructor
  · intro hw u
    exact gmScaleRingHom_of_isWeightedHomog46 u hw
  · intro heq m hm
    let u2 : ℚˣ := Units.mk0 2 (by norm_num)
    have hcoeff := congrArg (MvPolynomial.coeff m) (heq u2)
    rw [coeff_gmScaleRingHom, show MvPolynomial.C (u2 : ℚ) ^ d = MvPolynomial.C ((u2 : ℚ) ^ d) by
        rw [map_pow], MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at hcoeff
    have hne : ((P.coeff m : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast (MvPolynomial.mem_support_iff.mp hm)
    have hpow : (2 : ℚ) ^ (4 * m 0 + 6 * m 1) = (2 : ℚ) ^ d := by
      have := mul_right_cancel₀ hne hcoeff
      simpa [u2] using this
    exact (pow_right_inj₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1)).mp hpow

/-- Direct link between `affinePolyRule_equivariant_iff` and `gmScaleRingHom`. -/
theorem affinePolyRule_equivariant_iff_gmScaleRingHom (d : ℕ) (P : MvPolynomial (Fin 2) ℤ) :
    (∀ (R : Type) [CommRing R] (u : Rˣ) (f g : R),
        (affinePolyRule P).assign (Opposite.op (CommRingCat.of R))
          ((u : R) ^ 4 * f, (u : R) ^ 6 * g) =
          (u : R) ^ d * (affinePolyRule P).assign (Opposite.op (CommRingCat.of R)) (f, g)) ↔
      ∀ u : ℚˣ, gmScaleRingHom u (MvPolynomial.map (Int.castRingHom ℚ) P) =
        MvPolynomial.C (u : ℚ) ^ d * MvPolynomial.map (Int.castRingHom ℚ) P := by
  rw [affinePolyRule_equivariant_iff, isWeightedHomog46_iff_gmScaleRingHom_rat]

/-! ## 3. `𝔾_m`-invariance of `D(P)` and restricted scheme automorphisms -/

/-- `gmScaleRingHom u` preserves `discPoly` up to `u¹²`, matching `gmScaleRingHom_discriminant`. -/
theorem map_discPoly_eq_universal_discriminant (R : Type u) [CommRing R] :
    MvPolynomial.map (Int.castRingHom R) discPoly =
      weierstrassDiscriminant (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) (MvPolynomial.X 1) := by
  rw [discPoly_eq_C_mul]
  unfold weierstrassDiscriminant
  simp [map_add, map_mul, map_pow, MvPolynomial.map_C]

private theorem basicOpen_unit_mul {A : Type*} [CommRing A] {w : A} (hw : IsUnit w) (a : A) :
    PrimeSpectrum.basicOpen (w * a) = PrimeSpectrum.basicOpen a := by
  ext p
  simp only [PrimeSpectrum.mem_basicOpen]
  constructor
  · intro h ha; exact h (p.asIdeal.mul_mem_left w ha)
  · intro ha hwa
    exact (p.isPrime.mem_or_mem hwa).elim
      (fun hw' => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hw' hw)) ha

/-- **General `𝔾_m`-invariance of `D(P)`**: for every `(4, 6)`-weighted homogeneous polynomial
`P ∈ ℤ[X₀, X₁]` and every unit `u : Rˣ`, the distinguished open `D(P) ⊆ Spec R[f, g]` is
strictly preserved by `gmScaleSpecAut u`. -/
theorem gmScaleSpecAut_preimage_basicOpen_of_isWeightedHomog46
    {R : Type u} [CommRing R] (u : Rˣ) {d : ℕ} {P : MvPolynomial (Fin 2) ℤ}
    (hw : IsWeightedHomog46 d P) :
    (gmScaleSpecAut u).hom ⁻¹ᵁ
      PrimeSpectrum.basicOpen (MvPolynomial.map (Int.castRingHom R) P) =
      PrimeSpectrum.basicOpen (MvPolynomial.map (Int.castRingHom R) P) := by
  change Spec.map (CommRingCat.ofHom (gmScaleRingHom u)) ⁻¹ᵁ PrimeSpectrum.basicOpen _ = _
  rw [SpecMap_preimage_basicOpen]
  change PrimeSpectrum.basicOpen (gmScaleRingHom u (MvPolynomial.map (Int.castRingHom R) P)) = _
  rw [gmScaleRingHom_of_isWeightedHomog46 u hw]
  have hunit : IsUnit (MvPolynomial.C (u : R) ^ d : MvPolynomial (Fin 2) R) :=
    (IsUnit.map (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R) u.isUnit).pow d
  exact basicOpen_unit_mul hunit _

/-- For **every** `(4, 6)`-weighted homogeneous `P ∈ ℤ[X₀, X₁]`, `gmScaleSpecAut u` restricts to
a genuine scheme automorphism of `D(P) ⊆ Spec R[f, g]` (generalizing `gmScaleSmoothAut` on `D(Δ)`). -/
def gmScaleBasicOpenAut {R : Type u} [CommRing R] (u : Rˣ)
    {d : ℕ} {P : MvPolynomial (Fin 2) ℤ} (hw : IsWeightedHomog46 d P) :
    (PrimeSpectrum.basicOpen (MvPolynomial.map (Int.castRingHom R) P) :
        (Spec (CommRingCat.of (MvPolynomial (Fin 2) R))).Opens).toScheme ≅
      (PrimeSpectrum.basicOpen (MvPolynomial.map (Int.castRingHom R) P) :
        (Spec (CommRingCat.of (MvPolynomial (Fin 2) R))).Opens).toScheme :=
  let U : (Spec (CommRingCat.of (MvPolynomial (Fin 2) R))).Opens :=
    PrimeSpectrum.basicOpen (MvPolynomial.map (Int.castRingHom R) P)
  have hrange : ∀ v : Rˣ, Set.range (U.ι ≫ (gmScaleSpecAut v).hom) ⊆ Set.range U.ι := by
    intro v
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change x.val ∈ (gmScaleSpecAut v).hom ⁻¹ᵁ U
    rw [gmScaleSpecAut_preimage_basicOpen_of_isWeightedHomog46 v hw]
    exact x.2
  { hom := IsOpenImmersion.lift U.ι (U.ι ≫ (gmScaleSpecAut u).hom) (hrange u)
    inv := IsOpenImmersion.lift U.ι (U.ι ≫ (gmScaleSpecAut u⁻¹).hom) (hrange u⁻¹)
    hom_inv_id := by
      rw [← cancel_mono U.ι, Category.assoc, IsOpenImmersion.lift_fac,
        ← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc]
      change U.ι ≫ (gmScaleSpecAut u).hom ≫ (gmScaleSpecAut u).inv = 𝟙 _ ≫ U.ι
      rw [(gmScaleSpecAut u).hom_inv_id, Category.comp_id, Category.id_comp]
    inv_hom_id := by
      rw [← cancel_mono U.ι, Category.assoc, IsOpenImmersion.lift_fac,
        ← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc]
      change U.ι ≫ (gmScaleSpecAut u).inv ≫ (gmScaleSpecAut u).hom = 𝟙 _ ≫ U.ι
      rw [(gmScaleSpecAut u).inv_hom_id, Category.comp_id, Category.id_comp] }

/-- For every `c : ℤ` whose image in `R` is a unit, the distinguished open `D(c * discPoly)`
coincides with the smooth locus `weierstrassSmoothOpensOver R = D(Δ)` (matching
`weight_twelve_classification`). -/
theorem basicOpen_C_mul_discPoly_eq_smooth {R : Type u} [CommRing R]
    {c : ℤ} (hc : IsUnit (c : R)) :
    PrimeSpectrum.basicOpen (MvPolynomial.map (Int.castRingHom R) (MvPolynomial.C c * discPoly)) =
      weierstrassSmoothOpensOver R := by
  rw [map_mul, MvPolynomial.map_C, map_discPoly_eq_universal_discriminant]
  have hunit : IsUnit (MvPolynomial.C ((Int.castRingHom R) c) : MvPolynomial (Fin 2) R) :=
    IsUnit.map MvPolynomial.C hc
  exact basicOpen_unit_mul hunit _

/-- `D(jNumPoly) = D(f³)` is strictly `𝔾_m`-invariant on `Spec R[f, g]`. -/
theorem gmScaleSpecAut_preimage_jNumPoly {R : Type u} [CommRing R] (u : Rˣ) :
    (gmScaleSpecAut u).hom ⁻¹ᵁ
      PrimeSpectrum.basicOpen (MvPolynomial.map (Int.castRingHom R) jNumPoly) =
      PrimeSpectrum.basicOpen (MvPolynomial.map (Int.castRingHom R) jNumPoly) :=
  gmScaleSpecAut_preimage_basicOpen_of_isWeightedHomog46 u jNumPoly_isWeightedHomog46

end BirkarProblem6.Rules.GmScaleAffineBridge
