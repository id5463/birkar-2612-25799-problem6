import BirkarProblem6.UsageB.BirkarProblem6Synthesis

/-!
# Usage B for the value of the cubic division polynomial at a rational flex

For `f g : k[X]`, let `W = WeierstrassCurve.mk 0 0 0 f g`.  Mathlib's cubic
division polynomial is used directly, rather than redefined here.  Its short
Weierstrass expansion is

`W.Ψ₃ = 3 T⁴ + 6 f T² + 12 g T - f²`.

For a fixed `a : k`, `flexValue f g a` is the polynomial in the base variable
`X` obtained by evaluating the flex variable `T` at `Polynomial.C a`.  If
`deg f ≤ 4 H` and `deg g ≤ 6 H`, then `deg (flexValue f g a) ≤ 8 H`.  The four
summands have degrees at most `0`, `4 H`, `6 H`, and `8 H`, respectively.

When this value is nonzero, `Rules.sum_irreducible_ord_deg_le` gives the exact
sum of multiplicities over any finite set of pairwise non-associated
irreducible closed points.  The rank-one `diagLoss` comparison and the
codimension-one strict-multiplicity threshold follow exactly as in the sharp
discriminant theorem.  The threshold is only the necessary-condition conclusion
of `birkar_klt_threshold_bound`; no full klt assertion is made.

The witness `H = 1`, `k = ℚ`, `f = X⁴`, `g = X⁶`, `a = 1` has value
`3 + 6 X⁴ + 12 X⁶ - X⁸` and degree `8 = 8 H`, so the bound is sharp.  In
general `8 H < 12 H` for `1 ≤ H`, strictly improving the discriminant height.
The separate example `f = 0`, `g = 1`, `a = 0` has zero flex value although the
short discriminant is `27`, showing why the nonvanishing hypothesis is needed.
-/

namespace BirkarProblem6.UsageB.WeierstrassFlexUsageB

open scoped Polynomial BigOperators
open BirkarProblem6.Rules BirkarProblem6.StringTheory
open BirkarProblem6.TensorGeometry BirkarProblem6.UsageB

/-- The cubic division polynomial of a short Weierstrass curve, using
Mathlib's `WeierstrassCurve.Ψ₃` directly. -/
theorem shortWeierstrass_Ψ₃ {R : Type*} [CommRing R] (f g : R) :
    (_root_.WeierstrassCurve.mk 0 0 0 f g).Ψ₃ =
      3 * Polynomial.X ^ 4 + Polynomial.C (6 * f) * Polynomial.X ^ 2 +
        Polynomial.C (12 * g) * Polynomial.X - Polynomial.C (f ^ 2) := by
  simp only [_root_.WeierstrassCurve.Ψ₃, _root_.WeierstrassCurve.b₂,
    _root_.WeierstrassCurve.b₄, _root_.WeierstrassCurve.b₆,
    _root_.WeierstrassCurve.b₈]
  simp only [map_ofNat, Polynomial.C_0, Polynomial.C_1, Polynomial.C_neg,
    Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow]
  ring

/-- The value of the short Weierstrass cubic division polynomial at the
`k`-rational flex coordinate `a`.  The result is a polynomial in the original
base variable `X`, not in the flex variable. -/
noncomputable def flexValue {k : Type*} [CommRing k] (f g : k[X]) (a : k) : k[X] :=
  (_root_.WeierstrassCurve.mk 0 0 0 f g).Ψ₃.eval (Polynomial.C a)

/-- Explicit evaluated formula for `flexValue`. -/
theorem flexValue_eq {k : Type*} [CommRing k] (f g : k[X]) (a : k) :
    flexValue f g a =
      3 * (Polynomial.C a) ^ 4 + 6 * f * (Polynomial.C a) ^ 2 +
        12 * g * Polynomial.C a - f ^ 2 := by
  unfold flexValue
  rw [shortWeierstrass_Ψ₃]
  simp

/-- Ring-map base change for `flexValue`. -/
theorem map_flexValue {k l : Type*} [CommRing k] [CommRing l]
    (φ : k →+* l) (f g : k[X]) (a : k) :
    (flexValue f g a).map φ = flexValue (f.map φ) (g.map φ) (φ a) := by
  simp [flexValue_eq]

/-- General sharp height bound: the four terms have degrees at most `0`, `4 H`,
`6 H`, and `8 H`, respectively. -/
theorem flexValue_natDegree_le {k : Type*} [CommRing k]
    (f g : k[X]) (a : k) (H : ℕ)
    (hf : f.natDegree ≤ 4 * H) (hg : g.natDegree ≤ 6 * H) :
    (flexValue f g a).natDegree ≤ 8 * H := by
  have hconst : (3 * (Polynomial.C a) ^ 4 : k[X]).natDegree ≤ 0 := by
    compute_degree!
  have hCa2 : ((Polynomial.C a) ^ 2 : k[X]).natDegree ≤ 0 := by
    compute_degree!
  have hCa : (Polynomial.C a : k[X]).natDegree ≤ 0 := by
    compute_degree!
  have h6 : (6 : k[X]).natDegree ≤ 0 := by
    compute_degree!
  have h12 : (12 : k[X]).natDegree ≤ 0 := by
    compute_degree!
  have h0 : (3 * (Polynomial.C a) ^ 4 : k[X]).natDegree ≤ 8 * H :=
    hconst.trans (Nat.zero_le _)
  have hF : (6 * f * (Polynomial.C a) ^ 2 : k[X]).natDegree ≤ 8 * H := by
    calc
      (6 * f * (Polynomial.C a) ^ 2 : k[X]).natDegree
          ≤ (6 * f).natDegree + ((Polynomial.C a) ^ 2).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ ((6 : k[X]).natDegree + f.natDegree) + 0 :=
        add_le_add Polynomial.natDegree_mul_le hCa2
      _ ≤ (0 + 4 * H) + 0 := by omega
      _ ≤ 8 * H := by omega
  have hG : (12 * g * Polynomial.C a : k[X]).natDegree ≤ 8 * H := by
    calc
      (12 * g * Polynomial.C a : k[X]).natDegree
          ≤ (12 * g).natDegree + (Polynomial.C a).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ ((12 : k[X]).natDegree + g.natDegree) + 0 :=
        add_le_add Polynomial.natDegree_mul_le hCa
      _ ≤ (0 + 6 * H) + 0 := by omega
      _ ≤ 8 * H := by omega
  have hF2 : (f ^ 2).natDegree ≤ 8 * H := by
    calc
      (f ^ 2).natDegree ≤ 2 * f.natDegree := Polynomial.natDegree_pow_le
      _ ≤ 8 * H := by omega
  rw [flexValue_eq, sub_eq_add_neg]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le h0 hF)
    · exact hG
  · simpa using hF2

/-- Exact closed-point Usage B consequences of the `8 H` flex-value height.
The final conclusion is precisely the codimension-one necessary-condition bound
from `birkar_klt_threshold_bound`, not a full klt statement. -/
theorem flexValue_sharp_closed_point_comparison {k : Type*} [Field k] [DecidableEq k[X]]
    (f g : k[X]) (a : k) (H : ℕ)
    (hf : f.natDegree ≤ 4 * H) (hg : g.natDegree ≤ 6 * H)
    (hF : flexValue f g a ≠ 0)
    (S : Finset k[X])
    (hirr : ∀ p ∈ S, Irreducible p)
    (hpair : Set.Pairwise (S : Set k[X]) fun p q => ¬ Associated p q) :
    let F := flexValue f g a
    (∑ p ∈ S, (emultiplicity p F).toNat * p.natDegree ≤ 8 * H) ∧
    (∀ lam : ℝ, 0 < lam →
      ∑ p ∈ S, diagLoss 1 (fun _ : Fin 1 => ((emultiplicity p F).toNat * p.natDegree : ℝ)) lam ≤
        lam * (8 * H : ℝ)) ∧
    (∀ (multB : k[X] → ℝ) (b β t : ℝ),
      0 ≤ b → 0 ≤ β → β < 1 →
      (∀ p ∈ S, multB p ≤ β) →
      0 < b * β + 8 * (H : ℝ) →
      0 ≤ t → t < (1 - β) / (b * β + 8 * (H : ℝ)) →
      ∀ p ∈ S, multB p + t * (((emultiplicity p F).toNat * p.natDegree : ℝ) + b * multB p) < 1) := by
  intro F
  have hdeg : F.natDegree ≤ 8 * H := flexValue_natDegree_le f g a H hf hg
  have hsum : ∑ p ∈ S, (emultiplicity p F).toNat * p.natDegree ≤ 8 * H :=
    (sum_irreducible_ord_deg_le F hF S hirr hpair).trans hdeg
  have hcmp : ∀ lam : ℝ, 0 < lam →
      ∑ p ∈ S, diagLoss 1 (fun _ : Fin 1 => ((emultiplicity p F).toNat * p.natDegree : ℝ)) lam ≤
        lam * (8 * H : ℝ) := by
    intro lam hlam
    have hsumR : ∑ p ∈ S, ∑ _j : Fin 1, ((emultiplicity p F).toNat * p.natDegree : ℝ) ≤
        ((1 : ℕ) : ℝ) * (8 * (H : ℝ)) := by
      simp only [Fin.sum_univ_one, Nat.cast_one, one_mul]
      exact_mod_cast hsum
    calc
      ∑ p ∈ S, diagLoss 1 (fun _ : Fin 1 => ((emultiplicity p F).toNat * p.natDegree : ℝ)) lam
          ≤ ∑ p ∈ S, lam * ((∑ _j : Fin 1, ((emultiplicity p F).toNat * p.natDegree : ℝ)) /
              ((1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun p _ => diagLoss_le_mean_mul_lam Nat.one_pos zero_lt_one _ lam
      _ = lam * ∑ p ∈ S, ((emultiplicity p F).toNat * p.natDegree : ℝ) := by
        simp only [Fin.sum_univ_one, Nat.cast_one, div_one, Finset.mul_sum]
      _ ≤ lam * (8 * (H : ℝ)) := by
        have hsumR' : ∑ p ∈ S, ((emultiplicity p F).toNat * p.natDegree : ℝ) ≤ 8 * (H : ℝ) := by
          simpa using hsumR
        exact mul_le_mul_of_nonneg_left hsumR' hlam.le
  refine ⟨hsum, hcmp, ?_⟩
  intro multB b β t hb hβ0 hβ1 hB_le hdenom ht0 ht_lt p hp
  have ha_nn : ∀ q ∈ S, ∀ _j : Fin 1, 0 ≤ ((emultiplicity q F).toNat * q.natDegree : ℝ) :=
    fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hklt := birkar_klt_threshold_bound Nat.one_pos S
    (fun q _ => ((emultiplicity q F).toNat * q.natDegree : ℝ)) multB
    ha_nn hcmp hb hβ0 hβ1 hB_le (by simpa using hdenom) ht0 (by simpa using ht_lt) p hp
  simpa using hklt

/-- Sharpness witness over `ℚ[X]`: `H = 1`, `f = X⁴`, `g = X⁶`, and `a = 1`. -/
theorem flexValue_sharp_example :
    flexValue (Polynomial.X ^ 4 : ℚ[X]) (Polynomial.X ^ 6) (1 : ℚ) =
      3 + 6 * Polynomial.X ^ 4 + 12 * Polynomial.X ^ 6 - Polynomial.X ^ 8 := by
  norm_num [flexValue_eq] <;> ring

/-- The sharpness witness has degree exactly `8 = 8 * 1`. -/
theorem flexValue_sharp_example_natDegree :
    (flexValue (Polynomial.X ^ 4 : ℚ[X]) (Polynomial.X ^ 6) (1 : ℚ)).natDegree = 8 * 1 := by
  rw [flexValue_sharp_example]
  compute_degree!

/-- For positive `H`, the flex-value height is strictly smaller than the sharp
`12 H` discriminant height proved in `BirkarProblem6Synthesis`. -/
theorem flex_height_lt_discriminant_height {H : ℕ} (hH : 1 ≤ H) :
    8 * H < 12 * H := by
  omega

/-- Nonvanishing of the discriminant alone cannot replace nonvanishing of the
flex value: this example has zero flex value and short discriminant `27`. -/
theorem flexValue_zero_discriminant_27_example :
    flexValue (0 : ℚ[X]) 1 0 = 0 ∧
      weierstrassDiscriminant (0 : ℚ[X]) 1 = 27 := by
  constructor
  · norm_num [flexValue_eq]
  · norm_num [weierstrassDiscriminant]

end BirkarProblem6.UsageB.WeierstrassFlexUsageB
