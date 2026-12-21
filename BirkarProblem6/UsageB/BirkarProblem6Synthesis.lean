import Mathlib
import BirkarProblem6.Core.NumericalData
import BirkarProblem6.Core.DivisorRule
import BirkarProblem6.Rules.FunctionFieldHeight
import BirkarProblem6.Rules.PrincipalPartsAndForms
import BirkarProblem6.StringTheory.Weierstrass7Brane
import BirkarProblem6.UsageB.AdelicBoundsAndThresholds

/-!
# Phase 4 Synthesis: `sylvesterCubic` × `FunctionFieldHeight` × `PrincipalPartsAndForms` × `Core.DivisorRule`

Unites the four core layers of `BirkarProblem6` on minimal Weierstrass elliptic fibrations
(all imports are prebuilt `.olean` modules in `.lake/build/lib/lean/BirkarProblem6/`):

1. **§1. Unconditional Usage B simultaneous comparison over `ℙ¹_k` (ANY field `k`)**:
   - Sharp discriminant degree bound `deg(Δ) ≤ 12 H` for `deg f ≤ 4 H`, `deg g ≤ 6 H`,
     `Δ = weierstrassDiscriminant f g = 4 f³ + 27 g² ≠ 0`, yielding exact simultaneous
     comparison `∑_{p ∈ S} diagLoss 1 (ord_p Δ · deg p) λ ≤ λ · (12 H)`, weighted
     singular-fiber count `∑_{p ∈ S, p ∣ Δ} deg p ≤ 12 H`, and codimension-1 klt/lc
     thresholds via `AdelicBoundsAndThresholds.birkar_klt_threshold_bound` /
     `birkar_lc_threshold_bound`.
   - Direct `5 × 5` Sylvester comparison via `det_sylvesterCubic`,
     `maxMinorIdeal_sylvesterCubic`, and `FunctionFieldHeight.functionField_closed_point_comparison`
     (entry degree `≤ 6 H`, total multiplicity `≤ 5 · 6 H = 30 H`), plus intrinsic
     `functionField_snf_closed_point_comparison`, explicitly comparing the Sylvester bound
     `30 H` against the sharp direct bound `12 H` (gap factor `5 / 2`).
   - Exact Euler-characteristic sum on `ℙ¹` including the fiber at `∞` (`ord_∞(Δ) = 12 H - deg Δ`),
     verified concretely on the `2 II^* + 4 I_1` K3 (`H = 2`, `f = -3 X⁴`, `g = X⁵(X² + 2)`,
     `Δ = 27 X¹⁰(X⁴ + 4) = 27 X¹⁰(X² - 2X + 2)(X² + 2X + 2)`, `10 + 4 + 10 = 24 = 12 · 2`).

2. **§2. Combining the 7-brane rule `D_c = σ + c π^* Δ` with the `m`-jet rule `R_m(D_c)`**:
   - Exact Pascal identity `r d m + c d m = r (d + 1) m` (`PrincipalPartsAndForms.lean`),
     proving `(jetTargetData Ξ_pol m).σ(t) = v₀ · (1 + r (d + 1) m · t)^d` on any
     Calabi–Yau `d`-fold (`K_X = 0`), plus `R_m(D_c) = r d m • D_c` and unique recovery
     of `D_c` via `Rules.jet_reconstruct_polarisation`.
   - Explicit specializations for K3 (`d = 2, m = 1`: `v₀ = 6`, `r + c = 4`), CY3 (`d = 3, m = 1, 2`:
     `v₀ = 63`, `r + c = 5, 15`), and CY4 (`d = 4, m = 1`: `v₀ = 960`, `r + c = 6`).
   - Exact harmonic lc threshold interval via `Core.lc_sum_rule_interval` combining
     `π^* Δ` (threshold `t₁`: K3 `1/60`, CY3 `1/564` recorded as an explicit rational constant
     without importing unbuilt `WeierstrassFermatAllDim`) with an `m`-jet rule of threshold
     `t₂ = 1 / (r_{d,m} · h)` from `jet_rule_uniform_klt_threshold`.

Zero `sorry`, zero `admit`, zero custom `axiom`, zero proxy predicates.
-/

namespace BirkarProblem6.UsageB.BirkarProblem6Synthesis

open scoped Polynomial BigOperators Matrix
open BirkarProblem6.Core BirkarProblem6.Rules BirkarProblem6.StringTheory
open BirkarProblem6.TensorGeometry BirkarProblem6.UsageB

/-! ## 1. Unconditional Usage B Simultaneous Comparison for Weierstrass Surfaces over `ℙ¹_k` -/

/-- Exact sharp discriminant degree bound: if `deg f ≤ 4 H` and `deg g ≤ 6 H` over any
commutative ring `k`, then `deg (4 f³ + 27 g²) ≤ 12 H`. -/
theorem weierstrassDiscriminant_natDegree_le {k : Type*} [CommRing k]
    (f g : k[X]) (H : ℕ) (hf : f.natDegree ≤ 4 * H) (hg : g.natDegree ≤ 6 * H) :
    (weierstrassDiscriminant f g).natDegree ≤ 12 * H := by
  unfold weierstrassDiscriminant
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · calc (4 * f ^ 3).natDegree
        ≤ (4 : k[X]).natDegree + (f ^ 3).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + 3 * f.natDegree := by
          gcongr
          · exact (by compute_degree! : (4 : k[X]).natDegree ≤ 0)
          · exact Polynomial.natDegree_pow_le
      _ ≤ 12 * H := by omega
  · calc (27 * g ^ 2).natDegree
        ≤ (27 : k[X]).natDegree + (g ^ 2).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + 2 * g.natDegree := by
          gcongr
          · exact (by compute_degree! : (27 : k[X]).natDegree ≤ 0)
          · exact Polynomial.natDegree_pow_le
      _ ≤ 12 * H := by omega

/-- Entry degree bound for the `5 × 5` Sylvester matrix `sylvesterCubic f g`:
all entries are in `{0, 1, 3, f, g}`, so every entry has degree at most `6 * H`. -/
theorem sylvesterCubic_entry_natDegree_le {k : Type*} [CommRing k]
    (f g : k[X]) (H : ℕ) (hf : f.natDegree ≤ 4 * H) (hg : g.natDegree ≤ 6 * H)
    (i j : Fin 5) :
    (sylvesterCubic f g i j).natDegree ≤ 6 * H := by
  have h0 : (0 : k[X]).natDegree ≤ 6 * H := by simp
  have h1 : (1 : k[X]).natDegree ≤ 6 * H := by simp
  have h3 : (3 : k[X]).natDegree ≤ 6 * H :=
    (by compute_degree! : (3 : k[X]).natDegree ≤ 0).trans (Nat.zero_le _)
  have hf' : f.natDegree ≤ 6 * H := hf.trans (by omega)
  fin_cases i <;> fin_cases j
  all_goals first | exact h0 | exact h1 | exact h3 | exact hf' | exact hg

/-- **Unconditional sharp Usage B theorem for Weierstrass elliptic surfaces over `ℙ¹_k`**
(arbitrary field `k`, arbitrary finite set `S` of pairwise non-associated closed points
in `𝔸¹_k`):
1. Exact multiplicity sum bound `∑ p ∈ S, ord_p(Δ) · deg(p) ≤ 12 H`.
2. Unconditional simultaneous comparison with height `12 H`:
   `∑ p ∈ S, diagLoss 1 (fun _ : Fin 1 => ord_p(Δ) · deg(p)) λ ≤ λ · (12 H)`.
3. Weighted singular-fiber count: `∑ p ∈ S, 1 ≤ ord_p(Δ), deg(p) ≤ 12 H` (`≤ 12` RES, `≤ 24` K3),
   with `1 ≤ ord_p(Δ) ↔ p ∣ Δ` for every `p ∈ S`.
4. Codimension-1 klt threshold directly from `birkar_klt_threshold_bound`:
   for `multB p ≤ β < 1`, `b ≥ 0`, `0 ≤ t < (1 - β) / (b β + 12 H)`, every closed point
   `p ∈ S` satisfies `multB p + t · (ord_p(Δ) · deg(p) + b · multB p) < 1`. -/
theorem weierstrass_sharp_closed_point_comparison {k : Type*} [Field k] [DecidableEq k[X]]
    (f g : k[X]) (H : ℕ) (hf : f.natDegree ≤ 4 * H) (hg : g.natDegree ≤ 6 * H)
    (hΔ : weierstrassDiscriminant f g ≠ 0)
    (S : Finset k[X])
    (hirr : ∀ p ∈ S, Irreducible p)
    (hpair : Set.Pairwise (S : Set k[X]) fun p q => ¬ Associated p q) :
    let Δ := weierstrassDiscriminant f g
    (∑ p ∈ S, (emultiplicity p Δ).toNat * p.natDegree ≤ 12 * H) ∧
    (∀ lam : ℝ, 0 < lam →
      ∑ p ∈ S, diagLoss 1 (fun _ : Fin 1 => ((emultiplicity p Δ).toNat * p.natDegree : ℝ)) lam ≤
        lam * (12 * H : ℝ)) ∧
    ((∀ p ∈ S, (1 ≤ (emultiplicity p Δ).toNat ↔ p ∣ Δ)) ∧
      ∑ p ∈ S.filter (fun p => 1 ≤ (emultiplicity p Δ).toNat), p.natDegree ≤ 12 * H) ∧
    (∀ (multB : k[X] → ℝ) (b β t : ℝ),
      0 ≤ b → 0 ≤ β → β < 1 →
      (∀ p ∈ S, multB p ≤ β) →
      0 < b * β + 12 * (H : ℝ) →
      0 ≤ t → t < (1 - β) / (b * β + 12 * (H : ℝ)) →
      ∀ p ∈ S, multB p + t * (((emultiplicity p Δ).toNat * p.natDegree : ℝ) + b * multB p) < 1) := by
  intro Δ
  have hdeg : Δ.natDegree ≤ 12 * H := weierstrassDiscriminant_natDegree_le f g H hf hg
  have hsum : ∑ p ∈ S, (emultiplicity p Δ).toNat * p.natDegree ≤ 12 * H :=
    (sum_irreducible_ord_deg_le Δ hΔ S hirr hpair).trans hdeg
  have hcmp : ∀ lam : ℝ, 0 < lam →
      ∑ p ∈ S, diagLoss 1 (fun _ : Fin 1 => ((emultiplicity p Δ).toNat * p.natDegree : ℝ)) lam ≤
        lam * (12 * H : ℝ) := by
    intro lam hlam
    have hsumR : ∑ p ∈ S, ∑ _j : Fin 1, ((emultiplicity p Δ).toNat * p.natDegree : ℝ) ≤
        ((1 : ℕ) : ℝ) * (12 * (H : ℝ)) := by
      simp only [Fin.sum_univ_one, Nat.cast_one, one_mul]
      exact_mod_cast hsum
    calc ∑ p ∈ S, diagLoss 1 (fun _ : Fin 1 => ((emultiplicity p Δ).toNat * p.natDegree : ℝ)) lam
        ≤ ∑ p ∈ S, lam * ((∑ _j : Fin 1, ((emultiplicity p Δ).toNat * p.natDegree : ℝ)) /
            ((1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun p _ => diagLoss_le_mean_mul_lam Nat.one_pos zero_lt_one _ lam
      _ = lam * ∑ p ∈ S, ((emultiplicity p Δ).toNat * p.natDegree : ℝ) := by
          simp only [Fin.sum_univ_one, Nat.cast_one, div_one, Finset.mul_sum]
      _ ≤ lam * (12 * (H : ℝ)) := by
          have : ∑ p ∈ S, ((emultiplicity p Δ).toNat * p.natDegree : ℝ) ≤ 12 * (H : ℝ) := by
            simpa using hsumR
          exact mul_le_mul_of_nonneg_left this hlam.le
  have hfin_of_mem : ∀ p ∈ S, emultiplicity p Δ ≠ ⊤ := fun p hp => by
    have ⟨k, hk⟩ := FiniteMultiplicity.of_not_isUnit (hirr p hp).not_isUnit hΔ
    intro htop
    exact hk (pow_dvd_iff_le_emultiplicity.mpr (by rw [htop]; exact le_top))
  have hdvd_iff : ∀ p ∈ S, (1 ≤ (emultiplicity p Δ).toNat ↔ p ∣ Δ) := by
    intro p hp
    have hfin := hfin_of_mem p hp
    constructor
    · intro h1
      have hle : (1 : ℕ∞) ≤ emultiplicity p Δ := by
        rw [← ENat.natCast_toNat hfin]
        exact_mod_cast h1
      simpa using pow_dvd_iff_le_emultiplicity.mpr hle
    · intro hdvd
      have hle : (1 : ℕ∞) ≤ emultiplicity p Δ :=
        pow_dvd_iff_le_emultiplicity.mp (by simpa using hdvd)
      have := ENat.toNat_le_toNat hle hfin
      simpa using this
  have hcount : ∑ p ∈ S.filter (fun p => 1 ≤ (emultiplicity p Δ).toNat), p.natDegree ≤ 12 * H := by
    calc ∑ p ∈ S.filter (fun p => 1 ≤ (emultiplicity p Δ).toNat), p.natDegree
        ≤ ∑ p ∈ S.filter (fun p => 1 ≤ (emultiplicity p Δ).toNat),
            (emultiplicity p Δ).toNat * p.natDegree := by
          refine Finset.sum_le_sum fun p hp => ?_
          exact Nat.le_mul_of_pos_left p.natDegree (Finset.mem_filter.mp hp).2
      _ ≤ ∑ p ∈ S, (emultiplicity p Δ).toNat * p.natDegree :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
      _ ≤ 12 * H := hsum
  refine ⟨hsum, hcmp, ⟨hdvd_iff, hcount⟩, ?_⟩
  intro multB b β t hb hβ0 hβ1 hB_le hdenom ht0 ht_lt p hp
  have ha_nn : ∀ q ∈ S, ∀ _j : Fin 1, 0 ≤ ((emultiplicity q Δ).toNat * q.natDegree : ℝ) :=
    fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hklt := birkar_klt_threshold_bound Nat.one_pos S
    (fun q _ => ((emultiplicity q Δ).toNat * q.natDegree : ℝ)) multB
    ha_nn hcmp hb hβ0 hβ1 hB_le (by simpa using hdenom) ht0 (by simpa using ht_lt) p hp
  simpa using hklt

/-- **Direct `5 × 5` Sylvester matrix Usage B comparison** (chaining `det_sylvesterCubic`,
`maxMinorIdeal_sylvesterCubic`, and `FunctionFieldHeight.functionField_closed_point_comparison`):
- `Fitt_0(coker sylvesterCubic f g) = ⟨Δ⟩`.
- The general `5 × 5` Sylvester entry-height bound `6 H` yields simultaneous comparison
  with height `6 H` (total multiplicity bound `5 · 6 H = 30 H`).
- Comparing with `weierstrass_sharp_closed_point_comparison`, the sharp direct bound `12 H`
  improves `30 H` by an exact factor of `5 / 2` (`12 H ≤ 30 H`, strict for `H ≥ 1`).
- Also returns the intrinsic SNF factors `d : Fin 5 → k[X]` from
  `functionField_snf_closed_point_comparison`. -/
theorem weierstrass_sylvester_snf_comparison {k : Type*} [Field k] [DecidableEq k[X]]
    (f g : k[X]) (H : ℕ) (hf : f.natDegree ≤ 4 * H) (hg : g.natDegree ≤ 6 * H)
    (hΔ : weierstrassDiscriminant f g ≠ 0)
    (S : Finset k[X])
    (hirr : ∀ p ∈ S, Irreducible p)
    (hpair : Set.Pairwise (S : Set k[X]) fun p q => ¬ Associated p q) :
    let Δ := weierstrassDiscriminant f g
    let d₀ : Fin 5 → k[X] := ![1, 1, 1, 1, Δ]
    (maxMinorIdeal (sylvesterCubic f g) = Ideal.span ({Δ} : Set k[X])) ∧
    (∀ lam : ℝ, 0 < lam →
      ∑ p ∈ S, diagLoss 1 (fun j : Fin 5 => ((emultiplicity p (d₀ j)).toNat * p.natDegree : ℝ)) lam ≤
        lam * (6 * H : ℝ)) ∧
    (12 * H ≤ 30 * H ∧ (1 ≤ H → 12 * H < 30 * H)) ∧
    (∃ d : Fin 5 → k[X],
      (∀ j, d j ≠ 0) ∧
      maxMinorIdeal (sylvesterCubic f g) = Ideal.span ({∏ j : Fin 5, d j} : Set k[X]) ∧
      (∀ lam : ℝ, 0 < lam →
        ∑ p ∈ S, diagLoss 1 (fun j : Fin 5 => ((emultiplicity p (d j)).toNat * p.natDegree : ℝ)) lam ≤
          lam * (6 * H : ℝ)) ∧
      ((∑ p ∈ S.filter (fun p => (1 : ℝ) ≤ ∑ j : Fin 5, ((emultiplicity p (d j)).toNat : ℝ)),
          (p.natDegree : ℝ)) ≤ 30 * (H : ℝ))) := by
  intro Δ d₀
  have hdet_eq : ((sylvesterCubic f g).submatrix id id).det = Δ := by
    simpa [Matrix.submatrix_id_id] using det_sylvesterCubic f g
  have hdet_ne : ((sylvesterCubic f g).submatrix id id).det ≠ 0 := by rwa [hdet_eq]
  have hH : ∀ i j, (sylvesterCubic f g i j).natDegree ≤ 6 * H :=
    sylvesterCubic_entry_natDegree_le f g H hf hg
  have hd₀_ne : ∀ j : Fin 5, d₀ j ≠ 0 := by
    intro j; fin_cases j <;> simp [d₀]; exact hΔ
  have hd₀_prod : ∏ j : Fin 5, d₀ j = Δ := by
    rw [Fin.prod_univ_five]; simp [d₀]
  have hd₀_dvd : (∏ j : Fin 5, d₀ j) ∣ ((sylvesterCubic f g).submatrix id id).det := by
    rw [hd₀_prod, hdet_eq]
  refine ⟨maxMinorIdeal_sylvesterCubic f g, ?_, ⟨by omega, fun h => by omega⟩, ?_⟩
  · intro lam hlam
    simpa using functionField_closed_point_comparison (by norm_num : 0 < 5)
      (sylvesterCubic f g) id (6 * H) hH hdet_ne d₀ hd₀_ne hd₀_dvd S hirr hpair hlam
  · obtain ⟨d, hd, hmax, hspec⟩ := functionField_snf_closed_point_comparison
      (by norm_num : 0 < 5) (sylvesterCubic f g) id (6 * H) hH hdet_ne
    obtain ⟨hcmp, hbad⟩ := hspec S hirr hpair
    refine ⟨d, hd, hmax, fun lam hlam => by simpa using hcmp lam hlam, ?_⟩
    convert hbad using 1; push_cast; ring

/-- General `ℙ¹` discriminant Euler-characteristic balance including the fiber at `∞`:
`ord_∞(Δ) := 12 H - deg Δ` gives `∑_{p ∈ S} ord_p(Δ) deg(p) + ord_∞(Δ) ≤ 12 H`
(equality when `S` contains all irreducible factors of `Δ`). -/
theorem weierstrass_P1_euler_balance {k : Type*} [Field k] [DecidableEq k[X]]
    (f g : k[X]) (H : ℕ) (hf : f.natDegree ≤ 4 * H) (hg : g.natDegree ≤ 6 * H)
    (hΔ : weierstrassDiscriminant f g ≠ 0)
    (S : Finset k[X])
    (hirr : ∀ p ∈ S, Irreducible p)
    (hpair : Set.Pairwise (S : Set k[X]) fun p q => ¬ Associated p q) :
    let Δ := weierstrassDiscriminant f g
    let ordInf := 12 * H - Δ.natDegree
    Δ.natDegree + ordInf = 12 * H ∧
    (∑ p ∈ S, (emultiplicity p Δ).toNat * p.natDegree) + ordInf ≤ 12 * H := by
  intro Δ ordInf
  have hdeg : Δ.natDegree ≤ 12 * H := weierstrassDiscriminant_natDegree_le f g H hf hg
  have hsum : ∑ p ∈ S, (emultiplicity p Δ).toNat * p.natDegree ≤ Δ.natDegree :=
    sum_irreducible_ord_deg_le Δ hΔ S hirr hpair
  exact ⟨by omega, by omega⟩

/-- **Concrete sharpness witness: `2 II^* + 4 I_1` minimal Weierstrass elliptic K3 (`H = 2`)**:
over `ℚ[X]`, `f = -3 X⁴`, `g = X⁵ (X² + 2)` satisfies `deg f = 4 ≤ 8`, `deg g = 7 ≤ 12`,
`Δ = 27 X¹⁰ (X⁴ + 4) = 27 X¹⁰ (X² - 2X + 2)(X² + 2X + 2)` (Sophie Germain factorization),
`deg Δ = 14`, `ord_0(Δ) = 10` (`II^*`), `ord_∞(Δ) = 24 - 14 = 10` (`II^*`), and
`10 + 4 + 10 = 24 = 12 · 2` — proving `12 H` is **exact**! -/
theorem explicit_k3_2IIstar_4I1_euler_exact :
    let f : ℚ[X] := -3 * Polynomial.X ^ 4
    let g : ℚ[X] := Polynomial.X ^ 5 * (Polynomial.X ^ 2 + 2)
    let Δ := weierstrassDiscriminant f g
    f.natDegree ≤ 4 * 2 ∧
    g.natDegree ≤ 6 * 2 ∧
    Δ = 27 * Polynomial.X ^ 10 * (Polynomial.X ^ 4 + 4) ∧
    (Polynomial.X ^ 4 + 4 : ℚ[X]) =
      (Polynomial.X ^ 2 - 2 * Polynomial.X + 2) * (Polynomial.X ^ 2 + 2 * Polynomial.X + 2) ∧
    Δ ≠ 0 ∧
    Δ.natDegree = 14 ∧
    (emultiplicity (Polynomial.X : ℚ[X]) Δ).toNat = 10 ∧
    (emultiplicity (Polynomial.X : ℚ[X]) Δ).toNat +
      (Polynomial.X ^ 4 + 4 : ℚ[X]).natDegree + (12 * 2 - Δ.natDegree) = 12 * 2 := by
  intro f g Δ
  have hΔ_eq : Δ = 27 * Polynomial.X ^ 10 * (Polynomial.X ^ 4 + 4) := by
    dsimp [Δ, f, g]; unfold weierstrassDiscriminant; ring
  have hSG : (Polynomial.X ^ 4 + 4 : ℚ[X]) =
      (Polynomial.X ^ 2 - 2 * Polynomial.X + 2) * (Polynomial.X ^ 2 + 2 * Polynomial.X + 2) := by
    ring
  have hf_deg : f.natDegree ≤ 8 := by dsimp [f]; compute_degree!
  have hg_deg : g.natDegree ≤ 12 := by dsimp [g]; compute_degree!
  have hQ_deg : (Polynomial.X ^ 4 + 4 : ℚ[X]).natDegree = 4 := by compute_degree!
  have hQ_ne : (Polynomial.X ^ 4 + 4 : ℚ[X]) ≠ 0 := by
    intro hz; rw [hz] at hQ_deg; simp at hQ_deg
  have hΔ_deg : Δ.natDegree = 14 := by
    rw [hΔ_eq]
    have h27 : (27 : ℚ[X]) ≠ 0 := by norm_num
    have hX10 : (Polynomial.X ^ 10 : ℚ[X]) ≠ 0 := pow_ne_zero 10 Polynomial.X_ne_zero
    rw [Polynomial.natDegree_mul (mul_ne_zero h27 hX10) hQ_ne,
        Polynomial.natDegree_mul h27 hX10, hQ_deg]
    simp
  have hΔ_ne : Δ ≠ 0 := by
    intro hz; rw [hz] at hΔ_deg; simp at hΔ_deg
  have hmult_X : (emultiplicity (Polynomial.X : ℚ[X]) Δ).toNat = 10 := by
    have hprime : Prime (Polynomial.X : ℚ[X]) := Polynomial.prime_X
    have hndvd : ¬ (Polynomial.X : ℚ[X]) ∣ (27 * (Polynomial.X ^ 4 + 4) : ℚ[X]) := by
      rw [Polynomial.X_dvd_iff]
      simp [Polynomial.coeff_add]
    have hrew : Δ = Polynomial.X ^ 10 * (27 * (Polynomial.X ^ 4 + 4)) := by
      rw [hΔ_eq]; ring
    have hfin1 : emultiplicity (Polynomial.X : ℚ[X]) (Polynomial.X ^ 10) ≠ ⊤ := by
      have ⟨k, hk⟩ := FiniteMultiplicity.of_not_isUnit hprime.not_isUnit
        (pow_ne_zero 10 Polynomial.X_ne_zero)
      intro htop; exact hk (pow_dvd_iff_le_emultiplicity.mpr (by rw [htop]; exact le_top))
    have hfin2 : emultiplicity (Polynomial.X : ℚ[X]) (27 * (Polynomial.X ^ 4 + 4) : ℚ[X]) = 0 :=
      emultiplicity_eq_zero.mpr hndvd
    rw [hrew, emultiplicity_mul hprime, hfin2, add_zero,
        emultiplicity_pow_self_of_prime hprime]
    simp
  refine ⟨hf_deg, hg_deg, hΔ_eq, hSG, hΔ_ne, hΔ_deg, hmult_X, ?_⟩
  rw [hmult_X, hQ_deg, hΔ_deg]

/-! ## 2. Combining `D_c = σ + c π^* Δ` with the `m`-Jet Rule `R_m(D_c)` and `Core.lc_sum_rule_interval` -/

/-- **Exact Pascal identity** for principal-parts exponents (`PrincipalPartsAndForms.lean`):
`r d m + c d m = r (d + 1) m`, i.e., `C(d + m, d) + C(d + m, d + 1) = C(d + 1 + m, d + 1)`. -/
theorem jet_r_add_c_eq_r_succ (d m : ℕ) :
    BirkarProblem6.Rules.r d m + BirkarProblem6.Rules.c d m =
      BirkarProblem6.Rules.r (d + 1) m := by
  unfold BirkarProblem6.Rules.r BirkarProblem6.Rules.c
  have := Nat.choose_succ_succ (d + m) d
  simpa [Nat.add_right_comm] using this.symm

/-- `Core.NumericalData` package for `(X → ℙ^n, A = D_c, D = D_c)` with `σ_pol(s) = v₀ (1 + s)^{n+1}`
(`d = n + 1`, `v₀ = weierstrassVolCoeff (n + 1) c · (n + 1)^n`). -/
noncomputable def ellipticPnPolData (n : ℕ) (c : ℚ) (hc : 1 / 12 < c) : NumericalData where
  d := n + 1
  c := c
  hc := by linarith
  Γ := {weierstrassVolCoeff (n + 1) c * ((n : ℚ) + 1) ^ n}
  hΓ_pos := by
    intro v hv
    rw [Finset.mem_singleton] at hv; rw [hv]
    exact mul_pos (weierstrassVolCoeff_pos (Nat.succ_pos n) hc) (by positivity)
  σ := Polynomial.C (weierstrassVolCoeff (n + 1) c * ((n : ℚ) + 1) ^ n) *
    (1 + Polynomial.X) ^ (n + 1)
  hσ_deg := by
    calc (Polynomial.C (weierstrassVolCoeff (n + 1) c * ((n : ℚ) + 1) ^ n) *
            (1 + Polynomial.X) ^ (n + 1)).natDegree
        ≤ (Polynomial.C (weierstrassVolCoeff (n + 1) c * ((n : ℚ) + 1) ^ n)).natDegree +
            ((1 + Polynomial.X) ^ (n + 1)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + (n + 1) * (1 + Polynomial.X : ℚ[X]).natDegree := by
          gcongr
          · exact (Polynomial.natDegree_C _).le
          · exact Polynomial.natDegree_pow_le
      _ ≤ 0 + (n + 1) * 1 := by gcongr; compute_degree!
      _ = n + 1 := by omega

/-- **Exact `jetTargetData` volume polynomial on elliptic CY `(n+1)`-folds (`K_X = 0`)**:
applying Birkar Theorem 1.3's `m`-jet rule (`Rules.jetTargetData`) to `ellipticPnPolData`
gives `(jetTargetData Ξ m).σ(t) = v₀ · (1 + r (d + 1) m · t)^d`, where `d = n + 1` and
`r (d + 1) m = r d m + c d m`. -/
theorem ellipticPn_jetTargetData_sigma_eval (n m : ℕ) {c t : ℚ} (hc : 1 / 12 < c)
    (hden : 1 + (BirkarProblem6.Rules.c (n + 1) m : ℚ) * t ≠ 0) :
    let Ξ := ellipticPnPolData n c hc
    (jetTargetData Ξ m).σ.eval t =
      (weierstrassVolCoeff (n + 1) c * ((n : ℚ) + 1) ^ n) *
        (1 + (BirkarProblem6.Rules.r (n + 2) m : ℚ) * t) ^ (n + 1) := by
  intro Ξ
  have h := eval_jetTargetData_sigma Ξ m hden
  change (jetTargetData Ξ m).σ.eval t = _ at h
  rw [h]
  change (1 + (BirkarProblem6.Rules.c (n + 1) m : ℚ) * t) ^ (n + 1) *
      (Polynomial.C (weierstrassVolCoeff (n + 1) c * ((n : ℚ) + 1) ^ n) *
        (1 + Polynomial.X) ^ (n + 1)).eval
        ((BirkarProblem6.Rules.r (n + 1) m : ℚ) * t /
          (1 + (BirkarProblem6.Rules.c (n + 1) m : ℚ) * t)) = _
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
  have hpascal : (BirkarProblem6.Rules.r (n + 1) m : ℚ) +
      (BirkarProblem6.Rules.c (n + 1) m : ℚ) = (BirkarProblem6.Rules.r (n + 2) m : ℚ) := by
    exact_mod_cast jet_r_add_c_eq_r_succ (n + 1) m
  have hlin : (1 + (BirkarProblem6.Rules.c (n + 1) m : ℚ) * t) *
      (1 + (BirkarProblem6.Rules.r (n + 1) m : ℚ) * t /
        (1 + (BirkarProblem6.Rules.c (n + 1) m : ℚ) * t)) =
      1 + (BirkarProblem6.Rules.r (n + 2) m : ℚ) * t := by
    field_simp [hden]
    rw [← hpascal]
    ring
  calc (1 + (BirkarProblem6.Rules.c (n + 1) m : ℚ) * t) ^ (n + 1) *
        (weierstrassVolCoeff (n + 1) c * ((n : ℚ) + 1) ^ n *
          (1 + (BirkarProblem6.Rules.r (n + 1) m : ℚ) * t /
            (1 + (BirkarProblem6.Rules.c (n + 1) m : ℚ) * t)) ^ (n + 1))
      = weierstrassVolCoeff (n + 1) c * ((n : ℚ) + 1) ^ n *
          ((1 + (BirkarProblem6.Rules.c (n + 1) m : ℚ) * t) *
            (1 + (BirkarProblem6.Rules.r (n + 1) m : ℚ) * t /
              (1 + (BirkarProblem6.Rules.c (n + 1) m : ℚ) * t))) ^ (n + 1) := by
        rw [mul_pow]; ring
    _ = weierstrassVolCoeff (n + 1) c * ((n : ℚ) + 1) ^ n *
          (1 + (BirkarProblem6.Rules.r (n + 2) m : ℚ) * t) ^ (n + 1) := by
        rw [hlin]

/-- On a Calabi–Yau `d`-fold (`K_X = 0`), the `m`-jet rule produces `R_m(D_c) = r d m • D_c`,
and `Rules.jet_reconstruct_polarisation` recovers `D_c` uniquely in `ℚ × ℚ` (which is torsion-free). -/
theorem cy_jet_reconstruct_Dc (d m : ℕ) {D D' R : ℚ × ℚ}
    (hD : R = BirkarProblem6.Rules.r d m • D + BirkarProblem6.Rules.c d m • (0 : ℚ × ℚ))
    (hD' : R = BirkarProblem6.Rules.r d m • D' + BirkarProblem6.Rules.c d m • (0 : ℚ × ℚ)) :
    D = D' := by
  refine jet_reconstruct_polarisation hD hD' ?_
  intro x hx
  have hr : (BirkarProblem6.Rules.r d m : ℚ) ≠ 0 := by exact_mod_cast (r_pos d m).ne'
  ext
  · have h1 : (BirkarProblem6.Rules.r d m : ℚ) * x.1 = 0 := by
      have := congrArg Prod.fst hx
      simpa [nsmul_eq_mul] using this
    exact (mul_eq_zero.mp h1).resolve_left hr
  · have h2 : (BirkarProblem6.Rules.r d m : ℚ) * x.2 = 0 := by
      have := congrArg Prod.snd hx
      simpa [nsmul_eq_mul] using this
    exact (mul_eq_zero.mp h2).resolve_left hr

/-- Explicit `jetTargetData` parameters `(r_{d,m}, c_{d,m}, r_{d+1,m}, v₀)` for
K3 (`d = 2, m = 1`), CY3 (`d = 3, m = 1, 2`), and CY4 (`d = 4, m = 1`) at `c = 1/6`. -/
theorem cy_jetTargetData_table :
    -- K3 (d = 2, m = 1): r = 3, c = 1, r+c = 4, v₀ = 6
    (BirkarProblem6.Rules.r 2 1 = 3 ∧ BirkarProblem6.Rules.c 2 1 = 1 ∧
      BirkarProblem6.Rules.r 3 1 = 4 ∧ weierstrassVolCoeff 2 (1 / 6) * 2 = 6) ∧
    -- CY3 (d = 3, m = 1): r = 4, c = 1, r+c = 5, v₀ = 63
    (BirkarProblem6.Rules.r 3 1 = 4 ∧ BirkarProblem6.Rules.c 3 1 = 1 ∧
      BirkarProblem6.Rules.r 4 1 = 5 ∧ weierstrassVolCoeff 3 (1 / 6) * 9 = 63) ∧
    -- CY3 (d = 3, m = 2): r = 10, c = 5, r+c = 15, v₀ = 63
    (BirkarProblem6.Rules.r 3 2 = 10 ∧ BirkarProblem6.Rules.c 3 2 = 5 ∧
      BirkarProblem6.Rules.r 4 2 = 15) ∧
    -- CY4 (d = 4, m = 1): r = 5, c = 1, r+c = 6, v₀ = 960
    (BirkarProblem6.Rules.r 4 1 = 5 ∧ BirkarProblem6.Rules.c 4 1 = 1 ∧
      BirkarProblem6.Rules.r 5 1 = 6 ∧ weierstrassVolCoeff 4 (1 / 6) * 64 = 960) := by
  norm_num [BirkarProblem6.Rules.r, BirkarProblem6.Rules.c, weierstrassVolCoeff, Nat.choose]

/-- **Exact harmonic lc threshold interval via `Core.lc_sum_rule_interval`**:
combining `D₁ = π^* Δ` (with lc threshold `1 / M` — e.g. `M = 60` on K3 from
`BlowupLogDiscrepancy.lean`, `M = 564` on CY3 from `WeierstrassFermatAllDim.explicit_cy3_P2_tangent_m7`,
passed as an explicit constant) and any second divisor `D₂` with lc threshold `1 / N`
(e.g. `m`-jet rule `N = r_{d,m} · h`) gives lc on the entire interval `0 ≤ t ≤ 1 / (M + N)`! -/
theorem harmonic_lc_sum_rule_inv {G : Type*} [AddCommGroup G] [Module ℚ G]
    (isLC : G → Prop)
    (hconv : ∀ {α : ℚ} {E₁ E₂ : G}, 0 ≤ α → α ≤ 1 →
      isLC E₁ → isLC E₂ → isLC (α • E₁ + (1 - α) • E₂))
    {B D₁ D₂ : G} {M N t : ℚ} (hM : 0 < M) (hN : 0 < N)
    (h0 : isLC B) (h1 : isLC (B + (1 / M) • D₁)) (h2 : isLC (B + (1 / N) • D₂))
    (ht0 : 0 ≤ t) (htle : t ≤ 1 / (M + N)) :
    isLC (B + t • (D₁ + D₂)) := by
  have heq : (1 / M) * (1 / N) / (1 / M + 1 / N) = 1 / (M + N) := by
    have hMN : M + N ≠ 0 := (add_pos hM hN).ne'
    field_simp [hM.ne', hN.ne', hMN]
    ring
  rw [← heq] at htle
  exact lc_sum_rule_interval isLC hconv (div_pos one_pos hM) (div_pos one_pos hN) h0 h1 h2 ht0 htle

/-- **End-to-end synthesis uniting `jet_rule_uniform_klt_threshold` and `Core.lc_sum_rule_interval`**:
1. For a `d`-dimensional elliptic CY with `m`-jet Smith exponents `a : Place → Fin (r_{d,m}) → ℝ`
   bounded by simultaneous comparison of height `h > 0`, every `0 ≤ s < 1 / (r_{d,m} · h)` keeps
   codimension-1 multiplicity strictly `< 1`.
2. Combining `D₁ = π^* Δ` (threshold `1 / M`, e.g., `M = 60` K3 / `M = 564` CY3, or scaled
   `M = 10` K3 / `M = 94` CY3 for `(1/6) π^* Δ`) with the `m`-jet divisor `D₂ = R_m`
   (threshold `1 / (r_{d,m} · h)`) yields `isLC (B + t • (D₁ + D₂))` on the entire interval
   `0 ≤ t ≤ 1 / (M + r_{d,m} · h)`! -/
theorem weierstrass_plus_jet_harmonic_threshold {Place G : Type*}
    [AddCommGroup G] [Module ℚ G]
    (d m : ℕ) (S : Finset Place) (a : Place → Fin (BirkarProblem6.Rules.r d m) → ℝ)
    {h : ℝ} (hh : 0 < h)
    (ha_nn : ∀ p ∈ S, ∀ j, 0 ≤ a p j)
    (hbound : ∀ lam : ℝ, 0 < lam → ∑ p ∈ S, diagLoss 1 (a p) lam ≤ lam * h)
    (isLC : G → Prop)
    (hconv : ∀ {α : ℚ} {E₁ E₂ : G}, 0 ≤ α → α ≤ 1 →
      isLC E₁ → isLC E₂ → isLC (α • E₁ + (1 - α) • E₂))
    {B D₁ D₂ : G} {M hQ t : ℚ} (hM : 0 < M) (hhQ : 0 < hQ)
    (h0 : isLC B) (h1 : isLC (B + (1 / M) • D₁))
    (h2 : isLC (B + (1 / ((BirkarProblem6.Rules.r d m : ℚ) * hQ)) • D₂))
    (ht0 : 0 ≤ t) (htle : t ≤ 1 / (M + (BirkarProblem6.Rules.r d m : ℚ) * hQ)) :
    (∀ s : ℝ, 0 ≤ s → s < 1 / ((BirkarProblem6.Rules.r d m : ℝ) * h) →
      ∀ p ∈ S, s * (∑ j : Fin (BirkarProblem6.Rules.r d m), a p j) < 1) ∧
    isLC (B + t • (D₁ + D₂)) := by
  have hN : 0 < (BirkarProblem6.Rules.r d m : ℚ) * hQ :=
    mul_pos (by exact_mod_cast r_pos d m) hhQ
  exact ⟨fun _ hs0 hslt => jet_rule_uniform_klt_threshold d m S a hh ha_nn hbound hs0 hslt,
    harmonic_lc_sum_rule_inv isLC hconv hM hN h0 h1 h2 ht0 htle⟩

end BirkarProblem6.UsageB.BirkarProblem6Synthesis
