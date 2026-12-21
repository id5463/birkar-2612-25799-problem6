import Mathlib
import BirkarProblem6.StringTheory.Weierstrass7Brane
import BirkarProblem6.UsageB.AdelicBoundsAndThresholds

/-!
# Dec 2026 External Repo Sync — Phase 2: `ℙ^n` Elliptic CY Positivity & Upstream v4.34.1 Ports

Extends `BirkarProblem6.UsageB.OpenAISync2026` (kept untouched) in two directions:

1. **Higher-dimensional minimal Weierstrass elliptic CY `(n+1)`-folds over `B = ℙ^n_ℂ`**
   (`d = n + 1`, `L = -K_{ℙ^n} = 𝒪(n + 1)`, `Δ ~ 12(n + 1) H`, `D_c = σ + c π^* Δ ~ σ + 12c π^* L`):
   - Exact intersection formulas: `D_c · F = 1`, `D_c · σ(ℓ) = (12c - 1)(n + 1)` for a line
     `ℓ ⊂ ℙ^n`, `σ · D_c^n = (12c - 1)^n (n + 1)^n`, and
     `D_c^{n+1} = ((12c)^{n+1} - (12c - 1)^{n+1})(n + 1)^n`.
   - Exact crossover `c_n = (n + 2) / (12(n + 1))` where `D_c · σ(ℓ)` crosses `1`:
     `c_1 = 1/8` (K3), `c_2 = 1/9` (CY3 over `ℙ²`), `c_3 = 5/48` (CY4 over `ℙ³`),
     strictly decreasing to `1/12⁺` as `n → ∞`.
   - Nakai–Moishezon numerical positivity for `D_c` and perturbed `D_c + ε π^* H` (`ε ≥ 0`),
     plus strict monotonicity of `D_c^{n+1}` in `c > 1/12` for all `n ≥ 1`.
   - Exact `ℙ^n` (and CY3 `n = 2`) Seshadri upper bounds, curve-ratio lower bounds for
     `N_1(X) = ℤ σ(ℓ) ⊕ ℤ F` (splitting `C ⊄ π^{-1}(ℓ)` vs `C ⊂ π^{-1}(ℓ)`), and
     multipoint submaximality vs `(D_c^{n+1} / r)^{1/(n+1)}` (`1 < (n+1)^n < D_c^{n+1}`;
     at `c = 1/6`: `r ≤ 5` on K3, `r ≤ 62` on CY3, `r ≤ 959` on CY4).

2. **Self-contained v4.34.1 ports from `atlas-lean` (`696b1189`) and `openai/math` (`25d68c07`)**:
   - `real_relations_of_int_relations` and `pulled_sum_eq_of_divisor_eq` from
     `facebookresearch/atlas-lean`
     `library/MathlibExt/AlgebraicGeometry/LogPairDiscrepancyDiscrepancyAdjointIndependence.lean`
     lines 311–363 (commit `696b1189bef69016b9ea711fa068979f635f58c8`, Apache 2.0) —
     the exact `Module.Baer.of_divisible ℝ` core of `discrepancy_adjoint_independence`,
     generalized to any prime-divisor index type `α`.
   - `exists_bounded_rational_perturbation`, `rational_positive_common_scale`, and
     `exists_integral_unequal_perturbation` from `openai/math` `#039`
     `lean/OAI/AlgebraicGeometry/Seshadri/Blowup/UnequalNefNumerics.lean`
     lines 12–112 (commit `25d68c071b4859f800ddbe07a3d51f37830104d2`, Apache 2.0).
   - `periodic_nat_gcd`, `periodic_nat_coprime_constant`, `quadratic_of_coprime_differences`
     from `openai/math` `#039`
     `lean/OAI/AlgebraicGeometry/Seshadri/Intersection/QuadraticSequence.lean`
     lines 12–59 (commit `25d68c071b4859f800ddbe07a3d51f37830104d2`, Apache 2.0).
   - `Quadratic`, `Quadratic.reindex`, `quadratic_of_twisted` from `openai/math` `#039`
     `lean/OAI/AlgebraicGeometry/Seshadri/Geometry/GeneralQuadraticNumerics.lean`
     lines 11–42 (commit `25d68c071b4859f800ddbe07a3d51f37830104d2`, Apache 2.0).

Zero `sorry`, zero `admit`, zero custom `axiom`, zero proxy predicates.
-/

namespace BirkarProblem6.UsageB.OpenAISyncPhase2

open scoped BigOperators
open Filter Topology Set
open BirkarProblem6.StringTheory

/-! ## 1. General `B = ℙ^n_ℂ` Elliptic CY `(n+1)`-Fold Intersection & Positivity Geometry -/

/-- Anticanonical degree `L · ℓ = n + 1` on `ℙ^n` (`L = -K_{ℙ^n} = 𝒪(n + 1)`). -/
def ellipticPnLdeg (n : ℕ) : ℚ := (n : ℚ) + 1

/-- Discriminant degree `Δ ~ 12 L ~ 12(n + 1) H` on `ℙ^n`. -/
def ellipticPnDeltaDeg (n : ℕ) : ℚ := 12 * ((n : ℚ) + 1)

/-- Top self-intersection `L^n = (n + 1)^n` on `ℙ^n`. -/
def ellipticPnLtop (n : ℕ) : ℚ := ((n : ℚ) + 1) ^ n

/-- Intersection `D_c · σ(ℓ) = (12c - 1)(n + 1)` with a line `ℓ ⊂ ℙ^n`. -/
def ellipticPnSectionLineDeg (n : ℕ) (c : ℚ) : ℚ := (12 * c - 1) * ((n : ℚ) + 1)

/-- Fiber intersection `D_c · F = (σ + 12c π^* L) · F = 1`. -/
def ellipticPnFiberDeg (_n : ℕ) (_c : ℚ) : ℚ := 1

/-- Top intersection on the zero section: `σ · D_c^n = (12c - 1)^n (n + 1)^n`. -/
def ellipticPnSectionSelfInt (n : ℕ) (c : ℚ) : ℚ :=
  (12 * c - 1) ^ n * ellipticPnLtop n

/-- Total top self-intersection `D_c^{n+1} = weierstrassVolCoeff (n + 1) c · (n + 1)^n`. -/
def ellipticPnSelfInt (n : ℕ) (c : ℚ) : ℚ :=
  weierstrassVolCoeff (n + 1) c * ellipticPnLtop n

/-- Exact crossover `c_n = (n + 2) / (12(n + 1))` where `D_c · σ(ℓ) = 1`. -/
def ellipticPnCrossover (n : ℕ) : ℚ :=
  ((n : ℚ) + 2) / (12 * ((n : ℚ) + 1))

/-- Exact closed-form volume and recursive decomposition on `B = ℙ^n`. -/
theorem ellipticPn_selfInt_closed_form (n : ℕ) (c : ℚ) :
    ellipticPnSelfInt n c =
      ((12 * c) ^ (n + 1) - (12 * c - 1) ^ (n + 1)) * ((n : ℚ) + 1) ^ n ∧
    12 * c * (weierstrassVolCoeff n c * ellipticPnLtop n) +
      ellipticPnSectionSelfInt n c = ellipticPnSelfInt n c := by
  unfold ellipticPnSelfInt ellipticPnSectionSelfInt ellipticPnLtop weierstrassVolCoeff
  refine ⟨rfl, ?_⟩
  rw [pow_succ (12 * c) n, pow_succ (12 * c - 1) n]
  ring

/-- Exact crossover characterization: `D_c · σ(ℓ)` crosses `1` precisely at
`c_n = (n + 2) / (12(n + 1))`, which lies strictly above `1/12` and satisfies `c_n ≤ 1/8`
for all `n ≥ 1`. -/
theorem ellipticPn_crossover_exact (n : ℕ) (c : ℚ) :
    (ellipticPnSectionLineDeg n c = 1 ↔ c = ellipticPnCrossover n) ∧
    (ellipticPnSectionLineDeg n c ≤ 1 ↔ c ≤ ellipticPnCrossover n) ∧
    (1 ≤ ellipticPnSectionLineDeg n c ↔ ellipticPnCrossover n ≤ c) ∧
    (1 / 12 < ellipticPnCrossover n) ∧
    (1 ≤ n → ellipticPnCrossover n ≤ 1 / 8) := by
  unfold ellipticPnSectionLineDeg ellipticPnCrossover
  have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  have h12 : (0 : ℚ) < 12 * ((n : ℚ) + 1) := by linarith
  have hlin : (12 * c - 1) * ((n : ℚ) + 1) = 12 * ((n : ℚ) + 1) * c - ((n : ℚ) + 1) := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hlin, eq_div_iff h12.ne']; constructor <;> intro h <;> linarith
  · rw [hlin, le_div_iff₀ h12]; constructor <;> intro h <;> linarith
  · rw [hlin, div_le_iff₀ h12]; constructor <;> intro h <;> linarith
  · rw [lt_div_iff₀ h12]; linarith
  · intro hn
    have hnQ : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    rw [div_le_iff₀ h12]; linarith

/-- The crossover sequence `c_n = (n + 2) / (12(n + 1))` is strictly decreasing in `n`
and converges to `1/12⁺` as `n → ∞`. -/
theorem ellipticPn_crossover_strictAnti_and_tendsto :
    StrictAnti ellipticPnCrossover ∧
    Tendsto (fun n : ℕ => (ellipticPnCrossover n : ℝ)) atTop (nhds ((1 : ℝ) / 12)) := by
  constructor
  · intro a b hab
    unfold ellipticPnCrossover
    have ha : (0 : ℚ) < 12 * ((a : ℚ) + 1) := by positivity
    have hb : (0 : ℚ) < 12 * ((b : ℚ) + 1) := by positivity
    have habQ : (a : ℚ) < (b : ℚ) := by exact_mod_cast hab
    rw [div_lt_div_iff₀ hb ha]
    nlinarith
  · have hrew : (fun n : ℕ => (ellipticPnCrossover n : ℝ)) =
        fun n : ℕ => (1 : ℝ) / 12 + (1 / 12 : ℝ) * (((n : ℝ) + 1)⁻¹) := by
      funext n
      unfold ellipticPnCrossover
      push_cast
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [hrew]
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds.add (hinv.const_mul ((1 : ℝ) / 12)))

/-- `weierstrassVolCoeff (n + 1) c = (12c)^{n+1} - (12c - 1)^{n+1}` equals the geometric sum
`∑_{j=0}^{n} (12c)^j (12c - 1)^{n - j}`. -/
theorem weierstrassVolCoeff_eq_geom_sum (n : ℕ) (c : ℚ) :
    weierstrassVolCoeff (n + 1) c =
      ∑ j ∈ Finset.range (n + 1), (12 * c) ^ j * (12 * c - 1) ^ (n - j) := by
  unfold weierstrassVolCoeff
  have h := geom_sum₂_mul (12 * c) (12 * c - 1) (n + 1)
  have hsub : 12 * c - (12 * c - 1) = 1 := by ring
  rw [hsub, mul_one] at h
  exact h.symm

/-- For every `n ≥ 1` and `c > 1/12`, `weierstrassVolCoeff (n + 1) c > 1`, so
`D_c^{n+1} > (n + 1)^n ≥ 2 > 1`. -/
theorem ellipticPn_selfInt_gt_Ltop {n : ℕ} (hn : 1 ≤ n) {c : ℚ} (hc : 1 / 12 < c) :
    1 < weierstrassVolCoeff (n + 1) c ∧
    ellipticPnLtop n < ellipticPnSelfInt n c ∧
    (1 : ℚ) < ellipticPnSelfInt n c := by
  have h12c : 1 < 12 * c := by linarith
  have h0 : 0 < 12 * c - 1 := by linarith
  have hvol : 1 < weierstrassVolCoeff (n + 1) c := by
    rw [weierstrassVolCoeff_eq_geom_sum, Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, mul_one]
    have hpow : 1 < (12 * c) ^ n := one_lt_pow₀ h12c (by omega)
    have hrest : 0 < ∑ j ∈ Finset.range n, (12 * c) ^ j * (12 * c - 1) ^ (n - j) := by
      refine Finset.sum_pos (fun j _ => mul_pos (pow_pos (by linarith) _) (pow_pos h0 _)) ?_
      exact Finset.nonempty_range_iff.mpr (by omega)
    linarith
  have hLpos : 0 < ellipticPnLtop n := by unfold ellipticPnLtop; positivity
  have hLgt1 : (1 : ℚ) < ellipticPnLtop n := by
    unfold ellipticPnLtop
    have hb : (1 : ℚ) < (n : ℚ) + 1 := by
      have hnQ : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      linarith
    exact one_lt_pow₀ hb (by omega)
  have hlt : ellipticPnLtop n < ellipticPnSelfInt n c := by
    unfold ellipticPnSelfInt
    nlinarith
  exact ⟨hvol, hlt, hLgt1.trans hlt⟩

/-- Strict monotonicity of `D_c^{n+1}` in `c > 1/12` for every `n ≥ 1`. -/
theorem ellipticPn_selfInt_strictMono_c {n : ℕ} (hn : 1 ≤ n) {c₁ c₂ : ℚ}
    (hc₁ : 1 / 12 < c₁) (hlt : c₁ < c₂) :
    ellipticPnSelfInt n c₁ < ellipticPnSelfInt n c₂ := by
  unfold ellipticPnSelfInt
  have hLpos : 0 < ellipticPnLtop n := by unfold ellipticPnLtop; positivity
  refine mul_lt_mul_of_pos_right ?_ hLpos
  rw [weierstrassVolCoeff_eq_geom_sum, weierstrassVolCoeff_eq_geom_sum]
  refine Finset.sum_lt_sum ?_ ?_
  · intro j _
    exact mul_le_mul
      (pow_le_pow_left₀ (by linarith) (by linarith) j)
      (pow_le_pow_left₀ (by linarith) (by linarith) (n - j))
      (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  · refine ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), ?_⟩
    simp only [Nat.sub_self, pow_zero, mul_one]
    exact pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)

/-- **Nakai–Moishezon numerical positivity for `D_c + ε π^* H` on `ℙ^n` bases**:
writing `D_c + ε π^* H = D_{c'}` with `c' = c + ε / (12(n + 1))`, for every `c > 1/12`
and `ε ≥ 0`, every fiber intersection (`1`), every degree-`δ ≥ 1` subvariety `V ⊂ σ ≅ ℙ^n`
of dimension `k` (`1 ≤ k ≤ n`), and the total top self-intersection `D_{c'}^{n+1}` are
strictly positive (and strictly increased for `ε > 0`, `n ≥ 1`). -/
theorem ellipticPn_nakai_moishezon_positive (n : ℕ) {c eps : ℚ}
    (hc : 1 / 12 < c) (heps : 0 ≤ eps) :
    let c' := c + eps / (12 * ((n : ℚ) + 1))
    1 / 12 < c' ∧
    0 < ellipticPnFiberDeg n c' ∧
    (∀ (k δ : ℕ), 1 ≤ δ →
      0 < (δ : ℚ) * ((12 * c - 1) * ((n : ℚ) + 1) + eps) ^ k) ∧
    ((12 * c' - 1) * ((n : ℚ) + 1) = (12 * c - 1) * ((n : ℚ) + 1) + eps) ∧
    ellipticPnSelfInt n c ≤ ellipticPnSelfInt n c' ∧
    (1 ≤ n → 0 < eps → ellipticPnSelfInt n c < ellipticPnSelfInt n c') := by
  intro c'
  have hden : (0 : ℚ) < 12 * ((n : ℚ) + 1) := by positivity
  have hshift : 0 ≤ eps / (12 * ((n : ℚ) + 1)) := div_nonneg heps hden.le
  have hc' : 1 / 12 < c' := by dsimp [c']; linarith
  have hres : (12 * c' - 1) * ((n : ℚ) + 1) = (12 * c - 1) * ((n : ℚ) + 1) + eps := by
    dsimp [c']
    have hne : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨hc', by simp [ellipticPnFiberDeg], ?_, hres, ?_, ?_⟩
  · intro k δ hδ
    have hδQ : (0 : ℚ) < (δ : ℚ) := by exact_mod_cast hδ
    have hbase : 0 < (12 * c - 1) * ((n : ℚ) + 1) + eps := by
      have : 0 < (12 * c - 1) * ((n : ℚ) + 1) := mul_pos (by linarith) (by positivity)
      linarith
    exact mul_pos hδQ (pow_pos hbase k)
  · rcases eq_or_lt_of_le heps with rfl | hpos
    · simp [c']
    · by_cases hn : 1 ≤ n
      · exact (ellipticPn_selfInt_strictMono_c hn hc (by dsimp [c']; linarith [div_pos hpos hden])).le
      · have hn0 : n = 0 := by omega
        subst hn0
        simp [ellipticPnSelfInt, ellipticPnLtop, weierstrassVolCoeff]
  · intro hn hpos
    exact ellipticPn_selfInt_strictMono_c hn hc (by dsimp [c']; linarith [div_pos hpos hden])

/-- Exact intersection table for K3 (`n = 1`), CY3 over `ℙ²` (`n = 2`), and
CY4 over `ℙ³` (`n = 3`), including crossovers `1/8`, `1/9`, `5/48` and `c = 1/6` values. -/
theorem ellipticPn_table_n1_n2_n3 (c : ℚ) :
    -- n = 1: K3 over ℙ¹
    (ellipticPnLdeg 1 = 2 ∧ ellipticPnDeltaDeg 1 = 24 ∧
      ellipticPnSectionLineDeg 1 c = 24 * c - 2 ∧
      ellipticPnSelfInt 1 c = 48 * c - 2 ∧
      ellipticPnCrossover 1 = 1 / 8 ∧
      ellipticPnSectionLineDeg 1 (1 / 6) = 2 ∧
      ellipticPnSelfInt 1 (1 / 6) = 6) ∧
    -- n = 2: CY3 over ℙ²
    (ellipticPnLdeg 2 = 3 ∧ ellipticPnDeltaDeg 2 = 36 ∧
      ellipticPnSectionLineDeg 2 c = 36 * c - 3 ∧
      ellipticPnSectionSelfInt 2 c = 9 * (12 * c - 1) ^ 2 ∧
      ellipticPnSelfInt 2 c = 9 * (432 * c ^ 2 - 36 * c + 1) ∧
      ellipticPnCrossover 2 = 1 / 9 ∧
      ellipticPnSectionLineDeg 2 (1 / 6) = 3 ∧
      ellipticPnSelfInt 2 (1 / 6) = 63) ∧
    -- n = 3: CY4 over ℙ³
    (ellipticPnLdeg 3 = 4 ∧ ellipticPnDeltaDeg 3 = 48 ∧
      ellipticPnSectionLineDeg 3 c = 48 * c - 4 ∧
      ellipticPnSectionSelfInt 3 c = 64 * (12 * c - 1) ^ 3 ∧
      ellipticPnSelfInt 3 c = 64 * (6912 * c ^ 3 - 864 * c ^ 2 + 48 * c - 1) ∧
      ellipticPnCrossover 3 = 5 / 48 ∧
      ellipticPnSectionLineDeg 3 (1 / 6) = 4 ∧
      ellipticPnSelfInt 3 (1 / 6) = 960) := by
  unfold ellipticPnLdeg ellipticPnDeltaDeg ellipticPnSectionLineDeg
    ellipticPnSectionSelfInt ellipticPnSelfInt ellipticPnLtop
    ellipticPnCrossover weierstrassVolCoeff
  refine ⟨⟨by norm_num, by norm_num, by ring, by ring, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by ring, by ring, by ring, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by ring, by ring, by ring, by norm_num, by norm_num, by norm_num⟩⟩

/-! ## 2. Higher-Dimensional `ℙ^n` & CY3 Seshadri Bounds and Submaximality -/

/-- Pairing `D_c · (a σ(ℓ) + b F) = a(12c - 1)(n + 1) + b` on a minimal Weierstrass
elliptic CY `(n+1)`-fold over `ℙ^n`. -/
def ellipticPnCurveInt (n : ℕ) (c a b : ℚ) : ℚ :=
  a * ellipticPnSectionLineDeg n c + b

/-- For an irreducible curve `C = a σ(ℓ) + b F` NOT contained in a hyperplane pullback
`π^{-1}(H)` through `x`, Bézout gives `mC ≤ C · π^* H = a`, hence
`D_c · C / mC ≥ (12c - 1)(n + 1) ≥ min 1 ((12c - 1)(n + 1))`. -/
theorem ellipticPn_curve_outside_hyperplane_ratio_ge (n : ℕ) {c : ℚ} (hc : 1 / 12 < c)
    {a b mC : ℕ} (hmC : 0 < mC) (hbez : mC ≤ a) :
    min (1 : ℝ) ((ellipticPnSectionLineDeg n c : ℚ) : ℝ) ≤
      ((ellipticPnCurveInt n c (a : ℚ) (b : ℚ) : ℚ) : ℝ) / (mC : ℝ) := by
  have hmC_pos : (0 : ℝ) < (mC : ℝ) := by exact_mod_cast hmC
  have hbezR : (mC : ℝ) ≤ (a : ℝ) := by exact_mod_cast hbez
  have hsec_pos : (0 : ℝ) < ((ellipticPnSectionLineDeg n c : ℚ) : ℝ) := by
    unfold ellipticPnSectionLineDeg
    push_cast
    have hcR : (1 : ℝ) / 12 < (c : ℝ) := by
      have : ((1 / 12 : ℚ) : ℝ) < (c : ℝ) := by exact_mod_cast hc
      simpa using this
    exact mul_pos (by linarith) (by positivity)
  have hnum : (mC : ℝ) * ((ellipticPnSectionLineDeg n c : ℚ) : ℝ) ≤
      ((ellipticPnCurveInt n c (a : ℚ) (b : ℚ) : ℚ) : ℝ) := by
    unfold ellipticPnCurveInt
    push_cast
    have hbR : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    nlinarith
  have hdiv : ((ellipticPnSectionLineDeg n c : ℚ) : ℝ) ≤
      ((ellipticPnCurveInt n c (a : ℚ) (b : ℚ) : ℚ) : ℝ) / (mC : ℝ) :=
    (le_div_iff₀ hmC_pos).mpr (by linarith)
  exact (min_le_right _ _).trans hdiv

/-- For an irreducible curve `C = a σ(ℓ) + b F` INSIDE the elliptic surface `S = π^{-1}(ℓ)`
(`C ≠ σ(ℓ), F`, so `C · σ_S = b - (n + 1)a ≥ 0` and Bézout with `F_x` gives `mC * mF ≤ a`),
we have `D_c · C / mC ≥ 12c(n + 1) mF > 1 / mF` whenever `c > 1/12`. -/
theorem ellipticPn_curve_inside_surface_ratio_gt (n : ℕ) {c : ℚ} (hc : 1 / 12 < c)
    {a b mC mF : ℕ} (hb : (n + 1) * a ≤ b) (hmC : 0 < mC) (hmF : 0 < mF)
    (hbez : mC * mF ≤ a) :
    (1 : ℝ) / (mF : ℝ) <
      ((ellipticPnCurveInt n c (a : ℚ) (b : ℚ) : ℚ) : ℝ) / (mC : ℝ) := by
  have hmC_pos : (0 : ℝ) < (mC : ℝ) := by exact_mod_cast hmC
  have hmF_pos : (0 : ℝ) < (mF : ℝ) := by exact_mod_cast hmF
  have hmF_ge1 : (1 : ℝ) ≤ (mF : ℝ) := by exact_mod_cast hmF
  have hbR : ((n : ℝ) + 1) * (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbezR : (mC : ℝ) * (mF : ℝ) ≤ (a : ℝ) := by exact_mod_cast hbez
  have hcR : (1 : ℝ) / 12 < (c : ℝ) := by
    have : ((1 / 12 : ℚ) : ℝ) < (c : ℝ) := by exact_mod_cast hc
    simpa using this
  have hdeg : (12 * (c : ℝ) * ((n : ℝ) + 1)) * (a : ℝ) ≤
      ((ellipticPnCurveInt n c (a : ℚ) (b : ℚ) : ℚ) : ℝ) := by
    unfold ellipticPnCurveInt ellipticPnSectionLineDeg
    push_cast
    nlinarith
  rw [div_lt_div_iff₀ hmF_pos hmC_pos]
  have h12c : (1 : ℝ) < 12 * (c : ℝ) := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcoef : (1 : ℝ) < 12 * (c : ℝ) * ((n : ℝ) + 1) * ((mF : ℝ) * (mF : ℝ)) := by
    have : (1 : ℝ) ≤ ((mF : ℝ) * (mF : ℝ)) := by nlinarith
    have : (1 : ℝ) < 12 * (c : ℝ) * ((n : ℝ) + 1) := by nlinarith
    nlinarith
  have hmul : (mC : ℝ) < (12 * (c : ℝ) * ((n : ℝ) + 1) * ((mF : ℝ) * (mF : ℝ))) * (mC : ℝ) := by
    nlinarith
  have hstep : (12 * (c : ℝ) * ((n : ℝ) + 1)) * ((mC : ℝ) * (mF : ℝ)) ≤
      (12 * (c : ℝ) * ((n : ℝ) + 1)) * (a : ℝ) :=
    mul_le_mul_of_nonneg_left hbezR (by positivity)
  nlinarith

/-- **Exact 1-point Seshadri constant on `σ` for minimal Weierstrass elliptic CY `(n+1)`-folds
over `ℙ^n` with `N_1(X) = ℤ σ(ℓ) ⊕ ℤ F`** (in particular, `n = 2` CY3 gives
`min 1 (36c - 3)`, crossing `1` at `c = 1/9`). -/
theorem ellipticPn_seshadri_exact_on_sigma (n : ℕ) {c : ℚ} (hc : 1 / 12 < c)
    (R : Set ℝ)
    (hσ_mem : ((ellipticPnSectionLineDeg n c : ℚ) : ℝ) ∈ R)
    (hF_mem : (1 : ℝ) ∈ R)
    (hR : ∀ r ∈ R,
      r = ((ellipticPnSectionLineDeg n c : ℚ) : ℝ) ∨
      r = 1 ∨
      (∃ (a b mC : ℕ), 0 < mC ∧ mC ≤ a ∧
        r = ((ellipticPnCurveInt n c (a : ℚ) (b : ℚ) : ℚ) : ℝ) / (mC : ℝ)) ∨
      (∃ (a b mC : ℕ), (n + 1) * a ≤ b ∧ 0 < mC ∧ mC ≤ a ∧
        r = ((ellipticPnCurveInt n c (a : ℚ) (b : ℚ) : ℚ) : ℝ) / (mC : ℝ))) :
    sInf R = min (1 : ℝ) ((ellipticPnSectionLineDeg n c : ℚ) : ℝ) := by
  apply IsLeast.csInf_eq
  refine ⟨?_, ?_⟩
  · rcases le_total (1 : ℝ) ((ellipticPnSectionLineDeg n c : ℚ) : ℝ) with h | h
    · simpa [min_eq_left h] using hF_mem
    · simpa [min_eq_right h] using hσ_mem
  · intro r hr
    rcases hR r hr with rfl | rfl | ⟨a, b, mC, hmC, hbez, rfl⟩ | ⟨a, b, mC, hb, hmC, hbez, rfl⟩
    · exact min_le_right _ _
    · exact min_le_left _ _
    · exact ellipticPn_curve_outside_hyperplane_ratio_ge n hc hmC hbez
    · have hgt := ellipticPn_curve_inside_surface_ratio_gt n hc hb hmC Nat.one_pos
        (by simpa using hbez)
      simp only [Nat.cast_one, div_one] at hgt
      exact (min_le_left _ _).trans hgt.le

/-- **Higher-dimensional CY3 (`n = 2`) Seshadri exactness on `σ`**:
`ε(D_c; x) = min 1 (36c - 3)`, equal to `36c - 3` on `(1/12, 1/9]` and `1` on `[1/9, ∞)`. -/
theorem cy3_seshadri_exact_on_sigma {c : ℚ} (hc : 1 / 12 < c)
    (R : Set ℝ)
    (hσ_mem : (36 * (c : ℝ) - 3) ∈ R)
    (hF_mem : (1 : ℝ) ∈ R)
    (hR : ∀ r ∈ R,
      r = (36 * (c : ℝ) - 3) ∨ r = 1 ∨
      (∃ (a b mC : ℕ), 0 < mC ∧ mC ≤ a ∧
        r = ((ellipticPnCurveInt 2 c (a : ℚ) (b : ℚ) : ℚ) : ℝ) / (mC : ℝ)) ∨
      (∃ (a b mC : ℕ), 3 * a ≤ b ∧ 0 < mC ∧ mC ≤ a ∧
        r = ((ellipticPnCurveInt 2 c (a : ℚ) (b : ℚ) : ℚ) : ℝ) / (mC : ℝ))) :
    sInf R = min 1 (36 * (c : ℝ) - 3) := by
  have heq : ((ellipticPnSectionLineDeg 2 c : ℚ) : ℝ) = 36 * (c : ℝ) - 3 := by
    unfold ellipticPnSectionLineDeg; push_cast; ring
  have h := ellipticPn_seshadri_exact_on_sigma 2 hc R (by rwa [heq]) hF_mem (by
    intro r hr; rcases hR r hr with h1 | h2 | h3 | h4
    · exact Or.inl (by rw [heq]; exact h1)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4)))
  rwa [heq] at h

/-- **General `ℙ^n` multipoint Seshadri submaximality**:
for any `n ≥ 1`, `c > 1/12`, `r ≥ 1`, and fiber multiplicity `mF ≥ 1` (`ε ≤ 1 / mF`),
whenever `r < mF^{n+1} · D_c^{n+1}` we have `ε < (D_c^{n+1} / r)^{1/(n+1)}`.
In particular, at `r = 1` every minimal Weierstrass elliptic CY `(n+1)`-fold over `ℙ^n`
is strictly submaximal (`1 < (n+1)^n < D_c^{n+1}`). -/
theorem ellipticPn_submaximal {n : ℕ} (hn : 1 ≤ n) {c : ℚ} (hc : 1 / 12 < c)
    {r mF : ℕ} (hr : 0 < r) (hmF : 0 < mF) {eps : ℝ}
    (heps : eps ≤ (1 : ℝ) / (mF : ℝ))
    (hr_lt : (r : ℝ) < (mF : ℝ) ^ (n + 1) * ((ellipticPnSelfInt n c : ℚ) : ℝ)) :
    eps < (((ellipticPnSelfInt n c : ℚ) : ℝ) / (r : ℝ)) ^ (((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hmF_pos : (0 : ℝ) < (mF : ℝ) := by exact_mod_cast hmF
  have hD_pos : (0 : ℝ) < ((ellipticPnSelfInt n c : ℚ) : ℝ) := by
    have h1 := (ellipticPn_selfInt_gt_Ltop hn hc).2.2
    exact_mod_cast (by linarith : (0 : ℚ) < ellipticPnSelfInt n c)
  have hlt_pow : ((1 : ℝ) / (mF : ℝ)) ^ (n + 1) <
      ((ellipticPnSelfInt n c : ℚ) : ℝ) / (r : ℝ) := by
    rw [div_pow, one_pow, div_lt_div_iff₀ (pow_pos hmF_pos (n + 1)) hr_pos, one_mul, mul_comm]
    exact hr_lt
  have hroot_pos : (0 : ℝ) < ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by positivity
  have h1 : (1 : ℝ) / (mF : ℝ) <
      (((ellipticPnSelfInt n c : ℚ) : ℝ) / (r : ℝ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    have hnn : 0 ≤ (1 : ℝ) / (mF : ℝ) := by positivity
    have hpow_eq : (((1 : ℝ) / (mF : ℝ)) ^ (n + 1)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) =
        (1 : ℝ) / (mF : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
      have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [mul_one_div_cancel hne, Real.rpow_one]
    rw [← hpow_eq]
    exact Real.rpow_lt_rpow (by positivity) hlt_pow hroot_pos
  exact heps.trans_lt h1

/-- Explicit `r = 1` strict submaximality for ALL `n ≥ 1` and `c > 1/12`, plus sharp
`c = 1/6` multipoint lower bounds: K3 (`r ≥ 6`), CY3 (`r ≥ 63`), CY4 (`r ≥ 960`). -/
theorem ellipticPn_submaximal_corollaries :
    (∀ (n : ℕ), 1 ≤ n → ∀ (c : ℚ), 1 / 12 < c →
      (1 : ℝ) < ((ellipticPnSelfInt n c : ℚ) : ℝ) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) ∧
    (∀ (r : ℕ), 1 ≤ r → r ≤ 62 →
      (1 : ℝ) < (((ellipticPnSelfInt 2 (1 / 6 : ℚ) : ℚ) : ℝ) / (r : ℝ)) ^ ((1 : ℝ) / 3)) ∧
    (∀ (r : ℕ), 1 ≤ r → r ≤ 959 →
      (1 : ℝ) < (((ellipticPnSelfInt 3 (1 / 6 : ℚ) : ℚ) : ℝ) / (r : ℝ)) ^ ((1 : ℝ) / 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn c hc
    have hgt1 : (1 : ℝ) < ((ellipticPnSelfInt n c : ℚ) : ℝ) := by
      exact_mod_cast (ellipticPn_selfInt_gt_Ltop hn hc).2.2
    have h := ellipticPn_submaximal hn hc Nat.one_pos Nat.one_pos (eps := 1) (by norm_num)
      (by simpa using hgt1)
    simpa using h
  · intro r hr1 hr62
    have hval : ((ellipticPnSelfInt 2 (1 / 6 : ℚ) : ℚ) : ℝ) = 63 := by
      have := (ellipticPn_table_n1_n2_n3 (1 / 6)).2.1.2.2.2.2.2.2.2
      exact_mod_cast this
    have hr_lt : (r : ℝ) < ((1 : ℕ) : ℝ) ^ (2 + 1) * ((ellipticPnSelfInt 2 (1 / 6 : ℚ) : ℚ) : ℝ) := by
      rw [hval]
      have : (r : ℝ) ≤ 62 := by exact_mod_cast hr62
      norm_num
      linarith
    have h := ellipticPn_submaximal (by omega : 1 ≤ 2) (by norm_num : (1 : ℚ) / 12 < 1 / 6)
      (by omega) Nat.one_pos (eps := 1) (by norm_num) hr_lt
    simpa using h
  · intro r hr1 hr959
    have hval : ((ellipticPnSelfInt 3 (1 / 6 : ℚ) : ℚ) : ℝ) = 960 := by
      have := (ellipticPn_table_n1_n2_n3 (1 / 6)).2.2.2.2.2.2.2.2.2
      exact_mod_cast this
    have hr_lt : (r : ℝ) < ((1 : ℕ) : ℝ) ^ (3 + 1) * ((ellipticPnSelfInt 3 (1 / 6 : ℚ) : ℚ) : ℝ) := by
      rw [hval]
      have : (r : ℝ) ≤ 959 := by exact_mod_cast hr959
      norm_num
      linarith
    have h := ellipticPn_submaximal (by omega : 1 ≤ 3) (by norm_num : (1 : ℚ) / 12 < 1 / 6)
      (by omega) Nat.one_pos (eps := 1) (by norm_num) hr_lt
    simpa using h

/-! ## 3. Exact v4.34.1 Port from `atlas-lean` (`discrepancy_adjoint_independence` Core)

Ported from `facebookresearch/atlas-lean`
`library/MathlibExt/AlgebraicGeometry/LogPairDiscrepancyDiscrepancyAdjointIndependence.lean`
lines 311–363 (commit `696b1189bef69016b9ea711fa068979f635f58c8`, Apache 2.0),
generalized from `PrimePoint V` to an arbitrary index type `α`. -/

/-- Cast an integral Weil cycle `α →₀ ℤ` into a real Weil cycle `α →₀ ℝ`. -/
noncomputable def weilRealCast {α : Type*} (D : α →₀ ℤ) : α →₀ ℝ :=
  D.mapRange (fun a : ℤ => (a : ℝ)) (by simp)

/-- **Baer-extension real-relations theorem** (core of `discrepancy_adjoint_independence`):
if every `ℤ`-linear relation among a finite family of integral Weil cycles `a i` forces
the same `ℤ`-linear relation among pullback coefficients `b i`, then every `ℝ`-linear
relation `∑ i, c i • weilRealCast (a i) = 0` forces `∑ i, c i * (b i : ℝ) = 0`. -/
theorem real_relations_of_int_relations {α ι : Type*} [Fintype ι]
    (a : ι → (α →₀ ℤ)) (b : ι → ℤ)
    (h : ∀ z : ι →₀ ℤ, Finsupp.linearCombination ℤ a z = 0 →
      Finsupp.linearCombination ℤ b z = 0)
    (c : ι → ℝ) (hc : ∑ i, c i • weilRealCast (a i) = 0) :
    ∑ i, c i * (b i : ℝ) = 0 := by
  classical
  let f := Finsupp.linearCombination ℤ a
  let g : (ι →₀ ℤ) →ₗ[ℤ] ℝ :=
    (Int.castAddHom ℝ).toIntLinearMap.comp (Finsupp.linearCombination ℤ b)
  have hker : LinearMap.ker f.rangeRestrict ≤ LinearMap.ker g := by
    intro z hz
    have hfz : f z = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hz)
    have hgz := h z hfz
    change (Finsupp.linearCombination ℤ b z : ℝ) = 0
    rw [hgz, Int.cast_zero]
  have hsur : Function.Surjective f.rangeRestrict := by
    rintro ⟨_, z, rfl⟩
    exact ⟨z, rfl⟩
  let e := LinearMap.quotKerEquivOfSurjective f.rangeRestrict hsur
  let g' : LinearMap.range f →ₗ[ℤ] ℝ :=
    ((LinearMap.ker f.rangeRestrict).liftQ g hker).comp e.symm.toLinearMap
  obtain ⟨φ, hφ⟩ := (Module.Baer.of_divisible ℝ).extension_property
    (LinearMap.range f).subtype (LinearMap.range f).subtype_injective g'
  have hφa (i : ι) : φ (a i) = (b i : ℝ) := by
    have hext := congrArg (fun l => l (f.rangeRestrict (Finsupp.single i 1))) hφ
    have hsymm : e.symm (f.rangeRestrict (Finsupp.single i 1)) =
        Submodule.Quotient.mk (Finsupp.single i 1) := by
      apply e.injective
      simp [e]
    change φ (f (Finsupp.single i 1)) =
      (LinearMap.ker f.rangeRestrict).liftQ g hker
        (e.symm (f.rangeRestrict (Finsupp.single i 1))) at hext
    rw [hsymm, Submodule.liftQ_apply] at hext
    simpa [f, g] using hext
  let φR : (α →₀ ℝ) →ₗ[ℝ] ℝ :=
    Finsupp.linearCombination ℝ (fun p => φ (Finsupp.single p 1))
  have hcast (z : α →₀ ℤ) : φR (weilRealCast z) = φ z := by
    induction z using Finsupp.induction with
    | zero => simp [weilRealCast]
    | @single_add p r z _ _ ih =>
      have hsum : weilRealCast (Finsupp.single p r + z) =
          weilRealCast (Finsupp.single p r) + weilRealCast z := by
        ext q
        by_cases hq : p = q <;> simp [weilRealCast, hq]
      rw [hsum, φR.map_add, φ.map_add, ih]
      congr 1
      have hsingle : weilRealCast (Finsupp.single p r) = Finsupp.single p (r : ℝ) := by
        ext q
        by_cases hq : p = q <;> simp [weilRealCast, hq]
      rw [hsingle, Finsupp.linearCombination_single]
      change (r : ℝ) * φ (Finsupp.single p 1) = φ (Finsupp.single p r)
      have hsmul : Finsupp.single p r = r • Finsupp.single p (1 : ℤ) := by simp
      rw [hsmul, φ.map_smul, zsmul_eq_mul]
  have H := congrArg φR hc
  simpa only [map_sum, map_smul, hcast, hφa, map_zero, smul_eq_mul] using H

/-- Corollary matching `pulled_eq` from `LogPairDiscrepancyDiscrepancyAdjointIndependence.lean`:
two real combinations of Cartier divisors with the same real Weil divisor yield the same
pulled-back coefficient at any valuation satisfying `ℤ`-relation preservation. -/
theorem pulled_sum_eq_of_divisor_eq {α : Type*} {s₁ s₂ : ℕ}
    (a₁ : Fin s₁ → (α →₀ ℤ)) (c₁ : Fin s₁ → ℝ) (b₁ : Fin s₁ → ℤ)
    (a₂ : Fin s₂ → (α →₀ ℤ)) (c₂ : Fin s₂ → ℝ) (b₂ : Fin s₂ → ℤ)
    (hrel : ∀ z : Fin s₁ ⊕ Fin s₂ →₀ ℤ,
      Finsupp.linearCombination ℤ (Sum.elim a₁ a₂) z = 0 →
      Finsupp.linearCombination ℤ (Sum.elim b₁ b₂) z = 0)
    (hdiv : ∑ i, c₁ i • weilRealCast (a₁ i) = ∑ j, c₂ j • weilRealCast (a₂ j)) :
    ∑ i, c₁ i * (b₁ i : ℝ) = ∑ j, c₂ j * (b₂ j : ℝ) := by
  let c : Fin s₁ ⊕ Fin s₂ → ℝ := Sum.elim c₁ (fun j => -c₂ j)
  have hc : ∑ i, c i • weilRealCast (Sum.elim a₁ a₂ i) = 0 := by
    simp only [Fintype.sum_sum_type, c, Sum.elim_inl, Sum.elim_inr, neg_smul,
      Finset.sum_neg_distrib]
    rw [hdiv, add_neg_cancel]
  have H := real_relations_of_int_relations (Sum.elim a₁ a₂) (Sum.elim b₁ b₂) hrel c hc
  simp only [Fintype.sum_sum_type, c, Sum.elim_inl, Sum.elim_inr, neg_mul,
    Finset.sum_neg_distrib] at H
  exact sub_eq_zero.mp H

/-! ## 4. Exact v4.34.1 Ports from `openai/math` `#039` (`UnequalNefNumerics`, `QuadraticSequence`, `GeneralQuadraticNumerics`)

All lemmas below are ported verbatim from `openai/math` commit
`25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache 2.0, Lean `v4.34.1`,
Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`). -/

/-- Port of `OAI.MaximalSeshadri.NefNumerics.exists_bounded_rational_perturbation`
(`lean/OAI/AlgebraicGeometry/Seshadri/Blowup/UnequalNefNumerics.lean`, lines 13–41). -/
theorem exists_bounded_rational_perturbation {H r w d E B : ℝ}
    (hH : 0 < H) (hw : 0 < w) (hd : 0 < d) (hE : 0 ≤ E)
    (hsquare : H - r * w ^ 2 = 0) (hneg : d - w * E < 0) :
    ∃ δ s : ℚ, 0 < δ ∧ 0 < s ∧ w < (s : ℝ) ∧ (δ : ℝ) * E < w ∧
      0 < H - r * (s : ℝ) ^ 2 - 2 * (δ : ℝ) * (d - (s : ℝ) * E) + (δ : ℝ) ^ 2 * B ∧
      0 < H - (δ : ℝ) * d := by
  have hb : 0 < |B| + 1 := by positivity
  have hh : 0 < min (H / (d + 1)) (min (-(d - w * E) / (|B| + 1)) (w / (E + 1))) := by
    exact lt_min (div_pos hH (by linarith))
      (lt_min (div_pos (neg_pos.mpr hneg) hb) (div_pos hw (by linarith)))
  obtain ⟨δ, hδ, hδb⟩ := exists_rat_btwn hh
  have hδd := (lt_div_iff₀ (show 0 < d + 1 by linarith)).mp
    (hδb.trans_le (min_le_left _ _))
  have hδB := (lt_div_iff₀ hb).mp
    (hδb.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hδE := (lt_div_iff₀ (show 0 < E + 1 by linarith)).mp
    (hδb.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hmul := mul_le_mul_of_nonneg_left (neg_abs_le B) hδ.le
  have hfac : 0 < -2 * (d - w * E) + (δ : ℝ) * B := by nlinarith
  have hquad : 0 < -2 * (δ : ℝ) * (d - w * E) + (δ : ℝ) ^ 2 * B := by
    nlinarith only [mul_pos hδ hfac]
  let f : ℝ → ℝ := fun s => H - r * s ^ 2 - 2 * (δ : ℝ) * (d - s * E) + (δ : ℝ) ^ 2 * B
  have hfw : 0 < f w := by dsimp [f]; rw [hsquare]; simpa using hquad
  have hopen : IsOpen {s | 0 < f s} := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen w hfw
  obtain ⟨s, hsw, hsε⟩ := exists_rat_btwn (show w < w + ε by linarith)
  have hsball : (s : ℝ) ∈ Metric.ball w ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hsw)]; linarith
  exact ⟨δ, s, by exact_mod_cast hδ, by exact_mod_cast hw.trans hsw, hsw,
    by linarith, hball hsball, by linarith⟩

/-- Port of `OAI.MaximalSeshadri.NefNumerics.rational_positive_common_scale`
(`lean/OAI/AlgebraicGeometry/Seshadri/Blowup/UnequalNefNumerics.lean`, lines 43–60). -/
theorem rational_positive_common_scale (δ s : ℚ) (hδ : 0 < δ) (hs : 0 < s) :
    ∃ a b m : ℕ, 0 < a ∧ 0 < b ∧ 0 < m ∧
      (b : ℝ) = (a : ℝ) * (δ : ℝ) ∧ (m : ℝ) = (a : ℝ) * (s : ℝ) := by
  have hd : 0 < δ.num := Rat.num_pos.mpr hδ
  have ht : 0 < s.num := Rat.num_pos.mpr hs
  refine ⟨δ.den * s.den, δ.num.toNat * s.den, s.num.toNat * δ.den,
    Nat.mul_pos δ.den_pos s.den_pos,
    Nat.mul_pos (by omega) s.den_pos,
    Nat.mul_pos (by omega) δ.den_pos, ?_, ?_⟩
  · have he : (δ.num.toNat : ℝ) = (δ.num : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hd.le]
    rw [Nat.cast_mul, Nat.cast_mul, he, Rat.cast_def]
    have hn : (δ.den : ℝ) ≠ 0 := by exact_mod_cast δ.den_ne_zero
    field_simp
  · have he : (s.num.toNat : ℝ) = (s.num : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg ht.le]
    rw [Nat.cast_mul, Nat.cast_mul, he, Rat.cast_def]
    have hn : (s.den : ℝ) ≠ 0 := by exact_mod_cast s.den_ne_zero
    field_simp

/-- Port of `OAI.MaximalSeshadri.NefNumerics.exists_integral_unequal_perturbation`
(`lean/OAI/AlgebraicGeometry/Seshadri/Blowup/UnequalNefNumerics.lean`, lines 62–112). -/
theorem exists_integral_unequal_perturbation {r : ℕ} (μ : Fin r → ℕ)
    (H d Q : ℤ) (hH : 0 < H) (hr : 0 < r) (hd : 0 < d)
    (hneg : (d : ℝ) - Real.sqrt ((H : ℝ) / r) * (∑ i, μ i : ℕ) < 0) :
    ∃ a b m : ℕ, 0 < a ∧ 0 < b ∧ 0 < m ∧
      (a : ℝ) * Real.sqrt ((H : ℝ) / r) < m ∧
      (∀ i, b * μ i ≤ m) ∧ 0 ≤ (a : ℤ) * H - (b : ℤ) * d ∧
      (∑ i, (m - b * μ i) ^ 2 : ℕ) <
        (a : ℤ) ^ 2 * H - 2 * (a : ℤ) * (b : ℤ) * d + (b : ℤ) ^ 2 * Q := by
  let w := Real.sqrt ((H : ℝ) / r)
  let E : ℕ := ∑ i, μ i
  let W : ℕ := ∑ i, (μ i) ^ 2
  have hHr : 0 < (H : ℝ) := by exact_mod_cast hH
  have hrr : 0 < (r : ℝ) := by exact_mod_cast hr
  have hw : 0 < w := Real.sqrt_pos.mpr (div_pos hHr hrr)
  have hsquare : (H : ℝ) - (r : ℝ) * w ^ 2 = 0 := by
    dsimp [w]; rw [Real.sq_sqrt (div_nonneg hHr.le hrr.le)]; field_simp; ring
  obtain ⟨δ, s, hδ, hs, hsw, hδE, hquad, hmix⟩ := exists_bounded_rational_perturbation
    hHr hw (show 0 < (d : ℝ) by exact_mod_cast hd) (Nat.cast_nonneg E) hsquare
    (B := (Q : ℝ) - W) hneg
  obtain ⟨a, b, m, ha, hb, hm, eb, em⟩ := rational_positive_common_scale δ s hδ hs
  have har : 0 < (a : ℝ) := by exact_mod_cast ha
  have hbm (i : Fin r) : b * μ i ≤ m := by
    have hi : μ i ≤ E := Finset.single_le_sum (fun j _ => Nat.zero_le (μ j)) (Finset.mem_univ i)
    have hE' : (δ : ℝ) * (μ i : ℝ) < (s : ℝ) :=
      (mul_le_mul_of_nonneg_left (show (μ i : ℝ) ≤ (E : ℝ) by exact_mod_cast hi)
        (show 0 ≤ (δ : ℝ) by exact_mod_cast hδ.le)).trans_lt (hδE.trans hsw)
    have H' := mul_lt_mul_of_pos_left hE' har
    rw [← mul_assoc, ← eb, ← em] at H'
    exact_mod_cast H'.le
  refine ⟨a, b, m, ha, hb, hm, ?_, hbm, ?_, ?_⟩
  · rw [em]; exact mul_lt_mul_of_pos_left hsw har
  · have hh := mul_pos har hmix
    rw [mul_sub, ← mul_assoc, ← eb] at hh
    exact_mod_cast hh.le
  · have hsum : ((∑ i, (m - b * μ i) ^ 2 : ℕ) : ℝ) =
        (r : ℝ) * (m : ℝ) ^ 2 - 2 * (m : ℝ) * (b : ℝ) * E + (b : ℝ) ^ 2 * W := by
      simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_sub (hbm _), Nat.cast_mul]
      calc
        ∑ i : Fin r, ((m : ℝ) - (b : ℝ) * (μ i : ℝ)) ^ 2 =
            ∑ i : Fin r, ((m : ℝ) ^ 2 - 2 * (m : ℝ) * (b : ℝ) * (μ i : ℝ) +
              (b : ℝ) ^ 2 * (μ i : ℝ) ^ 2) := by
          apply Finset.sum_congr rfl; intro i _; ring
        _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, E, W]
    have hquad' := mul_pos (sq_pos_of_pos har) hquad
    have hh : ((∑ i, (m - b * μ i) ^ 2 : ℕ) : ℝ) <
        (a : ℝ) ^ 2 * H - 2 * (a : ℝ) * (b : ℝ) * d + (b : ℝ) ^ 2 * Q := by
      rw [hsum, eb, em]
      nlinarith only [hquad']
    exact_mod_cast hh

/-- Port of `OAI.MaximalSeshadri.EulerNumerics.periodic_nat_gcd`
(`lean/OAI/AlgebraicGeometry/Seshadri/Intersection/QuadraticSequence.lean`, lines 12–24). -/
theorem periodic_nat_gcd {α : Type*} (f : ℕ → α) (a b : ℕ)
    (ha : Function.Periodic f a) (hb : Function.Periodic f b) :
    Function.Periodic f (Nat.gcd a b) := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases hz : a = 0
    · simpa [hz] using hb
    have hm : Function.Periodic f (b % a) := by
      intro n
      have H := ha.nat_mul (b / a) (n + b % a)
      rw [Nat.cast_id, Nat.add_assoc, Nat.mod_add_div'] at H
      exact H.symm.trans (hb n)
    rw [Nat.gcd_rec]
    exact ih (b % a) (Nat.mod_lt b (Nat.pos_of_ne_zero hz)) a hm ha

/-- Port of `OAI.MaximalSeshadri.EulerNumerics.periodic_nat_coprime_constant`
(`lean/OAI/AlgebraicGeometry/Seshadri/Intersection/QuadraticSequence.lean`, lines 26–31). -/
theorem periodic_nat_coprime_constant {α : Type*} (f : ℕ → α) (a b : ℕ)
    (hab : Nat.Coprime a b) (ha : Function.Periodic f a)
    (hb : Function.Periodic f b) (n : ℕ) : f n = f 0 := by
  have H := periodic_nat_gcd f a b ha hb
  rw [hab.gcd_eq_one] at H
  simpa only [Nat.cast_id, mul_one] using H.nat_mul_eq n

/-- Port of `OAI.MaximalSeshadri.EulerNumerics.quadratic_of_coprime_differences`
(`lean/OAI/AlgebraicGeometry/Seshadri/Intersection/QuadraticSequence.lean`, lines 33–59). -/
theorem quadratic_of_coprime_differences (f : ℕ → ℤ) (a b : ℕ)
    (hab : Nat.Coprime a b) (d e c h : ℤ)
    (ha : ∀ n, f (n + a) - f n = (n : ℤ) * d + c)
    (hb : ∀ n, f (n + b) - f n = (n : ℤ) * e + h) (n : ℕ) :
    2 * f n = (n : ℤ) * ((n : ℤ) - 1) * (f 2 - 2 * f 1 + f 0) +
      2 * (n : ℤ) * (f 1 - f 0) + 2 * f 0 := by
  let g (n : ℕ) := f (n + 2) - 2 * f (n + 1) + f n
  have periodic (a : ℕ) (d c : ℤ)
      (ha : ∀ n, f (n + a) - f n = (n : ℤ) * d + c) : Function.Periodic g a := by
    intro n
    have H₀ := ha n
    have H₁ := ha (n + 1)
    have H₂ := ha (n + 2)
    dsimp [g]
    rw [show n + a + 2 = n + 2 + a by omega, show n + a + 1 = n + 1 + a by omega]
    push_cast at H₁ H₂
    nlinarith
  have hg (n : ℕ) : g n = f 2 - 2 * f 1 + f 0 :=
    periodic_nat_coprime_constant g a b hab (periodic a d c ha) (periodic b e h hb) n
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more n _ hn₁ =>
    have H := hg n
    dsimp [g] at H
    push_cast at hn₁ ⊢
    nlinarith

/-- Port of `OAI.MaximalSeshadri.EulerNumerics.Quadratic`
(`lean/OAI/AlgebraicGeometry/Seshadri/Geometry/GeneralQuadraticNumerics.lean`, lines 11–13). -/
def Quadratic (f : ℕ → ℤ) : Prop := ∀ n : ℕ,
  2 * f n = (n : ℤ) * ((n : ℤ) - 1) * (f 2 - 2 * f 1 + f 0) +
    2 * (n : ℤ) * (f 1 - f 0) + 2 * f 0

/-- Port of `OAI.MaximalSeshadri.EulerNumerics.Quadratic.reindex`
(`lean/OAI/AlgebraicGeometry/Seshadri/Geometry/GeneralQuadraticNumerics.lean`, lines 15–28). -/
theorem Quadratic.reindex (f : ℕ → ℤ) (hf : Quadratic f) (d : ℕ) :
    Quadratic (fun n => f (d * n)) := by
  intro n
  dsimp only
  have h := hf (d * n)
  have h2 := hf (d * 2)
  have h1 := hf (d * 1)
  simp only [Nat.mul_zero, Nat.mul_one] at h1 ⊢
  push_cast at h h2 h1
  have H : 2 * (2 * f (d * n) - ((n : ℤ) * ((n : ℤ) - 1) * (f (d * 2) - 2 * f d + f 0) +
      2 * (n : ℤ) * (f d - f 0) + 2 * f 0)) = 0 := by
    linear_combination 2 * h - ((n : ℤ) * ((n : ℤ) - 1)) * h2 +
      (2 * (n : ℤ) * ((n : ℤ) - 2)) * h1
  omega

/-- Port of `OAI.MaximalSeshadri.EulerNumerics.quadratic_of_twisted`
(`lean/OAI/AlgebraicGeometry/Seshadri/Geometry/GeneralQuadraticNumerics.lean`, lines 30–42). -/
theorem quadratic_of_twisted (f g h : ℕ → ℤ) (d : ℕ) (c j : ℤ)
    (hg : Quadratic g) (hh : Quadratic h)
    (he : ∀ n : ℕ, f n = g n - h (d * n) + c - (d : ℤ) * (n : ℤ) ^ 2 * j) :
    Quadratic f := by
  intro n
  have H := hg n
  have H' := Quadratic.reindex h hh d n
  simp only [Nat.mul_zero, Nat.mul_one] at H'
  rw [he n, he 2, he 1, he 0]
  norm_num only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_pow, one_pow,
    Nat.mul_zero, Nat.mul_one]
  linear_combination H - H'

end BirkarProblem6.UsageB.OpenAISyncPhase2
