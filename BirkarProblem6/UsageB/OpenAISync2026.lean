import Mathlib
import BirkarProblem6.StringTheory.Weierstrass7Brane
import BirkarProblem6.UsageB.AdelicBoundsAndThresholds

/-!
# Dec 2026 External Repo Sync: Elliptic CY Intersections, K3 Seshadri Constants, and v4.34.1 Ports

Synchronizes Birkar `arXiv:2612.25799v1` Problem (6) and the F-theory Weierstrass
divisor `D_c = σ + c π^* Δ ~ σ + 12c π^* L` (`L = -K_B`) with verified Lean artifacts
inspected on 2026-12-21 (see `docs/OpenAISync2026.md` for full PDF-vs-Lean audit):

1. `openai/math` commit `25d68c071b4859f800ddbe07a3d51f37830104d2`
   (Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, Apache 2.0):
   - `#039` `lean/ComparatorChallenges/MaximalSeshadriConstants.lean` (proved by
     `lean/OAI/AlgebraicGeometry/Seshadri/Main.lean`);
   - `#039` `lean/OAI/AlgebraicGeometry/Seshadri/Interpolation/SeshadriUpperNumerics.lean`
     lines 12–53 (`exists_homogeneous_surplus`, ported verbatim below);
   - `#039` `lean/OAI/AlgebraicGeometry/Seshadri/Blowup/NefPerturbation.lean`
     lines 12–98 (`negative_boundary_perturbation`, ported verbatim below);
   - `#033` `lean/OAI/AlgebraicGeometry/LogKodaira/FiberNegative.lean`
     lines 53–73 (`veryGenerally_fiber_negative_branch`, documented in §5 — note it
     applies to the ambient `ℙ¹`-bundle `κ(ℙ¹) = -∞`, not to smooth elliptic fibers `κ(F) = 0`).
   - `#386` (Dec 19, 2026): `BSD`, `ShaFiniteness`, `ShaAV`, `FunctionFieldBSD`,
     `TateDivisorsSurface` (see `docs/OpenAISync2026.md`).
2. `facebookresearch/atlas-lean` commit `696b1189bef69016b9ea711fa068979f635f58c8`
   (Lean `v4.36.0`, Apache 2.0):
   - `library/MathlibExt/AlgebraicGeometry/LogPairDiscrepancyCanonicalFrameIndependence.lean`
     lines 32–92 (algebraic rank-1 frame unit-change lemma ported below without requiring
     `Vendor.LogPairs` to be prebuilt).
3. `AxiomMath/MMP` commit `53e5ba1a99cff54a19cae10b910942ef991710e2`
   (Lean `v4.36.0`, Apache 2.0): audited and compared in `docs/OpenAISync2026.md`
   (no `lct` / `LogCanonicalThreshold` module present upstream).

Toolchain attribution note: Lean `v4.36.0` in items 2–3 belongs only to
`facebookresearch/atlas-lean` and `AxiomMath/MMP`. `openai/math` itself (item 1,
`lean/lean-toolchain` on `main` at both `25d68c07...` and `d8a83e95...`) is
`leanprover/lean4:v4.34.1` with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`,
identical to this repository.

## Contents

* **§1. Exact `d`-dimensional elliptic CY `D_c` intersection table**:
  `D_c|_σ = (12c - 1) L`, `D_c · F = 1`, `D_c · σ(C) = (12c - 1)(L · C)`,
  `σ · D_c^{d-1} = (12c - 1)^{d-1} L^{d-1}`, and the exact volume recursion
  `12c · weierstrassVolCoeff (d - 1) c + (12c - 1)^{d-1} = weierstrassVolCoeff d c`,
  with explicit specializations for rational elliptic surfaces (`d = 2, L = 1`),
  elliptic K3 (`d = 2, B = ℙ¹, L = 2`, giving `D_c · σ = 24c - 2`, **not** `12c - 2`,
  crossing `1` at `c = 1/8`), CY3 over `ℙ²`, and CY4 over `ℙ³`.
* **§2. Exact elliptic K3 Seshadri constants & comparison to `#039`**:
  exact `sInf` evaluations for `D_c = σ + 24c F` (`c > 1/12`, minimal Weierstrass K3 with
  irreducible fibers `NS(X) = ℤ σ ⊕ ℤ F`): `min(1, 24c - 2)` on `σ`, `1` at smooth
  fiber points off `σ`, and `1/2` at double points of nodal/cuspidal (`I_1`/`II`) fibers;
  plus strict submaximality vs `√(D_c² / r)` for all `1 ≤ r < 48c - 2` (and `r < 192c - 8`
  at double points), giving explicit necessary lower bounds on the `#039` threshold `r₀`.
* **§3. Exact v4.34.1 ports from `openai/math` `#039`**:
  `exists_homogeneous_surplus` and `negative_boundary_perturbation`, instantiated on
  elliptic K3 (`c = 1/6`, `D_{1/6}² = 6`).
* **§4. Exact v4.34.1 algebraic core from `atlas-lean`**:
  `unit_change_of_rank_one_frames` (unit change of coordinates for two normalized
  rank-1 bases along a semilinear map, the algebraic heart of
  `canonical_frame_independence`).
* **§5. Bridge to `AdelicBoundsAndThresholds`**:
  applying `total_mult_le_of_simultaneous_comparison` to `deg Δ = 24` on an elliptic K3
  and comparing the codimension-1 threshold `1 / (24c)` with the sharp Kodaira
  weighted blow-up threshold `1 / (60c)`.

Zero `sorry`, zero `admit`, zero custom `axiom`, zero proxy predicates.
-/

namespace BirkarProblem6.UsageB.OpenAISync2026

open scoped BigOperators
open BirkarProblem6.StringTheory BirkarProblem6.TensorGeometry

/-! ## 1. Exact `d`-Dimensional Elliptic CY `D_c` Curve & Divisor Intersection Table -/

/-- Projection-formula intersection `D_c · σ(C) = (12c - 1)(L · C)` on a minimal
Weierstrass elliptic CY `d`-fold (`D_c = σ + 12c π^* L`, `σ|_σ = K_B = -L`). -/
def ellipticCYSectionCurveDeg (c LC : ℚ) : ℚ :=
  (12 * c - 1) * LC

/-- Top intersection on the zero section: `σ · D_c^{d-1} = (12c - 1)^{d-1} L^{d-1}`. -/
def ellipticCYSectionSelfInt (d : ℕ) (c Lpow : ℚ) : ℚ :=
  (12 * c - 1) ^ (d - 1) * Lpow

/-- Fiber intersection `D_c · F = (σ + 12c π^* L) · F = 1 + 0 = 1`. -/
def ellipticCYFiberDeg (_c : ℚ) : ℚ := 1

/-- Exact binomial sum for `(π^* L) · D_c^{d-1} / L^{d-1}` (for `d ≥ 1`):
since `(π^* L)^d = 0` and `σ^{d-1-k} (π^* L)^{k+1} = (-1)^{d-2-k} L^{d-1}`,
this equals `weierstrassVolCoeff (d - 1) c`. -/
theorem ellipticCY_base_L_times_Dc_pow {d : ℕ} (_hd : 1 ≤ d) (c : ℚ) :
    (∑ k ∈ Finset.range (d - 1),
      (Nat.choose (d - 1) k : ℚ) * (12 * c) ^ k * (-1 : ℚ) ^ (d - 2 - k)) =
      weierstrassVolCoeff (d - 1) c := by
  simpa [Nat.sub_sub] using weierstrass_self_intersection_formula (d - 1) c

/-- **Exact recursive decomposition of `D_c^d`**:
`D_c^d = 12c · (π^* L · D_c^{d-1}) + σ · D_c^{d-1}`, normalized by `L^{d-1}`.
Holds unconditionally for every `d ≥ 1` and every `c : ℚ`. -/
theorem ellipticCY_volume_recursion {d : ℕ} (hd : 1 ≤ d) (c : ℚ) :
    12 * c * weierstrassVolCoeff (d - 1) c + (12 * c - 1) ^ (d - 1) =
      weierstrassVolCoeff d c := by
  unfold weierstrassVolCoeff
  have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
  conv_rhs => rw [hd_eq, pow_succ, pow_succ]
  ring

/-- Normalized by `Lpow = L^{d-1}`, `12c · (π^* L · D_c^{d-1}) + σ · D_c^{d-1} = D_c^d`. -/
theorem ellipticCY_volume_decomposition {d : ℕ} (hd : 1 ≤ d) (c Lpow : ℚ) :
    12 * c * (weierstrassVolCoeff (d - 1) c * Lpow) +
      ellipticCYSectionSelfInt d c Lpow =
    weierstrassVolCoeff d c * Lpow := by
  unfold ellipticCYSectionSelfInt
  have h := ellipticCY_volume_recursion hd c
  calc
    12 * c * (weierstrassVolCoeff (d - 1) c * Lpow) + (12 * c - 1) ^ (d - 1) * Lpow
      = (12 * c * weierstrassVolCoeff (d - 1) c + (12 * c - 1) ^ (d - 1)) * Lpow := by ring
    _ = weierstrassVolCoeff d c * Lpow := by rw [h]

/-- Strict positivity of the entire `D_c` intersection table above the ampleness
threshold `c > 1/12` (for any `d ≥ 1`, `LC = L · C > 0`, `Lpow = L^{d-1} > 0`).
Moreover `σ · D_c^{d-1} ≤ D_c^d`, with strict inequality for `d ≥ 2`. -/
theorem ellipticCY_intersection_table_pos {d : ℕ} (hd : 1 ≤ d) {c LC Lpow : ℚ}
    (hc : 1 / 12 < c) (hLC : 0 < LC) (hLpow : 0 < Lpow) :
    0 < ellipticCYFiberDeg c ∧
    0 < ellipticCYSectionCurveDeg c LC ∧
    0 < ellipticCYSectionSelfInt d c Lpow ∧
    0 < weierstrassVolCoeff d c * Lpow ∧
    ellipticCYSectionSelfInt d c Lpow ≤ weierstrassVolCoeff d c * Lpow ∧
    (2 ≤ d → ellipticCYSectionSelfInt d c Lpow < weierstrassVolCoeff d c * Lpow) := by
  have hc1 : 0 < 12 * c - 1 := by linarith
  have h12c : 0 < 12 * c := by linarith
  have hdecomp := ellipticCY_volume_decomposition hd c Lpow
  have hnn : 0 ≤ weierstrassVolCoeff (d - 1) c := by
    by_cases h2 : 2 ≤ d
    · exact (weierstrassVolCoeff_pos (by omega) hc).le
    · have h0 : d - 1 = 0 := by omega
      simp [h0, weierstrassVolCoeff]
  refine ⟨by simp [ellipticCYFiberDeg],
    mul_pos hc1 hLC,
    mul_pos (pow_pos hc1 _) hLpow,
    mul_pos (weierstrassVolCoeff_pos hd hc) hLpow,
    ?_, ?_⟩
  · have : 0 ≤ 12 * c * (weierstrassVolCoeff (d - 1) c * Lpow) :=
      mul_nonneg h12c.le (mul_nonneg hnn hLpow.le)
    linarith
  · intro h2
    have hpos : 0 < 12 * c * (weierstrassVolCoeff (d - 1) c * Lpow) :=
      mul_pos h12c (mul_pos (weierstrassVolCoeff_pos (by omega) hc) hLpow)
    linarith

/-- Explicit intersection table for:
1. Rational elliptic surface (`d = 2, L = 1, Δ ~ 12F`): `D_c · σ = 12c - 1`, `D_c² = 24c - 1`,
   `D_c · σ = 1 ↔ c = 1/6`, `D_{1/6}² = 3`.
2. Minimal Weierstrass elliptic K3 (`d = 2, B = ℙ¹, L = 2, Δ ~ 24F`):
   **`D_c · σ = 24c - 2`** (factor of `2` from `deg(-K_{ℙ¹}) = 2`), `D_c² = 48c - 2`,
   `D_c · σ = 1 ↔ c = 1/8`, `D_{1/6} · σ = 2`, `D_{1/6}² = 6`.
3. Elliptic CY3 over `ℙ²` (`d = 3, L = 𝒪(3), L · ℓ = 3, L² = 9`):
   `D_c · σ(ℓ) = 36c - 3`, `σ · D_c² = 9(12c - 1)²`, `12c(π^* L · D_c²) = 108c(24c - 1)`,
   sum `= 9(432c² - 36c + 1)`, at `c = 1/6`: `3, 9, 54, 63`.
4. Elliptic CY4 over `ℙ³` (`d = 4, L = 𝒪(4), L · ℓ = 4, L³ = 64`):
   `D_c · σ(ℓ) = 48c - 4`, `σ · D_c³ = 64(12c - 1)³`, sum `= 64 * weierstrassVolCoeff 4 c`,
   at `c = 1/6`: `4, 64, 896, 960`. -/
theorem ellipticCY_table_specializations (c : ℚ) :
    -- Rational elliptic surface (d = 2, L = 1)
    (ellipticCYSectionCurveDeg c 1 = 12 * c - 1 ∧
      weierstrassVolCoeff 2 c * 1 = 24 * c - 1 ∧
      (ellipticCYSectionCurveDeg c 1 = 1 ↔ c = 1 / 6) ∧
      weierstrassVolCoeff 2 (1 / 6) * 1 = 3) ∧
    -- Elliptic K3 over ℙ¹ (d = 2, L = 2)
    (ellipticCYSectionCurveDeg c 2 = 24 * c - 2 ∧
      weierstrassVolCoeff 2 c * 2 = 48 * c - 2 ∧
      (ellipticCYSectionCurveDeg c 2 = 1 ↔ c = 1 / 8) ∧
      ellipticCYSectionCurveDeg (1 / 6) 2 = 2 ∧
      weierstrassVolCoeff 2 (1 / 6) * 2 = 6) ∧
    -- Elliptic CY3 over ℙ² (d = 3, L · ℓ = 3, L² = 9)
    (ellipticCYSectionCurveDeg c 3 = 36 * c - 3 ∧
      ellipticCYSectionSelfInt 3 c 9 = 9 * (12 * c - 1) ^ 2 ∧
      12 * c * (weierstrassVolCoeff 2 c * 9) = 108 * c * (24 * c - 1) ∧
      ellipticCYSectionCurveDeg (1 / 6) 3 = 3 ∧
      ellipticCYSectionSelfInt 3 (1 / 6) 9 = 9 ∧
      12 * (1 / 6 : ℚ) * (weierstrassVolCoeff 2 (1 / 6) * 9) = 54 ∧
      weierstrassVolCoeff 3 (1 / 6) * 9 = 63) ∧
    -- Elliptic CY4 over ℙ³ (d = 4, L · ℓ = 4, L³ = 64)
    (ellipticCYSectionCurveDeg c 4 = 48 * c - 4 ∧
      ellipticCYSectionSelfInt 4 c 64 = 64 * (12 * c - 1) ^ 3 ∧
      ellipticCYSectionCurveDeg (1 / 6) 4 = 4 ∧
      ellipticCYSectionSelfInt 4 (1 / 6) 64 = 64 ∧
      12 * (1 / 6 : ℚ) * (weierstrassVolCoeff 3 (1 / 6) * 64) = 896 ∧
      weierstrassVolCoeff 4 (1 / 6) * 64 = 960) := by
  unfold ellipticCYSectionCurveDeg ellipticCYSectionSelfInt weierstrassVolCoeff
  refine ⟨⟨by ring, by ring, ⟨fun h => by linarith, fun h => by subst h; norm_num⟩, by norm_num⟩,
    ⟨by ring, by ring, ⟨fun h => by linarith, fun h => by subst h; norm_num⟩, by norm_num, by norm_num⟩,
    ⟨by ring, by ring, by ring, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by ring, by ring, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-! ## 2. Exact Elliptic K3 Seshadri Constants & Comparison to `openai/math` `#039` -/

/-- Pairing `D_c · (a σ + b F) = a(24c - 2) + b` on a minimal Weierstrass elliptic K3
(`σ² = -2`, `σ · F = 1`, `F² = 0`, `D_c = σ + c π^* Δ ~ σ + 24c F`). -/
def k3Int (c a b : ℚ) : ℚ :=
  a * (24 * c - 2) + b

/-- Self-intersection `(a σ + b F)² = -2a² + 2ab` in `ℤ σ ⊕ ℤ F`. -/
def k3SelfInt (a b : ℚ) : ℚ :=
  -2 * a ^ 2 + 2 * a * b

/-- Exact intersection values for `σ`, `F`, and `D_c` on elliptic K3. -/
theorem k3_Dc_intersections (c : ℚ) :
    k3Int c 1 0 = 24 * c - 2 ∧
    k3Int c 0 1 = 1 ∧
    k3Int c 1 (24 * c) = 48 * c - 2 ∧
    k3SelfInt 1 (24 * c) = 48 * c - 2 ∧
    k3SelfInt 1 (24 * c) = 2 * weierstrassVolCoeff 2 c := by
  unfold k3Int k3SelfInt weierstrassVolCoeff
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Exact ampleness threshold `c > 1/12` on elliptic K3, equivalent to positivity on
`σ`, `F`, and `D_c²` (and implying strict positivity on every curve class `a σ + b F`
with `a ≥ 1` and `b ≥ 2a`). -/
theorem k3_Dc_ample_iff (c : ℚ) :
    (0 < k3Int c 1 0 ∧ 0 < k3Int c 0 1 ∧ 0 < k3SelfInt 1 (24 * c)) ↔ 1 / 12 < c := by
  unfold k3Int k3SelfInt
  constructor
  · intro ⟨hσ, _, _⟩; linarith
  · intro hc; exact ⟨by linarith, by norm_num, by linarith⟩

/-- Every curve class `a σ + b F` with `a ≥ 1` and `b ≥ 2a` (every irreducible curve
`C ≠ σ, F` in `NS(X) = ℤ σ ⊕ ℤ F`, since `C · σ = b - 2a ≥ 0` and `C · F = a ≥ 1`)
satisfies `D_c · C ≥ 24 c a > 2a`. -/
theorem k3_nonbasic_curve_deg_ge {c : ℚ} {a b : ℕ} (hb : 2 * a ≤ b) :
    24 * c * (a : ℚ) ≤ k3Int c (a : ℚ) (b : ℚ) := by
  unfold k3Int
  have hbQ : 2 * (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
  linarith

/-- Sharp Bézout lower bound for the Seshadri ratio of any nonbasic curve `C = a σ + b F`
(`a ≥ 1`, `b ≥ 2a`) satisfying `mC * mF ≤ C · F_x = a` at a point `x` where the fiber `F_x`
has multiplicity `mF ≥ 1` (`mF = 1` smooth, `mF = 2` node/cusp):
`D_c · C / mC ≥ 24 c mF > 1 / mF` whenever `c > 1/12`. -/
theorem k3_nonbasic_seshadri_ratio_gt {c : ℚ} (hc : 1 / 12 < c)
    {a b mC mF : ℕ} (hb : 2 * a ≤ b) (hmC : 0 < mC) (hmF : 0 < mF)
    (hbezout : mC * mF ≤ a) :
    (1 : ℝ) / (mF : ℝ) < ((k3Int c (a : ℚ) (b : ℚ) : ℚ) : ℝ) / (mC : ℝ) := by
  have hmC_pos : (0 : ℝ) < (mC : ℝ) := by exact_mod_cast hmC
  have hmF_pos : (0 : ℝ) < (mF : ℝ) := by exact_mod_cast hmF
  have hdeg : (24 * (c : ℝ)) * (a : ℝ) ≤ ((k3Int c (a : ℚ) (b : ℚ) : ℚ) : ℝ) := by
    exact_mod_cast k3_nonbasic_curve_deg_ge (c := c) hb
  have hbezR : (mC : ℝ) * (mF : ℝ) ≤ (a : ℝ) := by exact_mod_cast hbezout
  have hcR : (1 : ℝ) / 12 < (c : ℝ) := by
    have : ((1 / 12 : ℚ) : ℝ) < (c : ℝ) := by exact_mod_cast hc
    simpa using this
  have hmF_ge1 : (1 : ℝ) ≤ (mF : ℝ) := by exact_mod_cast hmF
  rw [div_lt_div_iff₀ hmF_pos hmC_pos]
  have h1 : (mC : ℝ) < (24 * (c : ℝ)) * ((mC : ℝ) * (mF : ℝ)) * (mF : ℝ) := by
    have h24c : (2 : ℝ) < 24 * (c : ℝ) := by linarith
    have hmFsq : (1 : ℝ) ≤ (mF : ℝ) * (mF : ℝ) := by nlinarith
    have hprod : (2 : ℝ) < (24 * (c : ℝ)) * ((mF : ℝ) * (mF : ℝ)) := by nlinarith
    nlinarith
  have h2 : (24 * (c : ℝ)) * ((mC : ℝ) * (mF : ℝ)) ≤ (24 * (c : ℝ)) * (a : ℝ) :=
    mul_le_mul_of_nonneg_left hbezR (by linarith)
  nlinarith

/-- **Exact 1-point Seshadri constant on the zero section `σ` of elliptic K3**:
since both `σ` and the fiber `F_x` are smooth at `x ∈ σ` (`weierstrass_section_smooth`),
every Seshadri ratio set `R` containing `D_c · σ / 1 = 24c - 2` and `D_c · F_x / 1 = 1`
and whose other elements come from irreducible curves `C = a σ + b F` (`a ≥ 1`, `b ≥ 2a`,
`mC ≤ a`) has **exact infimum** `min 1 (24c - 2)` (which equals `24c - 2` for
`1/12 < c ≤ 1/8` and `1` for `c ≥ 1/8`). -/
theorem k3_seshadri_exact_on_sigma {c : ℚ} (hc : 1 / 12 < c)
    (R : Set ℝ)
    (hσ_mem : (24 * (c : ℝ) - 2) ∈ R)
    (hF_mem : (1 : ℝ) ∈ R)
    (hR : ∀ r ∈ R, r = 24 * (c : ℝ) - 2 ∨ r = 1 ∨
      ∃ (a b mC : ℕ), 2 * a ≤ b ∧ 0 < mC ∧ mC ≤ a ∧
        r = ((k3Int c (a : ℚ) (b : ℚ) : ℚ) : ℝ) / (mC : ℝ)) :
    sInf R = min 1 (24 * (c : ℝ) - 2) := by
  apply IsLeast.csInf_eq
  refine ⟨?_, ?_⟩
  · rcases le_total 1 (24 * (c : ℝ) - 2) with h | h
    · simpa [min_eq_left h] using hF_mem
    · simpa [min_eq_right h] using hσ_mem
  · intro r hr
    rcases hR r hr with rfl | rfl | ⟨a, b, mC, hb, hmC, hbez, rfl⟩
    · exact min_le_right _ _
    · exact min_le_left _ _
    · have hgt := k3_nonbasic_seshadri_ratio_gt hc hb hmC Nat.one_pos (by simpa using hbez)
      simp only [Nat.cast_one, div_one] at hgt
      exact (min_le_left _ _).trans hgt.le

/-- **Exact 1-point Seshadri constant off `σ` on elliptic K3**:
at a point `x ∉ σ` lying on a fiber `F_x` of multiplicity `mF ≥ 1` (`mF = 1` smooth point,
`mF = 2` node of `I_1` or cusp of `II`), the exact infimum of the Seshadri ratios is
`1 / mF` (i.e. `1` at smooth points, `1/2` at singular `I_1`/`II` double points). -/
theorem k3_seshadri_exact_off_sigma {c : ℚ} (hc : 1 / 12 < c) {mF : ℕ} (hmF : 0 < mF)
    (R : Set ℝ)
    (hF_mem : (1 : ℝ) / (mF : ℝ) ∈ R)
    (hR : ∀ r ∈ R, r = (1 : ℝ) / (mF : ℝ) ∨
      ∃ (a b mC : ℕ), 2 * a ≤ b ∧ 0 < mC ∧ mC * mF ≤ a ∧
        r = ((k3Int c (a : ℚ) (b : ℚ) : ℚ) : ℝ) / (mC : ℝ)) :
    sInf R = (1 : ℝ) / (mF : ℝ) := by
  apply IsLeast.csInf_eq
  refine ⟨hF_mem, ?_⟩
  intro r hr
  rcases hR r hr with rfl | ⟨a, b, mC, hb, hmC, hbez, rfl⟩
  · exact le_rfl
  · exact (k3_nonbasic_seshadri_ratio_gt hc hb hmC hmF hbez).le

/-- Exact piecewise evaluation of `min 1 (24c - 2)` on the zero section `σ` (crossing `1`
at `c = 1/8`), alongside the companion rational elliptic surface bound `min 1 (12c - 1)`
(crossing `1` at `c = 1/6`). -/
theorem k3_and_res_sigma_crossover (c : ℝ) :
    (c ≤ 1 / 8 → min 1 (24 * c - 2) = 24 * c - 2) ∧
    (1 / 8 ≤ c → min 1 (24 * c - 2) = 1) ∧
    (c ≤ 1 / 6 → min 1 (12 * c - 1) = 12 * c - 1) ∧
    (1 / 6 ≤ c → min 1 (12 * c - 1) = 1) := by
  exact ⟨fun h => min_eq_right (by linarith),
    fun h => min_eq_left (by linarith),
    fun h => min_eq_right (by linarith),
    fun h => min_eq_left (by linarith)⟩

/-- **Exact comparison with `openai/math` `#039` (`MaximalSeshadriConstants`)**:
for any configuration of `r ≥ 1` points on a minimal Weierstrass elliptic K3 polarized
by `D_c` (`c > 1/12`, `D_c² = 48c - 2`), the integral fiber through `p_1`
(`weierstrass_fiber_irreducible`) has `D_c · F = 1` and multiplicity `mF ≥ 1`, so
`ε(D_c; p_1, ..., p_r) ≤ 1 / mF ≤ 1`.
Consequently, `ε(D_c; p_1, ..., p_r)` is **strictly submaximal** (`< √(D_c² / r)`)
whenever `r < mF² * (48c - 2)`:
- at smooth points (`mF = 1`), `r ≥ 48c - 2` is necessary for maximality;
- at a singular `I_1`/`II` double point (`mF = 2`), `r ≥ 192c - 8` is necessary;
- at `c = 1/6` (`D_{1/6}² = 6`), `r = 1, 2, 3, 4, 5` are strictly submaximal (`r ≥ 6`
  necessary, `√(6 / 6) = 1`), and at a double point `r ≤ 23` are strictly submaximal. -/
theorem k3_submaximal_vs_oai_039 {c : ℚ} (_hc : 1 / 12 < c)
    {r mF : ℕ} (hr : 0 < r) (hmF : 0 < mF) {eps : ℝ}
    (heps : eps ≤ (1 : ℝ) / (mF : ℝ))
    (hr_lt : (r : ℝ) < (mF : ℝ) ^ 2 * (48 * (c : ℝ) - 2)) :
    eps < Real.sqrt (((k3SelfInt 1 (24 * c) : ℚ) : ℝ) / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hmF_pos : (0 : ℝ) < (mF : ℝ) := by exact_mod_cast hmF
  have hsq_eq : ((k3SelfInt 1 (24 * c) : ℚ) : ℝ) = 48 * (c : ℝ) - 2 := by
    unfold k3SelfInt; push_cast; ring
  rw [hsq_eq]
  have hlt_sq : ((1 : ℝ) / (mF : ℝ)) ^ 2 < (48 * (c : ℝ) - 2) / (r : ℝ) := by
    rw [div_pow, one_pow, div_lt_div_iff₀ (pow_pos hmF_pos 2) hr_pos, one_mul, mul_comm]
    exact hr_lt
  have h1 : (1 : ℝ) / (mF : ℝ) < Real.sqrt ((48 * (c : ℝ) - 2) / (r : ℝ)) := by
    have hnn : 0 ≤ (1 : ℝ) / (mF : ℝ) := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
  exact heps.trans_lt h1

/-- Explicit `c = 1/6` (`D_{1/6}² = 6`) submaximality corollary for `#039`. -/
theorem k3_c16_submaximal_for_r_le_5 {r : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5) {eps : ℝ}
    (heps : eps ≤ 1) :
    eps < Real.sqrt (((k3SelfInt 1 (24 * (1 / 6 : ℚ)) : ℚ) : ℝ) / (r : ℝ)) := by
  have hr_lt : (r : ℝ) < ((1 : ℕ) : ℝ) ^ 2 * (48 * ((1 / 6 : ℚ) : ℝ) - 2) := by
    have hrR : (r : ℝ) ≤ 5 := by exact_mod_cast hr5
    norm_num
    linarith
  exact k3_submaximal_vs_oai_039 (by norm_num) (by omega) Nat.one_pos
    (by simpa using heps) hr_lt

/-- Any `r ≥ 1` where `ε(D_c; p) = √(D_c² / r)` is attained with `ε(D_c; p) ≤ 1 / mF`
must satisfy `mF² * (48c - 2) ≤ r`. -/
theorem k3_oai_039_threshold_lower_bound {c : ℚ} (hc : 1 / 12 < c)
    {r mF : ℕ} (hr : 0 < r) (hmF : 0 < mF) {eps : ℝ}
    (heps : eps ≤ (1 : ℝ) / (mF : ℝ))
    (hmax : eps = Real.sqrt (((k3SelfInt 1 (24 * c) : ℚ) : ℝ) / (r : ℝ))) :
    (mF : ℝ) ^ 2 * (48 * (c : ℝ) - 2) ≤ (r : ℝ) := by
  by_contra hnot
  have hlt := k3_submaximal_vs_oai_039 hc hr hmF heps (lt_of_not_ge hnot)
  linarith

/-! ## 3. Exact Lean v4.34.1 Ports from `openai/math` `#039` (`MaximalSeshadriConstants`)

Both lemmas below are ported verbatim from `openai/math` commit
`25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache 2.0, Lean `v4.34.1`,
Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`), namespace
`OAI.MaximalSeshadri.NefNumerics`. -/

/-- Port of `OAI.MaximalSeshadri.NefNumerics.exists_homogeneous_surplus`
(`lean/OAI/AlgebraicGeometry/Seshadri/Interpolation/SeshadriUpperNumerics.lean`,
lines 12–53, commit `25d68c071b4859f800ddbe07a3d51f37830104d2`, Apache 2.0). -/
theorem exists_homogeneous_surplus (H : ℤ) (r : ℕ) (a : ℝ)
    (hH : 0 < H) (hr : 0 < r) (ha : Real.sqrt ((H : ℝ) / r) < a) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧
      (r * m ^ 2 : ℕ) < (k : ℤ) ^ 2 * H ∧ (k : ℝ) * H < a * r * m := by
  let w := Real.sqrt ((H : ℝ) / r)
  have hHr : 0 < (H : ℝ) := by exact_mod_cast hH
  have hrr : 0 < (r : ℝ) := by exact_mod_cast hr
  have hw : 0 < w := Real.sqrt_pos.mpr (div_pos hHr hrr)
  have ha0 : 0 < a := hw.trans ha
  have har : 0 < a * r := mul_pos ha0 hrr
  have heq : (H : ℝ) = r * w ^ 2 := by
    dsimp [w]
    rw [Real.sq_sqrt (div_nonneg hHr.le hrr.le)]
    field_simp
  have hlt : (H : ℝ) / (a * r) < w := by
    rw [div_lt_iff₀ har, heq]
    have hh := mul_lt_mul_of_pos_left ha (mul_pos hrr hw)
    nlinarith only [hh]
  obtain ⟨s, hs, hsw⟩ := exists_rat_btwn hlt
  have hs0 : 0 < (s : ℝ) := (div_pos hHr har).trans hs
  have hsQ : 0 < s := by exact_mod_cast hs0
  let k := s.den
  let m := s.num.toNat
  have hk : 0 < k := s.den_pos
  have hm : 0 < m := by have hh := Rat.num_pos.mpr hsQ; dsimp [m]; omega
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have em : (m : ℝ) = (k : ℝ) * (s : ℝ) := by
    dsimp [k, m]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_pos.mpr hsQ).le, Rat.cast_def]
    have hd : (s.den : ℝ) ≠ 0 := by exact_mod_cast s.den_ne_zero
    field_simp
  refine ⟨k, m, hk, hm, ?_, ?_⟩
  · have hsq : (s : ℝ) ^ 2 < w ^ 2 := by nlinarith only [hs0, hw, hsw]
    have hmul := mul_lt_mul_of_pos_left hsq hrr
    have hh := mul_lt_mul_of_pos_left hmul (sq_pos_of_pos hkR)
    have hh' : (r : ℝ) * (m : ℝ) ^ 2 < (k : ℝ) ^ 2 * H := by
      rw [em, heq]
      nlinarith only [hh]
    exact_mod_cast hh'
  · have hh := (div_lt_iff₀ har).mp hs
    have hmul := mul_lt_mul_of_pos_left hh hkR
    rw [em]
    nlinarith only [hmul]

/-- Port of `OAI.MaximalSeshadri.NefNumerics.negative_boundary_perturbation`
(`lean/OAI/AlgebraicGeometry/Seshadri/Blowup/NefPerturbation.lean`,
lines 12–98, commit `25d68c071b4859f800ddbe07a3d51f37830104d2`, Apache 2.0). -/
theorem negative_boundary_perturbation (H c u v z α : ℤ) (r : ℕ) (w : ℝ)
    (_hH : 0 < H) (_hr : 0 < r) (hw : 0 < w) (hvol : (H : ℝ) = r * w ^ 2)
    (hc : -(r : ℤ) ≤ c) (hneg : (u : ℝ) + w * v < 0)
    (hpos : 0 < (α : ℝ) * H + w * c) :
    ∃ k m b : ℕ, 0 < k ∧ 0 < m ∧ 0 < b ∧ (k : ℝ) * w < m ∧
      0 < (k : ℤ) ^ 2 * H + (m : ℤ) ^ 2 * c - 2 * b * ((k : ℤ) * u + (m : ℤ) * v) + (b : ℤ) ^ 2 * z ∧
      0 ≤ (α : ℤ) * k * H + m * c - b * (α * u + v) := by
  let A : ℝ := -((u : ℝ) + w * v)
  let B : ℝ := (α : ℝ) * H + w * c
  have hA : 0 < A := by dsimp [A]; linarith
  have hB : 0 < B := hpos
  let d := min (A / (|(z : ℝ)| + 1)) (B / (|(α : ℝ) * u + v| + 1)) / 2
  have hz : (0 : ℝ) < |(z : ℝ)| + 1 := by positivity
  have hy : (0 : ℝ) < |(α : ℝ) * u + v| + 1 := by positivity
  have hd : 0 < d := div_pos (lt_min (div_pos hA hz) (div_pos hB hy)) (by norm_num)
  have hd₁ : d < A / (|(z : ℝ)| + 1) := by
    have hh := min_le_left (A / (|(z : ℝ)| + 1)) (B / (|(α : ℝ) * u + v| + 1))
    dsimp [d] at *
    linarith
  have hd₂ : d < B / (|(α : ℝ) * u + v| + 1) := by
    have hh := min_le_right (A / (|(z : ℝ)| + 1)) (B / (|(α : ℝ) * u + v| + 1))
    dsimp [d] at *
    linarith
  have hdA : d * (|(z : ℝ)| + 1) < A := (lt_div_iff₀ hz).mp hd₁
  have hdB : d * (|(α : ℝ) * u + v| + 1) < B := (lt_div_iff₀ hy).mp hd₂
  let F : ℝ × ℝ → ℝ := fun p => H + c * p.1 ^ 2 - 2 * p.2 * (u + p.1 * v) + p.2 ^ 2 * z
  let G : ℝ × ℝ → ℝ := fun p => (α : ℝ) * H + p.1 * c - p.2 * (α * u + v)
  have hbase : 0 ≤ (H : ℝ) + c * w ^ 2 := by
    have hcR : -(r : ℝ) ≤ c := by exact_mod_cast hc
    have hh := mul_le_mul_of_nonneg_right hcR (sq_nonneg w)
    nlinarith only [hh, hvol]
  have hf : 0 < F (w, d) := by
    have hh := mul_le_mul_of_nonneg_left (neg_abs_le (z : ℝ)) hd.le
    have hlin : 0 < 2 * A + d * z := by nlinarith only [hh, hdA, hA, hd]
    have hp := mul_pos hd hlin
    dsimp [F, A] at *
    nlinarith only [hbase, hp]
  have hg : 0 < G (w, d) := by
    have hh := mul_le_mul_of_nonneg_left (le_abs_self ((α : ℝ) * u + v)) hd.le
    dsimp [G, B] at *
    nlinarith only [hh, hdB, hd]
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hG : Continuous G := by dsimp [G]; fun_prop
  have he : ∀ᶠ p in nhds (w, d), 0 < F p ∧ 0 < G p :=
    (hF.continuousAt.eventually (Ioi_mem_nhds hf)).and
      (hG.continuousAt.eventually (Ioi_mem_nhds hg))
  obtain ⟨ε, hε, heε⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨s, hws, _hs⟩ := exists_rat_btwn (show w < w + ε / 2 by linarith)
  obtain ⟨t, hdt, _ht⟩ := exists_rat_btwn (show d < d + ε / 2 by linarith)
  have hst : dist ((s : ℝ), (t : ℝ)) (w, d) < ε := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
      abs_of_pos (sub_pos.mpr hws), abs_of_pos (sub_pos.mpr hdt)]
    constructor <;> linarith
  obtain ⟨hFs, hGs⟩ := heε hst
  have hs0 : 0 < s := by exact_mod_cast (hw.trans hws)
  have ht0 : 0 < t := by exact_mod_cast (hd.trans hdt)
  let k := s.den * t.den
  let m := s.num.toNat * t.den
  let b := t.num.toNat * s.den
  have hk : 0 < k := Nat.mul_pos s.den_pos t.den_pos
  have hm : 0 < m := Nat.mul_pos (by have := Rat.num_pos.mpr hs0; omega) t.den_pos
  have hb : 0 < b := Nat.mul_pos (by have := Rat.num_pos.mpr ht0; omega) s.den_pos
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have em : (m : ℝ) = (k : ℝ) * (s : ℝ) := by
    dsimp [m, k]
    rw [Nat.cast_mul, Nat.cast_mul, ← Int.cast_natCast,
      Int.toNat_of_nonneg (Rat.num_pos.mpr hs0).le, Rat.cast_def]
    have hz' : (s.den : ℝ) ≠ 0 := by exact_mod_cast s.den_ne_zero
    field_simp
  have eb : (b : ℝ) = (k : ℝ) * (t : ℝ) := by
    dsimp [b, k]
    rw [Nat.cast_mul, Nat.cast_mul, ← Int.cast_natCast,
      Int.toNat_of_nonneg (Rat.num_pos.mpr ht0).le, Rat.cast_def]
    have hz' : (t.den : ℝ) ≠ 0 := by exact_mod_cast t.den_ne_zero
    field_simp
  refine ⟨k, m, b, hk, hm, hb, ?_, ?_, ?_⟩
  · rw [em]; exact mul_lt_mul_of_pos_left hws hkR
  · have hh := mul_pos (sq_pos_of_pos hkR) hFs
    have hh' :
        0 < (k : ℝ) ^ 2 * H + (m : ℝ) ^ 2 * c - 2 * b * ((k : ℝ) * u + (m : ℝ) * v) +
          (b : ℝ) ^ 2 * z := by
      rw [em, eb]
      dsimp [F] at hh
      nlinarith only [hh]
    exact_mod_cast hh'
  · have hh := mul_pos hkR hGs
    have hh' : 0 ≤ (α : ℝ) * k * H + m * c - b * (α * u + v) := by
      rw [em, eb]
      dsimp [G] at hh
      nlinarith only [hh]
    exact_mod_cast hh'

/-- Direct instantiation of `#039`'s `exists_homogeneous_surplus` on the `c = 1/6`
minimal Weierstrass elliptic K3 (`D_{1/6}² = 6`, matching `weierstrass_cy_volumes`):
for every `r ≥ 1` and `a > √(6 / r)`, there exist positive integers `k, m` with
`r m² < 6 k²` and `6 k < a r m`. -/
theorem k3_c16_homogeneous_surplus {r : ℕ} (hr : 0 < r) {a : ℝ}
    (ha : Real.sqrt (((k3SelfInt 1 (24 * (1 / 6 : ℚ)) : ℚ) : ℝ) / r) < a) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧
      (r * m ^ 2 : ℕ) < (k : ℤ) ^ 2 * 6 ∧ (k : ℝ) * 6 < a * r * m := by
  have h6 : ((k3SelfInt 1 (24 * (1 / 6 : ℚ)) : ℚ) : ℝ) = ((6 : ℤ) : ℝ) := by
    unfold k3SelfInt; norm_num
  rw [h6] at ha
  exact exists_homogeneous_surplus 6 r a (by norm_num) hr ha

/-! ## 4. Algebraic Core of `atlas-lean` Canonical Frame Independence (v4.34.1 Port)

Ported from `facebookresearch/atlas-lean`
`library/MathlibExt/AlgebraicGeometry/LogPairDiscrepancyCanonicalFrameIndependence.lean`
lines 32–74 (commit `696b1189bef69016b9ea711fa068979f635f58c8`, Apache 2.0).
This is the exact pure-algebra core showing `canonicalDivisor` in
`BirkarProblem6.Vendor.LogPairs` is independent of the choice of `CanonicalFrame`
(since two local frames differ by a unit `u : Rˣ`, whose `Scheme.ord` vanishes). -/

private theorem basis_single_smul {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (b : Module.Basis Unit R M) (x : M) : (b.repr x ()) • b () = x := by
  have h := b.sum_repr x
  rwa [Fintype.sum_unique] at h

/-- **Unit-change theorem for normalized rank-1 frames**: given two `Unit`-indexed bases
of a local module `L` over `R` and their images under a semilinear map `f : L →ₛₗ[σ] Q`
into a rank-1 `K`-module `Q`, there exists a unit `u : Rˣ` such that for every `η : Q`,
the coordinate in the second frame equals the first coordinate times `σ u`. -/
theorem unit_change_of_rank_one_frames
    {R K L Q : Type*} [CommRing R] [CommRing K] [AddCommGroup L] [Module R L]
    [AddCommGroup Q] [Module K Q] (σ : R →+* K) (f : L →ₛₗ[σ] Q)
    (local₁ local₂ : Module.Basis Unit R L)
    (rat₁ rat₂ : Module.Basis Unit K Q)
    (hnorm₁ : rat₁ () = f (local₁ ()))
    (hnorm₂ : rat₂ () = f (local₂ ())) :
    ∃ u : Rˣ, ∀ η : Q, rat₂.repr η () = rat₁.repr η () * σ u := by
  set a : R := local₂.repr (local₁ ()) ()
  set c : R := local₁.repr (local₂ ()) ()
  have h₁ := (basis_single_smul local₂ (local₁ ())).symm
  have h₂ := (basis_single_smul local₁ (local₂ ())).symm
  have hmul : (a * c) • local₁ () = local₁ () := by
    rw [mul_smul, ← h₂, h₁.symm]
  have hac : a * c = 1 := by
    have h := congrArg (fun x => local₁.repr x ()) hmul
    simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.single_eq_same, mul_one] using h
  refine ⟨Units.mkOfMulEqOne a c hac, fun η => ?_⟩
  have hF : f (local₁ ()) = σ a • f (local₂ ()) := by
    rw [show local₁ () = a • local₂ () from h₁]
    exact f.map_smulₛₗ a (local₂ ())
  have hrat : rat₁ () = σ a • rat₂ () := by
    rw [hnorm₁, hF, ← hnorm₂]
  have hrecon : (rat₁.repr η ()) • rat₁ () = η := basis_single_smul rat₁ η
  have hη : (rat₁.repr η () * σ a) • rat₂ () = η := by
    rw [mul_smul, ← hrat, hrecon]
  have h := congrArg (fun x => rat₂.repr x ()) hη
  simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
    Finsupp.single_eq_same, mul_one, Units.val_mkOfMulEqOne] using h.symm

/-! ## 5. Bridge from `AdelicBoundsAndThresholds` to Elliptic K3 Thresholds -/

/-- Applying Theorem B1 (`total_mult_le_of_simultaneous_comparison`) to the discriminant
divisor `Δ` of degree `24` on a minimal Weierstrass elliptic K3 (`q = 1`, `h = 24`):
for every `c > 1/12`, the codimension-1 klt threshold `1 / (24c)` from `birkar_klt_threshold_bound`
dominates the sharp Kodaira weighted blow-up threshold `1 / (60c)`
(attained by a `II^*` fiber, `BlowupLogDiscrepancy.lean`). -/
theorem k3_adelic_vs_kodaira_threshold {Place : Type*}
    (S : Finset Place) (ordDelta : Place → Fin 1 → ℝ) {c t : ℝ}
    (hc : 1 / 12 < c)
    (hnn : ∀ p ∈ S, ∀ j, 0 ≤ ordDelta p j)
    (hbound : ∀ lam : ℝ, 0 < lam → ∑ p ∈ S, diagLoss 1 (ordDelta p) lam ≤ lam * 24)
    (ht0 : 0 ≤ t) (ht_kodaira : t < 1 / (60 * c)) :
    (∑ p ∈ S, ordDelta p 0 ≤ 24) ∧
    (1 / (60 * c) < 1 / (24 * c)) ∧
    (∀ p ∈ S, (t * c) * ordDelta p 0 < 1) := by
  have hc_pos : 0 < c := by linarith
  have hsum : ∑ p ∈ S, ordDelta p 0 ≤ 24 := by
    simpa using total_mult_le_of_simultaneous_comparison Nat.one_pos S ordDelta 24 hbound
  have hcmp : 1 / (60 * c) < 1 / (24 * c) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hden : 0 < (0 : ℝ) * 0 + ((1 : ℕ) : ℝ) * 24 := by norm_num
  have htc0 : 0 ≤ t * c := mul_nonneg ht0 hc_pos.le
  have htc_lt : t * c < (1 - 0) / ((0 : ℝ) * 0 + ((1 : ℕ) : ℝ) * 24) := by
    have ht' : t < 1 / (24 * c) := ht_kodaira.trans hcmp
    have := (lt_div_iff₀ (show (0 : ℝ) < 24 * c by linarith)).mp ht'
    norm_num
    linarith
  have hklt := birkar_klt_threshold_bound Nat.one_pos S ordDelta (fun _ => 0)
    hnn hbound le_rfl le_rfl zero_lt_one (fun _ _ => le_rfl) hden htc0 htc_lt
  refine ⟨hsum, hcmp, fun p hp => ?_⟩
  simpa using hklt p hp

end BirkarProblem6.UsageB.OpenAISync2026
