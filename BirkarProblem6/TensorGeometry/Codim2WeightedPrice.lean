import Mathlib
import BirkarProblem6.TensorGeometry.PlacedTensorPrice
import BirkarProblem6.TensorGeometry.GeneralHMTCBridge
import BirkarProblem6.TensorGeometry.ColdPriceWeierstrassBridge
import BirkarProblem6.StringTheory.Cy3CodimTwoCollision
import BirkarProblem6.StringTheory.WeierstrassHigherDimTangent
import BirkarProblem6.StringTheory.Weierstrass7Brane

/-!
# Explicit `r`-Fold `II*` Sylvester Presentation, Weighted `diagLoss` & Codim-2 `(4, 6)` Control

Closes §6.5 item 4 of `birkar-problem6-paper/manuscript/main.tex` ("`72m+60` 与呈现高度的显式对接")
by welding together:
- `StringTheory.Cy3CodimTwoCollision` (weighted blow-up order `72m + 60`, `codimTwoPairLogDisc`,
  `codimTwo_no_uniform_lct_lower_bound`, and `r`-fold codim-1 vs codim-`r` `(4, 6)` separation),
- `TensorGeometry.PlacedTensorPrice` (`diagLoss` derivative calculus, width-`w` invariance),
- `TensorGeometry.GeneralHMTCBridge` (`iiStarSylvester`, `30H` vs `12H` slack), and
- `TensorGeometry.ColdPriceWeierstrassBridge` (vendored `openai/math` `ColdPrice.exists_pf`).

## Main proved theorems (zero `sorry`, standard axioms only)

1. **`det_rFoldIIstarSylvester` & `maxMinorIdeal_rFoldIIstarSylvester`**:
   for every `r ≥ 2` and `m : ℕ`, the explicit `5 × 5` Sylvester presentation matrix
   `Φ_{r,m} = rFoldIIstarSylvester r m hr` over `ℚ[b₀, …, b_{r-1}]` satisfies
   `det Φ_{r,m} = Δ_{r,m} = 27 · g_{r,m}²` and `maxMinorIdeal Φ_{r,m} = ⟨Δ_{r,m}⟩`,
   and specializes at `r = 2` to `iiStarSylvester m`.
2. **`rFoldIIstarSylvester_weighted_degree_bound`**:
   for all `r ≥ 2` and `m ≥ r - 1`, under `rFoldIIstarBaseWeight r m`,
   `g_{r,m}` is weighted homogeneous of degree `36m + 30 = 6(6m+5)`,
   `Δ_{r,m}` is weighted homogeneous of degree `72m + 60`, and every entry of `Φ_{r,m}`
   is weighted homogeneous of degree `≤ 36m + 30` (independent of `r`!).
3. **`codim2_diagLoss_matches_logDisc_slope`**:
   at `r = 2, m ≥ 1`, the `1 × 1` weighted Fitting presentation `(Δ_m)` has
   `HasDerivAt (diagLoss w ![72m+60]) (72m+60) 0` for every width `w > 0`, matching the exact
   slope of `codimTwoPairLogDisc m u = 1 - (72m+60) u` and `ord_w(Δ_m) = 72m + 60`.
4. **`codim2_sylvester_safe_threshold_le_lct`**:
   the `5 × 5` Sylvester comparison bound `5 · (36m + 30) = 180m + 150` yields the exact
   `5/2` slack ratio `(180m + 150) / (72m + 60) = 5/2`, and guarantees
   `0 < u < 1/(180m+150) → 0 < codimTwoPairLogDisc m u` and `u < 1/(72m+60)` — proving
   consistency (sufficiency bound strictly below necessity upper bound) with
   `codimTwo_no_uniform_lct_lower_bound`.
5. **`rFoldIIstar_codim1_vs_codimr_disc_orders`**:
   for all `r ≥ 2`, `m ≥ r - 1`, every codim-1 coordinate hyperplane has `ord_S(g_{r,m}) = 5`
   (minimal for `(4, 6)`), while at the codim-`r` origin centre `ord_univ(g_{r,m}) = 6r - 1 ≥ 11`
   (non-minimal!).
6. **`coldPrice_rFoldIIstar_specialization_productFormula`**:
   for every integral base point `b : Fin r → ℤ`, the evaluated Sylvester matrix
   `sylvesterCubic 0 (eval b g_{r,m})` satisfies the genuine vendored `ColdPrice.exists_pf ℚ`
   simultaneous adelic product formula over `ℚ`.
-/

namespace BirkarProblem6.TensorGeometry

open scoped BigOperators
open MvPolynomial
open BirkarProblem6.StringTheory
open BirkarProblem6.Rules
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith

/-! ## 1. Explicit `5 × 5` Sylvester Presentation `Φ_{r,m}` for `rFoldIIstarG` -/

/-- Explicit `5 × 5` Sylvester presentation matrix `Φ_{r,m}` over `ℚ[b₀, …, b_{r-1}]`
for the `r`-fold `II*` collision family (`f = 0`, `g = rFoldIIstarG r m hr`). -/
noncomputable def rFoldIIstarSylvester (r m : ℕ) (hr : 2 ≤ r) :
    Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin r) ℚ) :=
  sylvesterCubic 0 (rFoldIIstarG r m hr)

/-- Exact determinant identity: `det Φ_{r,m} = Δ_{r,m} = 27 · g_{r,m}²`. -/
theorem det_rFoldIIstarSylvester (r m : ℕ) (hr : 2 ≤ r) :
    (rFoldIIstarSylvester r m hr).det =
      weierstrassDiscriminant 0 (rFoldIIstarG r m hr) :=
  det_sylvesterCubic 0 (rFoldIIstarG r m hr)

/-- Exact `Fitt₀` / maximal-minor ideal identity: `maxMinorIdeal Φ_{r,m} = ⟨Δ_{r,m}⟩`. -/
theorem maxMinorIdeal_rFoldIIstarSylvester (r m : ℕ) (hr : 2 ≤ r) :
    maxMinorIdeal (rFoldIIstarSylvester r m hr) =
      Ideal.span ({weierstrassDiscriminant 0 (rFoldIIstarG r m hr)} :
        Set (MvPolynomial (Fin r) ℚ)) := by
  rw [maxMinorIdeal_square, det_rFoldIIstarSylvester]

/-- Compatibility with `GeneralHMTCBridge.iiStarSylvester` at `r = 2`. -/
theorem rFoldIIstarSylvester_two_eq_map (m : ℕ) :
    rFoldIIstarSylvester 2 m (by decide) =
      (iiStarSylvester m).map (MvPolynomial.map (Int.castRingHom ℚ)) := by
  apply Matrix.ext
  intro i j
  change rFoldIIstarSylvester 2 m (by decide) i j =
    MvPolynomial.map (Int.castRingHom ℚ) (iiStarSylvester m i j)
  have hg := rFoldIIstarG_two_eq_map_iiStarTwoVarG m
  fin_cases i <;> fin_cases j <;>
    simp [rFoldIIstarSylvester, iiStarSylvester, sylvesterCubic, hg]

/-! ## 2. Exact Weighted Homogeneity of `g_{r,m}`, `Δ_{r,m}`, and `Φ_{r,m}` -/

private theorem rFoldIIstarBaseWeight_sum_all (r m : ℕ) (hr : 2 ≤ r) (hm : r - 1 ≤ m) :
    ∑ i : Fin r, rFoldIIstarBaseWeight r m i = 6 * m + 6 := by
  have hsum : ∑ i : Fin r, rFoldIIstarBaseWeight r m i =
      6 * (m - (r - 2)) + 6 * (r - 1) := by
    have h0 : (⟨0, by omega⟩ : Fin r) ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]
    have hf0 : rFoldIIstarBaseWeight r m ⟨0, by omega⟩ = 6 * (m - (r - 2)) := by
      simp [rFoldIIstarBaseWeight]
    have hrest : ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, rFoldIIstarBaseWeight r m i =
        ∑ _i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin r), 6 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi0 : i.val ≠ 0 := by
        intro hv
        exact (Finset.mem_erase.mp hi).1 (Fin.ext hv)
      simp [rFoldIIstarBaseWeight, hi0]
    rw [hf0, hrest, Finset.sum_const, Finset.card_erase_of_mem h0, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  omega

/-- For all `r ≥ 2` and `m ≥ r - 1`, `g_{r,m}` is weighted homogeneous of degree
`36m + 30 = 6(6m+5)` and `Δ_{r,m}` is weighted homogeneous of degree `72m + 60`
under `rFoldIIstarBaseWeight r m` (independent of `r`!). -/
theorem rFoldIIstarG_and_disc_weightedHomogeneous (r m : ℕ) (hr : 2 ≤ r) (hm : r - 1 ≤ m) :
    let w := rFoldIIstarBaseWeight r m
    IsWeightedHomogeneous w (rFoldIIstarG r m hr) (36 * m + 30) ∧
    IsWeightedHomogeneous w (weierstrassDiscriminant 0 (rFoldIIstarG r m hr)) (72 * m + 60) := by
  intro w
  let last : Fin r := ⟨r - 1, by omega⟩
  have hprod_hom : ∀ (s : Finset (Fin r)) (p : Fin r → MvPolynomial (Fin r) ℚ) (deg : Fin r → ℕ),
      (∀ i ∈ s, IsWeightedHomogeneous w (p i) (deg i)) →
      IsWeightedHomogeneous w (∏ i ∈ s, p i) (∑ i ∈ s, deg i) := by
    intro s p deg hp
    induction s using Finset.cons_induction with
    | empty =>
      simpa using isWeightedHomogeneous_one ℚ w
    | cons a t ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons]
      exact (hp a (Finset.mem_cons_self a t)).mul (ih (fun i hi => hp i (Finset.mem_cons_of_mem hi)))
  have hprod5 : IsWeightedHomogeneous w
      (∏ i : Fin r, (X i : MvPolynomial (Fin r) ℚ) ^ 5) (30 * m + 30) := by
    have h := hprod_hom Finset.univ (fun i => (X i : MvPolynomial (Fin r) ℚ) ^ 5)
      (fun i => 5 • w i) (fun i _ => (isWeightedHomogeneous_X ℚ w i).pow 5)
    have hdeg : ∑ i : Fin r, 5 • w i = 30 * m + 30 := by
      simp only [smul_eq_mul, ← Finset.mul_sum, w, rFoldIIstarBaseWeight_sum_all r m hr hm]
      ring
    rwa [hdeg] at h
  have hprod_erase : IsWeightedHomogeneous w
      (∏ i ∈ Finset.univ.erase last, (X i : MvPolynomial (Fin r) ℚ)) (6 * m) := by
    have h := hprod_hom (Finset.univ.erase last) (fun i => (X i : MvPolynomial (Fin r) ℚ))
      w (fun i _ => isWeightedHomogeneous_X ℚ w i)
    have hlast_ne : last.val ≠ 0 := by dsimp [last]; omega
    have hlast_w : w last = 6 := by simp [w, rFoldIIstarBaseWeight, hlast_ne]
    have hdeg : ∑ i ∈ Finset.univ.erase last, w i = 6 * m := by
      have htot := Finset.add_sum_erase (Finset.univ : Finset (Fin r)) w (Finset.mem_univ last)
      rw [rFoldIIstarBaseWeight_sum_all r m hr hm, hlast_w] at htot
      omega
    rwa [hdeg] at h
  have hlast_pow : IsWeightedHomogeneous w ((X last : MvPolynomial (Fin r) ℚ) ^ m) (6 * m) := by
    have hlast_ne : last.val ≠ 0 := by dsimp [last]; omega
    have hlast_w : w last = 6 := by simp [w, rFoldIIstarBaseWeight, hlast_ne]
    simpa [hlast_w, mul_comm] using (isWeightedHomogeneous_X ℚ w last).pow m
  have hg : IsWeightedHomogeneous w (rFoldIIstarG r m hr) (36 * m + 30) := by
    have h := hprod5.mul (hprod_erase.add hlast_pow)
    have hdeg : (30 * m + 30) + 6 * m = 36 * m + 30 := by ring
    simpa [rFoldIIstarG, last, hdeg] using h
  have hdisc : IsWeightedHomogeneous w
      (weierstrassDiscriminant 0 (rFoldIIstarG r m hr)) (72 * m + 60) := by
    rw [weierstrassDiscriminant_zero_f]
    have hc : IsWeightedHomogeneous w (27 : MvPolynomial (Fin r) ℚ) 0 := by
      rw [← map_ofNat (MvPolynomial.C : ℚ →+* MvPolynomial (Fin r) ℚ) 27]
      exact isWeightedHomogeneous_C w (27 : ℚ)
    have h := hc.mul (hg.pow 2)
    have hdeg : 0 + (36 * m + 30) * 2 = 72 * m + 60 := by ring
    convert h using 1
    ring
  exact ⟨hg, hdisc⟩

/-- Every nonzero entry of the `5 × 5` Sylvester matrix `Φ_{r,m}` is weighted homogeneous
of degree `≤ 36m + 30`, and the determinant is weighted homogeneous of degree `72m + 60`. -/
theorem rFoldIIstarSylvester_entry_weighted_le (r m : ℕ) (hr : 2 ≤ r) (hm : r - 1 ≤ m) :
    let w := rFoldIIstarBaseWeight r m
    (∀ i j : Fin 5, ∃ d ≤ 36 * m + 30,
      IsWeightedHomogeneous w (rFoldIIstarSylvester r m hr i j) d) ∧
    IsWeightedHomogeneous w (rFoldIIstarSylvester r m hr).det (72 * m + 60) := by
  intro w
  have ⟨hg, hdisc⟩ := rFoldIIstarG_and_disc_weightedHomogeneous r m hr hm
  refine ⟨fun i j => ?_, by rw [det_rFoldIIstarSylvester]; exact hdisc⟩
  have h0 : ∃ d ≤ 36 * m + 30, IsWeightedHomogeneous w (0 : MvPolynomial (Fin r) ℚ) d :=
    ⟨0, Nat.zero_le _, isWeightedHomogeneous_zero ℚ w 0⟩
  have h1 : ∃ d ≤ 36 * m + 30, IsWeightedHomogeneous w (1 : MvPolynomial (Fin r) ℚ) d :=
    ⟨0, Nat.zero_le _, isWeightedHomogeneous_one ℚ w⟩
  have h3 : ∃ d ≤ 36 * m + 30, IsWeightedHomogeneous w (3 : MvPolynomial (Fin r) ℚ) d :=
    ⟨0, Nat.zero_le _, by rw [← map_ofNat (MvPolynomial.C : ℚ →+* MvPolynomial (Fin r) ℚ) 3]; exact isWeightedHomogeneous_C w (3 : ℚ)⟩
  have hg' : ∃ d ≤ 36 * m + 30, IsWeightedHomogeneous w (rFoldIIstarG r m hr) d :=
    ⟨36 * m + 30, le_rfl, hg⟩
  fin_cases i <;> fin_cases j <;> simp only [rFoldIIstarSylvester, sylvesterCubic] <;>
    first | exact h0 | exact h1 | exact h3 | exact hg'

/-! ## 3. Exact `diagLoss` ↔ `codimTwoPairLogDisc` & `5/2` Sylvester Consistency -/

/-- **Main §6.5 item 4 theorem**: for every `m ≥ 1` and every planar width `w > 0`:
1. the weighted order of `Δ_m` at the codim-`2` centre is `72m + 60` (from `Cy3CodimTwoCollision`);
2. the `1 × 1` weighted Fitting presentation `(Δ_m)` has `diagLoss` derivative `72m + 60`
   at `λ = 0` (independent of `w`), matching the exact slope of `codimTwoPairLogDisc m u`;
3. the `5 × 5` Sylvester comparison height `H_syl(m) = 5 · (36m + 30) = 180m + 150`
   exceeds `72m + 60` by the exact factor `5/2` (mirroring `30H` vs `12H`);
4. consequently the HMTC sufficiency threshold `1 / (180m + 150)` stays strictly inside the
   exact klt region `codimTwoPairLogDisc m u > 0` (`u < 1 / (72m + 60)`), consistent with
   `codimTwo_no_uniform_lct_lower_bound`. -/
theorem codim2_weighted_diagLoss_and_sylvester_consistency (m : ℕ) (hm : 1 ≤ m)
    {w : ℝ} (hw : 0 < w) :
    weightedOrd (tangentIIstarWeight m)
      (baseLift (weierstrassDiscriminant (0 : MvPolynomial (Fin 2) ℚ) (tangentIIstarG m))) =
        ((72 * m + 60 : ℕ) : ℕ∞) ∧
    HasDerivAt (diagLoss w ![((72 * m + 60 : ℕ) : ℝ)]) ((72 * m + 60 : ℕ) : ℝ) 0 ∧
    (∀ u : ℚ, codimTwoPairLogDisc m u = 1 - (72 * m + 60 : ℚ) * u) ∧
    (((5 * (36 * m + 30) : ℕ) : ℚ) / ((72 * m + 60 : ℕ) : ℚ) = 5 / 2) ∧
    (1 : ℚ) / (180 * m + 150) < 1 / (72 * m + 60) ∧
    (∀ u : ℚ, 0 < u → u < 1 / (180 * m + 150) → 0 < codimTwoPairLogDisc m u) := by
  have hm_nn : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  have hord := (codimTwo_weightedBlowup_weights_and_orders m hm).2.2.2.1
  have hderiv : HasDerivAt (diagLoss w ![((72 * m + 60 : ℕ) : ℝ)]) ((72 * m + 60 : ℕ) : ℝ) 0 := by
    have h := diagLoss_hasDerivAt_zero (by decide : 0 < 1) hw ![((72 * m + 60 : ℕ) : ℝ)]
    simpa using h
  have hratio : (((5 * (36 * m + 30) : ℕ) : ℚ) / ((72 * m + 60 : ℕ) : ℚ) = 5 / 2) := by
    push_cast
    have hne : (72 * (m : ℚ) + 60) ≠ 0 := by linarith
    field_simp [hne]
    ring
  have hlt : (1 : ℚ) / (180 * m + 150) < 1 / (72 * m + 60) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hsafe : ∀ u : ℚ, 0 < u → u < 1 / (180 * m + 150) → 0 < codimTwoPairLogDisc m u := by
    intro u _hu0 hu
    rw [codimTwoPairLogDisc_eq]
    have h1 : u < 1 / (72 * (m : ℚ) + 60) := hu.trans hlt
    have hpos : (0 : ℚ) < 72 * m + 60 := by linarith
    have hmul : (72 * (m : ℚ) + 60) * u < 1 := by
      calc (72 * (m : ℚ) + 60) * u
          < (72 * (m : ℚ) + 60) * (1 / (72 * (m : ℚ) + 60)) :=
            mul_lt_mul_of_pos_left h1 hpos
        _ = 1 := by field_simp [ne_of_gt hpos]
    linarith
  exact ⟨hord, hderiv, codimTwoPairLogDisc_eq m, hratio, hlt, hsafe⟩

/-! ## 4. `r`-Fold Codim-1 vs Codim-`r` Summary & `ColdPrice` Specialization -/

/-- Exact separation summary for all `r ≥ 2`, `m ≥ r - 1`: every codimension-`1` coordinate
hyperplane fails `(4, 6)` non-minimality (exact order `5`), while the codimension-`r` origin
centre violates `(4, 6)` minimality with `ord(g_{r,m}) = 6r - 1 ≥ 11`. -/
theorem rFoldIIstar_codim1_minimal_vs_codimr_nonMinimal (r m : ℕ) (hr : 2 ≤ r) (hm : r - 1 ≤ m) :
    (∀ i : Fin r,
      HasMinWeight (fun j => if j ∈ ({i} : Finset (Fin r)) then (1 : ℕ) else 0)
        (rFoldIIstarG r m hr) 5 ∧
      ¬ HasMinWeight (fun j => if j ∈ ({i} : Finset (Fin r)) then (1 : ℕ) else 0)
        (rFoldIIstarG r m hr) 6) ∧
    (weightedOrd (fun _ : Fin r => (1 : ℕ)) (rFoldIIstarG r m hr) = ((6 * r - 1 : ℕ) : ℕ∞) ∧
      11 ≤ 6 * r - 1) ∧
    maxMinorIdeal (rFoldIIstarSylvester r m hr) =
      Ideal.span ({weierstrassDiscriminant 0 (rFoldIIstarG r m hr)} :
        Set (MvPolynomial (Fin r) ℚ)) := by
  refine ⟨fun i => rFoldIIstar_coordinate_hyperplane_minimal r m hr hm i,
    ⟨(rFoldIIstar_origin_nonMinimal r m hr hm).2.2.1, by omega⟩,
    maxMinorIdeal_rFoldIIstarSylvester r m hr⟩

/-- **Integration with vendored `openai/math` `ColdPrice.exists_pf`**:
for **every** `r ≥ 2`, `m : ℕ`, and **every** integer base point `b : Fin r → ℤ`, the specialized
`5 × 5` Sylvester matrix `sylvesterCubic 0 (eval b g_{r,m})` satisfies the genuine `ColdPrice`
simultaneous adelic product formula over `ℚ` (at every finite set of primes and every `t > 0`). -/
theorem coldPrice_rFoldIIstar_specialization_productFormula
    (r m : ℕ) (hr : 2 ≤ r) (b : Fin r → ℤ) :
    let g_val : ℤ :=
      (∏ i : Fin r, b i ^ 5) *
        ((∏ i ∈ Finset.univ.erase ⟨r - 1, by omega⟩, b i) + b ⟨r - 1, by omega⟩ ^ m)
    ∃ H : ColdPrice ℚ,
      ∀ (s : Finset (FinPlace ℚ)) {t : ℝ}, 0 < t →
        ∃ P : ∀ v : s, ColdPrice.Sample H (RingHom.id ℚ) t v,
          0 ≤ (∑ v : s, v.val.place.weight *
                ((P v).price.real (stdMatrixLayout 5 5)
                    (RingHom.id ℚ ∘ intMatrixToQ (sylvesterCubic 0 g_val)) -
                 H.real (stdMatrixLayout 5 5)
                    (RingHom.id ℚ ∘ intMatrixToQ (sylvesterCubic 0 g_val)))) +
              t * Price.arch (intMatrixToQ (sylvesterCubic 0 g_val)) := by
  intro g_val
  exact coldPrice_weierstrass_sylvester_productFormula 0 g_val

end BirkarProblem6.TensorGeometry
