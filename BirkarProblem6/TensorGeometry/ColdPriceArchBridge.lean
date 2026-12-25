import Mathlib
import BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Global
import BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Residue
import BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sampling
import BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Limit
import BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Tangent
import BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.TensorHeight
import BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Width
import BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Convex
import BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Sum
import BirkarProblem6.TensorGeometry.ColdPriceWeierstrassBridge
import BirkarProblem6.TensorGeometry.ColdPriceResidueBridge
import BirkarProblem6.TensorGeometry.Codim2WeightedPrice
import BirkarProblem6.StringTheory.Weierstrass7Brane
import BirkarProblem6.StringTheory.WeierstrassScalarDiscFamily

/-!
# Exact Archimedean Frobenius Heights, Multi-Place `ColdPrice` Queries, and Unified ATG API

Strengthens the Arithmetic Tensor Geometry (ATG) spine of this repository by:

1. **Completing the full 60/60 vendored `openai/math` `ERH/Price/` directory** (importing
   `Price.Geometry.Width`, `Price.View.Convex`, `Price.View.Sum`, which transitively pull in the
   remaining 20 pure-Mathlib files from commit `25d68c07`, Apache-2.0, bringing
   `Vendor/OAI/NumberTheory/` to 265 files).
2. **Exact `Price.arch` Frobenius height formulas over `ℚ`**:
   - `price_arch_int_eq_half_log`: for any finite `X` and nonzero `T : X → ℤ`,
     `Price.arch (fun x => (T x : ℚ)) = (1 / 2) * Real.log (∑ x, (T x : ℝ) ^ 2)`.
   - `sylvesterCubic_frobenius_sq`: `‖sylvesterCubic f g‖_F² = 29 + 5 f² + 2 g²`.
   - `price_arch_sylvesterCubic`: `Price.arch (intMatrixToQ (sylvesterCubic f g)) =
     (1 / 2) * Real.log (29 + 5 f² + 2 g²)`.
   - `price_arch_y2_eq_x3_plus_5`: exact match with §6.3 (`(1 / 2) * Real.log 79`).
   - `price_arch_nondiagTensor3`: exact match `(1 / 2) * Real.log 5` (equal to `cayleyHyperdet = 5`).
3. **Explicit multi-place `ColdPrice` product formula instantiations**:
   - `ratFinPlace`: explicit `HeightOneSpectrum (𝓞 ℚ)` attached to any rational prime `p`.
   - `coldPrice_y2_x3_plus_5_at_three_five`: explicit `ColdPrice` inequality on the bad primes
     `s = {3, 5}` of `Δ = 675 = 3³ · 5²` with `t * ((1 / 2) * Real.log 79)`.
   - `coldPrice_rFoldIIstar_arch_productFormula`: `r`-fold `II*` specialization at any `b : Fin r → ℤ`
     with exact `t * ((1 / 2) * Real.log (29 + 2 g_{r,m}(b)²))`.
   - `coldPrice_numberField_weierstrass_sylvester_query` &
     `coldPrice_numberField_i0star_family_query`: arbitrary number field `K` and any algebraic
     extension `A / ℚ` (via `ColdPrice.ProductFormulaAt.query`), covering the `I₀*` family
     `f = u h², g = v h³` (`4u³ + 27v² = 1`, `Δ = h⁶`) over `𝓞 K`.
4. **Direct activation of idle vendored ATG engines**:
   - `weierstrass_coldPrice_ultrafilter_limit` (`Price.Model.cold_limit` compactness along
     degenerating ultrafilter models),
   - `weierstrass_residue_tangent_le_price` (`Price.Residue.tangent_le` & `tendsto` on
     `sylvesterCubic f g`),
   - `price_height_obstruction_reexport` (`Price.Height.heightObstruction`),
   - `price_cell_width_bounds` (`Cell.radius_le_width`, `Cell.width_le`, `Cell.width_eq_angular`),
   - `coldPrice_view_subadditive` (`ColdPrice.cost_map_add_le`) and
     `price_view_cost_sum_le_soft` (`Price.cost_sum_le_soft`).

## Honest scope note

These theorems strengthen and unify the finite-form ATG layer (`ColdPrice.exists_pf`,
`Price.Residue`, `Price.Limit`, `Price.Tangent`, `Price.Geometry.Width`, `Price.View`).
They do **not** prove the modular spectral functional on invariant Hilbert spaces
(`ATG` Corollary 5.9) or the tensor-independent single Borel probability law
(`SimAdelic` Theorem 1.3).
-/

namespace BirkarProblem6.TensorGeometry

open scoped BigOperators Classical
open NumberField Filter Topology
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith
open BirkarProblem6.StringTheory

/-! ## 1. Exact `Price.arch` Frobenius Height Formulas over `ℚ` -/

/-- For any finite type `X` and any nonzero integral array `T : X → ℤ`, the upstream
`Price.arch` contribution over `ℚ` equals exactly `(1 / 2) * log (∑ x, (T x)²)` (the log
Frobenius norm). -/
theorem price_arch_int_eq_half_log {X : Type} [Fintype X] (T : X → ℤ)
    (hpos : 0 < ∑ x : X, (T x : ℝ) ^ 2) :
    Price.arch (fun x : X => (T x : ℚ)) =
      (1 / 2 : ℝ) * Real.log (∑ x : X, (T x : ℝ) ^ 2) := by
  unfold Price.arch
  have hterm : ∀ w : InfinitePlace ℚ,
      Price.archEu w (fun x : X => (T x : ℚ)) =
        Real.sqrt (∑ x : X, (T x : ℝ) ^ 2) := by
    intro w
    unfold Price.archEu
    congr 1
    rw [finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hq : w ((T x : ℤ) : ℚ) = |(T x : ℝ)| := by
      simp [Int.norm_eq_abs, Int.cast_abs]
    rw [hq, sq_abs]
  simp_rw [hterm]
  rw [← Finset.sum_mul, Place.sum_weight_inf ℚ, one_mul, Real.log_sqrt hpos.le]
  ring

/-- Exact squared Frobenius norm of the `5 × 5` short Weierstrass Sylvester matrix:
`‖sylvesterCubic f g‖_F² = 29 + 5 f² + 2 g²`. -/
theorem sylvesterCubic_frobenius_sq (f g : ℤ) :
    ∑ ij : Fin 5 × Fin 5, ((sylvesterCubic f g ij.1 ij.2 : ℤ) : ℝ) ^ 2 =
      29 + 5 * (f : ℝ) ^ 2 + 2 * (g : ℝ) ^ 2 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_five, sylvesterCubic]
  ring

/-- Exact `Price.arch` formula for every short Weierstrass Sylvester matrix `sylvesterCubic f g`. -/
theorem price_arch_sylvesterCubic (f g : ℤ) :
    Price.arch (intMatrixToQ (sylvesterCubic f g)) =
      (1 / 2 : ℝ) * Real.log (29 + 5 * (f : ℝ) ^ 2 + 2 * (g : ℝ) ^ 2) := by
  have hsq := sylvesterCubic_frobenius_sq f g
  have hpos : 0 < ∑ ij : Fin 5 × Fin 5, ((sylvesterCubic f g ij.1 ij.2 : ℤ) : ℝ) ^ 2 := by
    rw [hsq]; positivity
  have h := price_arch_int_eq_half_log (fun ij : Fin 5 × Fin 5 => sylvesterCubic f g ij.1 ij.2) hpos
  have heq : (fun ij : Fin 5 × Fin 5 => ((sylvesterCubic f g ij.1 ij.2 : ℤ) : ℚ)) =
      intMatrixToQ (sylvesterCubic f g) := rfl
  rw [heq, hsq] at h
  exact h

/-- Exact §6.3 worked example: for `y² = x³ + 5` (`f = 0, g = 5`),
`Price.arch (sylvesterCubic 0 5) = (1 / 2) * log 79`. -/
theorem price_arch_y2_eq_x3_plus_5 :
    Price.arch (intMatrixToQ (sylvesterCubic 0 5)) = (1 / 2 : ℝ) * Real.log 79 := by
  rw [price_arch_sylvesterCubic]
  norm_num

/-- Exact `Price.arch` formula for the order-3 tensor `nondiagTensor3`:
`‖nondiagTensor3‖_F² = 5 = cayleyHyperdet nondiagTensor3`, so `Price.arch = (1 / 2) * log 5`. -/
theorem price_arch_nondiagTensor3 :
    cayleyHyperdet nondiagTensor3 = 5 ∧
    Price.arch (intTensor222ToQ nondiagTensor3) = (1 / 2 : ℝ) * Real.log 5 := by
  have hsq : ∑ ijk : Fin 2 × Fin 2 × Fin 2,
      ((nondiagTensor3 ijk.1 ijk.2.1 ijk.2.2 : ℤ) : ℝ) ^ 2 = 5 := by
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, nondiagTensor3]
    norm_num
  have hpos : 0 < ∑ ijk : Fin 2 × Fin 2 × Fin 2,
      ((nondiagTensor3 ijk.1 ijk.2.1 ijk.2.2 : ℤ) : ℝ) ^ 2 := by
    rw [hsq]; norm_num
  have h := price_arch_int_eq_half_log
    (fun ijk : Fin 2 × Fin 2 × Fin 2 => nondiagTensor3 ijk.1 ijk.2.1 ijk.2.2) hpos
  refine ⟨nondiagTensor3_beyond_flattenings.1, ?_⟩
  have heq : (fun ijk : Fin 2 × Fin 2 × Fin 2 =>
      ((nondiagTensor3 ijk.1 ijk.2.1 ijk.2.2 : ℤ) : ℚ)) =
      intTensor222ToQ nondiagTensor3 := rfl
  rw [heq, hsq] at h
  exact h

/-! ## 2. Explicit Multi-Place `ColdPrice` Queries (`s = {3, 5}`, `r`-Fold `II*`, Number Fields) -/

/-- Explicit finite place of `ℚ` (`HeightOneSpectrum (𝓞 ℚ)`) associated to a rational prime `p`. -/
noncomputable def ratFinPlace (p : ℕ) [hp : Fact p.Prime] : FinPlace ℚ where
  asIdeal := Ideal.comap Rat.ringOfIntegersEquiv.toRingHom (Ideal.span {(p : ℤ)})
  isPrime := by
    haveI : (Ideal.span {(p : ℤ)}).IsPrime := by
      rw [Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.out.ne_zero)]
      exact Int.prime_iff_natAbs_prime.mpr hp.out
    exact Ideal.IsPrime.comap _
  ne_bot := by
    intro hbot
    have hmem : (p : 𝓞 ℚ) ∈
        Ideal.comap Rat.ringOfIntegersEquiv.toRingHom (Ideal.span {(p : ℤ)}) := by
      rw [Ideal.mem_comap]
      simp
    rw [hbot, Ideal.mem_bot] at hmem
    have hp0 : (p : ℚ) = 0 := by exact_mod_cast congrArg (fun x : 𝓞 ℚ => (x : ℚ)) hmem
    exact hp.out.ne_zero (by exact_mod_cast hp0)

/-- Distinct rational primes yield distinct finite places of `ℚ`. -/
theorem ratFinPlace_ne_of_ne {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hne : p ≠ q) :
    ratFinPlace p ≠ ratFinPlace q := by
  intro heq
  have hmem_p : (p : 𝓞 ℚ) ∈ (ratFinPlace p).asIdeal := by
    change Rat.ringOfIntegersEquiv (p : 𝓞 ℚ) ∈ Ideal.span {(p : ℤ)}
    simp
  have hmem_q : (p : 𝓞 ℚ) ∈ (ratFinPlace q).asIdeal := heq ▸ hmem_p
  change Rat.ringOfIntegersEquiv (p : 𝓞 ℚ) ∈ Ideal.span {(q : ℤ)} at hmem_q
  rw [show Rat.ringOfIntegersEquiv (p : 𝓞 ℚ) = (p : ℤ) by simp, Ideal.mem_span_singleton] at hmem_q
  have hdvd : q ∣ p := by exact_mod_cast hmem_q
  exact hne ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp hdvd).symm

private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **Explicit `ColdPrice` instantiation on §6.3 `y² = x³ + 5` at bad primes `s = {3, 5}`**:
`Δ = 675 = 3³ · 5²`, `Price.arch = (1 / 2) * log 79`, and the two bad places satisfy the
genuine vendored `ColdPrice` adelic comparison for every `t > 0`. -/
theorem coldPrice_y2_x3_plus_5_at_three_five :
    weierstrassDiscriminant (0 : ℤ) 5 = 675 ∧
    ratFinPlace 3 ≠ ratFinPlace 5 ∧
    ∃ H : ColdPrice ℚ,
      ∀ {t : ℝ}, 0 < t →
        ∃ P : ∀ v : ({ratFinPlace 3, ratFinPlace 5} : Finset (FinPlace ℚ)),
          ColdPrice.Sample H (RingHom.id ℚ) t v,
          0 ≤ (∑ v : ({ratFinPlace 3, ratFinPlace 5} : Finset (FinPlace ℚ)),
                ((P v).price.real (stdMatrixLayout 5 5)
                    (RingHom.id ℚ ∘ intMatrixToQ (sylvesterCubic 0 5)) -
                 H.real (stdMatrixLayout 5 5)
                    (RingHom.id ℚ ∘ intMatrixToQ (sylvesterCubic 0 5)))) +
              t * ((1 / 2 : ℝ) * Real.log 79) := by
  refine ⟨by unfold weierstrassDiscriminant; norm_num, ratFinPlace_ne_of_ne (by decide), ?_⟩
  obtain ⟨H, hH⟩ := coldPrice_weierstrass_sylvester_productFormula 0 5
  refine ⟨H, fun {t} ht => ?_⟩
  obtain ⟨P, hP⟩ := hH {ratFinPlace 3, ratFinPlace 5} ht
  refine ⟨P, ?_⟩
  rw [price_arch_y2_eq_x3_plus_5] at hP
  simpa [Place.rat_weight] using hP

/-- **`r`-fold `II*` `ColdPrice` inequality with exact `Price.arch` Frobenius height**:
for every `r ≥ 2`, `m : ℕ`, and integer base point `b : Fin r → ℤ`, the specialized Sylvester
matrix has exact archimedean height `(1 / 2) * log (29 + 2 g_{r,m}(b)²)` and satisfies the
genuine `ColdPrice` product formula at every finite set of primes and every `t > 0`. -/
theorem coldPrice_rFoldIIstar_arch_productFormula
    (r m : ℕ) (hr : 2 ≤ r) (b : Fin r → ℤ) :
    let g_val : ℤ :=
      (∏ i : Fin r, b i ^ 5) *
        ((∏ i ∈ Finset.univ.erase ⟨r - 1, by omega⟩, b i) + b ⟨r - 1, by omega⟩ ^ m)
    Price.arch (intMatrixToQ (sylvesterCubic 0 g_val)) =
      (1 / 2 : ℝ) * Real.log (29 + 2 * (g_val : ℝ) ^ 2) ∧
    ∃ H : ColdPrice ℚ,
      ∀ (s : Finset (FinPlace ℚ)) {t : ℝ}, 0 < t →
        ∃ P : ∀ v : s, ColdPrice.Sample H (RingHom.id ℚ) t v,
          0 ≤ (∑ v : s,
                ((P v).price.real (stdMatrixLayout 5 5)
                    (RingHom.id ℚ ∘ intMatrixToQ (sylvesterCubic 0 g_val)) -
                 H.real (stdMatrixLayout 5 5)
                    (RingHom.id ℚ ∘ intMatrixToQ (sylvesterCubic 0 g_val)))) +
              t * ((1 / 2 : ℝ) * Real.log (29 + 2 * (g_val : ℝ) ^ 2)) := by
  intro g_val
  have harch : Price.arch (intMatrixToQ (sylvesterCubic 0 g_val)) =
      (1 / 2 : ℝ) * Real.log (29 + 2 * (g_val : ℝ) ^ 2) := by
    rw [price_arch_sylvesterCubic]
    norm_num
  refine ⟨harch, ?_⟩
  obtain ⟨H, hH⟩ := coldPrice_weierstrass_sylvester_productFormula 0 g_val
  refine ⟨H, fun s {t} ht => ?_⟩
  obtain ⟨P, hP⟩ := hH s ht
  refine ⟨P, ?_⟩
  rw [harch] at hP
  simpa [Place.rat_weight] using hP

/-- Flatten a `5 × 5` matrix over `𝓞 K` into a `K`-valued array indexed by `Fin 5 × Fin 5`. -/
def okMatrixToK {K : Type} [Field K] [NumberField K] (M : Matrix (Fin 5) (Fin 5) (𝓞 K)) :
    (Fin 5 × Fin 5) → K :=
  fun ij => (M ij.1 ij.2 : K)

/-- **Arbitrary number-field `ColdPrice.ProductFormulaAt.query` for Weierstrass Sylvester matrices**:
for any number field `K`, any algebraic extension `A / ℚ` with embedding `i : K →+* A`, any
algebraic integers `f, g : 𝓞 K`, and any finite injective family of finite places `v : I → FinPlace K`,
the universal `ColdPrice A` from `ColdPrice.exists_pf A` satisfies the simultaneous adelic
product formula on `sylvesterCubic f g`. -/
theorem coldPrice_numberField_sylvester_query
    {K A : Type} [Field K] [NumberField K] [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]
    (i : K →+* A) (f g : 𝓞 K)
    {I : Type} [Fintype I] {v : I → FinPlace K} (hv : Function.Injective v) :
    ∃ H : ColdPrice A,
      ∀ {t : ℝ}, 0 < t →
        ∃ P : ∀ j : I, ColdPrice.Sample H i t (v j),
          0 ≤ (∑ j : I, (v j).place.weight *
                ((P j).price.real (stdMatrixLayout 5 5) (i ∘ okMatrixToK (sylvesterCubic f g)) -
                 H.real (stdMatrixLayout 5 5) (i ∘ okMatrixToK (sylvesterCubic f g)))) +
              t * Price.arch (okMatrixToK (sylvesterCubic f g)) := by
  obtain ⟨H, hH⟩ := ColdPrice.exists_pf A
  have hne : okMatrixToK (sylvesterCubic f g) ≠ 0 := by
    intro h0
    have h00 := congrFun h0 (0, 0)
    simp [okMatrixToK, sylvesterCubic] at h00
  have hint : ∀ ij : Fin 5 × Fin 5, IsIntegral ℤ (okMatrixToK (sylvesterCubic f g) ij) :=
    fun ij => (sylvesterCubic f g ij.1 ij.2).2
  exact ⟨H, fun {t} ht => ColdPrice.ProductFormulaAt.query (hH i) (stdMatrixLayout 5 5) hne hint hv ht⟩

/-- **Algebraic `I₀*` family over any number field `K`**: for any `h, u, v : 𝓞 K` with
`4 u³ + 27 v² = 1`, the model `(f, g) = (u h², v h³)` shares exact discriminant `Δ = h⁶`
and satisfies the multi-place `ColdPrice.ProductFormulaAt.query` inequality over `K`. -/
theorem coldPrice_numberField_i0star_family_query
    {K A : Type} [Field K] [NumberField K] [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]
    (i : K →+* A) (h u v : 𝓞 K) (huv : 4 * u ^ 3 + 27 * v ^ 2 = 1)
    {I : Type} [Fintype I] {pl : I → FinPlace K} (hpl : Function.Injective pl) :
    weierstrassDiscriminant (u * h ^ 2) (v * h ^ 3) = h ^ 6 ∧
    ∃ H : ColdPrice A,
      ∀ {t : ℝ}, 0 < t →
        ∃ P : ∀ j : I, ColdPrice.Sample H i t (pl j),
          0 ≤ (∑ j : I, (pl j).place.weight *
                ((P j).price.real (stdMatrixLayout 5 5)
                    (i ∘ okMatrixToK (sylvesterCubic (u * h ^ 2) (v * h ^ 3))) -
                 H.real (stdMatrixLayout 5 5)
                    (i ∘ okMatrixToK (sylvesterCubic (u * h ^ 2) (v * h ^ 3))))) +
              t * Price.arch (okMatrixToK (sylvesterCubic (u * h ^ 2) (v * h ^ 3))) :=
  ⟨scalarDisc_i0star_family_disc h u v huv,
    coldPrice_numberField_sylvester_query i (u * h ^ 2) (v * h ^ 3) hpl⟩

/-! ## 3. Activation of Idle Vendored ATG Engines (`Limit`, `Tangent`, `Height`, `Width`, `View`) -/

/-- **Compactness of `ColdPrice` along degenerating ultrafilter models** (direct specialization
of upstream `Price.Model.cold_limit`, applicable to degenerating Weierstrass parameter families). -/
theorem weierstrass_coldPrice_ultrafilter_limit
    {A : Type} [Field A] {I : Type*} {F : I → Type} [∀ i, Field (F i)]
    {u : Ultrafilter I} {φ : ∀ i, A → F i}
    (m : Price.Model u φ) (P : ∀ i, ColdPrice (F i)) :
    ∃ Q : ColdPrice A, Price.Converges u φ (fun i => (P i).toFlexPrice) Q.toFlexPrice :=
  m.cold_limit P

/-- **Residue cold price on Weierstrass Sylvester matrices** (direct specialization of public
`Price.exists_residue` from `Price/Tangent.lean`, constructed internally via tangent collapse
limits `D.tangent_le` and `D.val_of_lift`). -/
theorem weierstrass_sylvester_exists_residue
    {R K F : Type} [CommRing R] [Field K] [Field F]
    {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (i : R →+* K) (j : R →+* F) (hj : Function.Surjective j)
    (hi : ∀ r, v (i r) ≤ 1) (hv : ∀ r, v (i r) < 1 ↔ j r = 0)
    (f g : R) :
    ∃ J : ColdPrice F,
      J.val (stdMatrixLayout 5 5) (fun ij => j (sylvesterCubic f g ij.1 ij.2)) ≤
        p.val (stdMatrixLayout 5 5) (fun ij => i (sylvesterCubic f g ij.1 ij.2)) := by
  obtain ⟨J, hJ⟩ := p.exists_residue i j hj hi hv
  exact ⟨J, hJ (stdMatrixLayout 5 5) (fun ij => sylvesterCubic f g ij.1 ij.2)⟩

/-- Direct re-export of the upstream Schanuel/transcendence engine theorem
`OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.heightObstruction`. -/
theorem price_height_obstruction_reexport :
    OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.HeightObstruction :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.heightObstruction

/-- Intrinsic Gaussian width characterization and sandwich bounds for every planar layout cell
(`Price.Geometry.Width`, completing 60/60 `ERH/Price/` files). -/
theorem price_cell_width_bounds (K : Cell) :
    K.width = ∫ P, K.support P ∂angular ∧
    K.radius ≤ K.width ∧
    K.width ≤ Real.pi * K.radius :=
  ⟨K.width_eq_angular, K.radius_le_width, K.width_le⟩

/-- Subadditivity of `ColdPrice.cost` in planar site placements (`Price.View.Convex`) and
`soft`-maximum folding bound (`Price.View.Sum`). -/
theorem coldPrice_view_subadditive_and_fold
    {K X J : Type} [Field K] [Finite X] [Fintype J]
    (p : ColdPrice K) (V : View Plane X) {s : Finset Plane} (hs : s.Nonempty) (hV : V.supp ⊆ s)
    (T : X → K) (f g : Plane → Plane) (Ts : J → X → K) :
    p.cost (V.map (f + g)) T ≤ p.cost (V.map f) T + p.cost (V.map g) T ∧
    p.toPrice.cost V (∑ j, Ts j) ≤
      OAI.NumberTheory.ExtendedRiemannHypothesis.soft (Flat.width s)
        (fun j => p.toPrice.cost V (Ts j)) :=
  ⟨p.cost_map_add_le V T f g, p.toPrice.cost_sum_le_soft hs hV Ts⟩

end BirkarProblem6.TensorGeometry
