/-
Adapted from constantterm/gln (Levent Alpöge), commit 9924a353b78b2920c20fdf585ae0e302d6206451, Apache-2.0.

  Upstream repository: https://github.com/constantterm/gln
  Exact commit:        9924a353b78b2920c20fdf585ae0e302d6206451 (branch main)
  Upstream license:    Apache License 2.0 (full text in LICENSES/Apache-2.0.txt
                       and at http://www.apache.org/licenses/LICENSE-2.0)
  Upstream file path:  AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/HomologicalAlgebra/TwoChartCech/FiniteH1.lean
  Local file path:     BirkarProblem6/Ports/Gln/FibreSections/FiniteH1.lean
  Upstream module:     AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.TwoChartCech.FiniteH1
  Local module:        BirkarProblem6.Ports.Gln.FibreSections.FiniteH1

Adapted / import-path-only changes made by this port:
  * The upstream file is one of gln's `p2m_*` two-layer files: the proof lives in
    `FermatProofs.S_TwoChartCech_Sections_finite_H1_of_chartFinite.solution` and the public theorem is
    the alias `p2m_exact_reverting @_root_.FermatProofs.S_….solution`. That wrapper layer is
    elaboration-time sugar only and is dropped; the public theorem is stated once, in
    `BirkarProblem6.Ports.Gln.TwoChartCech`, with the upstream proof inlined.
  * `namespace TwoChartCech` (and its `ChartFinite` sub-namespace) is nested inside
    `namespace BirkarProblem6.Ports.Gln.TwoChartCech`, so the declaration names are
    `…TwoChartCech.ChartFinite.*` and `…TwoChartCech.Sections.finite_H1_of_chartFinite`. Because the
    port lives inside that prefix, upstream's fully qualified references `TwoChartCech.Cover`,
    `TwoChartCech.Sections` and `TwoChartCech.Sections.cechDiff_apply` are written `Cover`,
    `Sections` and `Sections.cechDiff_apply`.
  * The upstream imports (`…Definitions.CechCohomology.TwoChartCech`,
    `AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand` and five granular Mathlib modules)
    are replaced by `import Mathlib` and the sibling port
    `BirkarProblem6.Ports.Gln.FibreSections.TwoChartCech`.
  * Statements and proofs are otherwise unchanged from upstream.

## Content

`TwoChartCech.Sections.finite_H1_of_chartFinite` is **effective `H¹` finiteness for a two-chart Čech
complex over an arbitrary commutative ring `R`**: if the `A₀`-module of sections on the first chart is
finitely generated over `R[f]` for some `f : A₀`, and both restrictions `r₀`, `r₁` satisfy the local
vanishing condition (every element of the overlap module becomes a coboundary after multiplying by a
power of `f`, resp. by a power of `g`, where `ρ₀ f · ρ₁ g = 1` in `A₀₁`), then
`H¹ = A₀₁ ⧸ range cechDiff` is a finite `R`-module.

The proof is the upstream one: a finite spanning set `s` of `M₀` over `R[f]`, the exponent bound
`N = s.sup (nOf ∘ r₀)`, the submodule `W = span (ρ₁ g ^ k • r₀ e) + range cechDiff`, and `W = ⊤`
(`W_eq_top`) with the exponent bookkeeping `ρ₁ g ^ n * ρ₀ f ^ j` (`restrict_pow_mul_pow_of_mul_eq_one`)
and polynomial expansion of the adjoined elements (`pow_smul_adjoin_smul_mem_W`).

There is no geometry here — no field, no scheme, no properness hypothesis — so this is the `h¹`-side
companion of the fibre-`h⁰` semicontinuity in
`BirkarProblem6/Ports/Gln/FibreSections/ResidueUpperSemicontinuity.lean`, and it fits two-affine-open
covers directly. Note the honest boundary: gln has no `R^q` direct-image sheaf and no Leray spectral
sequence, so this `H¹` finiteness is a Čech-complex statement, not (yet) a statement about `R¹π_*`.
-/

import Mathlib
import BirkarProblem6.Ports.Gln.FibreSections.TwoChartCech

set_option autoImplicit false

universe u

open Polynomial

namespace BirkarProblem6.Ports.Gln.TwoChartCech

namespace ChartFinite

variable {R : Type u} [CommRing R] {𝒰 : Cover.{u, u} R} (S : Sections.{u, u, u} 𝒰)

theorem restrict_pow_mul_pow_of_mul_eq_one (f : 𝒰.A0) (g : 𝒰.A1) (hfg : 𝒰.ρ0 f * 𝒰.ρ1 g = 1) (n j : ℕ) :
    𝒰.ρ1 g ^ n * 𝒰.ρ0 f ^ j = if j ≤ n then 𝒰.ρ1 g ^ (n - j) else 𝒰.ρ0 f ^ (j - n) := by
  have hvu : 𝒰.ρ1 g * 𝒰.ρ0 f = 1 := by rw [mul_comm]; exact hfg
  induction n generalizing j with
  | zero => cases j <;> simp
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      have : 𝒰.ρ1 g ^ (n + 1) * 𝒰.ρ0 f ^ (j + 1) = 𝒰.ρ1 g ^ n * 𝒰.ρ0 f ^ j := by
        rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc (𝒰.ρ1 g) (𝒰.ρ0 f), hvu, one_mul]
      rw [this, ih j]
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ]

noncomputable def T (g : 𝒰.A1) (s : Finset S.M0) (N : ℕ) : Finset S.M01 := by
  classical exact (s ×ˢ Finset.range N).image fun ek => 𝒰.ρ1 g ^ ek.2 • S.r0 ek.1

noncomputable def W (g : 𝒰.A1) (s : Finset S.M0) (N : ℕ) : Submodule R S.M01 :=
  Submodule.span R (T S g s N : Set S.M01) ⊔ LinearMap.range S.cechDiff

theorem range_r0_le (g : 𝒰.A1) (s : Finset S.M0) (N : ℕ) : LinearMap.range S.r0 ≤ W S g s N := by
  rintro _ ⟨x, rfl⟩
  apply Submodule.mem_sup_right
  refine ⟨((-x : S.M0), (0 : S.M1)), ?_⟩
  rw [Sections.cechDiff_apply, map_zero, map_neg, zero_sub, neg_neg]

theorem range_r1_le (g : 𝒰.A1) (s : Finset S.M0) (N : ℕ) : LinearMap.range S.r1 ≤ W S g s N := by
  rintro _ ⟨y, rfl⟩
  apply Submodule.mem_sup_right
  refine ⟨((0 : S.M0), y), ?_⟩
  rw [Sections.cechDiff_apply, map_zero, sub_zero]

theorem pow_smul_mem_range_r1_of_le (g : 𝒰.A1) {m : S.M01} {n : ℕ} (h : 𝒰.ρ1 g ^ n • m ∈ LinearMap.range S.r1)
    (k : ℕ) (hk : n ≤ k) : 𝒰.ρ1 g ^ k • m ∈ LinearMap.range S.r1 := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨g ^ d • y, ?_⟩
  rw [S.r1_smul, map_pow, hy, ← mul_smul, ← pow_add, add_comm]

theorem pow_smul_r0_mem_range (f : 𝒰.A0) (x : S.M0) (i : ℕ) : 𝒰.ρ0 f ^ i • S.r0 x ∈ LinearMap.range S.r0 :=
  ⟨f ^ i • x, by rw [S.r0_smul, map_pow]⟩

variable {S}

theorem pow_smul_r0_mem_W_of_mem {g : 𝒰.A1} {s : Finset S.M0} {N : ℕ}
    (hN : ∀ e ∈ s, 𝒰.ρ1 g ^ N • S.r0 e ∈ LinearMap.range S.r1)
    {e : S.M0} (he : e ∈ s) (k : ℕ) : 𝒰.ρ1 g ^ k • S.r0 e ∈ W S g s N := by
  classical
  by_cases hk : k < N
  · apply Submodule.mem_sup_left
    apply Submodule.subset_span
    rw [T, Finset.coe_image]
    exact ⟨(e, k), by simp [he, hk], rfl⟩
  · exact range_r1_le S g s N (pow_smul_mem_range_r1_of_le S g (hN e he) k (not_lt.mp hk))

theorem pow_smul_adjoin_smul_mem_W {f : 𝒰.A0} {g : 𝒰.A1} (hfg : 𝒰.ρ0 f * 𝒰.ρ1 g = 1) {s : Finset S.M0} {N : ℕ} {y : S.M01}
    (hv : ∀ i : ℕ, 𝒰.ρ1 g ^ i • y ∈ W S g s N) (hu : ∀ i : ℕ, 𝒰.ρ0 f ^ i • y ∈ W S g s N)
    (p : Algebra.adjoin R ({f} : Set 𝒰.A0)) (n : ℕ) :
    𝒰.ρ1 g ^ n • ((𝒰.ρ0 (p : 𝒰.A0)) • y) ∈ W S g s N := by
  have hp : (p : 𝒰.A0) ∈ (Polynomial.aeval (R := R) f).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact p.2
  obtain ⟨P, hP⟩ := hp
  rw [← hP]
  change 𝒰.ρ1 g ^ n • (𝒰.ρ0 (Polynomial.aeval f P) • y) ∈ _
  rw [← Polynomial.aeval_algHom_apply, Polynomial.aeval_eq_sum_range, Finset.sum_smul, Finset.smul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_

  have hterm : 𝒰.ρ1 g ^ n • ((P.coeff j • 𝒰.ρ0 f ^ j) • y)
      = P.coeff j • ((𝒰.ρ1 g ^ n * 𝒰.ρ0 f ^ j) • y) := by
    rw [smul_assoc, smul_comm (𝒰.ρ1 g ^ n) (P.coeff j), ← mul_smul]
  rw [hterm, restrict_pow_mul_pow_of_mul_eq_one f g hfg]
  refine Submodule.smul_mem _ _ ?_
  split_ifs
  · exact hv _
  · exact hu _

theorem pow_smul_r0_mem_W_of_mem_span {f : 𝒰.A0} {g : 𝒰.A1} (hfg : 𝒰.ρ0 f * 𝒰.ρ1 g = 1) {s : Finset S.M0} {N : ℕ}
    (hN : ∀ e ∈ s, 𝒰.ρ1 g ^ N • S.r0 e ∈ LinearMap.range S.r1)
    {x : S.M0} (hx : x ∈ Submodule.span (Algebra.adjoin R ({f} : Set 𝒰.A0)) (s : Set S.M0)) (n : ℕ) :
    𝒰.ρ1 g ^ n • S.r0 x ∈ W S g s N := by
  induction hx using Submodule.span_induction generalizing n with
  | mem e he => exact pow_smul_r0_mem_W_of_mem hN he n
  | zero => rw [map_zero, smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add, smul_add]; exact Submodule.add_mem _ (hx n) (hy n)
  | smul p x _ hx =>

    have : S.r0 ((p : Algebra.adjoin R ({f} : Set 𝒰.A0)) • x) = 𝒰.ρ0 (p : 𝒰.A0) • S.r0 x := by
      rw [← S.r0_smul]; rfl
    rw [this]
    exact pow_smul_adjoin_smul_mem_W hfg hx (fun i => range_r0_le S g s N (pow_smul_r0_mem_range S f x i)) p n

theorem W_eq_top {f : 𝒰.A0} {g : 𝒰.A1} (hfg : 𝒰.ρ0 f * 𝒰.ρ1 g = 1) {s : Finset S.M0}
    (hs : Submodule.span (Algebra.adjoin R ({f} : Set 𝒰.A0)) (s : Set S.M0) = ⊤) {N : ℕ}
    (hN : ∀ e ∈ s, 𝒰.ρ1 g ^ N • S.r0 e ∈ LinearMap.range S.r1)
    (hloc0 : ∀ m : S.M01, ∃ n : ℕ, 𝒰.ρ0 f ^ n • m ∈ LinearMap.range S.r0) :
    W S g s N = ⊤ := by
  rw [eq_top_iff]
  intro m _
  obtain ⟨n, x, hx⟩ := hloc0 m

  have hvu : 𝒰.ρ1 g ^ n * 𝒰.ρ0 f ^ n = 1 := by
    rw [restrict_pow_mul_pow_of_mul_eq_one f g hfg]; simp
  have hm : m = 𝒰.ρ1 g ^ n • S.r0 x := by rw [hx, ← mul_smul, hvu, one_smul]
  rw [hm]
  exact pow_smul_r0_mem_W_of_mem_span hfg hN (hs ▸ Submodule.mem_top) n

end ChartFinite

open ChartFinite in
theorem Sections.finite_H1_of_chartFinite
    {R : Type u} [CommRing R] {𝒰 : Cover.{u, u} R} (S : Sections.{u, u, u} 𝒰)
    (f : 𝒰.A0) (g : 𝒰.A1) (hfg : 𝒰.ρ0 f * 𝒰.ρ1 g = 1)
    (hfin0 : Module.Finite (Algebra.adjoin R ({f} : Set 𝒰.A0)) S.M0)
    (hloc0 : ∀ m : S.M01, ∃ n : ℕ, (𝒰.ρ0 f) ^ n • m ∈ LinearMap.range S.r0)
    (hloc1 : ∀ m : S.M01, ∃ n : ℕ, (𝒰.ρ1 g) ^ n • m ∈ LinearMap.range S.r1) :
    Module.Finite R S.H1 := by
  classical
  obtain ⟨s, hs⟩ := Module.finite_def.mp hfin0

  choose nOf hnOf using fun m => hloc1 m
  let N : ℕ := s.sup fun e => nOf (S.r0 e)
  have hN : ∀ e ∈ s, 𝒰.ρ1 g ^ N • S.r0 e ∈ LinearMap.range S.r1 := fun e he =>
    pow_smul_mem_range_r1_of_le S g (hnOf (S.r0 e)) N (Finset.le_sup (f := fun e => nOf (S.r0 e)) he)
  have hW := W_eq_top (S := S) hfg hs hN hloc0

  refine Module.finite_def.mpr ⟨(T S g s N).image (LinearMap.range S.cechDiff).mkQ, ?_⟩
  rw [Finset.coe_image, ← Submodule.map_span, eq_top_iff]
  rintro q -
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ q
  have hm : m ∈ W S g s N := by rw [hW]; trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hm
  have hb0 : (LinearMap.range S.cechDiff).mkQ b = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hb
  rw [map_add, hb0, add_zero]
  exact Submodule.mem_map_of_mem ha

end BirkarProblem6.Ports.Gln.TwoChartCech
