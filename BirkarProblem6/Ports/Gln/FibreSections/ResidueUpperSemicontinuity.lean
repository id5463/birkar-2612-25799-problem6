/-
Adapted from constantterm/gln (Levent Alpöge), commit 9924a353b78b2920c20fdf585ae0e302d6206451, Apache-2.0.

  Upstream repository: https://github.com/constantterm/gln
  Exact commit:        9924a353b78b2920c20fdf585ae0e302d6206451 (branch main)
  Upstream license:    Apache License 2.0 (full text in LICENSES/Apache-2.0.txt
                       and at http://www.apache.org/licenses/LICENSE-2.0)
  Upstream file path:  AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/Schemes/FibreSections/ResidueUpperSemicontinuity.lean
  Local file path:     BirkarProblem6/Ports/Gln/FibreSections/ResidueUpperSemicontinuity.lean
  Upstream module:     AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.ResidueUpperSemicontinuity
  Local module:        BirkarProblem6.Ports.Gln.FibreSections.ResidueUpperSemicontinuity

Adapted / import-path-only changes made by this port:
  * The upstream file is one of gln's `p2m_*` two-layer files: it states each public theorem in the
    root namespace as an alias of a private `FermatProofs.S_*` proof term (`p2m_exact_reverting`).
    That wrapper layer is elaboration-time sugar only and is dropped here; every statement is stated
    once, directly in `BirkarProblem6.Ports.Gln.FibreSections.H0Semicontinuity`.
  * `namespace CoherentBaseChange` is now
    `BirkarProblem6.Ports.Gln.FibreSections.CoherentBaseChange`, provided by the sibling port
    `BirkarProblem6/Ports/Gln/FibreSections/TwoTermComplex.lean`.
  * The nine upstream `import`s (eight gln-internal modules plus `Mathlib`) are replaced by
    `import Mathlib` and `import BirkarProblem6.Ports.Gln.FibreSections.TwoTermComplex`.
  * The two long upstream `attribute [-instance]` / `attribute [-simp]` blocks are dropped: they
    switch off *gln* instances and simp lemmas (`AlgebraicGeometry.OModulePresheaf.*`,
    `ProjSpaceCech.*`, `DoubleComplex.*`, …) that do not exist in this repository.
  * `set_option maxHeartbeats` is not needed: no upstream option is used.
  * Statements and proofs of the ported declarations are unchanged from upstream.

## What is ported, and what is not

Ported (upstream sections `FibreDim` and `TwoTerm`, upstream lines 28-154):

* `fibreDim Q 𝔭` — `dim_{κ(𝔭)}(κ(𝔭) ⊗[R] Q)`, the fibre dimension of a finite `R`-module at `𝔭`;
* `baseChangeCokerEquiv` — `(A ⊗ Q) ⧸ range (φ.baseChange A) ≃ₗ[A] A ⊗ (Q ⧸ range φ)`;
* `fibreDim_le_card` — a presentation by `card ι` generators bounds `fibreDim`;
* `exists_family_card_eq` — at any `𝔭` a finite module has a family of `fibreDim Q 𝔭` elements whose
  relations are `κ(𝔭)`-surjective;
* **`isClosed_setOf_le_fibreDim`** — `{𝔭 | m ≤ fibreDim Q 𝔭}` is closed for a finite `R`-module `Q`;
* **`fibreH0_add_finrank`** — for a two-term complex `G` of finite free `R`-modules,
  `G.fibreH0 𝔭 + finrank R G.C1 = finrank R G.C0 + fibreDim (G.C1 ⧸ range G.d) 𝔭`;
* **`isClosed_setOf_le_fibreH0`** — `{𝔭 | n ≤ G.fibreH0 𝔭}` is closed, i.e. fibre `h⁰` of a two-term
  complex is **upper semicontinuous** on `Spec R`.

Local additions (not in upstream, derived here; documented as such):

* `isOpen_setOf_lt_fibreDim` / `isOpen_setOf_lt_fibreH0` — the open-complement form
  `{𝔭 | fibreDim Q 𝔭 < m}` / `{𝔭 | G.fibreH0 𝔭 < n}` of the two closed loci above, which is the
  "`h⁰ ≤ n` on an open of the base" half of cohomology and base change.

**Not ported (honest gap):** upstream also proves the *scheme-level* headline
`AlgebraicGeometry.Scheme.Modules.isClosed_setOf_le_finrank_sections_pullback_residueField`

* for `f : X ⟶ Spec R` proper and flat over a noetherian ring `R` and `M : X.Modules` locally
  isomorphic to the structure sheaf, `{𝔭 : PrimeSpectrum R | n ≤ h⁰(X_𝔭, M_𝔭)}` is Zariski closed;

but its upstream proof runs through the whole two-affine-open Čech / base-change stack of
`AlgebraicGeometry.CurvesAndAbelianSchemes` (57 in-repo gln modules: `OModulePresheaf.ofModules`,
`Scheme.OrderedAffineCover`, `CohomologyBaseChange.TwoTermComplex`,
`CohomologyBaseChange.CechBaseChangeEquiv`, `CechCohomology.ZeroCocyclesGlobalSections`,
`Definitions.CechCohomology.CoverComap`, …), which is not in this repository. The ported algebraic core
above is exactly the part of it that needs no scheme layer, and is the semicontinuity input used by
`CoherentBaseChange.TwoTermComplex.fibreH0`; the scheme-level headline remains ours to prove. It is
also upstream's only statement of fibre-`h⁰` semicontinuity: gln has no `R^q` direct-image sheaf and
no Leray spectral sequence.
-/

import Mathlib
import BirkarProblem6.Ports.Gln.FibreSections.TwoTermComplex

set_option autoImplicit false

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace TensorProduct

namespace BirkarProblem6.Ports.Gln.FibreSections

namespace H0Semicontinuity

section FibreDim

variable {R : Type u} [CommRing R]

noncomputable abbrev fibreDim (Q : Type u) [AddCommGroup Q] [Module R Q]
    (𝔭 : PrimeSpectrum R) : ℕ :=
  Module.finrank 𝔭.asIdeal.ResidueField (𝔭.asIdeal.ResidueField ⊗[R] Q)

variable {Q : Type u} [AddCommGroup Q] [Module R Q]

noncomputable def baseChangeCokerEquiv {P : Type u} [AddCommGroup P] [Module R P]
    (φ : P →ₗ[R] Q) (A : Type u) [CommRing A] [Algebra R A] :
    ((A ⊗[R] Q) ⧸ LinearMap.range (φ.baseChange A)) ≃ₗ[A]
      A ⊗[R] (Q ⧸ LinearMap.range φ) := by
  have hex : Function.Exact φ (LinearMap.range φ).mkQ := LinearMap.exact_map_mkQ_range φ
  have hsurj : Function.Surjective (LinearMap.range φ).mkQ := Submodule.mkQ_surjective _
  have hexA : Function.Exact (φ.baseChange A) ((LinearMap.range φ).mkQ.baseChange A) := by
    have h := lTensor_exact A hex hsurj
    rwa [← LinearMap.baseChange_eq_ltensor, ← LinearMap.baseChange_eq_ltensor] at h
  exact hexA.linearEquivOfSurjective (LinearMap.baseChange_surjective A hsurj)

theorem fibreDim_le_card {ι : Type u} [Fintype ι] (φ : (ι → R) →ₗ[R] Q) (𝔮 : PrimeSpectrum R)
    (h : Subsingleton (𝔮.asIdeal.ResidueField ⊗[R] (Q ⧸ LinearMap.range φ))) :
    fibreDim Q 𝔮 ≤ Fintype.card ι := by
  haveI : Nontrivial R := ⟨⟨0, 1, fun h => 𝔮.isPrime.ne_top
    ((Ideal.eq_top_iff_one _).mpr (h ▸ 𝔮.asIdeal.zero_mem))⟩⟩
  set K := 𝔮.asIdeal.ResidueField
  have hrange : LinearMap.range (φ.baseChange K) = ⊤ := by
    rw [← Submodule.Quotient.subsingleton_iff]
    exact (baseChangeCokerEquiv φ K).toEquiv.subsingleton
  have hsurj : Function.Surjective (φ.baseChange K) := LinearMap.range_eq_top.mp hrange
  calc fibreDim Q 𝔮 ≤ Module.finrank K (K ⊗[R] (ι → R)) :=
        LinearMap.finrank_le_finrank_of_surjective hsurj
    _ = Fintype.card ι := by
        rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card]

theorem exists_family_card_eq (𝔭 : PrimeSpectrum R) [Module.Finite R Q] :
    ∃ (ι : Type u) (_ : Fintype ι) (q : ι → Q),
      Fintype.card ι = fibreDim Q 𝔭 ∧
        Subsingleton (𝔭.asIdeal.ResidueField ⊗[R]
          (Q ⧸ LinearMap.range (Fintype.linearCombination R q))) := by
  set K := 𝔭.asIdeal.ResidueField

  have hspan : Submodule.span K (Set.range (TensorProduct.mk R K Q 1)) = ⊤ := by
    have h := (Submodule.baseChange_eq_span (p := (⊤ : Submodule R Q)) (A := K)).symm.trans
      (Submodule.baseChange_top (R := R) (M := Q) (A := K))
    rwa [Submodule.map_coe, Submodule.top_coe, Set.image_univ] at h
  obtain ⟨ι, a, -, hspan', hli⟩ := exists_linearIndependent' (K := K) (TensorProduct.mk R K Q 1)
  rw [hspan] at hspan'
  let b : Module.Basis ι K (K ⊗[R] Q) := Module.Basis.mk hli hspan'.ge
  haveI : IsNoetherian K (K ⊗[R] Q) := IsNoetherian.iff_fg.2 inferInstance
  letI : Fintype ι := FiniteDimensional.fintypeBasisIndex b
  refine ⟨ι, inferInstance, a, (Module.finrank_eq_card_basis b).symm, ?_⟩
  classical
  set φ : (ι → R) →ₗ[R] Q := Fintype.linearCombination R a
  have hrange : LinearMap.range (φ.baseChange K) = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨1 ⊗ₜ[R] Pi.single i 1, ?_⟩
    rw [LinearMap.baseChange_tmul, Module.Basis.coe_mk]
    change (1 : K) ⊗ₜ[R] φ (Pi.single i 1) = (1 : K) ⊗ₜ[R] a i
    rw [Fintype.linearCombination_apply_single, one_smul]
  haveI : Subsingleton ((K ⊗[R] Q) ⧸ LinearMap.range (φ.baseChange K)) :=
    Submodule.Quotient.subsingleton_iff.mpr hrange
  exact (baseChangeCokerEquiv φ K).symm.toEquiv.subsingleton

theorem isClosed_setOf_le_fibreDim [Module.Finite R Q] (m : ℕ) :
    IsClosed {𝔭 : PrimeSpectrum R | m ≤ fibreDim Q 𝔭} := by
  rw [← isOpen_compl_iff]
  have hset : {𝔭 : PrimeSpectrum R | m ≤ fibreDim Q 𝔭}ᶜ = {𝔭 | fibreDim Q 𝔭 < m} := by
    ext 𝔭; simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le]
  rw [hset, isOpen_iff_forall_mem_open]
  intro 𝔭 h𝔭
  obtain ⟨ι, _, q, hcard, hsub⟩ := exists_family_card_eq (Q := Q) 𝔭
  set φ : (ι → R) →ₗ[R] Q := Fintype.linearCombination R q
  let Q' := Q ⧸ LinearMap.range φ
  refine ⟨(Module.support R Q')ᶜ, ?_, Module.isClosed_support.isOpen_compl, ?_⟩
  · intro 𝔮 h𝔮
    have h𝔮' : Subsingleton (𝔮.asIdeal.ResidueField ⊗[R] Q') := by
      rw [Set.mem_compl_iff, Module.mem_support_iff_nontrivial_residueField_tensorProduct,
        not_nontrivial_iff_subsingleton] at h𝔮
      exact h𝔮
    calc fibreDim Q 𝔮 ≤ Fintype.card ι := fibreDim_le_card φ 𝔮 h𝔮'
      _ = fibreDim Q 𝔭 := hcard
      _ < m := h𝔭
  · rw [Set.mem_compl_iff, Module.mem_support_iff_nontrivial_residueField_tensorProduct,
      not_nontrivial_iff_subsingleton]
    exact hsub

/-- Local addition (not in upstream): the open-complement form of `isClosed_setOf_le_fibreDim`,
i.e. the locus where the fibre dimension *drops below* `m` is open. -/
theorem isOpen_setOf_lt_fibreDim [Module.Finite R Q] (m : ℕ) :
    IsOpen {𝔭 : PrimeSpectrum R | fibreDim Q 𝔭 < m} := by
  have h : {𝔭 : PrimeSpectrum R | fibreDim Q 𝔭 < m} = {𝔭 | m ≤ fibreDim Q 𝔭}ᶜ := by
    ext 𝔭; simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
  rw [h]
  exact (isClosed_setOf_le_fibreDim (Q := Q) m).isOpen_compl

end FibreDim

section TwoTerm

variable {R : Type u} [CommRing R] (G : CoherentBaseChange.TwoTermComplex.{u, u} R)

theorem fibreH0_add_finrank (𝔭 : PrimeSpectrum R) :
    G.fibreH0 𝔭 + Module.finrank R G.C1 =
      Module.finrank R G.C0 + fibreDim (G.C1 ⧸ LinearMap.range G.d) 𝔭 := by
  haveI : Nontrivial R := ⟨⟨0, 1, fun h => 𝔭.isPrime.ne_top
    ((Ideal.eq_top_iff_one _).mpr (h ▸ 𝔭.asIdeal.zero_mem))⟩⟩
  set K := 𝔭.asIdeal.ResidueField
  set dK := G.d.baseChange K
  have h1 : Module.finrank K (LinearMap.range dK) + Module.finrank K (LinearMap.ker dK) =
      Module.finrank K (K ⊗[R] G.C0) := LinearMap.finrank_range_add_finrank_ker dK
  have h2 : Module.finrank K (K ⊗[R] G.C0) = Module.finrank R G.C0 := Module.finrank_baseChange
  have h3 : Module.finrank K ((K ⊗[R] G.C1) ⧸ LinearMap.range dK) +
      Module.finrank K (LinearMap.range dK) = Module.finrank K (K ⊗[R] G.C1) :=
    Submodule.finrank_quotient_add_finrank _
  have h4 : Module.finrank K (K ⊗[R] G.C1) = Module.finrank R G.C1 := Module.finrank_baseChange
  have h5 : Module.finrank K ((K ⊗[R] G.C1) ⧸ LinearMap.range dK) =
      fibreDim (G.C1 ⧸ LinearMap.range G.d) 𝔭 := (baseChangeCokerEquiv G.d K).finrank_eq
  have h0 : G.fibreH0 𝔭 = Module.finrank K (LinearMap.ker dK) := rfl
  omega

theorem isClosed_setOf_le_fibreH0 (n : ℕ) :
    IsClosed {𝔭 : PrimeSpectrum R | n ≤ G.fibreH0 𝔭} := by
  have hset : {𝔭 : PrimeSpectrum R | n ≤ G.fibreH0 𝔭} =
      {𝔭 | n + Module.finrank R G.C1 - Module.finrank R G.C0 ≤
        fibreDim (G.C1 ⧸ LinearMap.range G.d) 𝔭} := by
    ext 𝔭
    simp only [Set.mem_setOf_eq]
    have := fibreH0_add_finrank G 𝔭
    omega
  rw [hset]
  exact isClosed_setOf_le_fibreDim _

/-- Local addition (not in upstream): the open-complement form of `isClosed_setOf_le_fibreH0`,
i.e. fibre `h⁰` of a two-term complex is upper semicontinuous on `Spec R`, so `h⁰ < n` is open. -/
theorem isOpen_setOf_lt_fibreH0 (n : ℕ) :
    IsOpen {𝔭 : PrimeSpectrum R | G.fibreH0 𝔭 < n} := by
  have h : {𝔭 : PrimeSpectrum R | G.fibreH0 𝔭 < n} = {𝔭 | n ≤ G.fibreH0 𝔭}ᶜ := by
    ext 𝔭; simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
  rw [h]
  exact (isClosed_setOf_le_fibreH0 G n).isOpen_compl

end TwoTerm

end H0Semicontinuity

end BirkarProblem6.Ports.Gln.FibreSections

end
