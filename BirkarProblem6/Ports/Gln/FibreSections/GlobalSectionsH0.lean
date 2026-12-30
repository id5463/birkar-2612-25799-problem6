/-
Adapted from constantterm/gln (Levent Alpöge), commit 9924a353b78b2920c20fdf585ae0e302d6206451, Apache-2.0.

  Upstream repository: https://github.com/constantterm/gln
  Exact commit:        9924a353b78b2920c20fdf585ae0e302d6206451 (branch main)
  Upstream license:    Apache License 2.0 (full text in LICENSES/Apache-2.0.txt
                       and at http://www.apache.org/licenses/LICENSE-2.0)
  Upstream file path:  AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/Schemes/TwoAffineOpenCover/GlobalSectionsH0.lean
  Local file path:     BirkarProblem6/Ports/Gln/FibreSections/GlobalSectionsH0.lean
  Upstream module:     AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.GlobalSectionsH0
  Local module:        BirkarProblem6.Ports.Gln.FibreSections.GlobalSectionsH0

Adapted / import-path-only changes made by this port:
  * The upstream file is one of gln's `p2m_*` two-layer files: the proof lives in
    `FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_exists_linearEquiv_sectionsOf_H0`
    (`AlgebraicGeometry.Scheme.TwoAffineOpenCover.ModH0.exists_linearEquiv`) and the public theorem
    `AlgebraicGeometry.Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_H0` is the alias
    `p2m_exact_reverting @_root_.FermatProofs.S_….solution`. All `p2m_open` / `p2m_export` /
    `p2m_exact_reverting` invocations are elaboration-time sugar only and are dropped here.
  * Upstream's `namespace AlgebraicGeometry` / `namespace Scheme` /
    `namespace TwoAffineOpenCover` / `namespace ModH0` are collapsed into
    `namespace BirkarProblem6.Ports.Gln.TwoAffineOpenCover` / `namespace ModH0`, matching the sibling
    port `BirkarProblem6/Ports/Gln/FibreSections/TwoAffineOpenCover.lean`. Declaration names:
    `BirkarProblem6.Ports.Gln.TwoAffineOpenCover.ModH0.{rM, moduleRes_moduleRes,
    presheaf_map_op_eq_restrict, F, restrict_mem_H0, sectionsToH0, sectionsToH0_apply_coe,
    sectionsToH0_injective, U2, iSup_U2, sectionsToH0_surjective, exists_linearEquiv}` and
    `BirkarProblem6.Ports.Gln.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_H0`.
  * Upstream's `namespace AlgebraicGeometry` scope is replaced by an explicit
    `open AlgebraicGeometry` (for the names `Scheme`, `Spec`, `IsAffineOpen`, …) plus
    `open scoped AlgebraicGeometry` (this is what activates `Γ(M, U)` and `Γ(X, U)`).
  * The upstream imports (`Mathlib`, `…TwoChartCechSections`, `…Proofs.OpenCommand`) are replaced by
    `import Mathlib` and the sibling ports
    `BirkarProblem6.Ports.Gln.FibreSections.TwoChartCechSections` /
    `…TwoChartCechSections` (which pull in `TwoAffineOpenCover` and `TwoChartCech`).
  * `TwoChartCech.Sections.mem_H0_iff` is written `Sections.mem_H0_iff`.
  * Upstream writes the cover type by dot notation, `X.TwoAffineOpenCover`; that form resolves as
    `AlgebraicGeometry.Scheme.TwoAffineOpenCover` and fails here, so the port writes
    `TwoAffineOpenCover X`. The two-chart data `sectionsOf` is declared in the outer namespace
    here, so it is written applied, `sectionsOf 𝒱 c M`, instead of upstream's `𝒱.sectionsOf c M`.
  * Two proofs are repaired, both because `rw` does not find its pattern under the local
    instances of this repository:
    * `sectionsToH0_surjective`: the compatibility check applies `presheaf_map_op_eq_restrict`
      as a local `have` (`eL`, `eR`) and rewrites with those, instead of
      `rw [presheaf_map_op_eq_restrict, presheaf_map_op_eq_restrict]` (the lemma's `M.presheaf`
      elaborates as `Scheme.Modules.presheaf M`);
    * the mixed-overlap case of `hcomp` closes by an explicit term
      (`key2.symm.trans ((congrArg (fun z => rM M h10 z) hp').symm.trans key1)`) built
      from `moduleRes_moduleRes`, instead of
      `rw [← moduleRes_moduleRes M inf_le_right h10, ← moduleRes_moduleRes M inf_le_left h10, hp']`
      (the `rw` pattern carries the proof argument `h10.trans inf_le_right`, which is only
      *definitionally* equal to the goal's `leOfHom (Opens.infLELeft …)`).
    * `sectionsToH0_surjective`: the final step uses
      `(sectionsToH0_apply_coe 𝒱 c M s).trans (Prod.ext (hs false) (hs true))` instead of
      `rw [sectionsToH0_apply_coe]` followed by `exact Prod.ext …`.
  * Statements and proofs are otherwise unchanged from upstream.

## Content

`exists_linearEquiv_sectionsOf_H0` is the **two-affine-open `h⁰` identification for a sheaf of modules
on an arbitrary scheme**: for a scheme `X` with a cover by two affine opens `𝒱 = (U₀, U₁, U₀ ⊓ U₁)`,
a morphism `c : X ⟶ Spec R` and an `O_X`-module `M`, the ``R``-module of global sections `Γ(M, ⊤)`
is linearly isomorphic to the `H⁰` of the two-chart Čech data `(sectionsOf 𝒱 c M).H0 ⊆ M₀ × M₁`,
by restriction to the two charts; moreover the isomorphism is compatible with the two projections
(`e s = (s|_{U₀}, s|_{U₁})`).

The proof is the upstream one: injectivity of `sectionsToH0` from the sheaf condition on the two-set
cover `U2 𝒱 : Bool → X.Opens` covering `⊤` (`TopCat.Sheaf.eq_of_locally_eq₂`), and surjectivity by
gluing a compatible pair of sections with `TopCat.Sheaf.existsUnique_gluing'`.

This is the sheaf-level `h⁰` input of the fibre-`h⁰` semicontinuity formula
`fibreH0_add_finrank` of `BirkarProblem6/Ports/Gln/FibreSections/ResidueUpperSemicontinuity.lean`: for
a two-term complex coming from a two-chart Čech cover, the fibre-`h⁰` dimension computed from the
Čech complex is the dimension of the global sections of the fibre module. **Honest gap:** upstream's
scheme-level theorem `isClosed_setOf_le_finrank_sections_pullback_residueField`
(upper semicontinuity of fibre `h⁰` for a proper flat family over a noetherian ring) additionally
needs the `(ofModules)`/`OrderedAffineCover`/`CechBaseChangeEquiv` stack of gln, which is not ported;
and gln has neither an `R^q` direct-image sheaf nor a Leray spectral sequence.
-/

import Mathlib
import BirkarProblem6.Ports.Gln.FibreSections.TwoChartCechSections

set_option autoImplicit false

universe u

open CategoryTheory Opposite TopologicalSpace

open AlgebraicGeometry

open scoped AlgebraicGeometry

namespace BirkarProblem6.Ports.Gln.TwoAffineOpenCover

open BirkarProblem6.Ports.Gln.TwoChartCech (Cover Sections)

namespace ModH0

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : TwoAffineOpenCover X) (c : X ⟶ Spec (.of R))
  (M : X.Modules)

noncomputable abbrev rM {V W : X.Opens} (h : V ≤ W) : Γ(M, W) → Γ(M, V) :=
  fun y => M.presheaf.map (homOfLE h).op y

omit [CommRing R] in
theorem moduleRes_moduleRes {V₁ V₂ V₃ : X.Opens} (h₂₁ : V₂ ≤ V₁) (h₃₂ : V₃ ≤ V₂) (y : Γ(M, V₁)) :
    rM M h₃₂ (rM M h₂₁ y) = rM M (h₃₂.trans h₂₁) y := by
  show (M.presheaf.map (homOfLE h₂₁).op ≫ M.presheaf.map (homOfLE h₃₂).op) y = _
  rw [← Functor.map_comp]; rfl

omit [CommRing R] in
theorem presheaf_map_op_eq_restrict {V W : X.Opens} (i : V ⟶ W) (y : Γ(M, W)) :
    M.presheaf.map i.op y = rM M (leOfHom i) y := by
  rw [Subsingleton.elim i (homOfLE (leOfHom i))]

noncomputable def F : TopCat.Sheaf Ab X.carrier := ⟨M.presheaf, M.isSheaf⟩

theorem restrict_mem_H0 (s : Γ(M, ⊤)) :
    ((show (sectionsOf 𝒱 c M).M0 from rM M (le_top : 𝒱.U0 ≤ ⊤) s),
      (show (sectionsOf 𝒱 c M).M1 from rM M (le_top : 𝒱.U1 ≤ ⊤) s)) ∈ (sectionsOf 𝒱 c M).H0 := by
  rw [Sections.mem_H0_iff]
  show rM M inf_le_left (rM M le_top s) = rM M inf_le_right (rM M le_top s)
  rw [moduleRes_moduleRes, moduleRes_moduleRes]

noncomputable def sectionsToH0 : letI := moduleSectionsOfHom c M ⊤; Γ(M, ⊤) →ₗ[R] (sectionsOf 𝒱 c M).H0 :=
  letI := moduleSectionsOfHom c M ⊤
  letI := moduleSectionsOfHom c M 𝒱.U0
  letI := moduleSectionsOfHom c M 𝒱.U1
  LinearMap.codRestrict ((sectionsOf 𝒱 c M).H0)
    ((show Γ(M, ⊤) →ₗ[R] (sectionsOf 𝒱 c M).M0 from restrictSections c M (le_top : 𝒱.U0 ≤ ⊤)).prod
      (show Γ(M, ⊤) →ₗ[R] (sectionsOf 𝒱 c M).M1 from restrictSections c M (le_top : 𝒱.U1 ≤ ⊤)))
    (fun s => restrict_mem_H0 𝒱 c M s)

theorem sectionsToH0_apply_coe (s : Γ(M, ⊤)) :
    letI := moduleSectionsOfHom c M ⊤
    ((sectionsToH0 𝒱 c M s : (sectionsOf 𝒱 c M).M0 × (sectionsOf 𝒱 c M).M1)) =
      (M.presheaf.map (homOfLE (le_top : 𝒱.U0 ≤ ⊤)).op s,
        M.presheaf.map (homOfLE (le_top : 𝒱.U1 ≤ ⊤)).op s) := rfl

theorem sectionsToH0_injective : letI := moduleSectionsOfHom c M ⊤; Function.Injective (sectionsToH0 𝒱 c M) := by
  letI := moduleSectionsOfHom c M ⊤
  intro s t hst
  have h := congrArg Subtype.val hst
  rw [sectionsToH0_apply_coe, sectionsToH0_apply_coe] at h
  exact TopCat.Sheaf.eq_of_locally_eq₂ (F M) (homOfLE (le_top : 𝒱.U0 ≤ ⊤)) (homOfLE (le_top : 𝒱.U1 ≤ ⊤))
    𝒱.sup_eq_top.ge s t (congrArg Prod.fst h) (congrArg Prod.snd h)

def U2 : Bool → X.Opens := fun b => cond b 𝒱.U1 𝒱.U0

omit [CommRing R] in
theorem iSup_U2 : iSup (U2 𝒱) = ⊤ := by
  rw [← 𝒱.sup_eq_top]
  apply le_antisymm
  · exact iSup_le fun b => by cases b <;> simp [U2]
  · exact sup_le (le_iSup (U2 𝒱) false) (le_iSup (U2 𝒱) true)

theorem sectionsToH0_surjective : letI := moduleSectionsOfHom c M ⊤; Function.Surjective (sectionsToH0 𝒱 c M) := by
  letI := moduleSectionsOfHom c M ⊤
  rintro ⟨⟨p0, p1⟩, hp⟩
  have hp' : rM M inf_le_left p0 = rM M inf_le_right p1 :=
    (Sections.mem_H0_iff _ _).mp hp

  let sf : ∀ b : Bool, (F M).1.obj (op (U2 𝒱 b)) := fun b => match b with
    | false => p0
    | true => p1
  have hcomp : TopCat.Presheaf.IsCompatible (F M).1 (U2 𝒱) sf := by
    intro i j
    show M.presheaf.map _ (sf i) = M.presheaf.map _ (sf j)
    have eL := presheaf_map_op_eq_restrict (M := M) (Opens.infLELeft (U2 𝒱 i) (U2 𝒱 j)) (sf i)
    have eR := presheaf_map_op_eq_restrict (M := M) (Opens.infLERight (U2 𝒱 i) (U2 𝒱 j)) (sf j)
    rw [eL, eR]
    cases i <;> cases j
    · rfl
    ·
      exact hp'
    ·
      show rM M (inf_le_left : 𝒱.U1 ⊓ 𝒱.U0 ≤ 𝒱.U1) p1 = rM M (inf_le_right : 𝒱.U1 ⊓ 𝒱.U0 ≤ 𝒱.U0) p0
      have h10 : 𝒱.U1 ⊓ 𝒱.U0 ≤ 𝒱.U0 ⊓ 𝒱.U1 := le_of_eq (inf_comm _ _)
      have key1 : rM M h10 (rM M (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0) p0) =
          rM M (inf_le_right : 𝒱.U1 ⊓ 𝒱.U0 ≤ 𝒱.U0) p0 :=
        moduleRes_moduleRes M (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0) h10 p0
      have key2 : rM M h10 (rM M (inf_le_right : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1) p1) =
          rM M (inf_le_left : 𝒱.U1 ⊓ 𝒱.U0 ≤ 𝒱.U1) p1 :=
        moduleRes_moduleRes M (inf_le_right : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1) h10 p1
      exact key2.symm.trans ((congrArg (fun z => rM M h10 z) hp').symm.trans key1)
    · rfl
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' (F M) (U2 𝒱) ⊤ (fun b => homOfLE le_top)
    (iSup_U2 𝒱).ge sf hcomp
  refine ⟨s, Subtype.ext ?_⟩
  exact (sectionsToH0_apply_coe 𝒱 c M s).trans (Prod.ext (hs false) (hs true))

theorem exists_linearEquiv :
    letI := moduleSectionsOfHom c M ⊤
    ∃ e : Γ(M, ⊤) ≃ₗ[R] (sectionsOf 𝒱 c M).H0, ∀ s : Γ(M, ⊤),
      ((e s : (sectionsOf 𝒱 c M).M0 × (sectionsOf 𝒱 c M).M1)) =
        (M.presheaf.map (homOfLE (le_top : 𝒱.U0 ≤ ⊤)).op s,
          M.presheaf.map (homOfLE (le_top : 𝒱.U1 ≤ ⊤)).op s) := by
  letI := moduleSectionsOfHom c M ⊤
  exact ⟨LinearEquiv.ofBijective (sectionsToH0 𝒱 c M) ⟨sectionsToH0_injective 𝒱 c M, sectionsToH0_surjective 𝒱 c M⟩,
    fun s => sectionsToH0_apply_coe 𝒱 c M s⟩

end ModH0

/-- **Global sections as two-chart Čech `H⁰`.** Upstream
`AlgebraicGeometry.Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_H0`. -/
theorem exists_linearEquiv_sectionsOf_H0
    {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : TwoAffineOpenCover X) (c : X ⟶ Spec (.of R))
    (M : X.Modules) :
    letI := moduleSectionsOfHom c M ⊤
    ∃ e : Γ(M, ⊤) ≃ₗ[R] (sectionsOf 𝒱 c M).H0, ∀ s : Γ(M, ⊤),
      ((e s : (sectionsOf 𝒱 c M).M0 × (sectionsOf 𝒱 c M).M1)) =
        (M.presheaf.map (homOfLE (le_top : 𝒱.U0 ≤ ⊤)).op s,
          M.presheaf.map (homOfLE (le_top : 𝒱.U1 ≤ ⊤)).op s) :=
  ModH0.exists_linearEquiv 𝒱 c M

end BirkarProblem6.Ports.Gln.TwoAffineOpenCover
