/-
Adapted from constantterm/gln (Levent Alpöge), commit 9924a353b78b2920c20fdf585ae0e302d6206451, Apache-2.0.

  Upstream repository: https://github.com/constantterm/gln
  Exact commit:        9924a353b78b2920c20fdf585ae0e302d6206451 (branch main)
  Upstream license:    Apache License 2.0 (full text in LICENSES/Apache-2.0.txt
                       and at http://www.apache.org/licenses/LICENSE-2.0)
  Upstream file path:  AlgebraicGeometry/CurvesAndAbelianSchemes/Definitions/AlgebraicGeometry/TwoChartCechSections.lean
  Local file path:     BirkarProblem6/Ports/Gln/FibreSections/TwoChartCechSections.lean
  Upstream module:     AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicGeometry.TwoChartCechSections
  Local module:        BirkarProblem6.Ports.Gln.FibreSections.TwoChartCechSections

Adapted / import-path-only changes made by this port:
  * Upstream declares everything in `namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover`. Here the
    block lives in `namespace BirkarProblem6.Ports.Gln.TwoAffineOpenCover`, i.e. in the same namespace
    as the ported `TwoAffineOpenCover` structure of the sibling file, so the declarations are
    `…TwoAffineOpenCover.moduleSectionsOfHom`, `…TwoAffineOpenCover.isScalarTower_sections`,
    `…TwoAffineOpenCover.restrictSections`, `…TwoAffineOpenCover.restrictSections_apply`,
    `…TwoAffineOpenCover.sectionsOf` and the `sectionsOf_*` computation lemmas. Dot notation
    (`X.Modules`, `M.presheaf.map`, `𝒱.U0`, …) is unchanged.
  * Upstream's `namespace AlgebraicGeometry` scope is replaced by an explicit
    `open AlgebraicGeometry` (for the names `Scheme`, `Spec`, `IsAffineOpen`, `IsAffineHom`, …) plus
    `open scoped AlgebraicGeometry`, which is what activates the module-section notation `Γ(M, U)`.
  * The upstream imports (`…Definitions.CechCohomology.TwoAffineOpenCover` and
    `Mathlib.AlgebraicGeometry.Modules.Sheaf`) are replaced by `import Mathlib` and the sibling port
    `BirkarProblem6.Ports.Gln.FibreSections.TwoAffineOpenCover`.
  * The two occurrences of `TwoChartCech.Sections (𝒱.cover c)` are written `Sections (𝒱.cover c)`
    (brought into scope by `open BirkarProblem6.Ports.Gln.TwoChartCech (Cover Sections)`).
  * Upstream writes the cover type by dot notation, `X.TwoAffineOpenCover`; that form resolves as
    `AlgebraicGeometry.Scheme.TwoAffineOpenCover` and fails here, so the port writes
    `TwoAffineOpenCover X`.
  * Nothing else: definitions, theorems and proofs are unchanged from upstream.
-/

import Mathlib
import BirkarProblem6.Ports.Gln.FibreSections.TwoAffineOpenCover

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

open AlgebraicGeometry

open scoped AlgebraicGeometry

namespace BirkarProblem6.Ports.Gln.TwoAffineOpenCover

open BirkarProblem6.Ports.Gln.TwoChartCech (Cover Sections)

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

/-- The `R`-module structure on sections `Γ(M, U)` of an `O_X`-module over `Spec R`, induced by
`c : X ⟶ Spec R` through `TwoAffineOpenCover.algebraOfHom c U`. -/
@[reducible] def moduleSectionsOfHom (c : X ⟶ Spec (.of R)) (M : X.Modules) (U : X.Opens) :
    Module R Γ(M, U) :=
  letI := TwoAffineOpenCover.algebraOfHom c U
  Module.compHom Γ(M, U) (algebraMap R Γ(X, U))

theorem isScalarTower_sections (c : X ⟶ Spec (.of R)) (M : X.Modules) (U : X.Opens) :
    letI := TwoAffineOpenCover.algebraOfHom c U; letI := moduleSectionsOfHom c M U
    IsScalarTower R Γ(X, U) Γ(M, U) :=
  letI := TwoAffineOpenCover.algebraOfHom c U; letI := moduleSectionsOfHom c M U
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

def restrictSections (c : X ⟶ Spec (.of R)) (M : X.Modules) {U V : X.Opens} (h : V ≤ U) :
    letI := moduleSectionsOfHom c M U; letI := moduleSectionsOfHom c M V
    Γ(M, U) →ₗ[R] Γ(M, V) :=
  letI := TwoAffineOpenCover.algebraOfHom c U; letI := TwoAffineOpenCover.algebraOfHom c V
  letI := moduleSectionsOfHom c M U; letI := moduleSectionsOfHom c M V
  { toFun := fun x => M.presheaf.map (homOfLE h).op x
    map_add' := fun x y => map_add _ x y
    map_smul' := fun r x => by
      show M.presheaf.map (homOfLE h).op ((algebraMap R Γ(X, U) r) • x)
        = (algebraMap R Γ(X, V) r) • M.presheaf.map (homOfLE h).op x
      rw [Scheme.Modules.map_smul]
      congr 1
      exact (TwoAffineOpenCover.restrictAlgHom c h).commutes r }

theorem restrictSections_apply (c : X ⟶ Spec (.of R)) (M : X.Modules) {U V : X.Opens} (h : V ≤ U) (x : Γ(M, U)) :
    letI := moduleSectionsOfHom c M U; letI := moduleSectionsOfHom c M V
    restrictSections c M h x = M.presheaf.map (homOfLE h).op x := rfl

variable (𝒱 : TwoAffineOpenCover X) (c : X ⟶ Spec (.of R)) (M : X.Modules)

/-- The two-chart Čech data of the module `M` for the two-affine-open cover `𝒱` and the
`R`-scheme structure `c : X ⟶ Spec R`. -/
def sectionsOf : Sections (𝒱.cover c) :=
  letI : Module (𝒱.cover c).A0 Γ(M, 𝒱.U0) := inferInstanceAs (Module Γ(X, 𝒱.U0) Γ(M, 𝒱.U0))
  letI : Module (𝒱.cover c).A1 Γ(M, 𝒱.U1) := inferInstanceAs (Module Γ(X, 𝒱.U1) Γ(M, 𝒱.U1))
  letI : Module (𝒱.cover c).A01 Γ(M, 𝒱.U0 ⊓ 𝒱.U1) :=
    inferInstanceAs (Module Γ(X, 𝒱.U0 ⊓ 𝒱.U1) Γ(M, 𝒱.U0 ⊓ 𝒱.U1))
  letI : Module R Γ(M, 𝒱.U0) := moduleSectionsOfHom c M 𝒱.U0
  letI : Module R Γ(M, 𝒱.U1) := moduleSectionsOfHom c M 𝒱.U1
  letI : Module R Γ(M, 𝒱.U0 ⊓ 𝒱.U1) := moduleSectionsOfHom c M (𝒱.U0 ⊓ 𝒱.U1)
  haveI : IsScalarTower R (𝒱.cover c).A0 Γ(M, 𝒱.U0) := isScalarTower_sections c M 𝒱.U0
  haveI : IsScalarTower R (𝒱.cover c).A1 Γ(M, 𝒱.U1) := isScalarTower_sections c M 𝒱.U1
  haveI : IsScalarTower R (𝒱.cover c).A01 Γ(M, 𝒱.U0 ⊓ 𝒱.U1) := isScalarTower_sections c M (𝒱.U0 ⊓ 𝒱.U1)
  { M0 := Γ(M, 𝒱.U0)
    M1 := Γ(M, 𝒱.U1)
    M01 := Γ(M, 𝒱.U0 ⊓ 𝒱.U1)
    r0 := restrictSections c M inf_le_left
    r1 := restrictSections c M inf_le_right
    r0_smul := fun a m => by
      exact Scheme.Modules.map_smul M (homOfLE (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0)) a m
    r1_smul := fun a m => by
      exact Scheme.Modules.map_smul M (homOfLE (inf_le_right : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1)) a m }

theorem sectionsOf_M0 : (sectionsOf 𝒱 c M).M0 = Γ(M, 𝒱.U0) := rfl
theorem sectionsOf_M1 : (sectionsOf 𝒱 c M).M1 = Γ(M, 𝒱.U1) := rfl
theorem sectionsOf_M01 : (sectionsOf 𝒱 c M).M01 = Γ(M, 𝒱.U0 ⊓ 𝒱.U1) := rfl
theorem sectionsOf_r0_apply (x : Γ(M, 𝒱.U0)) :
    (sectionsOf 𝒱 c M).r0 (show (sectionsOf 𝒱 c M).M0 from x)
      = M.presheaf.map (homOfLE (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0)).op x := rfl
theorem sectionsOf_r1_apply (x : Γ(M, 𝒱.U1)) :
    (sectionsOf 𝒱 c M).r1 (show (sectionsOf 𝒱 c M).M1 from x)
      = M.presheaf.map (homOfLE (inf_le_right : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1)).op x := rfl

end BirkarProblem6.Ports.Gln.TwoAffineOpenCover

end
