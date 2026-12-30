/-
Adapted from constantterm/gln (Levent Alpöge), commit 9924a353b78b2920c20fdf585ae0e302d6206451, Apache-2.0.

  Upstream repository: https://github.com/constantterm/gln
  Exact commit:        9924a353b78b2920c20fdf585ae0e302d6206451 (branch main)
  Upstream license:    Apache License 2.0 (full text in LICENSES/Apache-2.0.txt
                       and at http://www.apache.org/licenses/LICENSE-2.0)
  Upstream file path:  AlgebraicGeometry/CurvesAndAbelianSchemes/Definitions/CechCohomology/TwoAffineOpenCover.lean
  Local file path:     BirkarProblem6/Ports/Gln/FibreSections/TwoAffineOpenCover.lean
  Upstream module:     AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoAffineOpenCover
  Local module:        BirkarProblem6.Ports.Gln.FibreSections.TwoAffineOpenCover

Adapted / import-path-only changes made by this port:
  * Upstream declares its objects in `namespace AlgebraicGeometry` as `Scheme.TwoAffineOpenCover`
    (with `namespace Scheme.TwoAffineOpenCover` for the API). Here the whole block lives in
    `namespace BirkarProblem6.Ports.Gln.TwoAffineOpenCover`, so the structure and its API are
    `BirkarProblem6.Ports.Gln.TwoAffineOpenCover.TwoAffineOpenCover`,
    `…TwoAffineOpenCover.specMap`, `…TwoAffineOpenCover.algebraOfHom`,
    `…TwoAffineOpenCover.restrictAlgHom`, `…TwoAffineOpenCover.cover`, `…TwoAffineOpenCover.toH0`,
    `…TwoAffineOpenCover.pullback`, … Dot notation `X.TwoAffineOpenCover` / `𝒱.U0` / `𝒱.cover c` is
    unchanged.
  * Upstream's `namespace AlgebraicGeometry` scope is replaced by an explicit
    `open AlgebraicGeometry` (for the names `Scheme`, `Spec`, `IsAffineOpen`, `IsAffineHom`, …) plus
    `open scoped AlgebraicGeometry`, which is what activates the section notation `Γ(X, U)`.
  * The upstream import of `…Definitions.CechCohomology.TwoChartCech` is replaced by the sibling port
    `BirkarProblem6.Ports.Gln.FibreSections.TwoChartCech`; the three granular Mathlib imports
    (`Mathlib.AlgebraicGeometry.AffineScheme`, `…Pullbacks`, `…Morphisms.Affine`) are replaced by the
    umbrella `import Mathlib`.
  * `TwoChartCech.Cover`, `TwoChartCech.Sections` and `TwoChartCech.Sections.mem_H0_iff` are written
    `Cover`, `Sections`, `Sections.mem_H0_iff` (brought into scope by
    `open BirkarProblem6.Ports.Gln.TwoChartCech (Cover Sections)`).
  * Nothing else: the structures, definitions, theorems and proofs are unchanged from upstream.
-/

import Mathlib
import BirkarProblem6.Ports.Gln.FibreSections.TwoChartCech

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

open AlgebraicGeometry

open scoped AlgebraicGeometry

namespace BirkarProblem6.Ports.Gln.TwoAffineOpenCover

open BirkarProblem6.Ports.Gln.TwoChartCech (Cover Sections)

/-- A cover of a scheme by **two affine opens**. Upstream
`AlgebraicGeometry.Scheme.TwoAffineOpenCover`. -/
structure TwoAffineOpenCover (X : Scheme.{u}) where

  U0 : X.Opens

  U1 : X.Opens
  isAffineOpen_U0 : IsAffineOpen U0
  isAffineOpen_U1 : IsAffineOpen U1
  sup_eq_top : U0 ⊔ U1 = ⊤
  isAffineOpen_inf : IsAffineOpen (U0 ⊓ U1)

namespace TwoAffineOpenCover

abbrev specMap (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] : Spec (.of A) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R A))

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

@[reducible] def algebraOfHom (c : X ⟶ Spec (.of R)) (U : X.Opens) : Algebra R Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ c.appLE ⊤ U le_top).hom.toAlgebra

theorem algebraMap_algebraOfHom (c : X ⟶ Spec (.of R)) (U : X.Opens) (r : R) :
    (algebraOfHom c U).algebraMap r = (c.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of R)).inv.hom r) :=
  rfl

def restrictAlgHom (c : X ⟶ Spec (.of R)) {U V : X.Opens} (h : V ≤ U) :
    letI := algebraOfHom c U; letI := algebraOfHom c V
    Γ(X, U) →ₐ[R] Γ(X, V) :=
  letI := algebraOfHom c U; letI := algebraOfHom c V
  { (X.presheaf.map (homOfLE h).op).hom with
    commutes' := fun r => by
      change (c.appLE ⊤ U le_top ≫ X.presheaf.map (homOfLE h).op).hom _ = (c.appLE ⊤ V le_top).hom _
      rw [Scheme.Hom.appLE_map] }

variable (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))

def cover : Cover.{u, u} R :=
  letI := algebraOfHom c 𝒱.U0; letI := algebraOfHom c 𝒱.U1; letI := algebraOfHom c (𝒱.U0 ⊓ 𝒱.U1)
  { A0 := Γ(X, 𝒱.U0)
    A1 := Γ(X, 𝒱.U1)
    A01 := Γ(X, 𝒱.U0 ⊓ 𝒱.U1)
    ρ0 := restrictAlgHom c inf_le_left
    ρ1 := restrictAlgHom c inf_le_right }

theorem cover_A0 : (𝒱.cover c).A0 = Γ(X, 𝒱.U0) := rfl
theorem cover_A1 : (𝒱.cover c).A1 = Γ(X, 𝒱.U1) := rfl
theorem cover_A01 : (𝒱.cover c).A01 = Γ(X, 𝒱.U0 ⊓ 𝒱.U1) := rfl
theorem cover_ρ0_apply (x : (𝒱.cover c).A0) :
    (𝒱.cover c).ρ0 x = (X.presheaf.map (homOfLE (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0)).op).hom x := rfl
theorem cover_ρ1_apply (x : (𝒱.cover c).A1) :
    (𝒱.cover c).ρ1 x = (X.presheaf.map (homOfLE (inf_le_right : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1)).op).hom x := rfl

abbrev structureSheafSections : Sections (𝒱.cover c) := (𝒱.cover c).structureSheaf

abbrev lineBundleSections (t : (𝒱.cover c).A01ˣ) : Sections (𝒱.cover c) :=
  (𝒱.cover c).lineBundle t

omit [CommRing R] in
theorem res_res {V₁ V₂ V₃ : X.Opens} (h₂₁ : V₂ ≤ V₁) (h₃₂ : V₃ ≤ V₂) (x : Γ(X, V₁)) :
    (X.presheaf.map (homOfLE h₃₂).op).hom ((X.presheaf.map (homOfLE h₂₁).op).hom x) =
      (X.presheaf.map (homOfLE (h₃₂.trans h₂₁)).op).hom x := by
  rw [← CategoryTheory.ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem restrict_mem_H0 (s : Γ(X, ⊤)) :
    ((X.presheaf.map (homOfLE (le_top : 𝒱.U0 ≤ ⊤)).op).hom s,
      (X.presheaf.map (homOfLE (le_top : 𝒱.U1 ≤ ⊤)).op).hom s)
      ∈ (𝒱.structureSheafSections c).H0 := by
  refine (Sections.mem_H0_iff _ _).mpr ?_
  change (X.presheaf.map (homOfLE (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0)).op).hom
      ((X.presheaf.map (homOfLE (le_top : 𝒱.U0 ≤ ⊤)).op).hom s)
    = ((1 : Γ(X, 𝒱.U0 ⊓ 𝒱.U1)ˣ) : Γ(X, 𝒱.U0 ⊓ 𝒱.U1)) •
      (X.presheaf.map (homOfLE (inf_le_right : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1)).op).hom
        ((X.presheaf.map (homOfLE (le_top : 𝒱.U1 ≤ ⊤)).op).hom s)
  rw [Units.val_one, one_smul, res_res, res_res]

def toH0 : letI := algebraOfHom c ⊤; Γ(X, ⊤) →ₗ[R] (𝒱.structureSheafSections c).H0 :=
  letI := algebraOfHom c ⊤; letI := algebraOfHom c 𝒱.U0; letI := algebraOfHom c 𝒱.U1
  LinearMap.codRestrict _
    (((restrictAlgHom c (le_top : 𝒱.U0 ≤ ⊤)).toLinearMap).prod
      ((restrictAlgHom c (le_top : 𝒱.U1 ≤ ⊤)).toLinearMap))
    (fun s => 𝒱.restrict_mem_H0 c s)

theorem toH0_apply_coe (s : Γ(X, ⊤)) :
    letI := algebraOfHom c ⊤
    ((𝒱.toH0 c s : (𝒱.structureSheafSections c).M0 × (𝒱.structureSheafSections c).M1)) =
      ((X.presheaf.map (homOfLE (le_top : 𝒱.U0 ≤ ⊤)).op).hom s,
        (X.presheaf.map (homOfLE (le_top : 𝒱.U1 ≤ ⊤)).op).hom s) := rfl

section Pullback

variable (A : Type u) [CommRing A] [Algebra R A]

theorem isAffineHom_fst : IsAffineHom (Limits.pullback.fst c (specMap R A)) :=
  MorphismProperty.pullback_fst (P := @IsAffineHom) _ _ inferInstance

def pullback : (Limits.pullback c (specMap R A)).TwoAffineOpenCover :=
  haveI := isAffineHom_fst c A
  { U0 := (Limits.pullback.fst c (specMap R A)) ⁻¹ᵁ 𝒱.U0
    U1 := (Limits.pullback.fst c (specMap R A)) ⁻¹ᵁ 𝒱.U1
    isAffineOpen_U0 := 𝒱.isAffineOpen_U0.preimage _
    isAffineOpen_U1 := 𝒱.isAffineOpen_U1.preimage _
    sup_eq_top := by rw [← Scheme.Hom.preimage_sup, 𝒱.sup_eq_top]; rfl
    isAffineOpen_inf := by rw [← Scheme.Hom.preimage_inf]; exact 𝒱.isAffineOpen_inf.preimage _ }

@[simp] theorem pullback_U0 : (𝒱.pullback c A).U0 = (Limits.pullback.fst c (specMap R A)) ⁻¹ᵁ 𝒱.U0 := rfl
@[simp] theorem pullback_U1 : (𝒱.pullback c A).U1 = (Limits.pullback.fst c (specMap R A)) ⁻¹ᵁ 𝒱.U1 := rfl

end Pullback

end TwoAffineOpenCover

end BirkarProblem6.Ports.Gln.TwoAffineOpenCover

end
