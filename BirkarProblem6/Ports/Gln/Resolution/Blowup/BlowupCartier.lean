/-
Copyright (c) 2026 Levent Alpöge and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from constantterm/gln (Levent Alpöge), commit 9924a353b78b2920c20fdf585ae0e302d6206451, Apache-2.0.
Upstream path: AlgebraicGeometry/Resolution/Blowup/BlowupCartier.lean
Local path:    BirkarProblem6/Ports/Gln/Resolution/Blowup/BlowupCartier.lean
Import/namespace changes: the gln-internal module paths
  AlgebraicGeometry.Resolution.* are rewritten to
  BirkarProblem6.Ports.Gln.Resolution.*; gln's Hironaka namespace is renamed to
  BirkarProblem6.Ports.Gln.Resolution; gln's `end Hironaka` closers are replaced by
  `end BirkarProblem6.Ports.Gln.Resolution`. Declarations and proofs are unchanged
  except for one renamed lemma (see its docstring).
-/
import Mathlib
import BirkarProblem6.Ports.Gln.Resolution.Blowup.AffineBlowup
import BirkarProblem6.Ports.Gln.Resolution.Blowup.BlowupBasic
import BirkarProblem6.Ports.Gln.Resolution.Blowup.ReesGrading
import BirkarProblem6.Ports.Gln.Resolution.ForMathlib.IdealSheafData
import BirkarProblem6.Ports.Gln.Resolution.Statement

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace BirkarProblem6.Ports.Gln.Resolution

universe u

variable {R : Type u} [CommRing R]

def specIdealSheaf (I : Ideal R) : (Spec (CommRingCat.of R)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I)

theorem specIdealSheaf_eq (I : Ideal R) :
    specIdealSheaf I =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I) := rfl

theorem specIdealSheaf_ideal_top (I : Ideal R) :
    (specIdealSheaf I).ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ =
      Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I :=
  Scheme.IdealSheafData.ofIdealTop_ideal_top _

def chartSectionsIso (I : Ideal R) (a : ↥I) :
    CommRingCat.of (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)) ≅
      Γ(affineBlowup I, affineBlowupChart I a ''ᵁ ⊤) :=
  (Scheme.ΓSpecIso
      (CommRingCat.of (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)))).symm ≪≫
    ((affineBlowupChart I a).appIso ⊤).symm

theorem chartSectionsIso_hom (I : Ideal R) (a : ↥I) :
    (chartSectionsIso I a).hom =
      (Scheme.ΓSpecIso
          (CommRingCat.of
            (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)))).inv ≫
        ((affineBlowupChart I a).appIso ⊤).inv := rfl

theorem chartSectionsIso_hom_apply (I : Ideal R) (a : ↥I)
    (x : HomogeneousLocalization.Away (reesGrading I) (reesGen I a)) :
    (chartSectionsIso I a).hom.hom x =
      ((affineBlowupChart I a).appIso ⊤).inv.hom
        ((Scheme.ΓSpecIso
            (CommRingCat.of
              (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)))).inv.hom x) := rfl

private theorem appLE_aux {Z : Scheme.{u}} {A : CommRingCat.{u}} (U : Z.Opens) (hU : U = ⊤)
    (φ : A ⟶ Γ(Z, U)) (h : (⊤ : Z.Opens) ≤ U) (ψ : A ⟶ Γ(Z, (⊤ : Z.Opens)))
    (hφ : HEq φ ψ) : φ ≫ Z.presheaf.map (homOfLE h).op = ψ := by
  subst hU
  obtain rfl : φ = ψ := eq_of_heq hφ
  rw [show (homOfLE h : (⊤ : Z.Opens) ⟶ ⊤) = 𝟙 (⊤ : Z.Opens) from rfl]
  simp

private theorem appLE_top_eq_appTop {Z S : Scheme.{u}} (f : Z ⟶ S)
    (h : (⊤ : Z.Opens) ≤ f ⁻¹ᵁ (⊤ : S.Opens)) : f.appLE ⊤ ⊤ h = f.appTop :=
  appLE_aux (f ⁻¹ᵁ (⊤ : S.Opens)) (le_antisymm le_top h) (f.app ⊤) h f.appTop HEq.rfl

private theorem appLE_image_top_comp_appIso {Z X S : Scheme.{u}} (g : Z ⟶ X)
    [IsOpenImmersion g] (p : X ⟶ S)
    (e : (g ''ᵁ (⊤ : Z.Opens)) ≤ p ⁻¹ᵁ (⊤ : S.Opens)) :
    p.appLE ⊤ (g ''ᵁ ⊤) e ≫ (g.appIso ⊤).hom = (g ≫ p).appTop := by
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
  exact appLE_top_eq_appTop (g ≫ p) _

theorem chartRingHom_comp_chartSectionsIso_hom (I : Ideal R) (a : ↥I) :
    CommRingCat.ofHom (chartRingHom I a) ≫ (chartSectionsIso I a).hom =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (AffineBlowup.toSpec I).appLE ⊤ (affineBlowupChart I a ''ᵁ ⊤)
          (le_top.trans_eq (Scheme.Hom.preimage_top (AffineBlowup.toSpec I)).symm) := by
  rw [chartSectionsIso_hom, ← Category.assoc, Iso.comp_inv_eq, Category.assoc,
    appLE_image_top_comp_appIso, affineBlowupChart_comp_toSpec, algebraMap_chart_eq]
  exact Scheme.ΓSpecIso_inv_naturality _

theorem comap_toSpec_ideal_chart (I : Ideal R) (a : ↥I)
    (hW : IsAffineOpen (affineBlowupChart I a ''ᵁ ⊤)) :
    ((specIdealSheaf I).comap (AffineBlowup.toSpec I)).ideal ⟨_, hW⟩ =
      Ideal.span {(chartSectionsIso I a).hom.hom (chartRingHom I a (a : R))} := by
  have hcomp := congrArg CommRingCat.Hom.hom (chartRingHom_comp_chartSectionsIso_hom I a)
  rw [CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hcomp
  have key : Ideal.map ((AffineBlowup.toSpec I).appLE ⊤ (affineBlowupChart I a ''ᵁ ⊤)
        (le_top.trans_eq (Scheme.Hom.preimage_top (AffineBlowup.toSpec I)).symm)).hom
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I)
      = Ideal.span {(chartSectionsIso I a).hom.hom (chartRingHom I a (a : R))} := by
    rw [Ideal.map_map, ← hcomp, ← Ideal.map_map, map_ideal_chartRingHom, Ideal.map_span,
      Set.image_singleton]
  rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE (specIdealSheaf I) (AffineBlowup.toSpec I)
      ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ ⟨_, hW⟩
      (le_top.trans_eq (Scheme.Hom.preimage_top (AffineBlowup.toSpec I)).symm)]
  rw [specIdealSheaf_ideal_top]
  exact key

theorem isEffectiveCartier_comap_toSpec (I : Ideal R) :
    IsEffectiveCartier ((specIdealSheaf I).comap (AffineBlowup.toSpec I)) := by
  intro x
  obtain ⟨a, hx⟩ : ∃ a : ↥I, x ∈ Set.range (affineBlowupChart I a).base :=
    ⟨(affineBlowupAffineOpenCover I).idx x, (affineBlowupAffineOpenCover I).covers x⟩
  have hW := (isAffineOpen_top (Spec (CommRingCat.of
      (HomogeneousLocalization.Away (reesGrading I) (reesGen I a))))).image_of_isOpenImmersion
      (affineBlowupChart I a)
  refine ⟨⟨_, hW⟩, (chartSectionsIso I a).hom.hom (chartRingHom I a (a : R)), ?_, ?_,
    comap_toSpec_ideal_chart I a hW⟩
  · obtain ⟨y, hy⟩ := hx
    exact ⟨y, trivial, hy⟩
  · exact mem_nonZeroDivisors_of_iso (chartSectionsIso I a) (chartRingHom_mem_nonZeroDivisors I a)

end BirkarProblem6.Ports.Gln.Resolution
