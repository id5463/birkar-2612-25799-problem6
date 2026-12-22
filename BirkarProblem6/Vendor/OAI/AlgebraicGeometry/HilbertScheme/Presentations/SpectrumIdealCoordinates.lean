/-
Third-party port from openai/math (Apache License 2.0).

Upstream repository: https://github.com/openai/math
Upstream commit:     25d68c071b4859f800ddbe07a3d51f37830104d2
Upstream path:       lean/OAI/AlgebraicGeometry/HilbertScheme/Presentations/SpectrumIdealCoordinates.lean
Upstream module:     OAI.AlgebraicGeometry.HilbertScheme.Presentations.SpectrumIdealCoordinates
Local module:        BirkarProblem6.Vendor.OAI.AlgebraicGeometry.HilbertScheme.Presentations.SpectrumIdealCoordinates
Copyright:           Copyright (c) 2026 OpenAI. All rights reserved.
License:             Apache License 2.0 (see NOTICE and LICENSES/Apache-2.0.txt;
                     full text at http://www.apache.org/licenses/LICENSE-2.0)

Scope of modifications: only the import module paths were rewritten to
`BirkarProblem6.Vendor.OAI.*`; all source namespaces and declarations are
unchanged (只改写了 import 模块路径到 `BirkarProblem6.Vendor.OAI.*`，源码命名空间与声明未改动).
This ported file retains its upstream Apache License 2.0 and OpenAI copyright;
it is not relicensed under this repository's MITNC-1.0 license, which applies
only to original project contributions of this repository.
-/

import BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.IdealFunctoriality

/-! # Spectrum Ideal Coordinates -/

namespace OAI.AlgebraicGeometry.HilbertScheme.Presentations.SpectrumIdealCoordinates

noncomputable section

/-! Actual ideal sheaves on an affine spectrum have their ordinary ring
ideals as coordinates, naturally for both image and inverse image. -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

def spectrumIdealCoordinates (R : CommRingCat.{u}) :
    (Spec R).IdealSheafData ≃o Ideal R :=
  (Scheme.IdealSheafData.equivOfIsAffine (X := Spec R)).toOrderIso.trans
    (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv.idealComapOrderIso

theorem spectrumIdealCoordinates_map {R A : CommRingCat.{u}} (φ : R ⟶ A)
    (I : (Spec A).IdealSheafData) :
    spectrumIdealCoordinates R (I.map (Spec.map φ)) =
      (spectrumIdealCoordinates A I).comap φ.hom := by
  change (Scheme.IdealSheafData.equivOfIsAffine (I.map (Spec.map φ))).comap
    (Scheme.ΓSpecIso R).inv.hom =
      ((Scheme.IdealSheafData.equivOfIsAffine I).comap (Scheme.ΓSpecIso A).inv.hom).comap φ.hom
  rw [AbelianModuli.HilbertConstruction.Affine.IdealFunctoriality.affine_ideal_map, Ideal.comap_comap, Ideal.comap_comap]
  have he : (Spec.map φ).appTop.hom.comp (Scheme.ΓSpecIso R).inv.hom =
      (Scheme.ΓSpecIso A).inv.hom.comp φ.hom :=
    congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality φ).symm
  rw [he]

theorem spectrumIdealCoordinates_comap {R A : CommRingCat.{u}} (φ : R ⟶ A)
    (I : (Spec R).IdealSheafData) :
    spectrumIdealCoordinates A (I.comap (Spec.map φ)) =
      (spectrumIdealCoordinates R I).map φ.hom := by
  let ER := spectrumIdealCoordinates R
  let EA := spectrumIdealCoordinates A
  have hiff (J : (Spec A).IdealSheafData) :
      EA (I.comap (Spec.map φ)) ≤ EA J ↔ (ER I).map φ.hom ≤ EA J := by
    rw [EA.le_iff_le, ← Scheme.IdealSheafData.le_map_iff_comap_le,
      Ideal.map_le_iff_le_comap, ← spectrumIdealCoordinates_map φ J]
    exact ER.le_iff_le.symm
  apply le_antisymm
  · have h := (hiff (EA.symm ((ER I).map φ.hom))).mpr
      (EA.apply_symm_apply _).symm.le
    exact h.trans_eq (EA.apply_symm_apply _)
  · exact (hiff (I.comap (Spec.map φ))).mp le_rfl

theorem spectrumIdealCoordinates_kernel {R A : CommRingCat.{u}} (φ : R ⟶ A) :
    spectrumIdealCoordinates R (Spec.map φ).ker = RingHom.ker φ.hom := by
  rw [← Scheme.IdealSheafData.map_bot, spectrumIdealCoordinates_map, OrderIso.map_bot]
  rfl

end

end OAI.AlgebraicGeometry.HilbertScheme.Presentations.SpectrumIdealCoordinates
