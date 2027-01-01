/-
Third-party port from openai/math (Apache License 2.0).

Upstream repository: https://github.com/openai/math
Upstream commit:     25d68c071b4859f800ddbe07a3d51f37830104d2
Upstream path:       lean/OAI/AlgebraicGeometry/HilbertScheme/Presentations/Affine/IdealCoefficientTests.lean
Upstream module:     OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientTests
Local module:        BirkarProblem6.Vendor.OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientTests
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

import BirkarProblem6.Vendor.OAI.AlgebraicGeometry.HilbertScheme.Presentations.KernelFlatBaseChange
import BirkarProblem6.Vendor.OAI.AlgebraicGeometry.HilbertScheme.Presentations.SpectrumIdealCoordinates

/-! # Ideal Coefficient Tests -/

namespace OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientTests

noncomputable section

/-! A least base ideal containing an ideal on a flat source detects
vanishing after every affine base change. -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u
variable (R : CommRingCat.{u}) {X : Scheme.{u}} (f : X ⟶ Spec R)
variable (K : X.IdealSheafData) (I : Ideal R)

def IsAffineIdealCoefficient : Prop :=
  ∀ J : Ideal R, K ≤ ((SpectrumIdealCoordinates.spectrumIdealCoordinates R).symm J).comap f ↔ I ≤ J

theorem affineIdealCoefficient_unique {J : Ideal R}
    (hI : IsAffineIdealCoefficient R f K I) (hJ : IsAffineIdealCoefficient R f K J) : I = J := by
  exact le_antisymm ((hI J).mp ((hJ J).mpr le_rfl))
    ((hJ I).mp ((hI I).mpr le_rfl))

theorem affineIdealCoefficient_test [Flat f] (hI : IsAffineIdealCoefficient R f K I)
    {A : CommRingCat.{u}} (φ : R ⟶ A) :
    K.comap (pullback.fst f (Spec.map φ)) = ⊥ ↔ I ≤ RingHom.ker φ.hom := by
  rw [KernelFlatBaseChange.ideal_vanishing_flat_baseChange]
  have hk : (Spec.map φ).ker = (SpectrumIdealCoordinates.spectrumIdealCoordinates R).symm (RingHom.ker φ.hom) := by
    apply (SpectrumIdealCoordinates.spectrumIdealCoordinates R).injective
    rw [OrderIso.apply_symm_apply, SpectrumIdealCoordinates.spectrumIdealCoordinates_kernel]
  rw [hk]
  exact hI _

theorem affineIdealCoefficient_of_tests [Flat f]
    (hI : ∀ (A : CommRingCat.{u}) (φ : R ⟶ A),
      K.comap (pullback.fst f (Spec.map φ)) = ⊥ ↔ I ≤ RingHom.ker φ.hom) :
    IsAffineIdealCoefficient R f K I := by
  intro J
  let φ : R ⟶ CommRingCat.of (R ⧸ J) := CommRingCat.ofHom (Ideal.Quotient.mk J)
  have h := hI _ φ
  rw [KernelFlatBaseChange.ideal_vanishing_flat_baseChange] at h
  have hk : (Spec.map φ).ker = (SpectrumIdealCoordinates.spectrumIdealCoordinates R).symm J := by
    apply (SpectrumIdealCoordinates.spectrumIdealCoordinates R).injective
    rw [OrderIso.apply_symm_apply, SpectrumIdealCoordinates.spectrumIdealCoordinates_kernel]
    exact Ideal.mk_ker
  rw [hk] at h
  simpa only [φ, CommRingCat.hom_ofHom, Ideal.mk_ker] using h

end

end OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientTests
