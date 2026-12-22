/-
Third-party port from openai/math (Apache License 2.0).

Upstream repository: https://github.com/openai/math
Upstream commit:     25d68c071b4859f800ddbe07a3d51f37830104d2
Upstream path:       lean/OAI/AlgebraicGeometry/HilbertScheme/Presentations/Affine/IdealCoefficientBaseChange.lean
Upstream module:     OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientBaseChange
Local module:        BirkarProblem6.Vendor.OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientBaseChange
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

import BirkarProblem6.Vendor.OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientTests
import BirkarProblem6.Vendor.OAI.AlgebraicGeometry.HilbertScheme.Presentations.Ideal.PullbackVanishing

/-! # Ideal Coefficient Base Change -/

namespace OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientBaseChange

noncomputable section

/-! Coefficient ideals for flat sources commute with every affine
base change, including non-Noetherian test algebras. -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u
variable {R A : CommRingCat.{u}} {X : Scheme.{u}}
variable (f : X ⟶ Spec R) [Flat f] (K : X.IdealSheafData)
variable (I : Ideal R) (hI : IdealCoefficientTests.IsAffineIdealCoefficient R f K I)
include hI

theorem affineIdealCoefficient_baseChange (φ : R ⟶ A) :
    IdealCoefficientTests.IsAffineIdealCoefficient A (pullback.snd f (Spec.map φ))
      (K.comap (pullback.fst f (Spec.map φ))) (I.map φ.hom) := by
  apply IdealCoefficientTests.affineIdealCoefficient_of_tests
  intro B ψ
  rw [Presentations.Ideal.PullbackVanishing.pullback_ideal_vanishing_comp, ← Spec.map_comp,
    IdealCoefficientTests.affineIdealCoefficient_test R f K I hI,
    Ideal.map_le_iff_le_comap, RingHom.comap_ker]
  rfl

end

end OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientBaseChange
