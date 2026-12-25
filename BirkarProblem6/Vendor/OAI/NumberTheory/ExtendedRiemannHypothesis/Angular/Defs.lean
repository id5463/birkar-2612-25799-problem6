/-
Third-party port from openai/math (Apache License 2.0).

Upstream repository: https://github.com/openai/math
Upstream commit:     25d68c071b4859f800ddbe07a3d51f37830104d2
Upstream path:       lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Angular/Defs.lean
Upstream module:     OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Defs
Local module:        BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Defs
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

module
public import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Tensor.Price
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Two measures on the momentum plane

`angular` (μ) is supported on the unit circle; `radial` (Λ) uses in addition
the distance `r > 0` from the origin with measure `dr/r²`.
Both definitions use the Euclidean `Plane` itself as carrier, to ease writing
integrals and comparing piecewise linear profiles there.
-/

public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor

/-- Half arc length on the unit circle in the momentum plane. -/
def angular : Measure Plane :=
  (2 : ENNReal)⁻¹ • (volume : Measure Plane).toSphere.map Subtype.val

lemma angular_def :
    angular = (2 : ENNReal)⁻¹ • (volume : Measure Plane).toSphere.map Subtype.val := by
  unfold angular
  rfl

instance : IsFiniteMeasure angular :=
  Measure.smul_finite _ (by simp)

/-- The distance variable's measure in Λ. -/
@[expose] def rayMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity (fun r => ENNReal.ofReal ((r ^ 2)⁻¹))

/-- Λ: half arc length times `dr/r²` in polar coordinates. -/
def radial : Measure Plane :=
  (angular.prod rayMeasure).map (fun x => x.2 • x.1)

lemma radial_def : radial = (angular.prod rayMeasure).map (fun x => x.2 • x.1) := by
  unfold radial
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis
