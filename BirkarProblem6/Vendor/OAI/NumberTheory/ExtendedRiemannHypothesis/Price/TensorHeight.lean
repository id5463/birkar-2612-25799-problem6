/-
Third-party port from openai/math (Apache License 2.0).

Upstream repository: https://github.com/openai/math
Upstream commit:     25d68c071b4859f800ddbe07a3d51f37830104d2
Upstream path:       lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/TensorHeight.lean
Upstream module:     OAI.NumberTheory.ExtendedRiemannHypothesis.Price.TensorHeight
Local module:        BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.TensorHeight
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

public import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Obstruction
import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Arith.Geometry.Transference
import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square
import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Existence
import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Schanuel.Cube.Amplification
import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final
import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric
import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree
import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Tensor.Robust.Final
import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Tensor.Tropical.Crossing
import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing
import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Kirsz

/-!
# A tensor profile with a height obstruction

Combine the diagonal estimates with the geometric price bounds and
transference. Cube amplification then provides the height obstruction.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open OAI.NumberTheory.Transcendence Tensor Diagonal WireGeometry
open OAI.NumberTheory.Transcendence.Schanuel

private theorem noCrossing : NoCrossing := by
  have panels := @HasPanelCert.assemblyStep HasNames.assemblyStep
  have compression := @PatchImpliesCompression.assemblyStep panels
    HasOpenLift.assemblyStep SparseGenus.assemblyStep HasSeparator.assemblyStep
  have meso := @HasMeso.assemblyStep Graded.Numeric.assemblyStep
  have phaseA := @CompressionImpliesPhaseA.assemblyStep SparseGenus.assemblyStep meso
  exact NoCrossing.assemblyStep Host.assemblyStep CrossingImpliesPatch.assemblyStep
    compression phaseA Recut.assemblyStep

/-- A tight conic profile with a height obstruction on each number field containing `i`. -/
public theorem heightObstruction : TensorHeight.HeightObstruction := by
  have block := @Tropical.assemblyStepBlock PriceGeometry.assemblyStep
    MetricResults.assemblyStep noCrossing
  have laws := @TensorPrice.of_estimates Arith.TransferLaws.assemblyStep
    (@RobustPrice.assemblyStep block) PriceGeometry.assemblyStep
  exact TensorHeight.HeightObstruction.of_estimates laws (@Cube.of_estimates laws)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
