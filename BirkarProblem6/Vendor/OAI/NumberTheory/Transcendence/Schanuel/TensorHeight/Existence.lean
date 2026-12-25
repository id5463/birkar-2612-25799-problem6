/-
Third-party port from openai/math (Apache License 2.0).

Upstream repository: https://github.com/openai/math
Upstream commit:     25d68c071b4859f800ddbe07a3d51f37830104d2
Upstream path:       lean/OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Existence.lean
Upstream module:     OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Existence
Local module:        BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Existence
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
public import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Schanuel.Cube.Basic
import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Plane
import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Amplification

/-!
# Existence of a profile with a height obstruction

For each number field in ℂ containing i, we construct a tight conic
profile satisfying the height condition used in the Schanuel proof.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

theorem HeightObstruction.of_estimates : TensorPrice.Laws → Cube.Amplification → HeightObstruction := by
  intro laws cube K _ _
  obtain ⟨H, metric, square, v, tight, conic, eq⟩ := cube K K.subtype
  exact ⟨v, tight, conic, height_of_fence K H v eq (fence_plane H
    (fun f => fence_square H metric square f))⟩

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
