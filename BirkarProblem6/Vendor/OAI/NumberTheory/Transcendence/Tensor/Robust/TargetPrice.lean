/-
Third-party port from openai/math (Apache License 2.0).

Upstream repository: https://github.com/openai/math
Upstream commit:     25d68c071b4859f800ddbe07a3d51f37830104d2
Upstream path:       lean/OAI/NumberTheory/Transcendence/Tensor/Robust/TargetPrice.lean
Upstream module:     OAI.NumberTheory.Transcendence.Tensor.Robust.TargetPrice
Local module:        BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Tensor.Robust.TargetPrice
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

public import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Tensor.Robust.Spec
import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Tensor.Price.Width

/-! Targets trivially have the nominal price, by the price rules. -/

public section
namespace OAI.NumberTheory.Transcendence.Tensor

theorem IsTarget.tp {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}
    (h : IsTarget L Y w) : TP L Y w := by
  induction h with
  | wire => exact tp_wire _ _ _
  | triple => exact tp_triple _ _ _ _
  | prod h₁ h₂ i₁ i₂ =>
    have := h₁.finite
    have := h₂.finite
    exact i₁.tmul i₂
  | pi h ih =>
    have := fun i => (h i).finite
    exact TP.tpi ih
  | reindex h e he hU ih =>
    have := h.finite
    exact (ih.pull (f := e) (fun _ _ _ => (he ..).mp)).congr fun _ => (hU _).symm

end OAI.NumberTheory.Transcendence.Tensor
