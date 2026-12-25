/-
Third-party port from openai/math (Apache License 2.0).

Upstream repository: https://github.com/openai/math
Upstream commit:     25d68c071b4859f800ddbe07a3d51f37830104d2
Upstream path:       lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Scale.lean
Upstream module:     OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Scale
Local module:        BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Scale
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

public import BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft

public section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open MeasureTheory
open scoped Classical

lemma width_image_smul (s : Finset Plane) {a : ℝ} (ha : 0 ≤ a) :
    width (s.image (a • ·)) = a * width s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [width]
  rw [width, width, dite_eq_left hs, dite_eq_left (hs.image _), mul_left_comm a,
    ← integral_const_mul a]
  simp only [Finset.sup'_image, Finset.mul₀_sup' ha, Function.comp_def, real_inner_smul_right]

end OAI.NumberTheory.Transcendence.Tensor.Flat

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Homogeneity of the soft maximum under positive scaling. -/
lemma scaleBot_soft {I : Type*} [Fintype I] {a : ℝ} (ha : 0 < a)
    (w : ℝ) (c : I → WithBot ℝ) :
    scaleBot a (soft w c) = soft (a * w) (fun i => scaleBot a (c i)) := by
  by_cases hw : w = 0
  · rw [hw, mul_zero, soft_zero, soft_zero]
    exact Finset.apply_sup_eq_sup_comp _ (scaleBot_mono ha.le).map_sup (scaleBot_bot a)
  rw [soft, soft, ite_eq_right hw, ite_eq_right (mul_ne_zero ha.ne' hw), scaleBot_scaleBot]
  simp only [scaleBot_scaleBot, mul_inv_rev, inv_mul_cancel_right₀ ha.ne']

end OAI.NumberTheory.ExtendedRiemannHypothesis
