/-
Third-party port from openai/math (Apache License 2.0).

Upstream repository: https://github.com/openai/math
Upstream commit:     25d68c071b4859f800ddbe07a3d51f37830104d2
Upstream path:       lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Residue.lean
Upstream module:     OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Residue
Local module:        BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Residue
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

public import BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula
import BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sampling
import BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Tangent
import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Arith.Place.Value

/-!
# Reduction inequality from the product formula

For every residue homomorphism, product formula yields a cold price dominating
a cold price on the residue field along that homomorphism, on integral
tensors. In fact, we don't need the archimedean estimate here -- only
the existence of a thermal sample.

See the paper at `r:residue`. For this application we state the bound on
**globally** integral tensors, which suffices here. The general residue
price construction in `Price.Tangent` also works with local integral
lifts.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice

open NumberField OAI.NumberTheory.Transcendence Arith Tensor

variable {A K F : Type} [Field A] [Field K] [NumberField K] [Field F]

public theorem ProductFormulaAt.exists_reduction {H : ColdPrice A} {i : K →+* A} (h : H.ProductFormulaAt i)
    (ρ : 𝓞 K →+* F) (hρ : Function.Surjective ρ) :
    ∃ J : ColdPrice F, ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → 𝓞 K),
      J.val L (ρ ∘ T) ≤ H.val L (fun x => i (T x)) := by
  have hmax := RingHom.ker_isMaximal_of_surjective ρ hρ
  let v : FinPlace K :=
    ⟨RingHom.ker ρ, hmax.isPrime,
      Ring.ne_bot_of_isMaximal_of_not_isField hmax (RingOfIntegers.not_isField K)⟩
  obtain ⟨P⟩ := h.sample_nonempty zero_lt_one v
  let j := i.comp (algebraMap (𝓞 K) K)
  have hj r : P.av (j r) = v.abv r := (P.av_map r).trans (Real.rpow_one _)
  have hi r : P.av (j r) ≤ 1 := (hj r).trans_le (v.abv_le_one r)
  have hv r : P.av (j r) < 1 ↔ ρ r = 0 := by
    rw [hj, v.abv_lt_one_iff]; rfl
  obtain ⟨J,hJ⟩ := P.price.exists_residue j ρ hρ hi hv
  exact ⟨J, fun L T => (hJ L T).trans (P.upper L (fun _ => hi _))⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
