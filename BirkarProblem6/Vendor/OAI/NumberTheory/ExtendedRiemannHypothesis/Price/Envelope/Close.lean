/-
Third-party port from openai/math (Apache License 2.0).

Upstream repository: https://github.com/openai/math
Upstream commit:     25d68c071b4859f800ddbe07a3d51f37830104d2
Upstream path:       lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Close.lean
Upstream module:     OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Close
Local module:        BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Close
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

public import BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Spec
import BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Relay

/-!
# Thermalization of the height bound

The height obstruction plus TP upper bound yield the desired
product formula at each field of interest (for the very same cold
price).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence.Tensor

variable {K : Subfield ℂ}

/-- Wire-tight admissible prices have the full direct sum law. -/
private def upgrade {H : ColdPrice K} {v : AbsoluteValue K ℝ} (htp : H.tpUpper)
    (p : Points H v) (hw : WireTight H p.val) : PlanePrice v where
  toFlexPrice := p.val
  width_nonneg := H.width_nonneg
  width_singleton := H.width_singleton
  direct hs hL hb := le_antisymm
    (p.property.2 _ hs hL _)
    (p.val.le_block_of_shared hs (H.width_nonneg _ hs)
      (fun I _ _ => le_shared I htp p.property.1 hw hs) hL hb)

variable [NumberField K]

private def Setting.samples (C : Setting K) (htp : C.H.tpUpper)
    (p : C.Space) (hw : ∀ v, WireTight C.H (p v).val) (v : C.s) :
    C.H.Sample (RingHom.id K) C.t v where
  av := C.av v
  price := upgrade htp (p v) (hw v)
  av_map := C.av_apply v
  upper L _ h := upper (p v).property.1 L h

/-- Product formula from height and TP upper bound. -/
public theorem thermalize (H : ColdPrice K) (height : H.height) (htp : H.tpUpper) :
    H.ProductFormulaAt (RingHom.id K) := by
  intro X _ L T hT h s t ht
  let C : Setting K := ⟨H, height, s, t, ht⟩
  obtain ⟨p, hp, hw⟩ := C.exists_wire_tight L hT h
  exact ⟨C.samples htp p hw, hp⟩

/-- Existence of a cold price with the product formula inequality,
for each number field in ℂ containing `i`, from the height input. -/
public theorem localProductFormula_of_height (h : Price.HeightInput) : Price.LocalProductFormula := by
  intro K _ hI
  obtain ⟨H, height, htp⟩ := h K hI
  exact ⟨H, thermalize H height htp⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
