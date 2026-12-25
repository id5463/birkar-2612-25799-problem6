/-
Third-party port from openai/math (Apache License 2.0).

Upstream repository: https://github.com/openai/math
Upstream commit:     25d68c071b4859f800ddbe07a3d51f37830104d2
Upstream path:       lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Global.lean
Upstream module:     OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Global
Local module:        BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Global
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
import BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Descent
import BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Close
import BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Close


namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Arithmetic tensor price input over a single number field
in ℂ containing i. -/
public theorem Price.localProductFormula : Price.LocalProductFormula :=
  Envelope.localProductFormula_of_height Price.Height.exists_price

/-- Arithmetic price comparison (`r:input`, finite form).
Build **one** price on the algebraic closure (even, any given
algebraic extension) of ℚ, providing the product formula estimate for
all number fields in it and all nonzero placed integral tensors. -/
public theorem ColdPrice.exists_pf (A : Type)
    [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] :
    ∃ H : ColdPrice A, H.ProductFormula :=
  Price.localProductFormula.global

end OAI.NumberTheory.ExtendedRiemannHypothesis
