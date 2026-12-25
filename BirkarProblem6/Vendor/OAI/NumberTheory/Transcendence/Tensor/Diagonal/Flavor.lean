/-
Third-party port from openai/math (Apache License 2.0).

Upstream repository: https://github.com/openai/math
Upstream commit:     25d68c071b4859f800ddbe07a3d51f37830104d2
Upstream path:       lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Flavor.lean
Upstream module:     OAI.NumberTheory.Transcendence.Tensor.Diagonal.Flavor
Local module:        BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Flavor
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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

inductive Flavor
| dyadic
| residue (m : ℕ) (hm : 2 ≤ m)

class Working (f : outParam Flavor) : Prop

instance (priority := low) : Working .dyadic := ⟨⟩

variable {flavor : Flavor}

noncomputable def cash [Working flavor] (e : ℤ) : ℝ :=
  match flavor with
  | .dyadic => 2 ^ e
  | .residue .. => if e = 0 then 1 else 0

@[simp]
lemma cash_zero [Working flavor] : cash 0 = 1 := by
  cases flavor <;> simp [cash]

def modulus [Working flavor] : ℕ :=
  match flavor with
  | .dyadic => 2
  | .residue m _ => m

lemma two_le_modulus [Working flavor] : 2 ≤ modulus := by
  cases flavor with
  | dyadic => exact le_rfl
  | residue _ h => exact h

def Expands [Working flavor] {I : Type} [Fintype I] (x : ℤ) (e v : I → ℤ) : Prop :=
  match flavor with
  | .dyadic => (x : ℝ) = ∑ i, (2 : ℝ) ^ e i * v i
  | .residue m _ => (∀ i, e i = 0) ∧ (x : ZMod m) = ∑ i, (v i : ZMod m)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
