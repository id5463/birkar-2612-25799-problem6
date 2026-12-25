/-
Third-party port from openai/math (Apache License 2.0).

Upstream repository: https://github.com/openai/math
Upstream commit:     25d68c071b4859f800ddbe07a3d51f37830104d2
Upstream path:       lean/OAI/NumberTheory/Transcendence/Arith/Geometry/Transfer.lean
Upstream module:     OAI.NumberTheory.Transcendence.Arith.Geometry.Transfer
Local module:        BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Arith.Geometry.Transfer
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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! # Transference interface for dual approximation arguments

Classical geometry of numbers: inhomogeneous approximation in terms of dual
obstructions. Polynomial losses suffice here. We use this to transport
information through algebraic approximations in the tensor arguments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Module Matrix
open scoped InnerProductSpace

/-- The subring of Gaussian integers in the complex numbers. -/
def gaussian : Subring ℂ := GaussianInt.toComplex.range

theorem mem_gaussian {z : ℂ} :
    z ∈ gaussian ↔ ∃ a b : ℤ, z = a + b * Complex.I := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_, _, GaussianInt.toComplex_def w⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨⟨a,b⟩, GaussianInt.toComplex_def' ..⟩

theorem I_mem_gaussian : Complex.I ∈ gaussian :=
  mem_gaussian.mpr ⟨0, 1, by simp⟩

/-- Transference principles (assembly node). -/
class TransferLaws : Prop where
  /-- Inhomogeneous approximation in Euclidean space. -/
  euclidean {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      (Γ : Submodule ℤ E) (x : E) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : E, ‖y‖ ≤ H →
        (∀ z ∈ Γ, ∃ n : ℤ, ⟪y,z⟫_ℝ = n) → ∃ n : ℤ, |⟪y,x⟫_ℝ - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (finrank ℝ E : ℝ)^2 / H
  /-- Coordinate formulation (sup norm). -/
  real {ι : Type} [Fintype ι]
      (Γ : Submodule ℤ (ι → ℝ)) (x : ι → ℝ) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : ι → ℝ, (∀ i, |y i| ≤ H) →
        (∀ z ∈ Γ, ∃ n : ℤ, y ⬝ᵥ z = n) → ∃ n : ℤ, |y ⬝ᵥ x - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (Fintype.card ι : ℝ)^2 / H
  /-- Complex torus approximation by a dictionary (dual obstruction only). -/
  torus {ι κ : Type} [Fintype ι] [Fintype κ]
      (X : Matrix ι κ ℂ) (y : ι → ℂ) (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
      (hy : ∀ p : ι → ℂ, (∀ i, p i ∈ gaussian) →
        (∀ i, ε * ‖p i‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        (∀ j, B * ‖(p ᵥ* X) j‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        p ⬝ᵥ y = 0) :
      ∃ z : κ → ℂ, (∀ j, ‖z j‖ ≤ B) ∧
        ∀ i, ∃ g ∈ gaussian, ‖y i - (X *ᵥ z) i - g‖ ≤ ε

end OAI.NumberTheory.Transcendence.Arith
