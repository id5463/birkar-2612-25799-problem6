/-
Third-party port from openai/math (Apache License 2.0).

Upstream repository: https://github.com/openai/math
Upstream commit:     25d68c071b4859f800ddbe07a3d51f37830104d2
Upstream path:       lean/OAI/NumberTheory/Transcendence/Arith/Geometry/Lattice.lean
Upstream module:     OAI.NumberTheory.Transcendence.Arith.Geometry.Lattice
Local module:        BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Arith.Geometry.Lattice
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

public import BirkarProblem6.Vendor.OAI.NumberTheory.Transcendence.Arith.Geometry.MinimaBasic
public import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
# Geometry of numbers interface

Classical lattice estimates used for the fixed-dimensional counting
applications of Paper 6. We state the interface for real coordinate spaces
(sup norm). The dimension-dependent constants are deliberately crude.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Module (Basis finrank)
open scoped Classical
open MeasureTheory

/-- Convenience: successive minima, starting at index 0. -/
abbrev latticeMin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) : ℕ → ℝ :=
  minimum ℝ (L : Set E) (‖·‖)

lemma finite_inter_discrete {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L]
    {s : Set E} (hs : Bornology.IsBounded s) : (s ∩ L).Finite := by
  have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  change (s ∩ L.toAddSubgroup).Finite
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hs
    AddSubgroup.isClosed_of_discreteTopology

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

lemma discreteCost_lattice : DiscreteCost ℝ (L : Set E) (‖·‖) where
  span := IsZLattice.span_top
  finite t := ((finite_inter_discrete L
    (Metric.isBounded_closedBall (x := (0 : E)) (r := t))).subset
      (fun x h => ⟨by simpa using h.2, h.1⟩)).image _

lemma latticeMin_pos {i : ℕ} (hi : i < finrank ℝ E) : 0 < latticeMin L i := by
  obtain ⟨x, _, hx, he⟩ := (discreteCost_lattice L).exists_eq hi
  exact (norm_pos_iff.mpr hx).trans_le he.le

end

/-- Dimension-only factor. -/
def gonError (n : ℕ) : ℝ := ((n : ℝ) + 2) ^ ((n + 2)^3)

theorem gonError_ge (n) : 1 ≤ gonError n := one_le_pow₀ (by linarith)

open Fintype

universe u

/-- Requested fixed-dimensional estimates in coordinate sup norm. -/
class GonLaws : Prop where
  count {ι : Type u} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (r : ℝ) (hr : 0 ≤ r) :
    let N := (Metric.closedBall (0 : ι → ℝ) r ∩ L).ncard
    let P := ∏ i ∈ Finset.range (card ι), max 1 (r / latticeMin L i)
    P ≤ gonError (card ι) * N ∧ (N : ℝ) ≤ gonError (card ι) * P
  covolume {ι : Type u} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] :
    let P := ∏ i ∈ Finset.range (card ι), latticeMin L i
    let V := ZLattice.covolume L volume
    P ≤ gonError (card ι) * V ∧ V ≤ gonError (card ι) * P
  basis {ι : Type u} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (e : ι ≃ Fin (card ι)) :
    ∃ b : Basis ι ℤ L, ∀ i,
      ‖b i‖ ≤ gonError (card ι) * latticeMin L (e i) ∧
      ∀ x, latticeMin L (e i) * |(b.ofZLatticeBasis ℝ L).repr x i| ≤
        gonError (card ι) * ‖x‖
  volume_le_count {ι : Type u} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {s t : Set (ι → ℝ)} (ht : Bornology.IsBounded t)
    (h : ∀ x ∈ s, Metric.closedBall x
      (gonError (card ι) * latticeMin L (card ι - 1)) ⊆ t) :
    volume.real s ≤ (t ∩ L).ncard * ZLattice.covolume L volume
  count_le_volume {ι : Type u} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {s t : Set (ι → ℝ)} (ht : Bornology.IsBounded t)
    (h : ∀ x ∈ s, Metric.closedBall x
      (gonError (card ι) * latticeMin L (card ι - 1)) ⊆ t) :
    (s ∩ L).ncard * ZLattice.covolume L volume ≤ volume.real t

end OAI.NumberTheory.Transcendence.Arith
