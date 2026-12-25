/-
Third-party port from openai/math (Apache License 2.0).

Upstream repository: https://github.com/openai/math
Upstream commit:     25d68c071b4859f800ddbe07a3d51f37830104d2
Upstream path:       lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Geometry/Lattice.lean
Upstream module:     OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Lattice
Local module:        BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Lattice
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

public import BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Decompose
public import BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Conv

/-! # Cell intersections via infimal convolution

The intersection of two cells is again a cell.
Its support is obtained by infimal convolution: the minimum of the sum
of supports on all pairs of momenta summing to the given one.

We derive polyhedrality directly from the PL results on convolution,
thus avoiding the need for a separate polytope duality theory.
-/

public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

variable (K L : Cell)

lemma finiteConv_support : K.support.FiniteConv L.support :=
  PL.finiteConv_of_nonneg K.support_nonneg L.support_nonneg

private lemma intersection :
    ∃ M : Cell, (M : Set Plane) = (K : Set Plane) ∩ L ∧
      M.support = K.support.conv L.support := by
  have h := K.finiteConv_support L
  have cv := K.cvx_support.conv L.cvx_support h
  have hg := K.homog_support.conv L.homog_support h
  have hn := PL.conv_nonneg K.support_nonneg L.support_nonneg
  obtain ⟨M, hM⟩ := cv.exists_cell hg hn
  refine ⟨M, Set.ext fun x => ⟨fun hx => ⟨?_, ?_⟩, ?_⟩, hM⟩
  · refine K.mem_iff.mpr fun P => (M.inner_le_support hx P).trans ?_
    rw [hM]
    simpa using h.le_add P 0
  · refine L.mem_iff.mpr fun P => (M.inner_le_support hx P).trans ?_
    rw [hM]
    simpa using h.le_add 0 P
  · rintro ⟨hxK, hxL⟩
    refine M.mem_iff.mpr fun P => ?_
    rw [hM]
    obtain ⟨Q, R, rfl, hQR⟩ := h.attain P
    rw [hQR, inner_add_right]
    exact add_le_add (K.inner_le_support hxK _) (L.inner_le_support hxL _)

instance : Lattice Cell where
  inf K L := {
    carrier := (K : Set Plane) ∩ L
    zero_mem' := ⟨K.zero_mem, L.zero_mem⟩
    fg' := by
      obtain ⟨M, h, _⟩ := K.intersection L
      rw [← h]
      exact M.fg
  }
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h g _ hx := ⟨h hx, g hx⟩

@[simp] lemma coe_inf : ((K ⊓ L : Cell) : Set Plane) = (K : Set Plane) ∩ L := rfl

@[simp] lemma mem_inf {x : Plane} : x ∈ K ⊓ L ↔ x ∈ K ∧ x ∈ L := Iff.rfl

/-- Support functions turn intersections into infimal convolution. -/
lemma support_inf : (K ⊓ L).support = K.support.conv L.support := by
  obtain ⟨M, h, hM⟩ := K.intersection L
  have he : K ⊓ L = M := SetLike.ext' h.symm
  rw [he, hM]

end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
