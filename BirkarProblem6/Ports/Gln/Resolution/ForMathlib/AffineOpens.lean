/-
Copyright (c) 2026 Levent Alpöge and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from constantterm/gln (Levent Alpöge), commit 9924a353b78b2920c20fdf585ae0e302d6206451, Apache-2.0.
Upstream path: AlgebraicGeometry/Resolution/ForMathlib/AffineOpens.lean
Local path:    BirkarProblem6/Ports/Gln/Resolution/ForMathlib/AffineOpens.lean
Import/namespace changes: the gln-internal module paths
  AlgebraicGeometry.Resolution.* are rewritten to
  BirkarProblem6.Ports.Gln.Resolution.*; gln's Hironaka namespace is renamed to
  BirkarProblem6.Ports.Gln.Resolution; gln's `end Hironaka` closers are replaced by
  `end BirkarProblem6.Ports.Gln.Resolution`. Declarations and proofs are unchanged
  except for one renamed lemma (see its docstring).
-/
import Mathlib

universe u

namespace AlgebraicGeometry.Scheme

theorem exists_isAffineOpen_mem {X : Scheme.{u}} (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U := by
  obtain ⟨U, hU, hxU, -⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens X)
      (show x ∈ (⊤ : X.Opens) from trivial)
  exact ⟨U, hxU, hU⟩

theorem exists_affineOpens_mem {X : Scheme.{u}} (x : X) : ∃ U : X.affineOpens, x ∈ U.1 := by
  have hx : x ∈ (⨆ U : X.affineOpens, (U : X.Opens)) := by
    rw [AlgebraicGeometry.iSup_affineOpens_eq_top X]
    trivial
  obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨U, hU⟩

theorem exists_affineOpens_mem_le {X : Scheme.{u}} {x : X} {U : X.Opens} (hx : x ∈ U) :
    ∃ V : X.affineOpens, x ∈ V.1 ∧ V.1 ≤ U := by
  obtain ⟨V, hV, hxV, hsub⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  obtain ⟨W, hW, rfl⟩ := hV
  exact ⟨⟨W, hW⟩, hxV, hsub⟩

end AlgebraicGeometry.Scheme
