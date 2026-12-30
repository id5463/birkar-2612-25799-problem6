/-
Copyright (c) 2026 Levent Alpöge and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from constantterm/gln (Levent Alpöge), commit 9924a353b78b2920c20fdf585ae0e302d6206451, Apache-2.0.
Upstream path: AlgebraicGeometry/Resolution/Blowup/AffineBlowupProper.lean
Local path:    BirkarProblem6/Ports/Gln/Resolution/Blowup/AffineBlowupProper.lean
Import/namespace changes: the gln-internal module paths
  AlgebraicGeometry.Resolution.* are rewritten to
  BirkarProblem6.Ports.Gln.Resolution.*; gln's Hironaka namespace is renamed to
  BirkarProblem6.Ports.Gln.Resolution; gln's `end Hironaka` closers are replaced by
  `end BirkarProblem6.Ports.Gln.Resolution`. Declarations and proofs are unchanged
  except for one renamed lemma (see its docstring).
-/
import Mathlib
import BirkarProblem6.Ports.Gln.Resolution.Blowup.AffineBlowup
import BirkarProblem6.Ports.Gln.Resolution.Blowup.ReesGrading

open CategoryTheory AlgebraicGeometry

namespace BirkarProblem6.Ports.Gln.Resolution

universe u

variable {R : Type u} [CommRing R]

private theorem algebraMap_gradeZero_apply (I : Ideal R) (x : ↥(reesGrading I 0)) :
    algebraMap ↥(reesGrading I 0) ↥(reesAlgebra I) x = (x : ↥(reesAlgebra I)) := rfl

private theorem algebraMap_degZero_comm (I : Ideal R) (r : R) :
    algebraMap R ↥(reesAlgebra I) r =
      algebraMap ↥(reesGrading I 0) ↥(reesAlgebra I) (reesDegZeroEquiv I r) := by
  apply Subtype.ext
  rw [algebraMap_gradeZero_apply, reesDegZeroEquiv_coe_coe]
  rfl

private noncomputable def degZeroRestrict (I : Ideal R) (s : Set ↥(reesAlgebra I)) :
    Subalgebra R ↥(reesAlgebra I) where
  toSubsemiring := (Algebra.adjoin ↥(reesGrading I 0) s).toSubsemiring
  algebraMap_mem' := fun r => by
    rw [algebraMap_degZero_comm]
    exact Subalgebra.algebraMap_mem (Algebra.adjoin ↥(reesGrading I 0) s) _

private theorem mem_degZeroRestrict (I : Ideal R) (s : Set ↥(reesAlgebra I))
    (x : ↥(reesAlgebra I)) (hx : x ∈ degZeroRestrict I s) :
    x ∈ Algebra.adjoin ↥(reesGrading I 0) s := hx

private theorem mem_degZeroRestrict_of_mem (I : Ideal R) (s : Set ↥(reesAlgebra I))
    (x : ↥(reesAlgebra I)) (hx : x ∈ Algebra.adjoin ↥(reesGrading I 0) s) :
    x ∈ degZeroRestrict I s := hx

private theorem adjoin_le_degZeroRestrict (I : Ideal R) (s : Set ↥(reesAlgebra I)) :
    Algebra.adjoin R s ≤ degZeroRestrict I s := by
  refine Algebra.adjoin_le ?_
  intro y hy
  rw [SetLike.mem_coe]
  exact mem_degZeroRestrict_of_mem I s y (Algebra.subset_adjoin hy)

private theorem adjoin_degZero_eq_top (I : Ideal R) (s : Set ↥(reesAlgebra I))
    (hs : Algebra.adjoin R s = ⊤) : Algebra.adjoin ↥(reesGrading I 0) s = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Algebra.adjoin R s := by
    rw [hs]
    exact Algebra.mem_top
  exact mem_degZeroRestrict I s x (adjoin_le_degZeroRestrict I s hx)

theorem finiteType_reesAlgebra_over_degZero (I : Ideal R) [IsNoetherianRing R] :
    Algebra.FiniteType ↥(reesGrading I 0) ↥(reesAlgebra I) := by
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType R ↥(reesAlgebra I)).out
  exact ⟨⟨s, adjoin_degZero_eq_top I (↑s : Set ↥(reesAlgebra I)) hs⟩⟩

instance instFiniteTypeReesAlgebraOverDegZero (I : Ideal R) [IsNoetherianRing R] :
    Algebra.FiniteType ↥(reesGrading I 0) ↥(reesAlgebra I) :=
  finiteType_reesAlgebra_over_degZero I

private theorem isProper_comp_isIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : AlgebraicGeometry.IsProper f) (hg : IsIso g) :
    AlgebraicGeometry.IsProper (f ≫ g) := by
  have := hf
  have := hg
  infer_instance

theorem isProper_affineBlowup_toSpec (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.IsProper (AffineBlowup.toSpec I) := by
  have hft : Algebra.FiniteType ↥(reesGrading I 0) ↥(reesAlgebra I) :=
    finiteType_reesAlgebra_over_degZero I
  have h1 : AlgebraicGeometry.IsProper (AlgebraicGeometry.Proj.toSpecZero (reesGrading I)) :=
    inferInstance
  rw [AffineBlowup.toSpec_eq]
  exact isProper_comp_isIso _ _ h1 (isIso_SpecMap_iff.mpr (reesDegZeroEquiv I).bijective)

instance instIsProperAffineBlowupToSpec (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.IsProper (AffineBlowup.toSpec I) :=
  isProper_affineBlowup_toSpec I

theorem locallyOfFiniteType_affineBlowup_toSpec (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.LocallyOfFiniteType (AffineBlowup.toSpec I) := by
  have := isProper_affineBlowup_toSpec I
  infer_instance

instance instLocallyOfFiniteTypeAffineBlowupToSpec (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.LocallyOfFiniteType (AffineBlowup.toSpec I) :=
  locallyOfFiniteType_affineBlowup_toSpec I

theorem universallyClosed_affineBlowup_toSpec (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.UniversallyClosed (AffineBlowup.toSpec I) := by
  have := isProper_affineBlowup_toSpec I
  infer_instance

instance instUniversallyClosedAffineBlowupToSpec (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.UniversallyClosed (AffineBlowup.toSpec I) :=
  universallyClosed_affineBlowup_toSpec I

theorem quasiCompact_affineBlowup_toSpec (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.QuasiCompact (AffineBlowup.toSpec I) := by
  have := isProper_affineBlowup_toSpec I
  infer_instance

instance instQuasiCompactAffineBlowupToSpec (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.QuasiCompact (AffineBlowup.toSpec I) :=
  quasiCompact_affineBlowup_toSpec I

end BirkarProblem6.Ports.Gln.Resolution
