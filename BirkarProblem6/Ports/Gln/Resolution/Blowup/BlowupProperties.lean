/-
Copyright (c) 2026 Levent Alpöge and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from constantterm/gln (Levent Alpöge), commit 9924a353b78b2920c20fdf585ae0e302d6206451, Apache-2.0.
Upstream path: AlgebraicGeometry/Resolution/Blowup/BlowupProperties.lean
Local path:    BirkarProblem6/Ports/Gln/Resolution/Blowup/BlowupProperties.lean
Import/namespace changes: the gln-internal module paths
  AlgebraicGeometry.Resolution.* are rewritten to
  BirkarProblem6.Ports.Gln.Resolution.*; gln's Hironaka namespace is renamed to
  BirkarProblem6.Ports.Gln.Resolution; gln's `end Hironaka` closers are replaced by
  `end BirkarProblem6.Ports.Gln.Resolution`. Declarations and proofs are unchanged
  except for one renamed lemma (see its docstring).
-/
import Mathlib
import BirkarProblem6.Ports.Gln.Resolution.Blowup.Transforms
import BirkarProblem6.Ports.Gln.Resolution.Coordinates.SNC
import BirkarProblem6.Ports.Gln.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace BirkarProblem6.Ports.Gln.Resolution

def BlowupRestrictsToClosedSubscheme : Prop :=
  ∀ (X X₁ S : Scheme.{u}) [AlgebraicGeometry.IsLocallyNoetherian X]
    (j : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X)
    (Z : X.IdealSheafData), IsBlowup π Z →
    (∀ T ∈ irreducibleComponents (↥S), ¬ (j.base '' T) ⊆ (Z.support : Set ↥X)) →
    ∃ ψ : (strictTransform π Z j.ker).subscheme ⟶ S,
      ψ ≫ j = (strictTransform π Z j.ker).subschemeι ≫ π ∧
        IsBlowup ψ (Z.comap j)

def BlowupIsProper : Prop :=
  ∀ (X X' : Scheme.{u}) [AlgebraicGeometry.IsLocallyNoetherian X] (π : X' ⟶ X)
    (Z : X.IdealSheafData), IsBlowup π Z → AlgebraicGeometry.IsProper π

def BlowupIsIsoOffCenter : Prop :=
  ∀ (X X' : Scheme.{u}) (π : X' ⟶ X) (Z : X.IdealSheafData),
    IsBlowup π Z →
      CategoryTheory.IsIso (AlgebraicGeometry.morphismRestrict π Z.support.compl)

theorem BlowupRestrictsToClosedSubscheme.apply (h : BlowupRestrictsToClosedSubscheme.{u})
    (X X₁ S : Scheme.{u}) [AlgebraicGeometry.IsLocallyNoetherian X]
    (j : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (hπ : IsBlowup π Z)
    (hS : ∀ T ∈ irreducibleComponents (↥S), ¬ (j.base '' T) ⊆ (Z.support : Set ↥X)) :
    ∃ ψ : (strictTransform π Z j.ker).subscheme ⟶ S,
      ψ ≫ j = (strictTransform π Z j.ker).subschemeι ≫ π ∧
        IsBlowup ψ (Z.comap j) :=
  h X X₁ S j π Z hπ hS

def BlowupDef1 : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (E : List W.IdealSheafData) (Z : W.IdealSheafData),
    CoordinatesDef2 p E → CoordinatesDef1 p Z E →
    ∀ U : (Z.subscheme).Opens, IsClosed (U : Set ↥(Z.subscheme)) →
    (∀ D ∈ E, ∀ T ∈ irreducibleComponents (↥(U.toScheme)),
        ¬ ((U.ι ≫ Z.subschemeι).base '' T) ⊆ (D.support : Set ↥W)) →
    ResolutionDef8 ((E.prod.comap (U.ι ≫ Z.subschemeι)).radical)

end BirkarProblem6.Ports.Gln.Resolution
