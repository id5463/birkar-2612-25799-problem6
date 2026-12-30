/-
Adapted from constantterm/gln (Levent Alpöge), commit 9924a353b78b2920c20fdf585ae0e302d6206451, Apache-2.0.

  Upstream repository: https://github.com/constantterm/gln
  Exact commit:        9924a353b78b2920c20fdf585ae0e302d6206451 (branch main)
  Upstream license:    Apache License 2.0 (full text in LICENSES/Apache-2.0.txt
                       and at http://www.apache.org/licenses/LICENSE-2.0)
  Upstream file path:  AlgebraicGeometry/CurvesAndAbelianSchemes/Definitions/CechCohomology/CoherentBaseChange.lean
  Local file path:     BirkarProblem6/Ports/Gln/FibreSections/TwoTermComplex.lean
  Upstream module:     AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CoherentBaseChange
  Local module:        BirkarProblem6.Ports.Gln.FibreSections.TwoTermComplex

Adapted / import-path-only changes made by this port:
  * `namespace CoherentBaseChange` is nested inside `namespace BirkarProblem6.Ports.Gln.FibreSections`.
    Every declaration keeps its upstream name under that prefix, e.g.
    `BirkarProblem6.Ports.Gln.FibreSections.CoherentBaseChange.TwoTermComplex.fibreH0`.
  * The seven granular Mathlib imports of the upstream file
    (`Mathlib.LinearAlgebra.TensorProduct.Tower`, `…Dimension.Finrank`, `…FreeModule.Basic`,
    `…Quotient.Defs`, `Mathlib.RingTheory.Finiteness.Defs`, `…Spectrum.Prime.Defs`,
    `…LocalRing.ResidueField.Ideal`) are replaced by the umbrella `import Mathlib`, which is the
    same Mathlib pin (`v4.34.1`, `d13f23b723b8a846827a245b89c10fc7d3f11612`) gln builds against.
  * The upstream `noncomputable section` is closed explicitly (`end`) at the end of the file.
  * Nothing else: the structure `TwoTermComplex` and the definitions `fibreH0`, `fibreH1`, `chi`,
    `H0`, `kerBaseChangeHom` with their proofs are unchanged from upstream.
-/

import Mathlib

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

universe u v w

namespace BirkarProblem6.Ports.Gln.FibreSections

namespace CoherentBaseChange

structure TwoTermComplex (R : Type u) [CommRing R] where

  C0 : Type v
  [C0_addCommGroup : AddCommGroup C0]
  [C0_module : Module R C0]
  [C0_finite : Module.Finite R C0]
  [C0_free : Module.Free R C0]

  C1 : Type v
  [C1_addCommGroup : AddCommGroup C1]
  [C1_module : Module R C1]
  [C1_finite : Module.Finite R C1]
  [C1_free : Module.Free R C1]

  d : C0 →ₗ[R] C1

attribute [instance] TwoTermComplex.C0_addCommGroup TwoTermComplex.C0_module
  TwoTermComplex.C0_finite TwoTermComplex.C0_free TwoTermComplex.C1_addCommGroup
  TwoTermComplex.C1_module TwoTermComplex.C1_finite TwoTermComplex.C1_free

namespace TwoTermComplex

variable {R : Type u} [CommRing R] (G : TwoTermComplex.{u, v} R)

def fibreH0 (𝔭 : PrimeSpectrum R) : ℕ :=
  Module.finrank 𝔭.asIdeal.ResidueField
    (LinearMap.ker (G.d.baseChange 𝔭.asIdeal.ResidueField))

def fibreH1 (𝔭 : PrimeSpectrum R) : ℕ :=
  Module.finrank 𝔭.asIdeal.ResidueField
    ((𝔭.asIdeal.ResidueField ⊗[R] G.C1) ⧸ LinearMap.range (G.d.baseChange 𝔭.asIdeal.ResidueField))

def chi : ℤ :=
  (Module.finrank R G.C0 : ℤ) - (Module.finrank R G.C1 : ℤ)

abbrev H0 (A : Type w) [CommRing A] [Algebra R A] : Submodule A (A ⊗[R] G.C0) :=
  LinearMap.ker (G.d.baseChange A)

def kerBaseChangeHom (A : Type w) [CommRing A] [Algebra R A] :
    A ⊗[R] (LinearMap.ker G.d) →ₗ[A] G.H0 A :=
  ((LinearMap.ker G.d).subtype.baseChange A).codRestrict (LinearMap.ker (G.d.baseChange A))
    (fun x => by
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
      have h : G.d ∘ₗ (LinearMap.ker G.d).subtype = 0 := by
        ext ⟨y, hy⟩
        exact hy
      rw [h, LinearMap.baseChange_zero, LinearMap.zero_apply])

theorem kerBaseChangeHom_apply_coe (A : Type w) [CommRing A] [Algebra R A]
    (x : A ⊗[R] (LinearMap.ker G.d)) :
    (G.kerBaseChangeHom A x : A ⊗[R] G.C0) = (LinearMap.ker G.d).subtype.baseChange A x :=
  rfl

end TwoTermComplex

end CoherentBaseChange

end BirkarProblem6.Ports.Gln.FibreSections

end
