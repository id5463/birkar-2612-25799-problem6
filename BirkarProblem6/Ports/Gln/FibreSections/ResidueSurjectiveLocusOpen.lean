/-
Adapted from constantterm/gln (Levent Alpöge), commit 9924a353b78b2920c20fdf585ae0e302d6206451, Apache-2.0.

  Upstream repository: https://github.com/constantterm/gln
  Exact commit:        9924a353b78b2920c20fdf585ae0e302d6206451 (branch main)
  Upstream license:    Apache License 2.0 (full text in LICENSES/Apache-2.0.txt
                       and at http://www.apache.org/licenses/LICENSE-2.0)
  Upstream file path:  AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/Algebra/Modules/ResidueSurjectiveLocusOpen.lean
  Local file path:     BirkarProblem6/Ports/Gln/FibreSections/ResidueSurjectiveLocusOpen.lean
  Upstream module:     AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Modules.ResidueSurjectiveLocusOpen
  Local module:        BirkarProblem6.Ports.Gln.FibreSections.ResidueSurjectiveLocusOpen

Adapted / import-path-only changes made by this port:
  * The upstream file is one of gln's `p2m_*` two-layer files: the proof body sits in the private
    declarations of `FermatProofs.S_LinearMap_isOpen_setOf_surjective_baseChange_residueField` and the
    public theorem is the alias `p2m_exact_reverting @_root_.FermatProofs.S_….solution`. That wrapper
    is elaboration-time sugar only; here the proof is inlined in the single public theorem.
  * Upstream `namespace` `LinearMap` is replaced by `BirkarProblem6.Ports.Gln.FibreSections`, so the
    declaration name is `…FibreSections.isOpen_setOf_surjective_baseChange_residueField` instead of
    `LinearMap.isOpen_setOf_surjective_baseChange_residueField`. The statement is unchanged.
  * `import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand` (the `p2m_*` macro layer,
    127 lines, `import Lean` only) is dropped; `import Mathlib` is unchanged.
  * The statement and the proof are otherwise unchanged from upstream.
-/

import Mathlib

set_option autoImplicit false

universe u v w

open TensorProduct

namespace BirkarProblem6.Ports.Gln.FibreSections

/-- **Openness of the residue-field surjectivity locus.**

For a linear map `d : P →ₗ[A] Q` over a commutative ring `A` whose cokernel `Q ⧸ range d` is a finite
`A`-module, the locus of primes `𝔭` of `A` at which the base change
`d.baseChange κ(𝔭) : κ(𝔭) ⊗[A] P →ₗ κ(𝔭) ⊗[A] Q` to the residue field `κ(𝔭)` is surjective is
**Zariski open** in `Spec A`.

This is the linear-algebra shadow of upper semicontinuity of fibre dimensions (`fibreDim`, in
`ResidueUpperSemicontinuity`): surjectivity at `𝔭` is equivalent to
`Subsingleton (κ(𝔭) ⊗[A] (Q ⧸ range d))`, i.e. to `𝔭 ∉ Module.support A (Q ⧸ range d)`, and the support
of a finite module is closed (`Module.isClosed_support`). -/
theorem isOpen_setOf_surjective_baseChange_residueField
    {A : Type u} [CommRing A] {P : Type v} {Q : Type w} [AddCommGroup P] [Module A P]
    [AddCommGroup Q] [Module A Q]
    (d : P →ₗ[A] Q) [Module.Finite A (Q ⧸ LinearMap.range d)] :
    IsOpen {𝔭 : PrimeSpectrum A | Function.Surjective (d.baseChange 𝔭.asIdeal.ResidueField)} := by
  have key : ∀ (K : Type u) [CommRing K] [Algebra A K],
      Function.Surjective (d.baseChange K) ↔ Subsingleton (K ⊗[A] (Q ⧸ LinearMap.range d)) := by
    intro K _ _
    rw [(TensorProduct.tensorQuotientEquiv K (LinearMap.range d)).toEquiv.subsingleton_congr,
      Submodule.Quotient.subsingleton_iff, LinearMap.baseChange_eq_ltensor, ← LinearMap.range_eq_top]
    have : (TensorProduct.map LinearMap.id (LinearMap.range d).subtype).range =
        (LinearMap.lTensor K d).range :=
      (LinearMap.lTensor_range K).symm
    rw [this]
  have h : {𝔭 : PrimeSpectrum A | Function.Surjective (d.baseChange 𝔭.asIdeal.ResidueField)} =
      (Module.support A (Q ⧸ LinearMap.range d))ᶜ := by
    ext 𝔭
    rw [Set.mem_setOf_eq, key, Set.mem_compl_iff,
      Module.mem_support_iff_nontrivial_residueField_tensorProduct,
      not_nontrivial_iff_subsingleton]
  rw [h]
  exact Module.isClosed_support.isOpen_compl

end BirkarProblem6.Ports.Gln.FibreSections
