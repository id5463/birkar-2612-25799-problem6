-- Ported from AxiomMath/MMP (MMP/AlgebraicGeometry/Divisor/Canonical/SmoothAdjunction.lean), Apache License 2.0.
-- Mathematical content adapted to Mathlib v4.34.1 + Aglib; see module docstring for exact correspondence.

import Mathlib
import Aglib.AlgebraicGeometry.Modules.Differentials.Relative.SmoothRank
import Aglib.AlgebraicGeometry.Modules.ExteriorPower.LocallyFree
import Aglib.AlgebraicGeometry.Modules.Invertible.Affine
import Aglib.AlgebraicGeometry.Modules.Invertible.Dual
import Aglib.AlgebraicGeometry.Modules.Invertible.Tensor
import Aglib.AlgebraicGeometry.Modules.Pullback.Tensor.Pairing
import Aglib.AlgebraicGeometry.Cohomology.Duality.Projective.Canonical
import Aglib.AlgebraicGeometry.Cohomology.ClosedImmersion.RightAdjoint.Cartier.Purity.Global
import Aglib.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic

/-!
# Canonical adjunction for a smooth effective Cartier divisor (ported from AxiomMath/MMP)

Attribution: ported from AxiomMath/MMP
`MMP/AlgebraicGeometry/Divisor/Canonical/SmoothAdjunction.lean`, licensed under the
Apache License, Version 2.0 (`LICENSE` of `AxiomMath/MMP`).

## Source statement vs. this port

In `AxiomMath/MMP` (toolchain `v4.36.0`), `MMP.Mori.nonempty_pullback_canonical_twist_iso_invertibleSheaf`
proves `i^*(Ω^{n+1}_{Y/k} ⊗ 𝒪_Y(T)) ≅ Ω^n_{T/k}` for `Y` separated and smooth of relative dimension
`n + 1` over a field `k` and `T` a smooth effective Cartier divisor. Its proof is built on
`AxiomMath/Stacks` (`StacksFrontier.*` modules: conormal short exact sequence, `Stacks.Divisors.*`
invertible sheaves, `Stacks.SheafOfModules.TopWedge.isIso_detComparison`), which is a separate Lake
dependency of MMP and is neither in Mathlib (`v4.34.1` nor `v4.36.0`) nor in Aglib.

In this repository (Mathlib `v4.34.1` + Aglib `4f65be4eafa8964bd1f7a83682e99aa8165bd418`, with no new
Lake dependencies), we prove the **same canonical adjunction sheaf isomorphism** using Aglib's native
canonical and divisor objects:

* `relativeDifferentialSheaf p` is `Ω_{P/S}` (Aglib's relative Kähler differential sheaf) and
  `moduleExteriorPower P (relativeDifferentialSheaf p) n` is `ω_{P/S} = ⋀^n Ω_{P/S}` (definitionally
  Aglib's `relativeCanonicalModule p n`).
* For a closed immersion `i : D ⟶ P` with `I = idealModule i` locally of rank one (Aglib's
  `IsEffectiveCartier i`, i.e. `i` is an effective Cartier divisor `T ⊆ P`), `I` is the ideal sheaf
  `𝒪_P(-T)` and its linear dual `dualSheaf P I = I^∨` (the underlying sheaf of
  `dualLineBundle P ⟨I, hI⟩`) is the divisor line bundle `𝒪_P(T)`.

We prove `i^*(ω_{P/S} ⊗ 𝒪_P(T)) ≅ ω_{D/S}` (`nonempty_pullback_canonical_twist_iso`), as well as the
equivalent forms `i^*(𝒪_P(T) ⊗ ω_{P/S}) ≅ ω_{D/S}` and `(i^*𝒪_P(T)) ⊗ (i^*ω_{P/S}) ≅ ω_{D/S}`.

## Precise differences (what is weakened or changed vs. MMP)

* **Base and hypotheses**: instead of `k` a field and `Y` separated, our theorem works over an
  arbitrary scheme `S` (`p : P ⟶ S`) with `[SmoothOfRelativeDimension (d + 1) p]` and
  `[SmoothOfRelativeDimension d (i ≫ p)]`, codimension one being built into the relative dimensions
  (`(d + 1) - d = 1`).
* **Extra Noetherian hypothesis**: we assume `[IsLocallyNoetherian P]` on the ambient scheme, required
  by Aglib's global Cartier right-adjoint purity theorem (`derivedClosedImmersionRightAdjointCartierIso`).
  MMP's `nonempty_pullback_canonical_twist_iso_invertibleSheaf` does not assume Noetherianness of `Y`.
* **Effective Cartier hypothesis**: stated via Aglib's `IsLocallyRankOne P (idealModule i)` (plus
  `[IsClosedImmersion i]`), or equivalently Aglib's structure `IsEffectiveCartier i`
  (`nonempty_pullback_canonical_twist_iso_of_isEffectiveCartier`), rather than `StacksFrontier`'s
  `IdealSheafData` and `Stacks.Divisors.IsEffectiveCartierDivisor`.
* **Proof strategy (adapted)**: MMP takes determinants of the conormal short exact sequence and cancels
  `𝒞_{T/P} ⊗ 𝒪_P(T) ≅ 𝒪_T`. Instead, we combine Aglib's smooth closed-immersion canonical purity
  `i^!(ω_P[d + 1]) ≅ ω_D[1]` (`smoothClosedImmersionCanonicalIso`, concentrated in degree `1`) with
  Aglib's global Cartier purity (`derivedClosedImmersionRightAdjointCartierIso`, identifying the
  degree-one concentration of the closed right adjoint on a coefficient single with the single placed
  at `i^*(I^∨ ⊗ M)`), and pass to degree-one homology to obtain the ordinary sheaf isomorphism.
  Monicity of the Cartier tensor section on `M` (needed for Cartier purity) is proved here from
  Aglib's `cartierCoefficientCancellationIso_section` and exactness of tensoring by finite locally
  free sheaves (`cartierTensorSection_mono_of_isLocallyRankOne`).
* **Not ported**: `nonempty_pullback_canonical_twist_iso_zeroScheme` (which uses `StacksFrontier`
  `zeroScheme`, `IdealSheafData`, and `Stacks.Divisors.invertibleSheaf'`) and MMP's standalone
  `TopWedge` determinant helper are not ported verbatim; Aglib's
  `relativeConormalAffineDeterminantIso` provides an affine conormal determinant instead.
* **Kodaira vanishing**: `KodairaSerreDual.lean` is not ported (its statement uses `StacksFrontier`
  derived cohomology over a field, divisor predicates, and `MMP.Mori` canonical/ample divisor
  definitions, and its proof imports `KodairaCharZero`, which uses complex Hodge theory and
  transcendental descent to `ℂ` — none of which is in Mathlib `v4.34.1`/`v4.36.0` or Aglib).

## Main results

* `BirkarProblem6.Ports.canonicalModule_isLocallyRankOne`
* `BirkarProblem6.Ports.cartierTensorSection_mono_of_isLocallyRankOne`
* `BirkarProblem6.Ports.nonempty_pullback_dualIdeal_tensor_canonical_iso`
* `BirkarProblem6.Ports.nonempty_pullback_canonical_twist_iso`
* `BirkarProblem6.Ports.nonempty_pullbackTensor_canonical_twist_iso`
* `BirkarProblem6.Ports.nonempty_pullback_canonical_twist_iso_of_isEffectiveCartier`
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.Differentials
open AlgebraicGeometry.Scheme.Modules.Invertible

universe u

namespace BirkarProblem6.Ports

/-- Standard derived category structure on module sheaves, matching the local instance used by
Aglib's `smoothClosedImmersionCanonicalIso` and `derivedClosedImmersionRightAdjointCartierIso`. -/
local instance portsStandardDerived (Z : Scheme.{u}) :
    HasDerivedCategory.{u + 1} Z.Modules :=
  HasDerivedCategory.standard _

/-- The canonical module `ω_{P/S} = ⋀^n Ω_{P/S}` of a smooth morphism `p` of relative dimension `n`
is a line bundle (locally free of rank one). Ported counterpart of the rank bookkeeping for
`relativeDifferentials` in `MMP.Mori.nonempty_pullback_canonical_twist_iso_invertibleSheaf`. -/
theorem canonicalModule_isLocallyRankOne {P S : Scheme.{u}} (p : P ⟶ S) (n : ℕ)
    [SmoothOfRelativeDimension n p] :
    Invertible.IsLocallyRankOne P
      (moduleExteriorPower P (relativeDifferentialSheaf p) n) :=
  moduleExteriorTop_isLocallyRankOne P (relativeDifferentialSheaf p) n
    (relativeDifferentialSheaf_hasRank_of_smooth p n inferInstance)

/-- For a closed immersion `i : D ⟶ X` whose ideal module is locally of rank one and any line bundle
`M` (locally of rank one), the Cartier tensor section `(cartierTensorSection i).app M` is a
monomorphism.

Proof: Aglib's `cartierCoefficientCancellationIso_section` shows that precomposing this map with the
isomorphism `cartierCoefficientCancellationIso` gives the map obtained by tensoring `idealInclusion i`
with `A = dualSheaf (idealModule i) ⊗ M` (followed by a right-unitor isomorphism). Since `A` is a
line bundle, tensoring with `A` preserves short exact sequences, hence preserves monomorphisms. -/
theorem cartierTensorSection_mono_of_isLocallyRankOne {D X : Scheme.{u}}
    (i : D ⟶ X) (hI : IsLocallyRankOne X (idealModule i)) (M : X.Modules)
    (hM : IsLocallyRankOne X M) : Mono ((cartierTensorSection i).app M) := by
  have hL : IsLocallyRankOne X (dualSheaf X (idealModule i)) :=
    dualSheaf_locallyRankOne X (idealModule i) hI
  have hA : IsLocallyRankOne X
      (tensorSheaf X (dualSheaf X (idealModule i)) M) :=
    tensorSheaf_locallyRankOne X _ _ hL hM
  haveI hFLF : IsFiniteLocallyFree X
      (tensorSheaf X (dualSheaf X (idealModule i)) M) :=
    isFiniteLocallyFree_of_isLocallyRankOne hA
  haveI hP : (moduleTensorLeftFunctor X
      (tensorSheaf X (dualSheaf X (idealModule i)) M)).PreservesMonomorphisms :=
    CategoryTheory.Functor.preservesMonomorphisms_of_preserves_shortExact_left _ (fun S hS =>
      let h := tensor_shortExact_finiteLocallyFree _ S hS
      ⟨h.exact, h.mono_f⟩)
  have hmap : Mono ((moduleTensorLeftFunctor X
      (tensorSheaf X (dualSheaf X (idealModule i)) M)).map (idealInclusion i)) := by
    infer_instance
  have hRHS : Mono ((moduleTensorLeftFunctor X
      (tensorSheaf X (dualSheaf X (idealModule i)) M)).map (idealInclusion i) ≫
        ((SheafOfModulesOfCommRing.tensorRightUnitIso X.sheaf).app
          (tensorSheaf X (dualSheaf X (idealModule i)) M)).hom) := by
    haveI := hmap
    infer_instance
  have hcomp : Mono ((cartierCoefficientCancellationIso i hI M).hom ≫
      (cartierTensorSection i).app M) := by
    rw [cartierCoefficientCancellationIso_section i hI M]
    exact hRHS
  have hinv : Mono ((cartierCoefficientCancellationIso i hI M).inv ≫
      ((cartierCoefficientCancellationIso i hI M).hom ≫ (cartierTensorSection i).app M)) := by
    haveI := hcomp
    infer_instance
  have heq : (cartierCoefficientCancellationIso i hI M).inv ≫
      ((cartierCoefficientCancellationIso i hI M).hom ≫ (cartierTensorSection i).app M) =
        (cartierTensorSection i).app M := by
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [heq] at hinv
  exact hinv

/-- Canonical adjunction for a smooth codimension-one closed immersion, in `𝒪(T)`-first tensor
order: `i^*(𝒪_P(T) ⊗ ω_{P/S}) ≅ ω_{D/S}`.

Here `𝒪_P(T)` is represented by `dualSheaf P (idealModule i)` (the dual of the ideal sheaf of `T`),
`ω_{P/S}` by `moduleExteriorPower P (relativeDifferentialSheaf p) (d + 1)`, and `ω_{D/S}` by
`moduleExteriorPower D (relativeDifferentialSheaf (i ≫ p)) d`. This is the mathematical content of
`MMP.Mori.nonempty_pullback_canonical_twist_iso_invertibleSheaf` adapted to Aglib objects, with the
ambient scheme assumed `[IsLocallyNoetherian P]` and smoothness over an arbitrary scheme `S`. -/
theorem nonempty_pullback_dualIdeal_tensor_canonical_iso
    {D P S : Scheme.{u}} (i : D ⟶ P) (p : P ⟶ S) [IsClosedImmersion i]
    [IsLocallyNoetherian P] (d : ℕ)
    [SmoothOfRelativeDimension (d + 1) p] [SmoothOfRelativeDimension d (i ≫ p)]
    (hI : IsLocallyRankOne P (idealModule i)) :
    Nonempty ((Scheme.Modules.pullback i).obj
        (tensorSheaf P (dualSheaf P (idealModule i))
          (moduleExteriorPower P (relativeDifferentialSheaf p) (d + 1))) ≅
      moduleExteriorPower D (relativeDifferentialSheaf (i ≫ p)) d) := by
  have hMr : IsLocallyRankOne P
      (moduleExteriorPower P (relativeDifferentialSheaf p) (d + 1)) :=
    canonicalModule_isLocallyRankOne p (d + 1)
  have hMmono : Mono ((cartierTensorSection i).app
      (moduleExteriorPower P (relativeDifferentialSheaf p) (d + 1))) :=
    cartierTensorSection_mono_of_isLocallyRankOne i hI _ hMr
  letI : Mono ((cartierTensorSection i).app
      (moduleExteriorPower P (relativeDifferentialSheaf p) (d + 1))) := hMmono
  have hMqc : (moduleExteriorPower P (relativeDifferentialSheaf p) (d + 1)).IsQuasicoherent :=
    lineBundle_isQuasicoherent
      ⟨moduleExteriorPower P (relativeDifferentialSheaf p) (d + 1), hMr⟩
  letI : (moduleExteriorPower P (relativeDifferentialSheaf p) (d + 1)).IsQuasicoherent := hMqc
  have eCartier := derivedClosedImmersionRightAdjointCartierIso i hI
    (moduleExteriorPower P (relativeDifferentialSheaf p) (d + 1))
  have eS := smoothClosedImmersionCanonicalIso i p (d + 1) d
  have hdeg : ((↑(d + 1) : ℤ) - (d : ℤ)) = (1 : ℤ) := by push_cast; ring
  have eDeg :
      (DerivedCategory.Plus.singleFunctor D.Modules (((d + 1 : ℕ) : ℤ) - (d : ℤ))).obj
          (moduleExteriorPower D (relativeDifferentialSheaf (i ≫ p)) d) ≅
        (DerivedCategory.Plus.singleFunctor D.Modules 1).obj
          (moduleExteriorPower D (relativeDifferentialSheaf (i ≫ p)) d) :=
    eqToIso (congrArg
      (fun k : ℤ => (DerivedCategory.Plus.singleFunctor D.Modules k).obj
        (moduleExteriorPower D (relativeDifferentialSheaf (i ≫ p)) d)) hdeg)
  have eObj :
      (DerivedCategory.Plus.singleFunctor D.Modules 1).obj
          ((Scheme.Modules.pullback i).obj
            (tensorSheaf P (dualSheaf P (idealModule i))
              (moduleExteriorPower P (relativeDifferentialSheaf p) (d + 1)))) ≅
        (DerivedCategory.Plus.singleFunctor D.Modules 1).obj
          (moduleExteriorPower D (relativeDifferentialSheaf (i ≫ p)) d) := by
    exact eCartier.symm ≪≫ eS ≪≫ eDeg
  exact ⟨
    ((DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := D.Modules) 1).app _).symm ≪≫
      (DerivedCategory.Plus.homologyFunctor D.Modules 1).mapIso eObj ≪≫
      (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := D.Modules) 1).app _⟩

/-- **Canonical adjunction formula** (Serre/AG adjunction `ω_D ≅ (ω_P ⊗ 𝒪_P(T))|_D` on the divisor),
matching the tensor order `Ω^{n+1} ⊗ 𝒪(T)` of MMP's
`nonempty_pullback_canonical_twist_iso_invertibleSheaf`:
`i^*(ω_{P/S} ⊗ 𝒪_P(T)) ≅ ω_{D/S}`. -/
theorem nonempty_pullback_canonical_twist_iso
    {D P S : Scheme.{u}} (i : D ⟶ P) (p : P ⟶ S) [IsClosedImmersion i]
    [IsLocallyNoetherian P] (d : ℕ)
    [SmoothOfRelativeDimension (d + 1) p] [SmoothOfRelativeDimension d (i ≫ p)]
    (hI : IsLocallyRankOne P (idealModule i)) :
    Nonempty ((Scheme.Modules.pullback i).obj
        (tensorSheaf P
          (moduleExteriorPower P (relativeDifferentialSheaf p) (d + 1))
          (dualSheaf P (idealModule i))) ≅
      moduleExteriorPower D (relativeDifferentialSheaf (i ≫ p)) d) := by
  obtain ⟨e⟩ := nonempty_pullback_dualIdeal_tensor_canonical_iso i p d hI
  exact ⟨(Scheme.Modules.pullback i).mapIso
    (tensorSheafBraiding P
      (moduleExteriorPower P (relativeDifferentialSheaf p) (d + 1))
      (dualSheaf P (idealModule i))) ≪≫ e⟩

/-- Canonical adjunction with pullback distributed over the tensor product:
`(i^*ω_{P/S}) ⊗ (i^*𝒪_P(T)) ≅ ω_{D/S}`. -/
theorem nonempty_pullbackTensor_canonical_twist_iso
    {D P S : Scheme.{u}} (i : D ⟶ P) (p : P ⟶ S) [IsClosedImmersion i]
    [IsLocallyNoetherian P] (d : ℕ)
    [SmoothOfRelativeDimension (d + 1) p] [SmoothOfRelativeDimension d (i ≫ p)]
    (hI : IsLocallyRankOne P (idealModule i)) :
    Nonempty ((show D.Modules from tensorSheaf D
        ((Scheme.Modules.pullback i).obj
          (moduleExteriorPower P (relativeDifferentialSheaf p) (d + 1)))
        ((Scheme.Modules.pullback i).obj (dualSheaf P (idealModule i)))) ≅
      moduleExteriorPower D (relativeDifferentialSheaf (i ≫ p)) d) := by
  obtain ⟨e⟩ := nonempty_pullback_canonical_twist_iso i p d hI
  exact ⟨(pullbackTensorMapIso i
    (moduleExteriorPower P (relativeDifferentialSheaf p) (d + 1))
    (dualSheaf P (idealModule i))).symm ≪≫ e⟩

/-- Canonical adjunction stated for an effective Cartier divisor hypothesis bundled as Aglib's
`IsEffectiveCartier i` (closed immersion with locally rank-one ideal sheaf):
`i^*(ω_{P/S} ⊗ 𝒪_P(T)) ≅ ω_{D/S}`. -/
theorem nonempty_pullback_canonical_twist_iso_of_isEffectiveCartier
    {D P S : Scheme.{u}} (i : D ⟶ P) (p : P ⟶ S) (hEC : IsEffectiveCartier i)
    [IsLocallyNoetherian P] (d : ℕ)
    [SmoothOfRelativeDimension (d + 1) p] [SmoothOfRelativeDimension d (i ≫ p)] :
    Nonempty ((Scheme.Modules.pullback i).obj
        (tensorSheaf P
          (moduleExteriorPower P (relativeDifferentialSheaf p) (d + 1))
          (dualSheaf P (idealModule i))) ≅
      moduleExteriorPower D (relativeDifferentialSheaf (i ≫ p)) d) := by
  letI : IsClosedImmersion i := hEC.isClosedImmersion
  exact nonempty_pullback_canonical_twist_iso i p d hEC.isLocallyRankOne

end BirkarProblem6.Ports
