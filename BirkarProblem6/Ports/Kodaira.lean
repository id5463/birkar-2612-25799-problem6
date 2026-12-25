-- Ported from AxiomMath/MMP (MMP/AlgebraicGeometry/Vanishing/KodairaSerreDual.lean and
-- MMP/AlgebraicGeometry/Cohomology/Duality/SmoothSerreDuality.lean), Apache License 2.0.
-- Mathematical content adapted to Mathlib v4.34.1 + Aglib; see module docstring for exact correspondence.

import Mathlib
import BirkarProblem6.Ports.Adjunction
import BirkarProblem6.StringTheory.WeierstrassDemarkingDischarge
import Aglib.AlgebraicGeometry.ProjectiveSpace.Twisting
import Aglib.AlgebraicGeometry.ProjectiveSpace.Structure
import Aglib.AlgebraicGeometry.ProjectiveSpace.Ample
import Aglib.AlgebraicGeometry.ProjectiveSpace.Twisting.Picard
import Aglib.AlgebraicGeometry.ProjectiveSpace.Tensor.Isomorphism
import Aglib.AlgebraicGeometry.ProjectiveSpace.Tensor.Unit
import Aglib.AlgebraicGeometry.ProjectiveSpace.Differentials.Determinant.Twisting
import Aglib.AlgebraicGeometry.Modules.Tensor.Basic
import Aglib.AlgebraicGeometry.Modules.Invertible.Ample.Tensor
import Aglib.AlgebraicGeometry.Modules.Linear
import Aglib.AlgebraicGeometry.Cohomology.Modules.Basic
import Aglib.AlgebraicGeometry.Cohomology.Modules.Scalars
import Aglib.AlgebraicGeometry.Cohomology.Exact.Modules
import Aglib.AlgebraicGeometry.Cohomology.Projective.TwistCohomology
import Aglib.AlgebraicGeometry.Cohomology.Projective.GlobalSections.Polynomial
import Aglib.AlgebraicGeometry.Cohomology.Projective.HilbertPolynomial.EulerCharacteristic
import Aglib.AlgebraicGeometry.Cohomology.Duality.Projective.Effacement
import Aglib.AlgebraicGeometry.Cohomology.Duality.Projective.Top
import Aglib.RingTheory.MvPolynomial.HomogeneousFinrank

/-!
# Algebraic Kodaira vanishing and Serre duality on projective space (ported / adapted)

Attribution: this module adapts to our toolchain the mathematical content of `AxiomMath/MMP`
`MMP/AlgebraicGeometry/Vanishing/KodairaSerreDual.lean` and
`MMP/AlgebraicGeometry/Cohomology/Duality/SmoothSerreDuality.lean` (both licensed under the
Apache License, Version 2.0, `LICENSE` of `AxiomMath/MMP`), using Aglib's already proved
cohomology and Serre duality theorems at the pinned revision
`4f65be4eafa8964bd1f7a83682e99aa8165bd418` (toolchain `v4.34.1`). Aglib is licensed under
Apache License 2.0 (`LICENSE` of `kangxyz/aglib`).

## Source statements vs. this port

In `AxiomMath/MMP` (toolchain `v4.36.0`, with the extra Lake dependency `AxiomMath/Stacks`),
`MMP.Mori.subsingleton_derivedCohomologyOverField_divisorialSheaf_of_isAmple_sub` proves
`H^i(X, 𝒪_X(B)) = 0` for every `i > 0` on a smooth projective variety `X` over an algebraically
closed field `k` of characteristic zero when `B - K_X` is ample. Its proof combines:

* `KodairaCharZero.lean` / `KodairaComplex.lean` / `KodairaTwistSurjective.lean`: Kodaira
  vanishing over `ℂ` by the covering trick, smooth Bertini, log complex cohomology surjectivity
  and Serre vanishing, followed by descent to a finitely generated subfield `k₀ ⊆ k`, embedding
  `k₀` into `ℂ`, and flat base change;
* `SmoothSerreDuality.lean`: `H^i(X, ℰ^∨) ≅ H^{n-i}(X, ω_X ⊗ ℰ)^∨` via `f^×` proper duality.

Both rest on `AxiomMath/Stacks` (`StacksFrontier.*`) APIs that are **not** present in Mathlib
`v4.34.1` or Aglib at our pin: `Stacks.Duality.derivedCohomologyOverField`, `Stacks.Ample.IsAmple`,
`Stacks.SmallDerivedModel`, `Scheme.Hom.relativeDifferentialForms` (as used there), MMP's
`Divisor` / `IsCanonicalDivisor` / `IsAmple` predicates, and `AxiomMath/Stacks` Serre and proper
duality models. Hence `KodairaSerreDual.lean` cannot be ported verbatim without new dependencies
and a Hodge-theoretic development that neither Mathlib `v4.34.1` nor Aglib has.

## What is proved here (real algebraic sheaf cohomology on `ℙ^n`)

Aglib at our pin **already proves** the complete cohomology and Serre duality theory of twists on
`ProjectiveSpace R ι = Proj (MvPolynomial.homogeneousSubmodule ι R)` by explicit Čech / Laurent
complexes and trace pairings. We build on those proved Aglib theorems to establish, for actual
Zariski sheaf cohomology `CategoryTheory.Sheaf.H` of module sheaves:

1. **Canonical module and pluricanonical powers**:
   `moduleExteriorPower P (relativeDifferentialSheaf p) n` is `ω_{P/S} = ⋀^n Ω_{P/S}`, and on
   `ℙ^n_R = ProjectiveSpace R ι` (`e : ι ≃ Fin (n + 1)`) Aglib's `differentialDeterminantTwistingIso`
   gives `ω_{ℙ^n} ≅ O(-(n+1))`. We define the genuine tensor powers `kodairaCanonicalPower p n r`
   (`ω^{⊗ r}`, with `r = 0` the structure module) and prove `ω^{⊗ r} ≅ O(-(n+1)·r)` on `ℙ^n`.
2. **Cohomology vanishing** (`Subsingleton` of `CategoryTheory.Sheaf.H`, over **any** commutative
   ring `R`, in particular any field of any characteristic):
   * `projectiveSpace_twist_higher_vanishing`: `H^q(ℙ^n, O(d)) = 0` for `q ≠ 0` and `d ≥ -n`
     (the sharp positive-degree vanishing bound on projective space).
   * `projectiveSpace_twist_h0_vanishing_of_neg`: `H⁰(ℙ^n, O(d)) = 0` for `d < 0` and `n > 0`.
   * `kodaira_vanishing_projectiveSpace_omega_twist`: `H^q(ℙ^n, ω_{ℙ^n} ⊗ O(d)) = 0` for `q ≠ 0`
     and `d > 0`. Since `K_{ℙ^n} = -(n+1)H`, `L = O(d)` with `d > 0` is ample and `B - K_{ℙ^n}`
     is ample for `B = K_{ℙ^n} + d•H`; this is the Kodaira vanishing `H^{>0}(X, ω_X ⊗ L) = 0`
     conclusion on `X = ℙ^n` (valid here in all characteristics, via explicit Čech cohomology).
   * `subsingleton_H0_canonicalTensorPower_of_pos`: `H⁰(ℙ^n, ω_{ℙ^n}^{⊗ r})` is a subsingleton
     for every `r ≥ 1` (`n ≥ 1`) — pluricanonical `H⁰` vanishing for positive multiples of `ω`
     on the Fano variety `ℙ^n`.
   * `subsingleton_H_canonicalTensorPower_of_ne_endpoints`: `H^q(ℙ^n, ω^{⊗ r}) = 0` for
     `q ≠ 0` and `q ≠ n`.
3. **Dimensions `h^q` over a field `k`** (`projectiveCohomologyDim` of Aglib, defined as the
   `Module.finrank` over `k` of the actual `CategoryTheory.Sheaf.H` with the structural `k`-action):
   * `projectiveCohomologyDim_twisting_natCast`: `h⁰(ℙ^n, O(r)) = binom(r + n, n)` for `r : ℕ`
     (identifying `H⁰` with homogeneous polynomials of degree `r`).
   * `projectiveCohomologyDim_twisting_zero_of_neg`: `h⁰(ℙ^n, O(d)) = 0` for `d < 0`, `n > 0`.
   * `projectiveCohomologyDim_top_canonical`: `h^n(ℙ^n, ω_{ℙ^n}) = 1`. This is the exactness
     witness / sharpness boundary: for `L = 𝒪_{ℙ^n}` (so `B = K_{ℙ^n}` is not ample) `H^n(ω)`
     does not vanish, matching `dim H⁰(𝒪) = 1` by Serre duality.
4. **Serre duality with the canonical module `ω_{ℙ^n} = ⋀^n Ω_{ℙ^n/k}`** (over a field `k`):
   * `projectiveCanonicalSerreDuality`: for every `M` with `affineLocallyFiniteType` (finite
     type on affine charts; e.g. every coherent sheaf over a Noetherian base),
     `(M ⟶ ω_{ℙ^n}) ≃ₗ[k] Module.Dual k H^n(ℙ^n, M)` (`Hom(M, ω) ≅ H^n(M)^∨`).
   * `projectiveCanonicalSerreDuality_apply`: the forward map is `projectiveTrace` after the
     coefficient cohomology map (the canonical trace pairing).
   * `projectiveCanonicalSerrePairing` and `projectiveCanonicalSerrePairing_isPerfPair`: the
     corresponding bilinear Serre pairing `Hom(M, ω) → H^n(M) → k` is a **perfect pairing**
     (`LinearMap.IsPerfPair`, bijective in both arguments) in every projective dimension `n`.
5. **Fano base `ℙ²_k`, concrete cohomological `h0ω`, and `DemarkingCore` wiring**:
   * `twistingLineBundle_isAmple_of_pos` and `kodaira_vanishing_projectiveSpace_ample`:
     for `d > 0`, `L = O(d) = twistingLineBundle R ι d` is an ample line bundle in Aglib's
     intrinsic affine-nonvanishing-open (`Stacks` Tag 01PR) sense, and `H^q(ℙ^n, ω ⊗ L) = 0`
     for `q ≠ 0`.
   * On `ℙ²_k` (`ProjectiveSpace k (Fin 3)`, the scheme behind `dcBase k` of
     `WeierstrassDemarkingDischarge`), we define the **cohomological** `h0ω` function `p2H0ω k r`
     as `projectiveCohomologyDim k (Fin 3) (kodairaCanonicalPower (toSpec k (Fin 3)) 2 r) 0`,
     i.e. literally `dim_k H⁰(ℙ²_k, ω_{ℙ²_k}^{⊗ r})` of the actual tensor powers of the
     canonical sheaf `ω_{ℙ²_k} = ⋀² Ω_{ℙ²_k/k}` — **not** a combinatorial function defined by cases.
   * `p2H0ω_zero` (`p2H0ω k 0 = 1`, `h⁰(ℙ², 𝒪) = 1`) and `p2H0ω_succ` (`p2H0ω k (m + 1) = 0`)
     are proved from the sheaf-cohomological vanishing above (`ω^{⊗(m+1)} ≅ O(-3(m+1))` with
     negative degree `-3(m+1) < 0`). `p2_h0_twist` computes `h⁰(ℙ²_k, O(t)) = (t+2).choose 2`.
   * `weierstrass_fano_h0omega_vanish` (`∀ m, p2H0ω k (m + 1) = 0`) backs the `h0ω_vanish`
     field of `DemarkingCore` with a sheaf-cohomology theorem.
   * `demarkingCoreKodairaFano` constructs a complete `DemarkingCore` over the point set of
     `ℙ²_k` whose `h0ω` field is this cohomological `p2H0ω k`, and
     `weierstrass_cy3_demarking_kodaira_fano` applies the de-marking theorem to it.

## Honest scope notes

* In `demarkingCoreKodairaFano` the base set `B = dcBase k` is the underlying point set of the
  actual scheme `ℙ²_k`, while `X = dcTotal k = dcBase k × k` is the point set of the ruled model
  `ℙ²_k × 𝔸¹_k` (inherited from `demarkingDischargeCore`, not an elliptic CY3). The fields `h0`,
  `σd`, `supp`, `hLES` source `h0` remain the combinatorial `dcH0` of `WeierstrassDemarkingDischarge`;
  what is upgraded here is specifically **`h0ω` and `h0ω_vanish`**: `h0ω` is now the actual
  `Module.finrank` of `H⁰(ℙ²_k, ω_{ℙ²_k}^{⊗ r})` and `h0ω_vanish` is proved by algebraic Kodaira
  vanishing for negative twists on `ℙ²` rather than `rfl` on `dcH0ω`.
* `AxiomMath/MMP`'s general `H^i(X, 𝒪_X(B)) = 0` for arbitrary smooth projective `X` and ample
  `B - K_X` over `k` alg. closed of characteristic `0` (and the corresponding `Subsingleton` of
  `derivedCohomologyOverField`) is **not** claimed here; what we prove is its `ℙ^n` / `ℙ²` special
  case with the canonical sheaf `ω_{ℙ^n}` (and its explicit powers `ω^{⊗ r}`), Serre duality with
  `ω_{ℙ^n}` (`H^n` top duality and perfect pairing), and `h⁰` vanishing on `ω^{⊗(m+1)}`.

## Main results

* `BirkarProblem6.Ports.kodairaCanonicalPower_iso_twist`
* `BirkarProblem6.Ports.kodaira_vanishing_projectiveSpace_omega_twist`
* `BirkarProblem6.Ports.subsingleton_H0_canonicalTensorPower_of_pos`
* `BirkarProblem6.Ports.projectiveCanonicalSerreDuality`
* `BirkarProblem6.Ports.projectiveCanonicalSerrePairing_isPerfPair`
* `BirkarProblem6.Ports.twistingLineBundle_isAmple_of_pos`
* `BirkarProblem6.Ports.p2H0ω_zero`
* `BirkarProblem6.Ports.p2H0ω_succ`
* `BirkarProblem6.Ports.weierstrass_fano_h0omega_vanish`
* `BirkarProblem6.Ports.demarkingCoreKodairaFano`
* `BirkarProblem6.Ports.weierstrass_cy3_demarking_kodaira_fano`
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpace
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.Differentials
open AlgebraicGeometry.Scheme.Modules.QuasiCoherent
open AlgebraicGeometry.Scheme.Modules.Invertible
open AlgebraicGeometry.Scheme.Cohomology

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace BirkarProblem6.Ports

/-! ## 1. Canonical module, pluricanonical tensor powers, and twist isomorphisms -/

/-- Tensoring two module-sheaf isomorphisms inside `moduleTensorLeftFunctor`: from `A ≅ A'` and
`B ≅ B'` we obtain `(A ⊗ -).obj B ≅ (A' ⊗ -).obj B'`. Bridges `moduleTensorLeftFunctor` and
Aglib's `tensorSheafIso` (the two object expressions are definitionally equal). -/
def moduleTensorLeftIso {X : Scheme.{u}} {A A' B B' : X.Modules}
    (eA : A ≅ A') (eB : B ≅ B') :
    (moduleTensorLeftFunctor X A).obj B ≅ (moduleTensorLeftFunctor X A').obj B' :=
  tensorSheafIso X eA eB

/-- The `r`-th tensor power `ω_{P/S}^{⊗ r}` of the relative canonical module
`ω_{P/S} = ⋀^n Ω_{P/S}` (`moduleExteriorPower P (relativeDifferentialSheaf p) n`).
For `r = 0` this is the structure module `𝒪_P` (`SheafOfModules.unit P.ringCatSheaf`). -/
def kodairaCanonicalPower {P S : Scheme.{u}} (p : P ⟶ S) (n : ℕ) : ℕ → P.Modules
  | 0 => SheafOfModules.unit P.ringCatSheaf
  | r + 1 =>
      (moduleTensorLeftFunctor P
        (moduleExteriorPower P (relativeDifferentialSheaf p) n)).obj (kodairaCanonicalPower p n r)

/-- The canonical sheaf `ω_{ℙ^n} = ⋀^n Ω_{ℙ^n/R}` identifies with the Serre residue twist
`O(-(card ι)) = O(-(n+1))` used in Aglib's projective Serre duality. Composes Aglib's
`differentialDeterminantTwistingIso` with the degree equality from `e : ι ≃ Fin (n + 1)`. -/
def canonicalResidueTwistIso (R : Type u) [CommRing R] (ι : Type u) [Fintype ι] (n : ℕ)
    (e : ι ≃ Fin (n + 1)) :
    moduleExteriorPower (ProjectiveSpace R ι) (relativeDifferentialSheaf (toSpec R ι)) n ≅
      twistingSheaf R ι (-(Fintype.card ι : ℤ)) := by
  have hdeg : -(n + 1 : ℤ) = -(Fintype.card ι : ℤ) := by
    rw [Fintype.card_congr e, Fintype.card_fin]
    push_cast
    ring
  exact (differentialDeterminantTwistingIso R ι n e) ≪≫
    eqToIso (congrArg (twistingSheaf R ι) hdeg)

/-- Pluricanonical powers on `ℙ^n_R` are integer twists: `ω_{ℙ^n}^{⊗ r} ≅ O(-(n+1)·r)`.
Constructed by induction on `r` using `differentialDeterminantTwistingIso` (`ω ≅ O(-(n+1))`),
`twistingTensorIso` (`O(a) ⊗ O(b) ≅ O(a + b)`), and `twistingZeroIso` (`O(0) ≅ 𝒪`). -/
def kodairaCanonicalPower_iso_twist (R : Type u) [CommRing R] (ι : Type u) (n : ℕ)
    (e : ι ≃ Fin (n + 1)) (r : ℕ) :
    kodairaCanonicalPower (toSpec R ι) n r ≅
      twistingSheaf R ι (-(n + 1 : ℤ) * (r : ℤ)) := by
  induction r with
  | zero =>
      exact (twistingZeroIso R ι).symm ≪≫
        eqToIso (congrArg (twistingSheaf R ι)
          (by norm_num : (0 : ℤ) = -(n + 1 : ℤ) * ((0 : ℕ) : ℤ)))
  | succ r ih =>
      exact (moduleTensorLeftIso (differentialDeterminantTwistingIso R ι n e) ih) ≪≫
        (twistingTensorIso R ι (-(n + 1 : ℤ)) (-(n + 1 : ℤ) * (r : ℤ))) ≪≫
        eqToIso (congrArg (twistingSheaf R ι) (by push_cast; ring))

/-- Twist of the canonical module by `O(d)` on `ℙ^n_R`:
`ω_{ℙ^n} ⊗ O(d) ≅ O(-(n+1) + d)`. -/
def canonicalTwistTensorIso (R : Type u) [CommRing R] (ι : Type u) (n : ℕ)
    (e : ι ≃ Fin (n + 1)) (d : ℤ) :
    (moduleTensorLeftFunctor (ProjectiveSpace R ι)
        (moduleExteriorPower (ProjectiveSpace R ι)
          (relativeDifferentialSheaf (toSpec R ι)) n)).obj (twistingSheaf R ι d) ≅
      twistingSheaf R ι (-(n + 1 : ℤ) + d) :=
  (moduleTensorLeftIso (differentialDeterminantTwistingIso R ι n e)
      (Iso.refl (twistingSheaf R ι d))) ≪≫
    twistingTensorIso R ι (-(n + 1 : ℤ)) d

/-! ## 2. Vanishing of actual Zariski sheaf cohomology `CategoryTheory.Sheaf.H` -/

/-- Sharp positive-degree vanishing for twists on `ℙ^n_R`: `H^q(ℙ^n_R, O(d)) = 0` (as
`Subsingleton` of actual `CategoryTheory.Sheaf.H`) for every `q ≠ 0` whenever `d ≥ -n`.
Direct port-facing wrapper of Aglib's `twistingCohomology_subsingleton_of_neg_le_degree`;
holds over every commutative ring `R`. -/
theorem projectiveSpace_twist_higher_vanishing (R : Type u) [CommRing R] (ι : Type u)
    (n : ℕ) (e : ι ≃ Fin (n + 1)) (d : ℤ) (hd : -(n : ℤ) ≤ d) (q : ℕ) (hq : q ≠ 0) :
    Subsingleton (CategoryTheory.Sheaf.H.{u + 1} (moduleAddSheaf (ProjectiveSpace R ι)
      (twistingSheaf R ι d)) q) :=
  twistingCohomology_subsingleton_of_neg_le_degree R ι n e d q hd hq

/-- Vanishing of `H⁰(ℙ^n_R, O(d))` for negative twists: for `n > 0` and `d < 0`, actual degree-zero
sheaf cohomology of `O(d)` is a subsingleton. Follows from Aglib's endpoint concentration
`twistingCohomology_subsingleton_of_neg_degree` (`q = 0 ≠ n`). -/
theorem projectiveSpace_twist_h0_vanishing_of_neg (R : Type u) [CommRing R] (ι : Type u)
    (n : ℕ) (e : ι ≃ Fin (n + 1)) (hn : 0 < n) (d : ℤ) (hd : d < 0) :
    Subsingleton (CategoryTheory.Sheaf.H.{u + 1} (moduleAddSheaf (ProjectiveSpace R ι)
      (twistingSheaf R ι d)) 0) :=
  twistingCohomology_subsingleton_of_neg_degree R ι n e d hd 0 (by omega)

/-- **Algebraic Kodaira vanishing on `ℙ^n` in the `ω ⊗ L` form** (Kollár–Mori Theorem 2.47 for
`X = ℙ^n`, adapted from `MMP.Mori.subsingleton_derivedCohomologyOverField_divisorialSheaf_of_isAmple_sub`
to projective space with Aglib's canonical and twisting sheaves).
For `d > 0` the line bundle `L = O(d)` is ample and `ω_{ℙ^n} ⊗ L ≅ O(d - (n+1))` has twist degree
`d - (n+1) ≥ -n`. Hence for every `q ≠ 0`, `H^q(ℙ^n_R, ω_{ℙ^n} ⊗ O(d))` is a subsingleton in actual
`CategoryTheory.Sheaf.H` — over **every** commutative ring `R` (so in any field characteristic,
not only characteristic zero). -/
theorem kodaira_vanishing_projectiveSpace_omega_twist (R : Type u) [CommRing R] (ι : Type u)
    (n : ℕ) (e : ι ≃ Fin (n + 1)) (d : ℤ) (hd : 0 < d) (q : ℕ) (hq : q ≠ 0) :
    Subsingleton (CategoryTheory.Sheaf.H.{u + 1} (moduleAddSheaf (ProjectiveSpace R ι)
      ((moduleTensorLeftFunctor (ProjectiveSpace R ι)
        (moduleExteriorPower (ProjectiveSpace R ι)
          (relativeDifferentialSheaf (toSpec R ι)) n)).obj (twistingSheaf R ι d))) q) := by
  refine moduleCohomology_subsingleton_of_iso (canonicalTwistTensorIso R ι n e d).symm q ?_
  exact twistingCohomology_subsingleton_of_neg_le_degree R ι n e _ q (by omega) hq

/-- **Pluricanonical `H⁰` vanishing on `ℙ^n`**: for `n > 0` and `r ≥ 1`, actual degree-zero sheaf
cohomology of the `r`-th tensor power `ω_{ℙ^n}^{⊗ r}` is a subsingleton. Proved from the sheaf
isomorphism `ω^{⊗ r} ≅ O(-(n+1)·r)` and negative-twist `H⁰` vanishing (the degree `-(n+1)·r` is
negative since `n + 1 > 0` and `r ≥ 1`). Over every commutative ring `R`. -/
theorem subsingleton_H0_canonicalTensorPower_of_pos (R : Type u) [CommRing R] (ι : Type u)
    (n : ℕ) (e : ι ≃ Fin (n + 1)) (hn : 0 < n) (r : ℕ) (hr : 0 < r) :
    Subsingleton (CategoryTheory.Sheaf.H.{u + 1} (moduleAddSheaf (ProjectiveSpace R ι)
      (kodairaCanonicalPower (toSpec R ι) n r)) 0) := by
  have hd : -(n + 1 : ℤ) * (r : ℤ) < 0 := by
    have hr' : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr
    have hpos : (0 : ℤ) < (n + 1 : ℤ) * (r : ℤ) := mul_pos (by positivity) hr'
    rw [neg_mul]
    exact neg_lt_zero.mpr hpos
  exact moduleCohomology_subsingleton_of_iso
    (kodairaCanonicalPower_iso_twist R ι n e r).symm 0
    (twistingCohomology_subsingleton_of_neg_degree R ι n e _ hd 0 (by omega))

/-- Cohomology of any pluricanonical power `ω_{ℙ^n}^{⊗ r}` on `ℙ^n_R` vanishes outside the two
endpoint degrees `0` and `n` (`Subsingleton` of `CategoryTheory.Sheaf.H` for `q ≠ 0` and `q ≠ n`).
Includes `r = 0` (`H^q(𝒪)` vanishing for intermediate degrees) and all `r`. -/
theorem subsingleton_H_canonicalTensorPower_of_ne_endpoints (R : Type u) [CommRing R] (ι : Type u)
    (n : ℕ) (e : ι ≃ Fin (n + 1)) (r : ℕ) (q : ℕ) (hq0 : q ≠ 0) (hqn : q ≠ n) :
    Subsingleton (CategoryTheory.Sheaf.H.{u + 1} (moduleAddSheaf (ProjectiveSpace R ι)
      (kodairaCanonicalPower (toSpec R ι) n r)) q) :=
  moduleCohomology_subsingleton_of_iso (kodairaCanonicalPower_iso_twist R ι n e r).symm q
    (twistingCohomology_subsingleton_of_ne_endpoints R ι n e _ q hq0 hqn)

/-! ## 3. Dimension computations `projectiveCohomologyDim` over a field -/

/-- `h⁰(ℙ^n_k, O(r)) = binom(r + n, n)` for natural `r : ℕ`, where `h⁰` is Aglib's
`projectiveCohomologyDim` (the `Module.finrank` over `k` of actual `CategoryTheory.Sheaf.H` in
degree `0` with structural `k`-action). Proved via Aglib's `twistingH0PolynomialLinearEquiv`
(`H⁰(𝒪(r)) ≃ k[ι]_r` homogeneous polynomials of degree `r`) and
`MvPolynomial.finrank_homogeneousSubmodule_eq`. -/
theorem projectiveCohomologyDim_twisting_natCast (k : Type u) [Field k] (ι : Type u)
    (n : ℕ) (e : ι ≃ Fin (n + 1)) (r : ℕ) :
    projectiveCohomologyDim k ι (twistingSheaf k ι (r : ℤ)) 0 = (r + n).choose n := by
  let := Fintype.ofEquiv (Fin (n + 1)) e.symm
  let := moduleCohomologyModuleOfHom (ProjectiveSpace k ι) (projectiveConstants k ι)
    (twistingSheaf k ι (r : ℤ)) 0
  have h := (twistingH0PolynomialLinearEquiv k ι (e.symm 0) r).finrank_eq
  rw [MvPolynomial.finrank_homogeneousSubmodule_eq, Fintype.card_congr e, Fintype.card_fin,
    show n + 1 + r - 1 = r + n by omega, Nat.choose_symm_add] at h
  exact h

/-- `h⁰(ℙ^n_k, O(d)) = 0` for negative `d < 0` and `n > 0`, in `projectiveCohomologyDim`
(`Module.finrank` of actual degree-zero sheaf cohomology). -/
theorem projectiveCohomologyDim_twisting_zero_of_neg (k : Type u) [Field k] (ι : Type u)
    (n : ℕ) (e : ι ≃ Fin (n + 1)) (hn : 0 < n) (d : ℤ) (hd : d < 0) :
    projectiveCohomologyDim k ι (twistingSheaf k ι d) 0 = 0 :=
  projectiveCohomologyDim_eq_zero_of_subsingleton
    (projectiveSpace_twist_h0_vanishing_of_neg k ι n e hn d hd)

/-- Sharpness of Kodaira vanishing at the canonical twist itself: `h^n(ℙ^n_k, ω_{ℙ^n}) = 1`
where `ω_{ℙ^n}` is the top exterior power of relative differentials. For `L = 𝒪_{ℙ^n}` (`B = K`),
`H^n(ω ⊗ L) = H^n(ω)` is 1-dimensional (not zero), and `H⁰(𝒪) = k` is its Serre dual. Proved from
`canonicalResidueTwistIso` (`ω ≅ O(-(card ι))`) and Aglib's `projectiveTraceLinearEquiv`. -/
theorem projectiveCohomologyDim_top_canonical (k : Type u) [Field k] (ι : Type u)
    (n : ℕ) (e : ι ≃ Fin (n + 1)) :
    projectiveCohomologyDim k ι
      (moduleExteriorPower (ProjectiveSpace k ι)
        (relativeDifferentialSheaf (toSpec k ι)) n) n = 1 := by
  let := Fintype.ofEquiv (Fin (n + 1)) e.symm
  rw [projectiveCohomologyDim_congr k ι (canonicalResidueTwistIso k ι n e) n]
  let := moduleCohomologyModuleOfHom (ProjectiveSpace k ι) (projectiveConstants k ι)
    (twistingSheaf k ι (-(Fintype.card ι : ℤ))) n
  have h := (projectiveTraceLinearEquiv k ι n e).finrank_eq
  rw [Module.finrank_self] at h
  exact h

/-! ## 4. Serre duality with the canonical module `ω_{ℙ^n}` over a field -/

/-- Postcomposition by the canonical-to-residue-twist isomorphism
`eI : ω_{ℙ^n} ≅ O(-(card ι))` gives a `k`-linear equivalence between `Hom(M, ω_{ℙ^n})` and
`Hom(M, O(-(card ι)))` for the structural `k`-linear category action. -/
def canonicalHomSerreLinearEquiv (k : Type u) [Field k] (ι : Type u) [Fintype ι] (n : ℕ)
    (e : ι ≃ Fin (n + 1)) (M : (ProjectiveSpace k ι).Modules) :
    let α : k →+* Γ(ProjectiveSpace k ι, ⊤) :=
      (toSpec k ι).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
    letI := moduleCategoryLinearOfHom (ProjectiveSpace k ι) α
    (M ⟶ moduleExteriorPower (ProjectiveSpace k ι)
        (relativeDifferentialSheaf (toSpec k ι)) n) ≃ₗ[k]
      (M ⟶ twistingSheaf k ι (-(Fintype.card ι : ℤ))) := by
  let α : k →+* Γ(ProjectiveSpace k ι, ⊤) :=
    (toSpec k ι).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  letI := moduleCategoryLinearOfHom (ProjectiveSpace k ι) α
  exact
    { toFun := fun f => f ≫ (canonicalResidueTwistIso k ι n e).hom
      invFun := fun g => g ≫ (canonicalResidueTwistIso k ι n e).inv
      left_inv := fun f => by simp [Category.assoc]
      right_inv := fun g => by simp [Category.assoc]
      map_add' := fun f g => by simp
      map_smul' := fun r f => by simp }

/-- **Serre duality on `ℙ^n_k` with canonical sheaf `ω_{ℙ^n} = ⋀^n Ω_{ℙ^n/k}`**: for every module
sheaf `M` of finite type on affine charts (`affineLocallyFiniteType`), morphisms `M ⟶ ω_{ℙ^n}`
are `k`-linearly equivalent to the `k`-linear dual of top cohomology `H^n(ℙ^n_k, M)`
(`Module.Dual k` of actual `CategoryTheory.Sheaf.H` in degree `n`).
Adapted counterpart of `MMP.Mori.nonempty_linearEquiv_dual_exteriorPower_tensor`
(`SmoothSerreDuality.lean`) in Aglib's top Serre duality model. -/
def projectiveCanonicalSerreDuality (k : Type u) [Field k] (ι : Type u) [Fintype ι] (n : ℕ)
    (e : ι ≃ Fin (n + 1)) (M : (ProjectiveSpace k ι).Modules)
    (hM : affineLocallyFiniteType (ProjectiveSpace k ι) M) :
    let α : k →+* Γ(ProjectiveSpace k ι, ⊤) :=
      (toSpec k ι).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
    letI := moduleCategoryLinearOfHom (ProjectiveSpace k ι) α
    letI := moduleCohomologyModuleOfHom (ProjectiveSpace k ι) α M n
    (M ⟶ moduleExteriorPower (ProjectiveSpace k ι)
        (relativeDifferentialSheaf (toSpec k ι)) n) ≃ₗ[k]
      Module.Dual k (CategoryTheory.Sheaf.H.{u + 1} (moduleAddSheaf (ProjectiveSpace k ι) M) n) := by
  let α : k →+* Γ(ProjectiveSpace k ι, ⊤) :=
    (toSpec k ι).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  letI := moduleCategoryLinearOfHom (ProjectiveSpace k ι) α
  letI := moduleCohomologyModuleOfHom (ProjectiveSpace k ι) α M n
  exact (canonicalHomSerreLinearEquiv k ι n e M).trans (projectiveTopSerreDuality k ι n e M hM)

/-- Value formula for the Serre duality equivalence: the image of `f : M ⟶ ω_{ℙ^n}` applied to a
top cohomology class `x` is `projectiveTrace` of the image of `x` under `H^n` of the coefficient
map `f ≫ eI.hom` (where `eI : ω_{ℙ^n} ≅ O(-(card ι))` is `canonicalResidueTwistIso`). -/
theorem projectiveCanonicalSerreDuality_apply (k : Type u) [Field k] (ι : Type u) [Fintype ι]
    (n : ℕ) (e : ι ≃ Fin (n + 1)) (M : (ProjectiveSpace k ι).Modules)
    (hM : affineLocallyFiniteType (ProjectiveSpace k ι) M)
    (f : M ⟶ moduleExteriorPower (ProjectiveSpace k ι)
      (relativeDifferentialSheaf (toSpec k ι)) n)
    (x : CategoryTheory.Sheaf.H.{u + 1} (moduleAddSheaf (ProjectiveSpace k ι) M) n) :
    let α : k →+* Γ(ProjectiveSpace k ι, ⊤) :=
      (toSpec k ι).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
    letI := moduleCategoryLinearOfHom (ProjectiveSpace k ι) α
    letI := moduleCohomologyModuleOfHom (ProjectiveSpace k ι) α M n
    projectiveCanonicalSerreDuality k ι n e M hM f x =
      projectiveTrace k ι n e
        (CategoryTheory.Sheaf.H.map
          ((SheafOfModules.toSheaf (ProjectiveSpace k ι).ringCatSheaf).map
            (f ≫ (canonicalResidueTwistIso k ι n e).hom)) n x) := by
  let α : k →+* Γ(ProjectiveSpace k ι, ⊤) :=
    (toSpec k ι).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  let := moduleCategoryLinearOfHom (ProjectiveSpace k ι) α
  let := moduleCohomologyModuleOfHom (ProjectiveSpace k ι) α M n
  exact projectiveTopSerreDuality_apply k ι n e M hM
    (f ≫ (canonicalResidueTwistIso k ι n e).hom) x

/-- The canonical top Serre pairing on `ℙ^n_k` with `ω_{ℙ^n} = ⋀^n Ω_{ℙ^n/k}`:
`Hom(M, ω_{ℙ^n}) →ₗ[k] Module.Dual k H^n(M)`, i.e. `(f, x) ↦ trace(H^n(f ≫ eI.hom)(x))`.
This is the underlying `LinearMap` of `projectiveCanonicalSerreDuality`. -/
def projectiveCanonicalSerrePairing (k : Type u) [Field k] (ι : Type u) [Fintype ι] (n : ℕ)
    (e : ι ≃ Fin (n + 1)) (M : (ProjectiveSpace k ι).Modules)
    (hM : affineLocallyFiniteType (ProjectiveSpace k ι) M) :
    let α : k →+* Γ(ProjectiveSpace k ι, ⊤) :=
      (toSpec k ι).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
    letI := moduleCategoryLinearOfHom (ProjectiveSpace k ι) α
    letI := moduleCohomologyModuleOfHom (ProjectiveSpace k ι) α M n
    (M ⟶ moduleExteriorPower (ProjectiveSpace k ι)
        (relativeDifferentialSheaf (toSpec k ι)) n) →ₗ[k]
      Module.Dual k (CategoryTheory.Sheaf.H.{u + 1} (moduleAddSheaf (ProjectiveSpace k ι) M) n) := by
  let α : k →+* Γ(ProjectiveSpace k ι, ⊤) :=
    (toSpec k ι).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  letI := moduleCategoryLinearOfHom (ProjectiveSpace k ι) α
  letI := moduleCohomologyModuleOfHom (ProjectiveSpace k ι) α M n
  exact (projectiveCanonicalSerreDuality k ι n e M hM).toLinearMap

/-- Application formula for the canonical Serre pairing via `projectiveTrace`. -/
theorem projectiveCanonicalSerrePairing_apply (k : Type u) [Field k] (ι : Type u) [Fintype ι]
    (n : ℕ) (e : ι ≃ Fin (n + 1)) (M : (ProjectiveSpace k ι).Modules)
    (hM : affineLocallyFiniteType (ProjectiveSpace k ι) M)
    (f : M ⟶ moduleExteriorPower (ProjectiveSpace k ι)
      (relativeDifferentialSheaf (toSpec k ι)) n)
    (x : CategoryTheory.Sheaf.H.{u + 1} (moduleAddSheaf (ProjectiveSpace k ι) M) n) :
    let α : k →+* Γ(ProjectiveSpace k ι, ⊤) :=
      (toSpec k ι).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
    letI := moduleCategoryLinearOfHom (ProjectiveSpace k ι) α
    letI := moduleCohomologyModuleOfHom (ProjectiveSpace k ι) α M n
    projectiveCanonicalSerrePairing k ι n e M hM f x =
      projectiveTrace k ι n e
        (CategoryTheory.Sheaf.H.map
          ((SheafOfModules.toSheaf (ProjectiveSpace k ι).ringCatSheaf).map
            (f ≫ (canonicalResidueTwistIso k ι n e).hom)) n x) := by
  let α : k →+* Γ(ProjectiveSpace k ι, ⊤) :=
    (toSpec k ι).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  let := moduleCategoryLinearOfHom (ProjectiveSpace k ι) α
  let := moduleCohomologyModuleOfHom (ProjectiveSpace k ι) α M n
  exact projectiveCanonicalSerreDuality_apply k ι n e M hM f x

/-- **Perfectness of the canonical Serre pairing on `ℙ^n_k`** (`LinearMap.IsPerfPair`):
for every `M` with `affineLocallyFiniteType`, the pairing between `Hom(M, ω_{ℙ^n})` and
`H^n(ℙ^n_k, M)` is bijective on the left (`Hom(M, ω) → H^n(M)^∨`) and bijective on the right
after flip (`H^n(M) → Hom(M, ω)^∨`). Derived from Aglib's `projectiveTopSerreMap_isPerfPair`
transported along `canonicalHomSerreLinearEquiv` (`Hom(M, ω) ≃ Hom(M, O(-(card ι)))`). -/
theorem projectiveCanonicalSerrePairing_isPerfPair (k : Type u) [Field k] (ι : Type u)
    [Fintype ι] (n : ℕ) (e : ι ≃ Fin (n + 1)) (M : (ProjectiveSpace k ι).Modules)
    (hM : affineLocallyFiniteType (ProjectiveSpace k ι) M) :
    let α : k →+* Γ(ProjectiveSpace k ι, ⊤) :=
      (toSpec k ι).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
    letI := moduleCategoryLinearOfHom (ProjectiveSpace k ι) α
    letI := moduleCohomologyModuleOfHom (ProjectiveSpace k ι) α M n
    (projectiveCanonicalSerrePairing k ι n e M hM).IsPerfPair := by
  let α : k →+* Γ(ProjectiveSpace k ι, ⊤) :=
    (toSpec k ι).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  let := moduleCategoryLinearOfHom (ProjectiveSpace k ι) α
  let := moduleCohomologyModuleOfHom (ProjectiveSpace k ι) α M n
  have hP : (projectiveTopSerreMap k ι n e M).IsPerfPair :=
    projectiveTopSerreMap_isPerfPair ι n e M hM
  apply LinearMap.IsPerfPair.congr (p := projectiveTopSerreMap k ι n e M)
    (canonicalHomSerreLinearEquiv k ι n e M)
    (LinearEquiv.refl k (CategoryTheory.Sheaf.H.{u + 1}
      (moduleAddSheaf (ProjectiveSpace k ι) M) n))
    (projectiveCanonicalSerrePairing k ι n e M hM)
  ext g x
  change projectiveCanonicalSerrePairing k ι n e M hM
      ((canonicalHomSerreLinearEquiv k ι n e M).symm g) x =
    projectiveTopSerreMap k ι n e M g x
  rw [projectiveCanonicalSerrePairing_apply, projectiveTopSerreMap_apply]
  have hs : (canonicalHomSerreLinearEquiv k ι n e M).symm g =
      g ≫ (canonicalResidueTwistIso k ι n e).inv := rfl
  rw [hs]
  simp [Category.assoc]

/-! ## 5. Fano base `ℙ²_k`: ampleness, cohomological `h0ω`, and `DemarkingCore` wiring -/

/-- Every positive integer twist line bundle `O(d)` (`0 < d`) on `ProjectiveSpace R ι` is ample
in Aglib's intrinsic affine-nonvanishing-open sense (`LineBundle.IsAmple`, Stacks Tag 01PR).
Proved from `twistingLineBundle_one_isAmple` (`O(1)` is ample), `LineBundle.IsAmple.tensorPower`
(positive tensor powers of an ample line bundle on a separated scheme are ample), and the Picard
class computation `classOf (O(n)) = n • classOf O(1)` via `twistClassHom`. -/
theorem twistingLineBundle_isAmple_of_pos (R : Type u) [CommRing R] (ι : Type u) [Finite ι]
    (d : ℤ) (hd : 0 < d) : (twistingLineBundle R ι d).IsAmple := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = (n : ℤ) := ⟨d.toNat, by omega⟩
  have hn : 0 < n := by omega
  have hnZ : n • (1 : ℤ) = ((n : ℕ) : ℤ) := Nat.smul_one_eq_cast n
  have h1 : (twistingLineBundle R ι 1).IsAmple := twistingLineBundle_one_isAmple R ι
  have hpow : (tensorPowerLineBundle (ProjectiveSpace R ι)
      (twistingLineBundle R ι 1) n).IsAmple := h1.tensorPower n hn
  have hclass : classOf (ProjectiveSpace R ι)
      (tensorPowerLineBundle (ProjectiveSpace R ι) (twistingLineBundle R ι 1) n) =
        classOf (ProjectiveSpace R ι) (twistingLineBundle R ι ((n : ℕ) : ℤ)) := by
    rw [classOf_tensorPower]
    calc n • classOf (ProjectiveSpace R ι) (twistingLineBundle R ι 1)
        = n • twistClassHom R ι (1 : ℤ) := by rw [twistClassHom_apply]
      _ = twistClassHom R ι (n • (1 : ℤ)) :=
          (map_nsmul (twistClassHom R ι) n (1 : ℤ)).symm
      _ = twistClassHom R ι ((n : ℕ) : ℤ) := by rw [hnZ]
      _ = classOf (ProjectiveSpace R ι) (twistingLineBundle R ι ((n : ℕ) : ℤ)) :=
          twistClassHom_apply R ι ((n : ℕ) : ℤ)
  exact LineBundle.IsAmple.of_classOf_eq hpow hclass

/-- Combined ampleness + Kodaira vanishing statement on `ℙ^n_R` (Kollár–Mori `H^{>0}(X, ω_X ⊗ L) = 0`
for `L` ample on `X = ℙ^n`): for every integer `d > 0`, the line bundle `L = O(d)`
(`twistingLineBundle R ι d`) is ample, and for every `q ≠ 0` the positive cohomology group
`H^q(ℙ^n_R, ω_{ℙ^n} ⊗ O(d))` of `ω_{ℙ^n} ⊗ L` is a subsingleton in `CategoryTheory.Sheaf.H`.
Unlike the general characteristic-zero Hodge-theoretic proof of `KodairaSerreDual.lean`, on `ℙ^n`
this holds over every commutative ring `R`. -/
theorem kodaira_vanishing_projectiveSpace_ample (R : Type u) [CommRing R] (ι : Type u)
    [Finite ι] (n : ℕ) (e : ι ≃ Fin (n + 1)) (d : ℤ) (hd : 0 < d) (q : ℕ) (hq : q ≠ 0) :
    (twistingLineBundle R ι d).IsAmple ∧
      Subsingleton (CategoryTheory.Sheaf.H.{u + 1} (moduleAddSheaf (ProjectiveSpace R ι)
        ((moduleTensorLeftFunctor (ProjectiveSpace R ι)
          (moduleExteriorPower (ProjectiveSpace R ι)
            (relativeDifferentialSheaf (toSpec R ι)) n)).obj (twistingSheaf R ι d))) q) :=
  ⟨twistingLineBundle_isAmple_of_pos R ι d hd,
    kodaira_vanishing_projectiveSpace_omega_twist R ι n e d hd q hq⟩

section FanoP2

open BirkarProblem6.StringTheory

/-- **Cohomological `h0ω` on the Fano base `ℙ²_k`**: `p2H0ω k r = dim_k H⁰(ℙ²_k, ω_{ℙ²_k}^{⊗ r})`,
the `Module.finrank` over `k` of actual Zariski sheaf cohomology `CategoryTheory.Sheaf.H` in degree
`0` (via `projectiveCohomologyDim`) of `kodairaCanonicalPower (toSpec k (Fin 3)) 2 r`, the `r`-th
tensor power of `ω_{ℙ²_k} = ⋀² Ω_{ℙ²_k/k}`. Here `ℙ²_k = ProjectiveSpace k (Fin 3)` is the actual
scheme whose point set is `dcBase k`. Unlike `dcH0ω` (which is `1` at `0` and `0` at `m + 1` by
combinatorial definition), this function is defined from sheaf cohomology, and its values are
proved by theorems. -/
def p2H0ω (k : Type) [Field k] (r : ℕ) : ℕ :=
  projectiveCohomologyDim k (Fin 3)
    (kodairaCanonicalPower (toSpec k (Fin 3)) 2 r) 0

/-- `p2H0ω k 0 = 1`: `h⁰(ℙ²_k, ω^{⊗ 0}) = h⁰(ℙ²_k, 𝒪_{ℙ²}) = 1`. Proved from the sheaf isomorphism
`ω^{⊗ 0} ≅ O(0)` (`kodairaCanonicalPower_iso_twist` + `twistingZeroIso` degree equality) and the
polynomial description of `H⁰(ℙ²_k, O(0))` (`projectiveCohomologyDim_twisting_natCast` at `r = 0`). -/
theorem p2H0ω_zero (k : Type) [Field k] : p2H0ω k 0 = 1 := by
  let e : Fin 3 ≃ Fin (2 + 1) := finCongr (by decide)
  have hdeg : -(2 + 1 : ℤ) * ((0 : ℕ) : ℤ) = (0 : ℤ) := by norm_num
  have e0 : kodairaCanonicalPower (toSpec k (Fin 3)) 2 0 ≅ twistingSheaf k (Fin 3) 0 :=
    (kodairaCanonicalPower_iso_twist k (Fin 3) 2 e 0) ≪≫
      eqToIso (congrArg (twistingSheaf k (Fin 3)) hdeg)
  have hcong : p2H0ω k 0 =
      projectiveCohomologyDim k (Fin 3) (twistingSheaf k (Fin 3) 0) 0 :=
    projectiveCohomologyDim_congr k (Fin 3) e0 0
  rw [hcong]
  simpa using projectiveCohomologyDim_twisting_natCast k (Fin 3) 2 e 0

/-- `p2H0ω k (m + 1) = 0` for every `m : ℕ`: `h⁰(ℙ²_k, ω_{ℙ²_k}^{⊗(m+1)}) = 0`, proved by actual
sheaf-cohomological Kodaira vanishing on the Fano base `ℙ²_k` (`ω_{ℙ²} = O(-3)` so
`ω^{⊗(m+1)} ≅ O(-3(m+1))` with strictly negative twist degree and `H⁰` is a subsingleton).
This is not `rfl` on a combinatorial function. -/
theorem p2H0ω_succ (k : Type) [Field k] (m : ℕ) : p2H0ω k (m + 1) = 0 := by
  unfold p2H0ω
  apply projectiveCohomologyDim_eq_zero_of_subsingleton
  exact subsingleton_H0_canonicalTensorPower_of_pos k (Fin 3) 2 (finCongr (by decide))
    (by omega) (m + 1) (Nat.succ_pos m)

/-- `h⁰(ℙ²_k, O(t)) = binom(t + 2, 2)` for `t : ℕ` on the actual scheme `ℙ²_k` (matching the
classical binomial formula used in the arithmetic `dcH0` of `WeierstrassDemarkingDischarge`).
Specialization of `projectiveCohomologyDim_twisting_natCast` to dimension `n = 2`. -/
theorem p2_h0_twist (k : Type) [Field k] (t : ℕ) :
    projectiveCohomologyDim k (Fin 3) (twistingSheaf k (Fin 3) (t : ℤ)) 0 = (t + 2).choose 2 :=
  projectiveCohomologyDim_twisting_natCast k (Fin 3) 2 (finCongr (by decide)) t

/-- **Kodaira vanishing on the Fano base `ℙ²_k` for the cohomological `h0ω` model** — the theorem
backing the `h0ω_vanish` field of `DemarkingCore`: for every `m : ℕ`,
`dim_k H⁰(ℙ²_k, ω_{ℙ²_k}^{⊗(m+1)}) = 0`, where `h⁰` is the actual `Module.finrank` over `k` of
`CategoryTheory.Sheaf.H` in degree `0` of the `(m+1)`-st tensor power of the canonical module
`ω_{ℙ²_k} = ⋀² Ω_{ℙ²_k/k}` on Aglib's scheme `ℙ²_k = ProjectiveSpace k (Fin 3)`. -/
theorem weierstrass_fano_h0omega_vanish (k : Type) [Field k] :
    ∀ m : ℕ, p2H0ω k (m + 1) = 0 := fun m => p2H0ω_succ k m

/-- Sheaf-cohomological `Subsingleton` form of Kodaira vanishing for positive pluricanonical
powers on `ℙ²_k`: for every `m : ℕ`, `H⁰(ℙ²_k, ω_{ℙ²_k}^{⊗(m+1)})` (actual
`CategoryTheory.Sheaf.H` in degree `0`) is a subsingleton (every two cohomology classes are equal). -/
theorem weierstrass_fano_h0omega_subsingleton (k : Type) [Field k] (m : ℕ) :
    Subsingleton (CategoryTheory.Sheaf.H.{1} (moduleAddSheaf (ProjectiveSpace k (Fin 3))
      (kodairaCanonicalPower (toSpec k (Fin 3)) 2 (m + 1))) 0) :=
  subsingleton_H0_canonicalTensorPower_of_pos k (Fin 3) 2 (finCongr (by decide))
    (by omega) (m + 1) (Nat.succ_pos m)

/-- **`DemarkingCore` over `ℙ²_k` whose `h0ω` field is cohomological**: all data fields except
`h0ω` and all `Prop` fields except `hLES`, `h0ω_vanish` are those of `demarkingDischargeCore k`
(on the base point set `dcBase k` of the actual scheme `ℙ²_k`); `h0ω` is replaced by `p2H0ω k`
(`r ↦ dim_k H⁰(ℙ²_k, ω_{ℙ²_k}^{⊗ r})`). The two dependent `Prop` fields are then proved from
cohomology: `h0ω_vanish` by `weierstrass_fano_h0omega_vanish` (algebraic Kodaira vanishing on
`ℙ²_k`) and `hLES` using `dcH0 (m • σd) = 1` and `p2H0ω (m + 1) = 0`. See the module docstring
for what is cohomological and what remains combinatorial in this model. -/
def demarkingCoreKodairaFano (k : Type) [Field k] :
    DemarkingCore (dcTotal k) (dcBase k) (dcBase k) (ℤ × ℤ) (ℕ × ℕ) where
  π := dcPi k
  π' := dcPi' k
  σ := dcSigma k
  σ' := dcSigma' k
  I := dcPairing
  A := (1, 4)
  sigCls := (1, 0)
  sigCls' := (1, 0)
  kB := (0, 2)
  kB' := (0, 2)
  Dnef := (1, 2)
  b := 2
  fibreClass := fun _ => (0, 1)
  degC := fun _ => 0
  IsCurveB := dcIsCurveB k
  IsCurveX := dcIsCurveX k
  h0 := dcH0
  h0ω := p2H0ω k
  σd := dcSigmaD
  supp := dcSupp k
  LinearlyEquivalent := dcLinEq
  hb := demarkingDischarge_hb
  hA := demarkingDischarge_hA
  hA' := demarkingDischarge_hA'
  hDnef_def := demarkingDischarge_hDnef_def
  hsigF := demarkingDischarge_hsigF k
  hkBF' := demarkingDischarge_hkBF' k
  hnef := demarkingDischarge_hnef k
  hproj := demarkingDischarge_hproj k
  hdeg := demarkingDischarge_hdeg k
  hF_curve := demarkingDischarge_hF_curve k
  hcurve_antisym := demarkingDischarge_hcurve_antisym k
  himage_point := demarkingDischarge_himage_point k
  hsec := demarkingDischarge_hsec k
  hsec' := demarkingDischarge_hsec' k
  h0_zero := demarkingDischarge_h0_zero
  hLES := by
    intro m
    show dcH0 ((m + 1) • dcSigmaD) ≤ dcH0 (m • dcSigmaD) + p2H0ω k (m + 1)
    rw [demarkingDischarge_h0_smul_sigma_eq_one (m + 1),
      demarkingDischarge_h0_smul_sigma_eq_one m, p2H0ω_succ k m]
  h0ω_vanish := weierstrass_fano_h0omega_vanish k
  h0_pos := demarkingDischarge_h0_pos
  hlinSys_unique := demarkingDischarge_hlinSys_unique
  hsupp_smul := demarkingDischarge_hsupp_smul k
  hsupp_σd := demarkingDischarge_hsupp_sigmaD k
  hsecond := demarkingDischarge_hsecond k

/-- The `h0ω` field of `demarkingCoreKodairaFano k` is literally the cohomological `p2H0ω k`
(definitional equality). -/
theorem demarkingCoreKodairaFano_h0ω_eq (k : Type) [Field k] :
    (demarkingCoreKodairaFano k).h0ω = p2H0ω k := rfl

/-- **De-marking theorem backed by cohomological Fano `h0ω` vanishing**: the de-marking conclusion
(`σ' = σ` and factorization of `π'` through a bijection `α : B ≃ B'`) holds for the model
`demarkingCoreKodairaFano k` whose `h0ω` field is `dim_k H⁰(ℙ²_k, ω_{ℙ²_k}^{⊗ r})` and whose
`h0ω_vanish` field is proved by algebraic Kodaira vanishing on `ℙ²_k`. (As documented above,
`X` is the point set of the ruled model `ℙ²_k × 𝔸¹_k`, not an elliptic CY3.) -/
theorem weierstrass_cy3_demarking_kodaira_fano (k : Type) [Field k] :
    (demarkingCoreKodairaFano k).σ' = (demarkingCoreKodairaFano k).σ ∧
      ∃ α : dcBase k ≃ dcBase k,
        (demarkingCoreKodairaFano k).π' =
          (α : dcBase k → dcBase k) ∘ (demarkingCoreKodairaFano k).π :=
  weierstrass_cy3_demarking_core (demarkingCoreKodairaFano k)

end FanoP2

end BirkarProblem6.Ports
