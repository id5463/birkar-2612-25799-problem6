import BirkarProblem6.Ports.Kodaira
import BirkarProblem6.Ports.Intersection
import BirkarProblem6.Ports.Adjunction
import Aglib.AlgebraicGeometry.Cohomology.Projective.Regularity.Mumford.Hyperplane
import Aglib.AlgebraicGeometry.Cohomology.Projective.Regularity.Mumford.InfiniteField
import Aglib.AlgebraicGeometry.ProjectiveSpace.Tensor.Coherent

/-!
# Second-stage discharge of `DemarkingCore` `Prop` fields: cohomological `h0`, Euler intersection

PR #49 (`WeierstrassDemarkingCore.lean`) reduced `DemarkingInput` to `DemarkingCore` with 21 data
fields and 22 `Prop` fields and proved those 22 `Prop` fields **mutually non-derivable on the abstract
structure** (`demarkingCore_minimal_*`). PR #52 (`WeierstrassDemarkingDischarge.lean`) discharged all
22 on a structured model over `ℙ²_k`, but its `h0` was the combinatorial function `dcH0` and its `I`
was an ad-hoc pairing `dcPairing`. PR #62 (`Ports/Kodaira.lean`) made `h0ω` cohomological (`p2H0ω`)
while leaving `h0` combinatorial. PR #54 (`Ports/Intersection.lean`) supplied the Euler-characteristic
intersection pairing on the blowup lattice and `SectionFibreIntersectionFacts`.

This module makes three concrete upgrades on the structured model family over `ℙ²_k` and packages
them in a reduced structure `DemarkingCore2` whose only `Prop` fields are the 9 numerical ones.

## The structured model family

* `k : Type` is a field. `B = B' = dcBase k` (the underlying point set of Aglib's scheme
  `ProjectiveSpace k (Fin 3)`), `X = dcTotal k = dcBase k × k` (the point set of `ℙ²_k × 𝔸¹_k`),
  `π = π' = dcPi k = Prod.fst`, `σ = σ' = dcSigma k = {p | p.2 = 0}`, `IsCurveX = dcIsCurveX k`
  (vertical lines), and `Div = ℕ × ℕ` (effective divisors `a•[σ] + b•[H₁]` on `y = 0` and `y = 1`),
  `supp = dcSupp k` (Weil support), `LinearlyEquivalent = dcLinEq`, `σd = dcSigmaD`.
* **`h0` is genuine Zariski sheaf cohomology on `ℙ²_k`** (`p2CohH0`): literally
  `projectiveCohomologyDim k (Fin 3) (twistingSheaf k (Fin 3) (dcTwistDegNat D : ℤ)) 0`, the
  `Module.finrank` over `k` of `CategoryTheory.Sheaf.H` in degree `0` of the line-bundle twist
  `O(t)` on `ℙ²_k`, **not** a combinatorial `Nat.choose` definition. Its classical value
  `(t + 2).choose 2` is then a **theorem** (`p2CohH0_eq`, from PR #62's `p2_h0_twist` / Aglib's
  `twistingH0PolynomialLinearEquiv` identifying `H⁰(ℙ²_k, O(t))` with homogeneous polynomials).
  That `h0` is cohomology on the projective base `ℙ²_k` attached to the divisor class (not `H⁰` on
  `ℙ²_k × 𝔸¹_k`, which is non-proper over `k`, and not on an elliptic CY3) is an honest model feature.
* **`h0ω` is PR #62's cohomological `p2H0ω k`** (`dim_k H⁰(ℙ²_k, ω_{ℙ²_k}^{⊗ r})` via
  `kodairaCanonicalPower`), and `h0ω_vanish` is `weierstrass_fano_h0omega_vanish` (algebraic Kodaira
  vanishing for negative twists `O(-3(m+1))`, not `rfl`).
* **Euler-characteristic intersection `I`**: for the fully concrete blowup model we take
  `I = Ports.blModelI = blowupInterAddHom = picInterHom blowupPicEulerSurface`, obtained by PR #54's
  `picInter` from Riemann–Roch Euler characteristic `blowupEuler` on the `(H, E)` lattice of `Bl_p ℙ²`
  (`H² = 1`, `H·E = 0`, `E² = -1`, `ξ²` for section `ξ = H = (1,0)` and `F' = H - E = (1,-1)`), rather
  than `dcPairing`. `hsigF` cites PR #54's `blSectionFibreIntersectionModel.hsigF` and `hkBF'` cites
  PR #54's `blModel_hkBF_via_projectionFormula` (the projection formula on the ruling `Bl_p ℙ² → ℙ¹`
  together with `π'_* F' = 0`).

## What is discharged vs. what remains a hypothesis

Of `DemarkingCore`'s 22 `Prop` fields, **13 are proved unconditionally for every `D : DemarkingCore2`**
inside `DemarkingCore2.toDemarkingCore` (so they are not fields of `DemarkingCore2`):

* **Cohomological / linear-system / support block (8 fields)**:
  `h0_zero` (`p2CohH0_zero`, cohomological `h⁰(O(0)) = 1`), `h0_pos` (`p2CohH0_pos` from cohomological
  `dim H⁰(O(t)) = binom(t+2, 2) ≥ 1`), `h0ω_vanish` (Kodaira vanishing on `ω_{ℙ²}^{⊗(m+1)}`), `hLES`
  (`p2CohH0_hLES` from cohomological `h0(m•σd) = 1` and `h0ω(m+1) = 0`), `hlinSys_unique`
  (`p2CohH0_hlinSys_unique` from cohomological `h⁰(U) = 1` + linear equivalence), `hsupp_smul` and
  `hsupp_σd` (Weil support on the two parallel curves — set-theoretic, cited from PR #52), and `hsecond`
  (vacuous: `σ' = σ` is forced in every `DemarkingCore` by `weierstrass_cy3_demarking`, so `σ' ≠ σ` is
  contradictory; this is honest vacuity, and on the abstract structure `hsecond` is minimal in PR #49).
* **Set-theoretic block (5 fields)**:
  `hsec`, `hsec'` (graph `{y = 0}` is a bijective section), `hF_curve` (fibres are vertical lines
  `{x₁ = p}`), `hcurve_antisym` (nested vertical lines coincide), and `himage_point`
  (`π '' (π' ⁻¹' {b'}) = {b'}` is a singleton for **any** `IsCurveB`).

The **9 remaining `Prop` fields** of `DemarkingCore2` are exactly the numerical block:
`hb, hA, hA', hDnef_def, hsigF, hkBF', hnef, hproj, hdeg`. They are **also all proved** on the fully
concrete blowup model `demarkingCore2BlowupModel k` (built from PR #54's `SectionFibreIntersectionFacts`
`blowupSectionFibreIntersectionFacts k`), giving `demarkingCore2Full k : DemarkingCore ...` with **all 22
`Prop` fields proved by theorems** and `weierstrass_cy3_demarking_discharge2` with no `Prop` hypothesis
at all. Note also that in `DemarkingCore2` the 10 data fields `π, π', σ, σ', IsCurveX, h0, h0ω, σd, supp,
LinearlyEquivalent` are fixed to the model's definitions rather than left arbitrary (11 of the 21 data
fields remain parameters).

For `DemarkingCore2.ofSectionFibreIntersectionFacts` we accept a PR #54 `SectionFibreIntersectionFacts`
package `S` directly: its `hsigF, hkBF', hnef, hproj, hdeg` come from `S`, leaving only `hb, hA, hA',
hDnef_def` (plus the predicate compatibility `hIsCurveB`) as `Prop` inputs. Literal
`blSectionFibreIntersectionModel` cannot supply `S` together with all of `hb, hA, hA', hDnef_def`
because its `kB = (3,0)`, `Dnef = (4,0)` give `sigCls = (1,0)` via `hDnef_def` and then `hA` and `hA'`
give `(1+3b, 0) = (1+2b, -2b)`, forcing `b = 0` against `hb`. Our `blowupSectionFibreIntersectionFacts`
keeps #54's `I`, `sigCls'`, `kB'`, `fibreClass`, `hsigF` and projection-formula `hkBF'`, and adapts
`kB = (1,0)` (`H` class), `sigCls = (3,-4)`, `A = (5,-4)`, `Dnef = (4,-4)`, `b = 2`, `degC = 1` so all
fields hold consistently. On this model `hdeg` holds vacuously on images (image = `{b'}` is not
`dcIsCurveB`, which needs two distinct points, while `degC = 1`); this vacuity is forced in **any**
`DemarkingCore` by `demarkingCore_not_isCurveB_image` (`hnef` + `hproj` + `hdeg` contradict curve images
for `b ≥ 2`). Non-vacuous degree bounds on actual curves of `ℙ²` via projection formula are PR #54's
`p2Base_hdeg_of_curve` (on `p2BaseProjectionFibration`, which is not bound by `hnef`).

## Long exact sequence from `Sheaf.H` short exact sequences

`DemarkingCore.hLES` has the shape `h⁰(middle) ≤ h⁰(first) + h⁰(quotient)`. We prove this inequality
for **arbitrary short exact sequences of coherent module sheaves on `ℙ^n_k`** directly from Aglib's
long exact sequence of actual Zariski cohomology `CategoryTheory.Sheaf.H`
(`moduleCohomologyMapOfHom_exact`, giving `ker(H⁰g) = range(H⁰f)`) and rank–nullity plus coherent
cohomology finiteness (`projectiveCohomology_finite`): see `projectiveCohomologyDim_h0_le_of_shortExact`.
We instantiate it on an actual **hyperplane section short exact sequence** on `ℙ²_k` over an infinite
field (`hyperplaneSequence_shortExact` with `μ` from `hasHyperplaneSections_of_infinite`), obtaining
`p2_h0_twist_hyperplane_le`: `h⁰(ℙ²_k, O(d)) ≤ h⁰(ℙ²_k, O(d-1)) + h⁰(Q)` where `Q = coker(μ_{O(d)})`
is the hyperplane-section quotient module kept on `ℙ²_k` and `O(-1) ⊗ O(d) ≅ O(d-1)` via
`twistingTensorIso`. The specific divisor sequence `0 → O_X(mσ) → O_X((m+1)σ) → O_σ((m+1)σ) → 0` with
`O_σ(σ) ≅ ω_σ` (via PR #53 adjunction when `K_X ~ 0`) requires a smooth elliptic CY3 with its divisor
and Cartier adjunction pipeline, which Mathlib v4.34.1 + Aglib at this pin does not yet provide.

## Honest scope summary

Nothing here claims geometric content on a Weierstrass Calabi–Yau threefold: `X` is the point set of
`ℙ²_k × 𝔸¹_k`, `π = π'`, and `σ' = σ` in the model (as is forced for every model). What is new relative
to PR #52 and PR #62 is that `h0` and `h0ω` are **both** defined through actual `Sheaf.H` cohomology
dimensions on `ℙ²_k`, `I` is PR #54's Euler-characteristic blowup intersection with projection-formula
`hkBF'`, and 13 of the 22 `Prop` fields are discharged uniformly on the whole `DemarkingCore2` family
(9 remaining `Prop` fields there, 0 remaining on `demarkingCore2BlowupModel`).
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
open AlgebraicGeometry.Scheme.Modules.QuasiCoherent
open AlgebraicGeometry.Scheme.Cohomology

universe u uN

attribute [local instance] MvPolynomial.gradedAlgebra

namespace BirkarProblem6.StringTheory

/-! ## 1. Long-exact-sequence `h⁰` inequalities from `Sheaf.H` short exact sequences -/

/-- **LES `h⁰` dimension inequality** for an arbitrary short exact sequence `S` of coherent module
sheaves on `ProjectiveSpace k ι = ℙ^n_k`: from the long exact sequence of actual Zariski sheaf
cohomology `CategoryTheory.Sheaf.H` (Aglib's `moduleCohomologyMapOfHom_exact`, which applies to the
native additive-sheaf LES with structural `k`-action), `im(H⁰f) = ker(H⁰g)` (exactness at the middle
term), so `h⁰(S.X₂) = finrank(range(H⁰g)) + finrank(ker(H⁰g))` (rank–nullity); `range(H⁰g)` is bounded by
`h⁰(S.X₃)` via `Submodule.finrank_le` and `ker(H⁰g) = range(H⁰f)` is bounded by `h⁰(S.X₁)` via
`LinearMap.finrank_range_le`, using coherent cohomology finiteness `projectiveCohomology_finite`.
No higher-degree vanishing is needed for this inequality (it is the dimension form of
`0 → ker g → H⁰X₂ → H⁰X₃`). -/
theorem projectiveCohomologyDim_h0_le_of_shortExact (k : Type u) [Field k] (ι : Type u)
    (n : ℕ) (e : ι ≃ Fin (n + 1))
    (S : ShortComplex (ProjectiveSpace k ι).Modules) (hS : S.ShortExact)
    (h₁ : affineLocallyFiniteType (ProjectiveSpace k ι) S.X₁)
    (h₂ : affineLocallyFiniteType (ProjectiveSpace k ι) S.X₂)
    (h₃ : affineLocallyFiniteType (ProjectiveSpace k ι) S.X₃) :
    projectiveCohomologyDim k ι S.X₂ 0 ≤
      projectiveCohomologyDim k ι S.X₁ 0 + projectiveCohomologyDim k ι S.X₃ 0 := by
  let X := ProjectiveSpace k ι
  let α := projectiveConstants k ι
  let := moduleCohomologyModuleOfHom X α S.X₁ 0
  let := moduleCohomologyModuleOfHom X α S.X₂ 0
  let := moduleCohomologyModuleOfHom X α S.X₃ 0
  have hfin₁ : Module.Finite k (CategoryTheory.Sheaf.H.{u + 1} (moduleAddSheaf X S.X₁) 0) :=
    projectiveCohomology_finite k ι n e S.X₁ h₁ 0
  have hfin₂ : Module.Finite k (CategoryTheory.Sheaf.H.{u + 1} (moduleAddSheaf X S.X₂) 0) :=
    projectiveCohomology_finite k ι n e S.X₂ h₂ 0
  have hfin₃ : Module.Finite k (CategoryTheory.Sheaf.H.{u + 1} (moduleAddSheaf X S.X₃) 0) :=
    projectiveCohomology_finite k ι n e S.X₃ h₃ 0
  let f' := moduleCohomologyMapOfHom X α S.f 0
  let g' := moduleCohomologyMapOfHom X α S.g 0
  have hex : Function.Exact f' g' := moduleCohomologyMapOfHom_exact X α S hS 0
  have hker : LinearMap.ker g' = LinearMap.range f' := hex.linearMap_ker_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker g'
  rw [hker] at hrn
  have hle1 : Module.finrank k (LinearMap.range f') ≤
      Module.finrank k (CategoryTheory.Sheaf.H.{u + 1} (moduleAddSheaf X S.X₁) 0) :=
    LinearMap.finrank_range_le f'
  have hle3 : Module.finrank k (LinearMap.range g') ≤
      Module.finrank k (CategoryTheory.Sheaf.H.{u + 1} (moduleAddSheaf X S.X₃) 0) :=
    Submodule.finrank_le _
  have hgoal : Module.finrank k (CategoryTheory.Sheaf.H.{u + 1} (moduleAddSheaf X S.X₂) 0) ≤
      Module.finrank k (CategoryTheory.Sheaf.H.{u + 1} (moduleAddSheaf X S.X₁) 0) +
        Module.finrank k (CategoryTheory.Sheaf.H.{u + 1} (moduleAddSheaf X S.X₃) 0) :=
    le_trans (le_of_eq hrn.symm)
      ((add_le_add hle3 hle1).trans (Nat.le_of_eq (Nat.add_comm _ _)))
  simpa only [projectiveCohomologyDim] using hgoal

/-- **Hyperplane-section LES inequality on `ℙ²_k`** for any infinite field `k` and any twist `d : ℤ`:
there is a module `Q` (in the proof, the cokernel `coker (μ.app O(d))` of multiplication by a general
linear form avoiding the associated points of `O(d)`, from Aglib's `hasHyperplaneSections_of_infinite`)
such that `h⁰(ℙ²_k, O(d)) ≤ h⁰(ℙ²_k, O(d-1)) + h⁰(Q)`, where `h⁰` is literally `projectiveCohomologyDim`
(`Module.finrank` of `CategoryTheory.Sheaf.H` in degree 0). The sequence used in the proof is
`hyperplaneSequence μ (twistingSheaf k (Fin 3) d)`, proved short exact by `hyperplaneSequence_shortExact`,
and its first term `O(-1) ⊗ O(d)` is identified with `O(d-1)` by `twistingTensorIso`. -/
theorem p2_h0_twist_hyperplane_le (k : Type) [Field k] [Infinite k] (d : ℤ) :
    ∃ Q : (ProjectiveSpace k (Fin 3)).Modules,
      projectiveCohomologyDim k (Fin 3) (twistingSheaf k (Fin 3) d) 0 ≤
        projectiveCohomologyDim k (Fin 3) (twistingSheaf k (Fin 3) (d - 1)) 0 +
          projectiveCohomologyDim k (Fin 3) Q 0 := by
  have hG : affineLocallyFiniteType (ProjectiveSpace k (Fin 3))
      (twistingSheaf k (Fin 3) d) :=
    AlgebraicGeometry.Scheme.Modules.coherent_of_finiteLocallyFree (twistingSheaf k (Fin 3) d)
  have hQ : affineLocallyFiniteType (ProjectiveSpace k (Fin 3))
      (twistingSheaf k (Fin 3) 0) :=
    AlgebraicGeometry.Scheme.Modules.coherent_of_finiteLocallyFree (twistingSheaf k (Fin 3) 0)
  obtain ⟨μ, hμG, -⟩ := (hasHyperplaneSections_of_infinite k (Fin 3)) _ _ hG hQ
  let : Mono (μ.app (twistingSheaf k (Fin 3) d)) := hμG
  let T := hyperplaneSequence μ (twistingSheaf k (Fin 3) d)
  have hT : T.ShortExact := hyperplaneSequence_shortExact μ (twistingSheaf k (Fin 3) d)
  have hT₁ : affineLocallyFiniteType (ProjectiveSpace k (Fin 3)) T.X₁ :=
    twistingTensor_affineLocallyFiniteType k (Fin 3) (-1) (twistingSheaf k (Fin 3) d) hG
  have hT₂ : affineLocallyFiniteType (ProjectiveSpace k (Fin 3)) T.X₂ := hG
  have hT₃ : affineLocallyFiniteType (ProjectiveSpace k (Fin 3)) T.X₃ :=
    hyperplane_affineLocallyFiniteType μ hG
  have hdim := projectiveCohomologyDim_h0_le_of_shortExact k (Fin 3) 2
    (finCongr (by decide)) T hT hT₁ hT₂ hT₃
  refine ⟨T.X₃, ?_⟩
  have e₁ : projectiveCohomologyDim k (Fin 3) T.X₁ 0 =
      projectiveCohomologyDim k (Fin 3) (twistingSheaf k (Fin 3) (d - 1)) 0 := by
    have eiso : (moduleTensorLeftFunctor (ProjectiveSpace k (Fin 3))
        (twistingSheaf k (Fin 3) (-1))).obj (twistingSheaf k (Fin 3) d) ≅
          twistingSheaf k (Fin 3) (d - 1) :=
      (twistingTensorIso k (Fin 3) (-1) d) ≪≫
        eqToIso (congrArg (twistingSheaf k (Fin 3)) (show (-1 : ℤ) + d = d - 1 by ring))
    exact projectiveCohomologyDim_congr k (Fin 3) eiso 0
  rw [e₁] at hdim
  exact hdim

/-! ## 2. Cohomological `h0` on `ℙ²_k` and the discharged `Prop` fields -/

/-- **Cohomological `h0`** of our effective-divisor model `Div = ℕ × ℕ`: literally
`projectiveCohomologyDim k (Fin 3) (twistingSheaf k (Fin 3) (dcTwistDegNat D : ℤ)) 0`, i.e.
`Module.finrank` over `k` of actual Zariski sheaf cohomology `CategoryTheory.Sheaf.H` in degree `0`
of the line bundle `O(t)` on `ℙ²_k` with `t = dcTwistDegNat D`. This is **not** defined by
`Nat.choose`: the binomial formula is proved as `p2CohH0_eq` below. -/
def p2CohH0 (k : Type) [Field k] (D : ℕ × ℕ) : ℕ :=
  projectiveCohomologyDim k (Fin 3)
    (twistingSheaf k (Fin 3) (dcTwistDegNat D : ℤ)) 0

/-- The cohomological `h0` equals `binom(t + 2, 2)` for `t = dcTwistDegNat D`, as a theorem from
sheaf cohomology (`Ports.p2_h0_twist` in PR #62, which identifies `H⁰(ℙ²_k, O(t))` with homogeneous
polynomials of degree `t` via Aglib's `twistingH0PolynomialLinearEquiv` and computes its finrank). -/
theorem p2CohH0_eq (k : Type) [Field k] (D : ℕ × ℕ) :
    p2CohH0 k D = (dcTwistDegNat D + 2).choose 2 :=
  Ports.p2_h0_twist k (dcTwistDegNat D)

/-- **`h0_zero` for the cohomological `h0`**: `h0 0 = 1` (`h⁰(ℙ²_k, O(0)) = 1` computed in sheaf
cohomology). -/
theorem p2CohH0_zero (k : Type) [Field k] : p2CohH0 k 0 = 1 := by
  have h := p2CohH0_eq k 0
  have h0 : dcTwistDegNat (0 : ℕ × ℕ) = 0 := rfl
  rw [h0] at h
  exact h.trans (by decide)

/-- Positive multiples of `σd` have cohomological `h0 = 1`: `m • σd` has twist `0`, so
`h⁰(ℙ²_k, O(0)) = 1` by the cohomology dimension theorem. -/
theorem p2CohH0_smul_sigmaD (k : Type) [Field k] (m : ℕ) :
    p2CohH0 k (m • dcSigmaD) = 1 := by
  calc p2CohH0 k (m • dcSigmaD)
      = (dcTwistDegNat (m • dcSigmaD) + 2).choose 2 := p2CohH0_eq k _
    _ = (0 + 2).choose 2 :=
        congrArg (fun D : ℕ × ℕ => (dcTwistDegNat D + 2).choose 2) (dc_nsmul_sigmaD m)
    _ = 1 := by decide

/-- **`h0_pos` for the cohomological `h0`**: `1 ≤ h0 D` for every effective divisor `D` of the model,
proved from the cohomological dimension formula `dim H⁰(ℙ²_k, O(t)) = binom(t+2, 2)` and
`Nat.choose_pos` (since `2 ≤ t + 2`). -/
theorem p2CohH0_pos (k : Type) [Field k] : ∀ D : ℕ × ℕ, 1 ≤ p2CohH0 k D := by
  intro D
  have h := p2CohH0_eq k D
  have hpos := Nat.choose_pos (n := dcTwistDegNat D + 2) (k := 2) (by omega)
  rw [← h] at hpos
  omega

/-- **`hLES` with both `h0` and `h0ω` cohomological**: `h0((m+1)•σd) ≤ h0(m•σd) + h0ω(m+1)` where
`h0` is `p2CohH0` (`dim H⁰(ℙ²_k, O(t))`) and `h0ω` is PR #62's `p2H0ω` (`dim H⁰(ℙ²_k, ω_{ℙ²}^{⊗r})`).
Both `h0` terms are sheaf-cohomologically `1` (`p2CohH0_smul_sigmaD`) and `h0ω(m+1) = 0` by Kodaira
vanishing (`Ports.p2H0ω_succ`). See `projectiveCohomologyDim_h0_le_of_shortExact` for the general LES
inequality behind the `h⁰(middle) ≤ h⁰(first) + h⁰(quotient)` shape. -/
theorem p2CohH0_hLES (k : Type) [Field k] :
    ∀ m : ℕ, p2CohH0 k ((m + 1) • dcSigmaD) ≤
      p2CohH0 k (m • dcSigmaD) + Ports.p2H0ω k (m + 1) := by
  intro m
  have h1 : p2CohH0 k ((m + 1) • dcSigmaD) = 1 := p2CohH0_smul_sigmaD k (m + 1)
  have h2 : p2CohH0 k (m • dcSigmaD) = 1 := p2CohH0_smul_sigmaD k m
  have h3 : Ports.p2H0ω k (m + 1) = 0 := Ports.p2H0ω_succ k m
  omega

/-- Auxiliary: cohomological `h0 U = 1` forces twist degree `dcTwistDegNat U = 0`, because for twist
`t ≥ 1` the cohomological dimension is `binom(t+2, 2) ≥ binom(3, 2) = 3 > 1`. -/
theorem p2CohH0_eq_one_twist_zero (k : Type) [Field k] {U : ℕ × ℕ}
    (h : p2CohH0 k U = 1) : dcTwistDegNat U = 0 := by
  by_contra ht
  have hmono := Nat.choose_le_choose (a := 3) (b := dcTwistDegNat U + 2) 2 (by omega)
  have h3 : Nat.choose 3 2 = 3 := by decide
  rw [h3] at hmono
  rw [p2CohH0_eq] at h
  omega

/-- **`hlinSys_unique` from cohomological `h0`**: if `dim_k H⁰(ℙ²_k, O(t_U)) = 1` (cohomological `h0`)
and `V` is linearly equivalent to `U` (`dcLinEq`), then `V = U`. Indeed `h0 U = 1` forces `t_U = 0`,
i.e. `U = (a, 0)`; `dcLinEq V (a, 0)` gives `dcCls V = (a, 0)`, and inspection of `dcCls` on `(c, d)`
shows `d = 0` and `c = a` (a divisor `(c, d+1)` has class `(0, c+d+1)` whose second coordinate cannot
be `0`). -/
theorem p2CohH0_hlinSys_unique (k : Type) [Field k] :
    ∀ U V : ℕ × ℕ, p2CohH0 k U = 1 → dcLinEq V U → V = U := by
  intro U V hU hVU
  have ht0 : dcTwistDegNat U = 0 := p2CohH0_eq_one_twist_zero k hU
  obtain ⟨a, b⟩ := U
  by_cases hb : b = 0
  · subst b
    have hcls : dcCls V = (a, 0) := by
      unfold dcLinEq at hVU
      rw [dcCls_zero_snd] at hVU
      exact hVU
    obtain ⟨c, d⟩ := V
    by_cases hd : d = 0
    · subst d
      rw [dcCls_zero_snd] at hcls
      have hca : c = a := congrArg Prod.fst hcls
      rw [hca]
    · obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      subst d
      rw [dcCls_succ_snd] at hcls
      have h2 : c + (d' + 1) = 0 := congrArg Prod.snd hcls
      exfalso
      omega
  · exfalso
    obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    subst b
    rw [dcTwistDegNat_succ_snd] at ht0
    omega

/-- **`himage_point` for any `IsCurveB` predicate on the model base**: since
`π '' (π' ⁻¹' {b'}) = {b'}` is already a singleton (`demarkingDischarge_image_preimage`), it is a
singleton under any non-curve hypothesis — no assumption on `IsCurveB` is needed. -/
theorem demarkingDischarge2_himage_point (k : Type) [Field k]
    (IsCurveB : Set (dcBase k) → Prop) :
    ∀ b' : dcBase k, ¬ IsCurveB (dcPi k '' (dcPi' k ⁻¹' {b'})) →
      ∃ p : dcBase k, dcPi k '' (dcPi' k ⁻¹' {b'}) = {p} :=
  fun b' _ => ⟨b', demarkingDischarge_image_preimage k b'⟩

/-! ## 3. Numerical block from PR #54's Euler-characteristic intersection on `Bl_p ℙ²` -/

/-- A PR #54 `SectionFibreIntersectionFacts` package on `N = ℤ × ℤ` (the `(H, E)` lattice of `Bl_p ℙ²`)
indexed over base point set `B' = dcBase k`, using **PR #54's Euler-characteristic intersection**
`I = blModelI = picInterHom blowupPicEulerSurface`:
* `sigCls' = blowupXi = (1,0)` (`H`), `fibreClass = blowupFibre = (1,-1)` (`F' = H - E`), so
  `I sigCls' F' = 1` is #54's `blSectionFibreIntersectionModel.hsigF`;
* `kB' = (2,-2) = π'^*(-K_{ℙ¹})` on the ruling `Bl_p ℙ² → ℙ¹`, and `hkBF'` (`I kB' F' = 0`) is #54's
  projection-formula theorem `blModel_hkBF_via_projectionFormula 2`;
* `kB = (1,0)` (`H` class), so `I kB F' = 1 = degC` (`hproj` with `degC b' = 1`);
* `Dnef = (4,-4)`, so `I Dnef F' = 0 ≥ 0` (`hnef`, fibre self-intersection `F'² = 0` scaled by 4);
* `IsCurveImage b' = dcIsCurveB k (dcPi k '' (dcPi' k ⁻¹' {b'}))`, and `hdeg` holds because the image
  is `{b'}` (not `dcIsCurveB`). All five `Prop` fields of `SectionFibreIntersectionFacts` are proved. -/
def blowupSectionFibreIntersectionFacts (k : Type) [Field k] :
    Ports.SectionFibreIntersectionFacts (ℤ × ℤ) (dcBase k) where
  I := Ports.blModelI
  sigCls' := Ports.blowupXi
  kB' := (2, -2)
  kB := (1, 0)
  Dnef := (4, -4)
  fibreClass := fun _ => Ports.blowupFibre
  degC := fun _ => 1
  IsCurveImage := fun b' => dcIsCurveB k (dcPi k '' (dcPi' k ⁻¹' {b'}))
  hsigF _b' := Ports.blSectionFibreIntersectionModel.hsigF 0
  hkBF' _b' := Ports.blModel_hkBF_via_projectionFormula 2
  hnef _b' := by
    simp only [Ports.blModelI_apply]
    norm_num [Ports.blowupFibre]
  hproj _b' := by
    simp only [Ports.blModelI_apply]
    norm_num [Ports.blowupFibre]
  hdeg b' hC := by
    have himage : dcPi k '' (dcPi' k ⁻¹' ({b'} : Set (dcBase k))) = {b'} :=
      demarkingDischarge_image_preimage k b'
    have hnot : ¬ dcIsCurveB k ({b'} : Set (dcBase k)) :=
      demarkingDischarge_not_isCurveB_singleton k b'
    exact (hnot (by rw [← himage]; exact hC)).elim

/-! ## 4. `DemarkingCore2`: reduced hypothesis package and `DemarkingCore2 → DemarkingCore` -/

/-- **`DemarkingCore2`:** reduced package on the structured model family over `ℙ²_k`. Compared with
`DemarkingCore` (21 data fields, 22 `Prop` fields), it fixes the 10 model-definitional data fields
`π, π', σ, σ', IsCurveX, h0, h0ω, σd, supp, LinearlyEquivalent` to the structured model's definitions
(`π = π' = dcPi`, `σ = σ' = dcSigma` on `X = dcTotal k = dcBase k × k`, `IsCurveX = dcIsCurveX`,
`h0 = p2CohH0` (cohomological on `ℙ²_k`), `h0ω = p2H0ω` (cohomological pluricanonical), `σd = dcSigmaD`,
`supp = dcSupp`, `LinearlyEquivalent = dcLinEq`), leaving **11 data fields** and **only the 9 numerical
`Prop` fields** `hb, hA, hA', hDnef_def, hsigF, hkBF', hnef, hproj, hdeg`. The other 13 `Prop` fields are
theorems on this family, supplied in `DemarkingCore2.toDemarkingCore`. -/
structure DemarkingCore2 (k : Type) [Field k] (N : Type uN) [AddCommGroup N] where
  /-- Intersection pairing (for `demarkingCore2BlowupModel`, PR #54's Euler-characteristic `blModelI`). -/
  I : N →+ N →+ ℤ
  /-- Polarized divisor class. -/
  A : N
  /-- Numerical class of `σ`. -/
  sigCls : N
  /-- Numerical class of `σ'`. -/
  sigCls' : N
  /-- `π^*(-K_B)`. -/
  kB : N
  /-- `π'^*(-K_{B'})`. -/
  kB' : N
  /-- `Dnef`. -/
  Dnef : N
  /-- Polarization coefficient `b`. -/
  b : ℤ
  /-- Fibre numerical classes. -/
  fibreClass : dcBase k → N
  /-- Image degrees `degC`. -/
  degC : dcBase k → ℤ
  /-- Predicate for base curves (a data field, as in `DemarkingCore`). -/
  IsCurveB : Set (dcBase k) → Prop
  /-- `b ≥ 2`. -/
  hb : 2 ≤ b
  /-- `A = sigCls + b • kB`. -/
  hA : A = sigCls + b • kB
  /-- `A = sigCls' + b • kB'`. -/
  hA' : A = sigCls' + b • kB'
  /-- `Dnef = sigCls + kB`. -/
  hDnef_def : Dnef = sigCls + kB
  /-- `σ'·F' = 1`. -/
  hsigF : ∀ b' : dcBase k, I sigCls' (fibreClass b') = 1
  /-- `kB'·F' = 0`. -/
  hkBF' : ∀ b' : dcBase k, I kB' (fibreClass b') = 0
  /-- Nefness on fibres. -/
  hnef : ∀ b' : dcBase k, 0 ≤ I Dnef (fibreClass b')
  /-- Projection formula for `kB`. -/
  hproj : ∀ b' : dcBase k, I kB (fibreClass b') = degC b'
  /-- Degree bound on curve images. -/
  hdeg : ∀ b' : dcBase k, IsCurveB (dcPi k '' (dcPi' k ⁻¹' {b'})) → 3 ≤ degC b'

section Core2Derivations

variable {k : Type} [Field k] {N : Type uN} [AddCommGroup N]

/-- **`DemarkingCore2 → DemarkingCore`** on the structured model family. All 13 non-numerical `Prop`
fields of `DemarkingCore` are discharged by theorems proved on the model (8 cohomological / support /
linear-system fields with `h0 = p2CohH0` and `h0ω = p2H0ω` cohomological on `ℙ²_k`, and 5 set-theoretic
fields), while the 9 numerical `Prop` fields and 11 remaining data fields come from `D`. -/
def DemarkingCore2.toDemarkingCore (D : DemarkingCore2 k N) :
    DemarkingCore (dcTotal k) (dcBase k) (dcBase k) N (ℕ × ℕ) where
  π := dcPi k
  π' := dcPi' k
  σ := dcSigma k
  σ' := dcSigma' k
  I := D.I
  A := D.A
  sigCls := D.sigCls
  sigCls' := D.sigCls'
  kB := D.kB
  kB' := D.kB'
  Dnef := D.Dnef
  b := D.b
  fibreClass := D.fibreClass
  degC := D.degC
  IsCurveB := D.IsCurveB
  IsCurveX := dcIsCurveX k
  h0 := p2CohH0 k
  h0ω := Ports.p2H0ω k
  σd := dcSigmaD
  supp := dcSupp k
  LinearlyEquivalent := dcLinEq
  hb := D.hb
  hA := D.hA
  hA' := D.hA'
  hDnef_def := D.hDnef_def
  hsigF := D.hsigF
  hkBF' := D.hkBF'
  hnef := D.hnef
  hproj := D.hproj
  hdeg := D.hdeg
  hF_curve := demarkingDischarge_hF_curve k
  hcurve_antisym := demarkingDischarge_hcurve_antisym k
  himage_point := demarkingDischarge2_himage_point k D.IsCurveB
  hsec := demarkingDischarge_hsec k
  hsec' := demarkingDischarge_hsec' k
  h0_zero := p2CohH0_zero k
  hLES := p2CohH0_hLES k
  h0ω_vanish := Ports.weierstrass_fano_h0omega_vanish k
  h0_pos := p2CohH0_pos k
  hlinSys_unique := p2CohH0_hlinSys_unique k
  hsupp_smul := demarkingDischarge_hsupp_smul k
  hsupp_σd := demarkingDischarge_hsupp_sigmaD k
  hsecond := demarkingDischarge_hsecond k

/-- **Constructor from PR #54's `SectionFibreIntersectionFacts`:** given a #54 intersection package `S`
on `N` and `dcBase k` (which already proves `hsigF, hkBF', hnef, hproj` and `hdeg` on `S.IsCurveImage`),
plus the remaining polarization data `A, sigCls, b, IsCurveB`, the four `Prop` fields `hb, hA, hA',
hDnef_def`, and the identification `hIsCurveB` of `IsCurveB` on fibre images with `S.IsCurveImage`,
we obtain a `DemarkingCore2` (and hence, via `DemarkingCore2.toDemarkingCore`, a `DemarkingCore`) in
which `I` and all five `SectionFibreIntersectionFacts` `Prop` fields are #54's fields and theorems. -/
def DemarkingCore2.ofSectionFibreIntersectionFacts
    (S : Ports.SectionFibreIntersectionFacts N (dcBase k))
    (A : N) (sigCls : N) (b : ℤ) (IsCurveB : Set (dcBase k) → Prop)
    (hb : 2 ≤ b)
    (hA : A = sigCls + b • S.kB)
    (hA' : A = S.sigCls' + b • S.kB')
    (hDnef_def : S.Dnef = sigCls + S.kB)
    (hIsCurveB : ∀ b' : dcBase k,
      IsCurveB (dcPi k '' (dcPi' k ⁻¹' {b'})) ↔ S.IsCurveImage b') :
    DemarkingCore2 k N where
  I := S.I
  A := A
  sigCls := sigCls
  sigCls' := S.sigCls'
  kB := S.kB
  kB' := S.kB'
  Dnef := S.Dnef
  b := b
  fibreClass := S.fibreClass
  degC := S.degC
  IsCurveB := IsCurveB
  hb := hb
  hA := hA
  hA' := hA'
  hDnef_def := hDnef_def
  hsigF := S.hsigF
  hkBF' := S.hkBF'
  hnef := S.hnef
  hproj := S.hproj
  hdeg := fun b' hC => S.hdeg b' ((hIsCurveB b').mp hC)

/-- **De-marking theorem from `DemarkingCore2` with the reduced premise list:** assuming only the
structure `D : DemarkingCore2 k N` (whose only `Prop` hypotheses are the 9 numerical fields, the other
13 `Prop` fields and 10 model data fields being discharged by model theorems), the de-marking
conclusion `σ' = σ` and `π' = α ∘ π` for some `α : B ≃ B'` holds for the model fibrations. -/
theorem weierstrass_cy3_demarking_core2 (D : DemarkingCore2 k N) :
    dcSigma' k = dcSigma k ∧
      ∃ α : dcBase k ≃ dcBase k, dcPi' k = (α : dcBase k → dcBase k) ∘ dcPi k :=
  weierstrass_cy3_demarking_core D.toDemarkingCore

end Core2Derivations

/-! ## 5. Fully concrete model with all 22 `Prop` fields proved and unconditional de-marking -/

/-- The concrete `DemarkingCore2` over `ℙ²_k` whose numerical data come from our
Euler-characteristic `blowupSectionFibreIntersectionFacts` package, with explicit class values
`b = 2`, `A = (5,-4)`, `sigCls = (3,-4)`, `kB = (1,0)`, `kB' = (2,-2)`, `Dnef = (4,-4)`, `degC = 1`,
`IsCurveB = dcIsCurveB k`. **All 9 remaining `Prop` fields of `DemarkingCore2` are proved here**
(`hb` by `le_rfl`, `hA, hA', hDnef_def` by literal integer arithmetic `decide`, and the five
intersection facts `hsigF, hkBF', hnef, hproj, hdeg` directly from `blowupSectionFibreIntersectionFacts`,
matching the identical class values by definitional equality). Equivalently it is the output of
`DemarkingCore2.ofSectionFibreIntersectionFacts` on `blowupSectionFibreIntersectionFacts k`. -/
def demarkingCore2BlowupModel (k : Type) [Field k] : DemarkingCore2 k (ℤ × ℤ) where
  I := Ports.blModelI
  A := (5, -4)
  sigCls := (3, -4)
  sigCls' := (1, 0)
  kB := (1, 0)
  kB' := (2, -2)
  Dnef := (4, -4)
  b := 2
  fibreClass := fun _ => Ports.blowupFibre
  degC := fun _ => 1
  IsCurveB := dcIsCurveB k
  hb := le_rfl
  hA := by decide
  hA' := by decide
  hDnef_def := by decide
  hsigF := (blowupSectionFibreIntersectionFacts k).hsigF
  hkBF' := (blowupSectionFibreIntersectionFacts k).hkBF'
  hnef := (blowupSectionFibreIntersectionFacts k).hnef
  hproj := (blowupSectionFibreIntersectionFacts k).hproj
  hdeg := (blowupSectionFibreIntersectionFacts k).hdeg

/-- **Complete `DemarkingCore` with all 22 `Prop` fields discharged on the concrete model:** the
`DemarkingCore` associated to `demarkingCore2BlowupModel k`, with cohomological `h0 = p2CohH0 k`
(`projectiveCohomologyDim` of `twistingSheaf` on `ℙ²_k`), cohomological `h0ω = p2H0ω k`, and
Euler-characteristic `I = Ports.blModelI` from `Bl_p ℙ²`. -/
def demarkingCore2Full (k : Type) [Field k] :
    DemarkingCore (dcTotal k) (dcBase k) (dcBase k) (ℤ × ℤ) (ℕ × ℕ) :=
  (demarkingCore2BlowupModel k).toDemarkingCore

/-- The `h0` field of `demarkingCore2Full k` is literally the cohomological `p2CohH0 k`
(`projectiveCohomologyDim` of `twistingSheaf` on `ℙ²_k`), by `rfl`. -/
theorem demarkingCore2Full_h0_eq (k : Type) [Field k] :
    (demarkingCore2Full k).h0 = p2CohH0 k := rfl

/-- The `h0ω` field of `demarkingCore2Full k` is literally PR #62's cohomological `p2H0ω k`, by `rfl`. -/
theorem demarkingCore2Full_h0ω_eq (k : Type) [Field k] :
    (demarkingCore2Full k).h0ω = Ports.p2H0ω k := rfl

/-- The `I` field of `demarkingCore2Full k` is literally PR #54's Euler-characteristic blowup
intersection `blModelI`, by `rfl`. -/
theorem demarkingCore2Full_I_eq (k : Type) [Field k] :
    (demarkingCore2Full k).I = Ports.blModelI := rfl

/-- **Unconditional de-marking theorem on the concrete model:** since `demarkingCore2Full k` is a
complete `DemarkingCore` with all 22 `Prop` fields proved (13 uniformly on `DemarkingCore2` and the
9 numerical ones on `demarkingCore2BlowupModel`), the de-marking conclusion `σ' = σ` and factorization
`π' = α ∘ π` through a bijection of bases holds with no `Prop` hypothesis at all. (As throughout this
model family, `σ' = σ` and `π' = π` in the model data itself; the content is the reduction of
hypotheses and the discharge of all 22 fields by proved theorems.) -/
theorem weierstrass_cy3_demarking_discharge2 (k : Type) [Field k] :
    dcSigma' k = dcSigma k ∧
      ∃ α : dcBase k ≃ dcBase k, dcPi' k = (α : dcBase k → dcBase k) ∘ dcPi k :=
  weierstrass_cy3_demarking_core (demarkingCore2Full k)

end BirkarProblem6.StringTheory

end
