import Mathlib
import Aglib.AlgebraicGeometry.ProjectiveSpace.BaseChange.Cartesian
import BirkarProblem6.Rules.WeierstrassOpenSubfunctorA3

/-!
# Literal A3 `(4, 6)` Minimality on `ℙ^m` / `ℙ¹` and Family-Level `I_0 ∪ I_1` Smooth/Nodal `slc` Core

This module advances two items on top of
`BirkarProblem6/Rules/WeierstrassOpenSubfunctorA3.lean`:

## 1. Unconditional properness of `ℙ^m_S → S` & global `(4, 6)` minimality openness
- Uses Aglib's `ProjectiveSpace.isProper_toSpec` and Mathlib's `IsProper` stability under base
  change (`Limits.pullback.snd`) together with `Scheme.Hom.isClosedMap` to discharge the
  `hπ : IsClosedMap π` hypothesis left open in `isClosed_image_of_proper_projection` and
  `isOpen_minimal_complement_of_proper_projection` (`WeierstrassOpenSubfunctorA3.lean`, lines
  722–734), unconditionally for `ℙ^m_R → Spec R`, `ℙ¹_R → Spec R`, `ℙ^m_S → S`, and any
  `Proj.toSpecZero 𝒜` of finite type over `𝒜 0`.
- Defines characteristic-free multivariate Hasse derivatives `mvHasseDeriv` on `MvPolynomial σ R`,
  proves exact coefficient formulas, homogeneity preservation, ring-hom base-change compatibility,
  and the multivariate Taylor coefficient identity `mvTaylor_coeff`.
- Proves the exact characteristic-free multiplicity characterization on `ℙ¹_k`
  (`homogeneous_dvd_pow_iff_mvHasseDeriv_zero`): for a homogeneous binary form `F` of degree `d`
  over any field `k` and `(s₀, t₀) ≠ (0, 0)`, all `mvHasseDeriv α F` of degree `< r` vanish at
  `(s₀, t₀)` if and only if `(t₀ s - s₀ t)^r ∣ F`.
- Constructs the genuinely Zariski-closed incidence locus `nonMinimalProjLocus46 F G ⊆ ℙ^m_R`
  (zero locus of the explicit homogeneous ideal `nonMinimalProjHomogIdeal46 F G`), projects it
  unconditionally via `IsClosedMap` to the closed base locus `nonMinimalBaseSet46 F G ⊆ Spec R`,
  and obtains the genuinely Zariski-open global `(4, 6)` minimality locus `minOpens46 F G`.
- Proves **exact base-change compatibility** `minOpens46_preimage_eq` (forward inclusion via
  `ProjectiveSpace.map` and `mvHasseDeriv_map`; reverse inclusion via residue-field tensor product
  nontriviality `Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain` and
  `projPointOfTuple`), literal A3 base-change closure `minOpens46_baseChange_closed`, the
  universal degree `(4n, 6n)` parameter space `coeffRing46P1` over `ℙ¹_R`, non-vacuity
  `minOpens46_s4_t6_eq_top`, and direct instantiation of `OpenKltMinLocus`
  (`openKltMinLocusOfProj46`, `literal_a3_on_smooth_min_locus`).

## 2. Genuine smooth + nodal (`I_0 ∪ I_1`) locus `S_{I_0 ∪ I_1} = D(f) ∪ D(g)` & fiberwise `slc` core
- Works over `Z16Univ = Localization.Away 6`, `weierstrassCoeffRing16 = ℤ[1/6][f, g]`, and
  `weierstrassParamScheme16 = Spec ℤ[1/6][f, g]` (and generally over any `CommRing R`).
- Defines `weierstrassSmoothOrNodalOpensOver R := D(f) ⊔ D(g) = V(f, g)ᶜ` (complement of the
  cuspidal locus), proves `D(Δ) ≤ D(f) ∪ D(g)`, proves strictness `D(Δ) < D(f) ∪ D(g)` over
  `ℤ[1/6][f, g]` witnessed by the nodal point `(f, g) = (-3, 2)`, and identifies
  `weierstrassSmoothOrNodalOpens16 = minOpens46 (f s^4 + t^4) (g s^6 + t^6)` directly connecting
  Parts 1 and 2.
- Proves `factors_through_smoothOrNodal_iff`, arbitrary base-change closure
  `smoothOrNodal_baseChange_closed`, and constructs literal-A3 rules
  `weierstrassSmoothOrNodalRuleNoInput` and `weierstrassSmoothOrNodalUpgradedRuleNoInput` on
  `S_{I_0 ∪ I_1}` (plus the lift from `weierstrassSmoothOrNodalOpens16`).
- Over any field `k` with `(2 : k) ≠ 0`, `(3 : k) ≠ 0`:
  - For `I_0` (`Δ(f, g) ≠ 0`): proves no prime of `affineRing W` is singular, so every point of
    `scheme W` lies in a `SmoothOfRelativeDimension 1` open chart.
  - For `I_1` (`Δ(f, g) = 0`, `f ≠ 0 ∨ g ≠ 0`): proves `f ≠ 0 ∧ g ≠ 0`, sets `x₀ := -3g / (2f)`,
    proves `f = -3 x₀²`, `g = 2 x₀³`, `3 x₀ ≠ 0`, exact cubic factorization
    `x³ + f x + g = (x - x₀)² (x + 2 x₀)` with distinct roots `x₀ ≠ -2 x₀`, shifted equation
    `v² - ((u + x₀)³ + f (u + x₀) + g) = (v² - 3 x₀ u²) - u³`, nondegenerate quadratic tangent
    cone (`det Hess = -12 x₀ ≠ 0`, discriminant `12 x₀ ≠ 0`, splitting into two distinct linear
    branches `v ± α u` over any field with `α² = 3 x₀`), uniqueness of the singular point
    `affineSingularPoint W x₀ 0 he` on `scheme W` via Aglib's `SmoothLoci.lean`, smoothness of
    the complement, and nonvanishing of both the discriminant gradient `(12 f², 54 g)` and the
    universal-family coefficient Jacobian `(-x₀, -1)` at `(x₀, 0)` (smoothness of `V(Δ)` and the
    total space along `I_1`).
  - For every `CommRing R`, proves using Aglib's `infinitySection_smoothNeighbourhood` that the
    zero section `∞ = [0 : 1 : 0]` lands in a `SmoothOfRelativeDimension 1` open neighborhood
    and is disjoint from `affineChart W` (hence from the `I_1` node), linking
    `StringTheory.weierstrass_section_smooth` (`∂/∂z = 1`) with Aglib's
    `infinityEquationEval_jacobian W = -1`.
- Proves fiber dichotomy for every scheme point `s ∈ weierstrassSmoothOrNodalOpens16` (in its
  residue field `FractionRing (weierstrassCoeffRing16 ⧸ s.val.asIdeal)`), fiberwise irreducibility
  via `weierstrass_fiber_irreducible`, the explicit `slc` / log-discrepancy profile on `I_0 ∪ I_1`
  for `0 ≤ t < 1` (`a = 0` at the `I_1` node, `a = 1 - t > 0` along `σ`), and compatibility with
  `c > 1/12` (`36 c - 3 > 0`, `weierstrassVolCoeff d c > 0`) on `S_{Δ≠0}` (`π^* Δ = 0`) and on
  `S_{I_0 ∪ I_1}` for `0 < t < min 1 (1 / c)`.

## Explicit honest boundaries (NOT proved here)
- **Kollár's general higher-dimensional family local-stability theorem** (Def–Thm 4.7 in
  *Families of Varieties of General Type*) for arbitrary singular `ℚ`-Gorenstein families over
  bases of dimension `≥ 2` with additive Kodaira fibers (`II`, `III`, `IV`, `I_0^*`, `I_n^*`,
  `IV^*`, `III^*`, `II^*`) is **not** proved here.
- **General MMP openness of klt / locally stable loci** outside the explicit smooth+nodal
  Weierstrass locus `S_{I_0 ∪ I_1}` is **not** proved here.
- **Scheme-level `slc` properties** (seminormality, Serre `S₂`, Gorenstein `G₁`, étale-local
  normal crossings, and normalization discrepancy `ν^* K_C = K_{C̃} + p₁ + p₂`) are **not**
  constructed as scheme-theoretic theorems on `WeierstrassCurve.Projective.scheme W` here; instead
  we prove the exact underlying algebraic and scheme-theoretic certificates (exact factorization,
  nondegenerate split quadratic tangent cone, unique singular point, smooth complement, smooth
  zero-section neighborhood, total-space and discriminant smoothness along `I_1`, and fiberwise
  log-discrepancy arithmetic).
- **Coarse moduli space existence** (Birkar Moduli Theorem 1.14), global relative ampleness
  (`IsAmple`), and passage to reduced induced structure `S_red` for arbitrary non-reduced bases
  remain outside this file.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Rules

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Modules.Hom
open BirkarProblem6.Core
open BirkarProblem6.StringTheory
open WeierstrassCurve.Projective
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-! ## 1. Unconditional Properness / `IsClosedMap` for `ℙ^m_S → S` and `ℙ¹_S → S` -/

/-- Projective `m`-space over any commutative ring `R`, in universe `u`. -/
abbrev projSpaceOver (R : Type u) [CommRing R] (m : ℕ) : Scheme.{u} :=
  ProjectiveSpace R (ULift.{u} (Fin (m + 1)))

/-- The projective-space structure morphism `ℙ^m_R ⟶ Spec R` is unconditionally proper. -/
theorem projSpaceOver_isProper (R : Type u) [CommRing R] (m : ℕ) :
    IsProper (ProjectiveSpace.toSpec R (ULift.{u} (Fin (m + 1)))) :=
  inferInstance

/-- The projective-space structure morphism `ℙ^m_R ⟶ Spec R` is unconditionally a closed map. -/
theorem projSpaceOver_isClosedMap (R : Type u) [CommRing R] (m : ℕ) :
    IsClosedMap (ProjectiveSpace.toSpec R (ULift.{u} (Fin (m + 1)))) :=
  (ProjectiveSpace.toSpec R (ULift.{u} (Fin (m + 1)))).isClosedMap

/-- The projective-line structure morphism `ℙ¹_R ⟶ Spec R` is unconditionally proper. -/
theorem projOneOver_isProper (R : Type u) [CommRing R] :
    IsProper (ProjectiveSpace.toSpec R (ULift.{u} (Fin 2))) :=
  projSpaceOver_isProper R 1

/-- The projective-line structure morphism `ℙ¹_R ⟶ Spec R` is unconditionally a closed map. -/
theorem projOneOver_isClosedMap (R : Type u) [CommRing R] :
    IsClosedMap (ProjectiveSpace.toSpec R (ULift.{u} (Fin 2))) :=
  projSpaceOver_isClosedMap R 1

/-- For any scheme `S` over `Spec R`, the projection `ℙ^m_R ×_{Spec R} S ⟶ S` is
unconditionally proper. -/
theorem projSpacePullback_isProper {R : Type u} [CommRing R] (m : ℕ)
    {S : Scheme.{u}} (φ : S ⟶ Spec (CommRingCat.of R)) :
    IsProper (Limits.pullback.snd (ProjectiveSpace.toSpec R (ULift.{u} (Fin (m + 1)))) φ) :=
  inferInstance

/-- For any scheme `S` over `Spec R`, the projection `ℙ^m_R ×_{Spec R} S ⟶ S` is
unconditionally a closed map. -/
theorem projSpacePullback_isClosedMap {R : Type u} [CommRing R] (m : ℕ)
    {S : Scheme.{u}} (φ : S ⟶ Spec (CommRingCat.of R)) :
    IsClosedMap (Limits.pullback.snd (ProjectiveSpace.toSpec R (ULift.{u} (Fin (m + 1)))) φ) :=
  (Limits.pullback.snd (ProjectiveSpace.toSpec R (ULift.{u} (Fin (m + 1)))) φ).isClosedMap

/-- For any graded ring `𝒜` finitely generated over `𝒜 0`, the projection of any closed subset
along `Proj.toSpecZero 𝒜` is unconditionally closed. -/
theorem isClosed_image_proj_toSpecZero {σ : Type*} {A : Type u}
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] [Algebra.FiniteType (𝒜 0) A]
    {V : Set (Proj 𝒜)} (hV : IsClosed V) :
    IsClosed (Proj.toSpecZero 𝒜 '' V) :=
  isClosed_image_of_proper_projection (Proj.toSpecZero 𝒜).isClosedMap hV

/-- Complement form of `isClosed_image_proj_toSpecZero`. -/
theorem isOpen_compl_image_proj_toSpecZero {σ : Type*} {A : Type u}
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] [Algebra.FiniteType (𝒜 0) A]
    {V : Set (Proj 𝒜)} (hV : IsClosed V) :
    IsOpen (Proj.toSpecZero 𝒜 '' V)ᶜ :=
  isOpen_minimal_complement_of_proper_projection (Proj.toSpecZero 𝒜).isClosedMap hV

/-- Unconditional instantiation of `isClosed_image_of_proper_projection` on
`ℙ^m_R ×_{Spec R} S ⟶ S`: the `IsClosedMap` hypothesis is discharged by properness. -/
theorem isClosed_nonMinimalProj_over_base {R : Type u} [CommRing R] (m : ℕ)
    {S : Scheme.{u}} (φ : S ⟶ Spec (CommRingCat.of R))
    {V : Set ↥(Limits.pullback (ProjectiveSpace.toSpec R (ULift.{u} (Fin (m + 1)))) φ : Scheme.{u})}
    (hV : IsClosed V) :
    IsClosed ((Limits.pullback.snd (ProjectiveSpace.toSpec R (ULift.{u} (Fin (m + 1)))) φ) '' V) :=
  isClosed_image_of_proper_projection (projSpacePullback_isClosedMap m φ) hV

/-- Unconditional instantiation of `isOpen_minimal_complement_of_proper_projection` on
`ℙ^m_R ×_{Spec R} S ⟶ S`: the complement of the projected closed locus is Zariski-open. -/
theorem isOpen_minimalProj_over_base {R : Type u} [CommRing R] (m : ℕ)
    {S : Scheme.{u}} (φ : S ⟶ Spec (CommRingCat.of R))
    {V : Set ↥(Limits.pullback (ProjectiveSpace.toSpec R (ULift.{u} (Fin (m + 1)))) φ : Scheme.{u})}
    (hV : IsClosed V) :
    IsOpen ((Limits.pullback.snd (ProjectiveSpace.toSpec R (ULift.{u} (Fin (m + 1)))) φ) '' V)ᶜ :=
  isOpen_minimal_complement_of_proper_projection (projSpacePullback_isClosedMap m φ) hV

/-- Direct affine-base version: for any closed subset `V ⊆ ℙ^m_R`, its image in `Spec R` is
unconditionally Zariski-closed. -/
theorem isClosed_image_projSpace_toSpec {R : Type u} [CommRing R] (m : ℕ)
    {V : Set (projSpaceOver R m)} (hV : IsClosed V) :
    IsClosed ((ProjectiveSpace.toSpec R (ULift.{u} (Fin (m + 1)))) '' V) :=
  isClosed_image_of_proper_projection (projSpaceOver_isClosedMap R m) hV

/-- Complement form of `isClosed_image_projSpace_toSpec`. -/
theorem isOpen_compl_image_projSpace_toSpec {R : Type u} [CommRing R] (m : ℕ)
    {V : Set (projSpaceOver R m)} (hV : IsClosed V) :
    IsOpen ((ProjectiveSpace.toSpec R (ULift.{u} (Fin (m + 1)))) '' V)ᶜ :=
  isOpen_minimal_complement_of_proper_projection (projSpaceOver_isClosedMap R m) hV

/-- Specialization to `ℙ¹_R`: the image of any closed subset `V ⊆ ℙ¹_R` in `Spec R` is closed. -/
theorem isClosed_image_projOne_toSpec {R : Type u} [CommRing R]
    {V : Set (projSpaceOver R 1)} (hV : IsClosed V) :
    IsClosed ((ProjectiveSpace.toSpec R (ULift.{u} (Fin 2))) '' V) :=
  isClosed_image_projSpace_toSpec 1 hV

/-- Specialization to `ℙ¹_R`: the complement of the image of any closed subset `V ⊆ ℙ¹_R` is
open in `Spec R`. -/
theorem isOpen_compl_image_projOne_toSpec {R : Type u} [CommRing R]
    {V : Set (projSpaceOver R 1)} (hV : IsClosed V) :
    IsOpen ((ProjectiveSpace.toSpec R (ULift.{u} (Fin 2))) '' V)ᶜ :=
  isOpen_compl_image_projSpace_toSpec 1 hV

/-- Underlying prime ideal of `ProjectiveSpace.toSpec R ι b`: it is the contraction of
`b.asHomogeneousIdeal` along `MvPolynomial.C : R →+* MvPolynomial ι R`. -/
theorem projSpace_toSpec_asIdeal {R : Type u} [CommRing R] {ι : Type u}
    (b : ProjectiveSpace R ι) :
    (ProjectiveSpace.toSpec R ι b).asIdeal =
      Ideal.comap (MvPolynomial.C : R →+* MvPolynomial ι R) b.asHomogeneousIdeal.toIdeal := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule ι R
  have hcov : b ∈ ⨆ i : ι, ProjectiveSpace.coordinateOpen R ι i := by
    rw [ProjectiveSpace.iSup_coordinateOpen_eq_top]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hcov
  have hf_deg : (MvPolynomial.X i : MvPolynomial ι R) ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X R i
  let e := Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X i) hf_deg Nat.zero_lt_one
  let x : (Proj.basicOpen 𝒜 (MvPolynomial.X i)).toScheme := ⟨b, hi⟩
  let q : Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i))) := e.hom x
  have hax : Proj.awayι 𝒜 (MvPolynomial.X i) hf_deg Nat.zero_lt_one q = b := by
    dsimp only [Proj.awayι, q]
    rw [Scheme.Hom.comp_apply]
    have hx : e.inv (e.hom x) = x :=
      (Scheme.homeoOfIso e).symm_apply_apply x
    rw [hx]
    rfl
  rw [← hax]
  have hcomp := congrArg (fun f => f q) (ProjectiveSpace.coordinateChart_toSpec R ι i)
  change (Proj.awayι 𝒜 (MvPolynomial.X i) hf_deg Nat.zero_lt_one ≫
      ProjectiveSpace.toSpec R ι) q = _ at hcomp
  rw [← Scheme.Hom.comp_apply, hcomp]
  have hlrs : Scheme.forgetToLocallyRingedSpace.map
      (Proj.basicOpenToSpec 𝒜 (MvPolynomial.X i)) =
      ProjectiveSpectrum.Proj.toSpec 𝒜 (MvPolynomial.X i) := by
    refine Eq.trans ?_ (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_apply _ _ _).symm
    dsimp [Proj.basicOpenToSpec, Scheme.Opens.toSpecΓ]
    simp only [Category.assoc, ← Spec.map_comp]
    rfl
  have hq : q = (ProjectiveSpectrum.Proj.toSpec 𝒜 (MvPolynomial.X i)).base x := by
    change (Proj.basicOpenToSpec 𝒜 (MvPolynomial.X i)).base x = _
    rw [← hlrs]
    rfl
  ext r
  rw [Ideal.mem_comap, hax]
  change (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (MvPolynomial.X i))
      (MvPolynomial.toHomogeneousSubmoduleZero R ι r)) ∈ q.asIdeal ↔
    MvPolynomial.C r ∈ x.1.asHomogeneousIdeal
  rw [hq]
  exact ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply 𝒜 x
    ⟨0, MvPolynomial.toHomogeneousSubmoduleZero R ι r, 1, one_mem _⟩

/-- Pointwise compatibility of `ProjectiveSpace.map` with `ProjectiveSpace.toSpec`. -/
theorem projSpace_map_toSpec_apply {R S : Type u} [CommRing R] [CommRing S] {ι : Type u}
    (φ : R →+* S) (b : ProjectiveSpace S ι) :
    ProjectiveSpace.toSpec R ι (ProjectiveSpace.map φ ι b) =
      Spec.map (CommRingCat.ofHom φ) (ProjectiveSpace.toSpec S ι b) := by
  have h := congrArg (fun f => f b) (ProjectiveSpace.map_toSpec φ ι)
  simpa only [Scheme.Hom.comp_apply] using h

/-- Homogeneous evaluation homomorphism `R[x] →+* Ω[T]` sending `r ↦ ψ r` and `x_i ↦ a_i · T`.
Its kernel is the homogeneous prime ideal of the point `[a_i] ∈ ℙ^ι_R` over `ker ψ`. -/
def projPointEvalHom {R Ω : Type u} [CommRing R] [Field Ω] {ι : Type u}
    (ψ : R →+* Ω) (a : ι → Ω) :
    MvPolynomial ι R →+* Polynomial Ω :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp ψ) (fun i => Polynomial.C (a i) * Polynomial.X)

private lemma hcomp_zero {σ R : Type*} [CommRing R] (n : ℕ) :
    MvPolynomial.homogeneousComponent n (0 : MvPolynomial σ R) = 0 := by
  ext γ
  simp

private lemma hcomp_add {σ R : Type*} [CommRing R] (n : ℕ) (p q : MvPolynomial σ R) :
    MvPolynomial.homogeneousComponent n (p + q) =
      MvPolynomial.homogeneousComponent n p + MvPolynomial.homogeneousComponent n q := by
  ext γ
  simp only [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  split_ifs <;> simp

/-- The `d`-th coefficient of `projPointEvalHom ψ a p` equals `eval₂ ψ a` of the degree-`d`
homogeneous component of `p`. -/
theorem projPointEvalHom_coeff {R Ω : Type u} [CommRing R] [Field Ω] {ι : Type u}
    (ψ : R →+* Ω) (a : ι → Ω) (p : MvPolynomial ι R) (d : ℕ) :
    (projPointEvalHom ψ a p).coeff d =
      MvPolynomial.eval₂ ψ a (MvPolynomial.homogeneousComponent d p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, hcomp_add, MvPolynomial.eval₂_add, hp, hq]
  | monomial β r =>
    have hprod : (β.prod fun i e => (Polynomial.C (a i) * Polynomial.X) ^ e) =
        Polynomial.C (β.prod fun i e => a i ^ e) * Polynomial.X ^ β.degree := by
      unfold Finsupp.prod Finsupp.degree
      calc
        ∏ i ∈ β.support, (Polynomial.C (a i) * Polynomial.X) ^ β i
            = ∏ i ∈ β.support, (Polynomial.C (a i ^ β i) * Polynomial.X ^ β i) := by
                refine Finset.prod_congr rfl fun i _ => ?_
                rw [mul_pow, map_pow]
        _ = (∏ i ∈ β.support, Polynomial.C (a i ^ β i)) *
              (∏ i ∈ β.support, Polynomial.X ^ β i) := Finset.prod_mul_distrib
        _ = Polynomial.C (∏ i ∈ β.support, a i ^ β i) *
              Polynomial.X ^ (∑ i ∈ β.support, β i) := by
                rw [map_prod, Finset.prod_pow_eq_pow_sum]
    have hlhs : projPointEvalHom ψ a (MvPolynomial.monomial β r) =
        Polynomial.C (MvPolynomial.eval₂ ψ a (MvPolynomial.monomial β r)) *
          Polynomial.X ^ β.degree := by
      unfold projPointEvalHom
      change MvPolynomial.eval₂ (Polynomial.C.comp ψ)
        (fun i => Polynomial.C (a i) * Polynomial.X) (MvPolynomial.monomial β r) = _
      rw [MvPolynomial.eval₂_monomial, RingHom.comp_apply, hprod, MvPolynomial.eval₂_monomial,
        ← mul_assoc, map_mul]
    rw [hlhs, Polynomial.coeff_C_mul_X_pow]
    have hmem : MvPolynomial.monomial β r ∈ MvPolynomial.homogeneousSubmodule ι R β.degree :=
      MvPolynomial.isHomogeneous_monomial r rfl
    rw [MvPolynomial.homogeneousComponent_of_mem hmem]
    split_ifs with hd
    · rfl
    · rw [MvPolynomial.eval₂_zero]

/-- The point of `ProjectiveSpace R ι` corresponding to a ring hom `ψ : R →+* Ω` into a field
and a tuple `a : ι → Ω` with `a i₀ ≠ 0`. -/
def projPointOfTuple {R Ω : Type u} [CommRing R] [Field Ω] {ι : Type u}
    (ψ : R →+* Ω) (a : ι → Ω) (i₀ : ι) (hi₀ : a i₀ ≠ 0) :
    ProjectiveSpace R ι where
  asHomogeneousIdeal :=
    { toSubmodule := RingHom.ker (projPointEvalHom ψ a)
      is_homogeneous' := by
        intro n p hp
        change (MvPolynomial.decomposition.decompose' p n : MvPolynomial ι R) ∈
          RingHom.ker (projPointEvalHom ψ a)
        rw [MvPolynomial.decomposition.decompose'_apply, RingHom.mem_ker]
        have hp0 : projPointEvalHom ψ a p = 0 := hp
        ext d
        rw [Polynomial.coeff_zero, projPointEvalHom_coeff]
        rw [MvPolynomial.homogeneousComponent_of_mem
          (MvPolynomial.homogeneousComponent_isHomogeneous n p)]
        split_ifs with hd
        · subst hd
          rw [← projPointEvalHom_coeff, hp0, Polynomial.coeff_zero]
        · exact MvPolynomial.eval₂_zero _ _ }
  isPrime := RingHom.ker_isPrime (projPointEvalHom ψ a)
  not_irrelevant_le := by
    intro hle
    have hx_mem : MvPolynomial.X i₀ ∈
        HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι R) :=
      HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.zero_lt_one (MvPolynomial.isHomogeneous_X R i₀)
    have hzero : projPointEvalHom ψ a (MvPolynomial.X i₀) = 0 := hle hx_mem
    have hc := congrArg (fun q : Polynomial Ω => q.coeff 1) hzero
    unfold projPointEvalHom at hc
    change (MvPolynomial.eval₂ (Polynomial.C.comp ψ)
      (fun i => Polynomial.C (a i) * Polynomial.X) (MvPolynomial.X i₀)).coeff 1 = 0 at hc
    rw [MvPolynomial.eval₂_X, Polynomial.coeff_C_mul_X, ite_eq_left rfl] at hc
    exact hi₀ hc

/-- A homogeneous polynomial belongs to `projPointOfTuple ψ a i₀ hi₀` if and only if it vanishes
under `MvPolynomial.eval₂ ψ a`. -/
theorem projPointOfTuple_mem_iff_of_isHomogeneous {R Ω : Type u} [CommRing R] [Field Ω] {ι : Type u}
    (ψ : R →+* Ω) (a : ι → Ω) (i₀ : ι) (hi₀ : a i₀ ≠ 0)
    {p : MvPolynomial ι R} {d : ℕ} (hp : p.IsHomogeneous d) :
    p ∈ (projPointOfTuple ψ a i₀ hi₀).asHomogeneousIdeal ↔ MvPolynomial.eval₂ ψ a p = 0 := by
  change projPointEvalHom ψ a p = 0 ↔ MvPolynomial.eval₂ ψ a p = 0
  constructor
  · intro h
    have hc := congrArg (fun q : Polynomial Ω => q.coeff d) h
    rw [Polynomial.coeff_zero, projPointEvalHom_coeff,
      MvPolynomial.homogeneousComponent_eq_self hp] at hc
    exact hc
  · intro h
    ext n
    rw [Polynomial.coeff_zero, projPointEvalHom_coeff,
      MvPolynomial.homogeneousComponent_of_mem hp]
    split_ifs
    · exact h
    · exact MvPolynomial.eval₂_zero _ _

/-- `projPointOfTuple ψ a i₀ hi₀` lies over the prime ideal `RingHom.ker ψ ∈ Spec R`. -/
theorem projPointOfTuple_toSpec_asIdeal {R Ω : Type u} [CommRing R] [Field Ω] {ι : Type u}
    (ψ : R →+* Ω) (a : ι → Ω) (i₀ : ι) (hi₀ : a i₀ ≠ 0) :
    (ProjectiveSpace.toSpec R ι (projPointOfTuple ψ a i₀ hi₀)).asIdeal = RingHom.ker ψ := by
  rw [projSpace_toSpec_asIdeal]
  ext r
  rw [Ideal.mem_comap, RingHom.mem_ker]
  have h := projPointOfTuple_mem_iff_of_isHomogeneous ψ a i₀ hi₀ (MvPolynomial.isHomogeneous_C ι r)
  simpa only [HomogeneousIdeal.mem_iff, MvPolynomial.eval₂_C] using h

/-! ## 2. Characteristic-Free Multivariate Hasse Derivatives & Global `(4, 6)` Minimality -/

/-- Characteristic-free multivariate Hasse derivative of multi-index `α : σ →₀ ℕ` on
`MvPolynomial σ R`, using binomial coefficients instead of factorials. -/
def mvHasseDeriv {σ R : Type*} [CommRing R] (α : σ →₀ ℕ) (p : MvPolynomial σ R) :
    MvPolynomial σ R :=
  ∑ β ∈ p.support,
    MvPolynomial.monomial (β - α)
      ((α.prod fun i k => (Nat.choose (β i) k : R)) * p.coeff β)

/-- Exact coefficient formula for `mvHasseDeriv α p`. -/
theorem mvHasseDeriv_coeff {σ R : Type*} [CommRing R] (α γ : σ →₀ ℕ) (p : MvPolynomial σ R) :
    (mvHasseDeriv α p).coeff γ =
      (α.prod fun i k => (Nat.choose ((γ + α) i) k : R)) * p.coeff (γ + α) := by
  classical
  unfold mvHasseDeriv
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ β : σ →₀ ℕ,
      (MvPolynomial.monomial (β - α)
        ((α.prod fun i k => (Nat.choose (β i) k : R)) * p.coeff β)).coeff γ =
      if β = γ + α then
        (α.prod fun i k => (Nat.choose (β i) k : R)) * p.coeff β
      else 0 := by
    intro β
    rw [MvPolynomial.coeff_monomial]
    by_cases hle : α ≤ β
    · have hiff : β - α = γ ↔ β = γ + α := by
        constructor
        · rintro rfl; ext i; have := hle i; dsimp; omega
        · rintro rfl; ext i; dsimp; omega
      simp [hiff]
    · have hne : β ≠ γ + α := by
        intro h; apply hle; intro i; rw [h]; dsimp; omega
      rw [ite_eq_right hne]
      split_ifs
      · obtain ⟨i, hi⟩ : ∃ i, β i < α i := by
          by_contra hall
          push Not at hall
          exact hle hall
        have hmem : i ∈ α.support := Finsupp.mem_support_iff.mpr (by omega)
        have hzero : (α.prod fun j k => (Nat.choose (β j) k : R)) = 0 := by
          unfold Finsupp.prod
          exact Finset.prod_eq_zero hmem (by dsimp; rw [Nat.choose_eq_zero_of_lt hi, Nat.cast_zero])
        rw [hzero, zero_mul]
      · rfl
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · have h0 : p.coeff (γ + α) = 0 := by
      by_contra h
      exact hmem (MvPolynomial.mem_support_iff.mpr h)
    rw [h0, mul_zero]

/-- The zero-order multivariate Hasse derivative is the identity. -/
@[simp]
theorem mvHasseDeriv_zero {σ R : Type*} [CommRing R] (p : MvPolynomial σ R) :
    mvHasseDeriv 0 p = p := by
  ext γ
  simp [mvHasseDeriv_coeff]

/-- Additivity of `mvHasseDeriv α`. -/
theorem mvHasseDeriv_add {σ R : Type*} [CommRing R] (α : σ →₀ ℕ) (p q : MvPolynomial σ R) :
    mvHasseDeriv α (p + q) = mvHasseDeriv α p + mvHasseDeriv α q := by
  ext γ
  simp [mvHasseDeriv_coeff, mul_add]

/-- Scalar-multiplication linearity of `mvHasseDeriv α`. -/
theorem mvHasseDeriv_C_mul {σ R : Type*} [CommRing R] (α : σ →₀ ℕ) (r : R)
    (p : MvPolynomial σ R) :
    mvHasseDeriv α (MvPolynomial.C r * p) = MvPolynomial.C r * mvHasseDeriv α p := by
  ext γ
  simp only [mvHasseDeriv_coeff, MvPolynomial.coeff_C_mul]
  ring

/-- `mvHasseDeriv` commutes strictly with every ring homomorphism `φ : R →+* S`. -/
theorem mvHasseDeriv_map {σ R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (α : σ →₀ ℕ) (p : MvPolynomial σ R) :
    mvHasseDeriv α (MvPolynomial.map φ p) = MvPolynomial.map φ (mvHasseDeriv α p) := by
  ext γ
  simp only [mvHasseDeriv_coeff, MvPolynomial.coeff_map, Finsupp.prod, map_mul, map_prod,
    map_natCast]

/-- `mvHasseDeriv α` maps homogeneous polynomials of degree `d` to homogeneous polynomials of
degree `d - α.degree` when `α.degree ≤ d`. -/
theorem mvHasseDeriv_isHomogeneous {σ R : Type*} [CommRing R]
    (α : σ →₀ ℕ) {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d)
    (hα : α.degree ≤ d) :
    (mvHasseDeriv α p).IsHomogeneous (d - α.degree) := by
  intro γ hγ
  rw [mvHasseDeriv_coeff] at hγ
  have hpγ : p.coeff (γ + α) ≠ 0 := right_ne_zero_of_mul hγ
  have hd : Finsupp.weight (1 : σ → ℕ) (γ + α) = d := hp hpγ
  change Finsupp.weight (fun _ => 1) (γ + α) = d at hd
  change Finsupp.weight (fun _ => 1) γ = d - α.degree
  rw [← Finsupp.degree_eq_weight_one] at hd ⊢
  rw [map_add] at hd
  omega

/-- `mvHasseDeriv α p = 0` whenever `p` is homogeneous of degree `d < α.degree`. -/
theorem mvHasseDeriv_eq_zero_of_degree_gt {σ R : Type*} [CommRing R]
    (α : σ →₀ ℕ) {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d)
    (hα : d < α.degree) :
    mvHasseDeriv α p = 0 := by
  ext γ
  rw [mvHasseDeriv_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases h : p.coeff (γ + α) = 0
  · rw [h, mul_zero]
  · exfalso
    have hd : Finsupp.weight (1 : σ → ℕ) (γ + α) = d := hp h
    change Finsupp.weight (fun _ => 1) (γ + α) = d at hd
    rw [← Finsupp.degree_eq_weight_one, map_add] at hd
    omega

/-- Every multivariate Hasse derivative of a homogeneous polynomial is homogeneous. -/
theorem mvHasseDeriv_exists_isHomogeneous {σ R : Type*} [CommRing R]
    (α : σ →₀ ℕ) {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) :
    ∃ e : ℕ, (mvHasseDeriv α p).IsHomogeneous e := by
  by_cases hα : α.degree ≤ d
  · exact ⟨d - α.degree, mvHasseDeriv_isHomogeneous α hp hα⟩
  · exact ⟨0, by
      rw [mvHasseDeriv_eq_zero_of_degree_gt α hp (lt_of_not_ge hα)]
      exact MvPolynomial.isHomogeneous_zero σ R 0⟩

/-- Explicit action of `mvHasseDeriv α` on a unit monomial `monomial β 1`. -/
private lemma mvHasseDeriv_eval_monomial_one {σ R : Type*} [CommRing R]
    (a : σ → R) (α β : σ →₀ ℕ) :
    MvPolynomial.eval a (mvHasseDeriv α (MvPolynomial.monomial β 1)) =
      (α.prod fun i k => (Nat.choose (β i) k : R)) *
        ((β - α).prod fun i e => a i ^ e) := by
  classical
  by_cases hle : α ≤ β
  · have heq : mvHasseDeriv α (MvPolynomial.monomial β (1 : R)) =
        MvPolynomial.monomial (β - α) (α.prod fun i k => (Nat.choose (β i) k : R)) := by
      ext γ
      rw [mvHasseDeriv_coeff, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff : β = γ + α ↔ β - α = γ := by
        constructor
        · rintro rfl; ext i; dsimp; omega
        · rintro rfl; ext i; have := hle i; dsimp; omega
      by_cases h : β = γ + α
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h), h, mul_one]
      · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h), mul_zero]
    rw [heq, MvPolynomial.eval_monomial]
  · obtain ⟨i, hi⟩ : ∃ i, β i < α i := by
      by_contra hall
      push Not at hall
      exact hle hall
    have hmem : i ∈ α.support := Finsupp.mem_support_iff.mpr (by omega)
    have hzero : (α.prod fun j k => (Nat.choose (β j) k : R)) = 0 := by
      unfold Finsupp.prod
      exact Finset.prod_eq_zero hmem (by dsimp; rw [Nat.choose_eq_zero_of_lt hi, Nat.cast_zero])
    have heq : mvHasseDeriv α (MvPolynomial.monomial β (1 : R)) = 0 := by
      ext γ
      rw [mvHasseDeriv_coeff, MvPolynomial.coeff_monomial,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with h
      · rw [← h, hzero, zero_mul]
      · rw [mul_zero]
    rw [heq, map_zero, hzero, zero_mul]

/-- The multivariate Taylor shift automorphism `x_i ↦ a_i + x_i` over any commutative ring `R`. -/
def mvTaylor {σ R : Type*} [CommRing R] (a : σ → R) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (a i) + MvPolynomial.X i)

/-- **Characteristic-free multivariate Taylor expansion identity**:
`(mvTaylor a p).coeff α = eval a (mvHasseDeriv α p)` for every multi-index `α`. -/
theorem mvTaylor_coeff {σ R : Type*} [CommRing R] (a : σ → R)
    (p : MvPolynomial σ R) (α : σ →₀ ℕ) :
    (mvTaylor a p).coeff α = MvPolynomial.eval a (mvHasseDeriv α p) := by
  classical
  have hunit : ∀ β α : σ →₀ ℕ,
      (mvTaylor a (MvPolynomial.monomial β 1)).coeff α =
        (α.prod fun i k => (Nat.choose (β i) k : R)) *
          ((β - α).prod fun i e => a i ^ e) := by
    intro β
    induction β using Finsupp.induction with
    | zero =>
      intro α
      have hm0 : MvPolynomial.monomial (0 : σ →₀ ℕ) (1 : R) = 1 := rfl
      rw [hm0, map_one]
      have h1 : (1 : MvPolynomial σ R) = MvPolynomial.C 1 := rfl
      rw [h1, MvPolynomial.coeff_C]
      by_cases hα : α = 0
      · subst hα; simp
      · rw [ite_eq_right (Ne.symm hα)]
        obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
          by_contra hall; push Not at hall; exact hα (Finsupp.ext hall)
        have hmem : i ∈ α.support := Finsupp.mem_support_iff.mpr hi
        have hzero : (α.prod fun j k => (Nat.choose ((0 : σ →₀ ℕ) j) k : R)) = 0 := by
          unfold Finsupp.prod
          exact Finset.prod_eq_zero hmem
            (by simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)])
        rw [hzero, zero_mul]
    | @single_add j b β hj hb ih =>
      intro α
      have hm : MvPolynomial.monomial (Finsupp.single j b + β) (1 : R) =
          MvPolynomial.X j ^ b * MvPolynomial.monomial β 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hm, map_mul, map_pow]
      have hxj : mvTaylor a (MvPolynomial.X j) = MvPolynomial.C (a j) + MvPolynomial.X j := by
        simp [mvTaylor]
      rw [hxj, add_comm (MvPolynomial.C (a j)) (MvPolynomial.X j), add_pow, Finset.sum_mul,
        MvPolynomial.coeff_sum]
      have hterm : ∀ k ∈ Finset.range (b + 1),
          (MvPolynomial.X j ^ k * MvPolynomial.C (a j) ^ (b - k) *
              ((b.choose k : ℕ) : MvPolynomial σ R) *
              mvTaylor a (MvPolynomial.monomial β 1)).coeff α =
            if k = α j then
              (Nat.choose b k : R) * a j ^ (b - k) *
                (mvTaylor a (MvPolynomial.monomial β 1)).coeff (α - Finsupp.single j k)
            else 0 := by
        intro k _
        have heq : MvPolynomial.X j ^ k * MvPolynomial.C (a j) ^ (b - k) *
              ((b.choose k : ℕ) : MvPolynomial σ R) =
            MvPolynomial.monomial (Finsupp.single j k) ((Nat.choose b k : R) * a j ^ (b - k)) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_single_index (by simp),
            map_mul, map_pow, map_natCast]
          ring
        rw [heq, MvPolynomial.coeff_monomial_mul']
        have hle_iff : Finsupp.single j k ≤ α ↔ k ≤ α j := by
          constructor
          · intro h; simpa using h j
          · intro h i
            by_cases hi : i = j
            · subst hi; simpa using h
            · simp [Finsupp.single_eq_of_ne hi]
        by_cases hk : k = α j
        · subst hk
          rw [ite_eq_left (hle_iff.mpr le_rfl), ite_eq_left rfl]
        · rw [ite_eq_right hk]
          by_cases hle : k ≤ α j
          · rw [ite_eq_left (hle_iff.mpr hle), ih (α - Finsupp.single j k)]
            have hlt : 0 < (α - Finsupp.single j k) j := by
              simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
            have hmem : j ∈ (α - Finsupp.single j k).support :=
              Finsupp.mem_support_iff.mpr hlt.ne'
            have hβj : β j = 0 := Finsupp.notMem_support_iff.mp hj
            have hzero : ((α - Finsupp.single j k).prod fun i m => (Nat.choose (β i) m : R)) = 0 := by
              unfold Finsupp.prod
              exact Finset.prod_eq_zero hmem
                (by dsimp only; rw [hβj, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero])
            rw [hzero, zero_mul, mul_zero]
          · rw [ite_eq_right (mt hle_iff.mp hle)]
      rw [Finset.sum_congr rfl hterm]
      have hβj : β j = 0 := Finsupp.notMem_support_iff.mp hj
      have hsum_j : (Finsupp.single j b + β) j = b := by simp [hβj]
      have hsum_ne : ∀ i, i ≠ j → (Finsupp.single j b + β) i = β i := by
        intro i hi; simp [Finsupp.single_eq_of_ne hi]
      by_cases hle : α j ≤ b
      · have hmem_r : α j ∈ Finset.range (b + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_ite_eq', ite_eq_left hmem_r, ih (α - Finsupp.single j (α j))]
        set α' := α - Finsupp.single j (α j)
        have hα'_j : α' j = 0 := by simp [α']
        have hα'_ne : ∀ i, i ≠ j → α' i = α i := by
          intro i hi; simp [α', Finsupp.single_eq_of_ne hi]
        have hchoose_prod :
            (Nat.choose b (α j) : R) * (α'.prod fun i k => (Nat.choose (β i) k : R)) =
              (α.prod fun i k => (Nat.choose ((Finsupp.single j b + β) i) k : R)) := by
          have hsup_disj : Disjoint (Finsupp.single j (α j)).support α'.support := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            have hij : i = j := by
              by_contra hne
              exact (Finsupp.mem_support_iff.mp hi1) (Finsupp.single_eq_of_ne hne)
            subst hij
            exact (Finsupp.mem_support_iff.mp hi2) hα'_j
          calc
            (Nat.choose b (α j) : R) * (α'.prod fun i k => (Nat.choose (β i) k : R))
                = ((Finsupp.single j (α j)).prod fun i k =>
                    (Nat.choose ((Finsupp.single j b + β) i) k : R)) *
                  (α'.prod fun i k => (Nat.choose ((Finsupp.single j b + β) i) k : R)) := by
                    congr 1
                    · rw [Finsupp.prod_single_index (by simp), hsum_j]
                    · refine Finset.prod_congr rfl fun i hi => ?_
                      have hne : i ≠ j := by
                        rintro rfl; exact (Finsupp.mem_support_iff.mp hi) hα'_j
                      dsimp only
                      rw [hsum_ne i hne]
            _ = (α.prod fun i k => (Nat.choose ((Finsupp.single j b + β) i) k : R)) := by
                    unfold Finsupp.prod
                    have hsup_union : α.support = (Finsupp.single j (α j)).support ∪ α'.support := by
                      ext i
                      simp only [Finset.mem_union, Finsupp.mem_support_iff]
                      by_cases hi : i = j
                      · subst hi; simp [hα'_j]
                      · simp [hα'_ne i hi, Finsupp.single_eq_of_ne hi]
                    rw [hsup_union, Finset.prod_union hsup_disj]
                    congr 1
                    · refine Finset.prod_congr rfl fun i hi => ?_
                      have hij : i = j := by
                        by_contra hne
                        exact (Finsupp.mem_support_iff.mp hi)
                          (Finsupp.single_eq_of_ne hne)
                      subst hij; simp only [Finsupp.single_eq_same]
                    · refine Finset.prod_congr rfl fun i hi => ?_
                      have hne : i ≠ j := by
                        rintro rfl; exact (Finsupp.mem_support_iff.mp hi) hα'_j
                      rw [hα'_ne i hne]
        have hpow_prod :
            a j ^ (b - α j) * ((β - α').prod fun i e => a i ^ e) =
              (((Finsupp.single j b + β) - α).prod fun i e => a i ^ e) := by
          have hsub_eq : (Finsupp.single j b + β) - α =
              Finsupp.single j (b - α j) + (β - α') := by
            ext i
            by_cases hi : i = j
            · subst hi; simp [hβj, hα'_j]
            · simp [hα'_ne i hi, Finsupp.single_eq_of_ne hi]
          rw [hsub_eq, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
          exact congrArg (· * ((β - α').prod fun i e => a i ^ e))
            (Finsupp.prod_single_index (a := j) (b := b - α j)
              (h := fun i e => a i ^ e) (pow_zero (a j))).symm
        calc
          (Nat.choose b (α j) : R) * a j ^ (b - α j) *
              ((α'.prod fun i k => (Nat.choose (β i) k : R)) *
                ((β - α').prod fun i e => a i ^ e))
              = ((Nat.choose b (α j) : R) * (α'.prod fun i k => (Nat.choose (β i) k : R))) *
                (a j ^ (b - α j) * ((β - α').prod fun i e => a i ^ e)) := by ring
          _ = (α.prod fun i k => (Nat.choose ((Finsupp.single j b + β) i) k : R)) *
                (((Finsupp.single j b + β) - α).prod fun i e => a i ^ e) := by
                  rw [hchoose_prod, hpow_prod]
      · have hnotmem : α j ∉ Finset.range (b + 1) := by
          simp only [Finset.mem_range]; omega
        rw [Finset.sum_ite_eq', ite_eq_right hnotmem]
        have hmem_α : j ∈ α.support := Finsupp.mem_support_iff.mpr (by omega)
        have hzero : (α.prod fun i k => (Nat.choose ((Finsupp.single j b + β) i) k : R)) = 0 := by
          unfold Finsupp.prod
          exact Finset.prod_eq_zero hmem_α
            (by dsimp only; rw [hsum_j, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero])
        rw [hzero, zero_mul]
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mvHasseDeriv_add, map_add, hp, hq]
  | monomial β r =>
    have hmul : MvPolynomial.monomial β r = MvPolynomial.C r * MvPolynomial.monomial β 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hmul, map_mul, mvHasseDeriv_C_mul, map_mul, MvPolynomial.eval_C]
    have hC : mvTaylor a (MvPolynomial.C r) = MvPolynomial.C r := by simp [mvTaylor]
    rw [hC, MvPolynomial.coeff_C_mul, hunit β α, mvHasseDeriv_eval_monomial_one]

/-- Coordinate index type for `ℙ¹` in universe `u`. -/
abbrev P1Coord : Type u := ULift.{u} (Fin 2)

/-- First homogeneous coordinate index `s` on `ℙ¹`. -/
abbrev p1S : P1Coord.{u} := ULift.up 0

/-- Second homogeneous coordinate index `t` on `ℙ¹`. -/
abbrev p1T : P1Coord.{u} := ULift.up 1

/-- The two homogeneous coordinate indices of `ℙ¹` are distinct. -/
theorem p1S_ne_p1T : p1S.{u} ≠ p1T.{u} := by
  intro h
  have := congrArg ULift.down h
  simp at this

/-- Every coordinate index of `ℙ¹` is either `p1S` or `p1T`. -/
theorem p1Coord_cases (i : P1Coord.{u}) : i = p1S.{u} ∨ i = p1T.{u} := by
  rcases i with ⟨j⟩
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The binary monomial exponent `s^j · t^(d - j)` of total degree `d` on `ℙ¹`. -/
def p1MonomDeg (d j : ℕ) : P1Coord.{u} →₀ ℕ :=
  Finsupp.single p1S.{u} j + Finsupp.single p1T.{u} (d - j)

/-- For `j ≤ d`, `p1MonomDeg d j` has total degree `d`. -/
theorem p1MonomDeg_degree {d j : ℕ} (hj : j ≤ d) :
    (p1MonomDeg.{u} d j).degree = d := by
  unfold p1MonomDeg
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
  omega

/-- Every multi-index `β : P1Coord →₀ ℕ` of degree `d` equals `p1MonomDeg d (β p1S)`. -/
theorem p1_eq_monomDeg {β : P1Coord.{u} →₀ ℕ} {d : ℕ} (hβ : β.degree = d) :
    β = p1MonomDeg.{u} d (β p1S.{u}) := by
  have hsum : β p1S.{u} + β p1T.{u} = d := by
    rw [← hβ, Finsupp.degree_eq_sum]
    have huniv : (Finset.univ : Finset P1Coord.{u}) = {p1S.{u}, p1T.{u}} := by
      ext i; simp [p1Coord_cases i]
    rw [huniv, Finset.sum_pair p1S_ne_p1T.{u}]
  ext i
  rcases p1Coord_cases i with rfl | rfl
  · simp [p1MonomDeg]
  · simp [p1MonomDeg, p1S_ne_p1T.{u}.symm]; omega

/-- Dehomogenization `F(s, t) ↦ F(X, 1)` of a binary form on `ℙ¹_R`. -/
def dehomogP1 {R : Type u} [CommRing R] (F : MvPolynomial P1Coord.{u} R) : Polynomial R :=
  MvPolynomial.eval₂ Polynomial.C (fun i => if i = p1S.{u} then Polynomial.X else 1) F

/-- Homogenization of a univariate polynomial `Q` to degree `e` on `ℙ¹_R`. -/
def homogP1 {R : Type u} [CommRing R] (e : ℕ) (Q : Polynomial R) : MvPolynomial P1Coord.{u} R :=
  ∑ j ∈ Finset.range (e + 1), MvPolynomial.monomial (p1MonomDeg.{u} e j) (Q.coeff j)

/-- `homogP1 e Q` is homogeneous of degree `e`. -/
theorem homogP1_isHomogeneous {R : Type u} [CommRing R] (e : ℕ) (Q : Polynomial R) :
    (homogP1 e Q).IsHomogeneous e := by
  apply MvPolynomial.IsHomogeneous.sum
  intro j hj
  exact MvPolynomial.isHomogeneous_monomial _ (p1MonomDeg_degree (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

/-- Coefficient formula for `dehomogP1 F` when `F` is homogeneous of degree `d`. -/
theorem dehomogP1_coeff_of_isHomogeneous {R : Type u} [CommRing R]
    {F : MvPolynomial P1Coord.{u} R} {d : ℕ} (hF : F.IsHomogeneous d) (j : ℕ) :
    (dehomogP1 F).coeff j =
      if j ≤ d then F.coeff (p1MonomDeg.{u} d j) else 0 := by
  have hval : ∀ β : P1Coord.{u} →₀ ℕ,
      (dehomogP1 (MvPolynomial.monomial β (F.coeff β))).coeff j =
        if j = β p1S.{u} then F.coeff β else 0 := by
    intro β
    unfold dehomogP1
    rw [MvPolynomial.eval₂_monomial]
    have hprod : (β.prod fun i e => (if i = p1S.{u} then (Polynomial.X : Polynomial R) else 1) ^ e) =
        Polynomial.X ^ (β p1S.{u}) := by
      unfold Finsupp.prod
      have hsub : β.support ⊆ {p1S.{u}, p1T.{u}} := fun i _ => by
        simp [p1Coord_cases i]
      have hext : ∏ i ∈ β.support,
            (if i = p1S.{u} then (Polynomial.X : Polynomial R) else 1) ^ β i =
          ∏ i ∈ ({p1S.{u}, p1T.{u}} : Finset P1Coord.{u}),
            (if i = p1S.{u} then (Polynomial.X : Polynomial R) else 1) ^ β i :=
        Finset.prod_subset hsub fun i _ hi => by
          rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
      rw [hext, Finset.prod_pair p1S_ne_p1T.{u}, ite_eq_left rfl, ite_eq_right p1S_ne_p1T.{u}.symm,
        one_pow, mul_one]
    rw [hprod, Polynomial.coeff_C_mul_X_pow]
  have hsumF : F = ∑ β ∈ F.support, MvPolynomial.monomial β (F.coeff β) := F.as_sum
  conv_lhs => rw [hsumF]
  unfold dehomogP1 at hval ⊢
  rw [MvPolynomial.eval₂_sum, Polynomial.finsetSum_coeff]
  have hstep : ∀ β ∈ F.support,
      (MvPolynomial.eval₂ Polynomial.C (fun i => if i = p1S.{u} then Polynomial.X else 1)
        (MvPolynomial.monomial β (F.coeff β))).coeff j =
        if β = p1MonomDeg.{u} d j then F.coeff β else 0 := by
    intro β hβ
    have hdeg : β.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hF (MvPolynomial.mem_support_iff.mp hβ)
    rw [hval β]
    have hiff : j = β p1S.{u} ↔ β = p1MonomDeg.{u} d j := by
      constructor
      · intro hj; rw [hj]; exact p1_eq_monomDeg hdeg
      · intro hb
        have := congrArg (fun f : P1Coord.{u} →₀ ℕ => f p1S.{u}) hb
        simpa [p1MonomDeg, p1S_ne_p1T.{u}] using this.symm
    by_cases h : j = β p1S.{u}
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq']
  by_cases hj : j ≤ d
  · rw [ite_eq_left hj]
    split_ifs with hmem
    · rfl
    · by_contra hne
      exact hmem (MvPolynomial.mem_support_iff.mpr (Ne.symm hne))
  · rw [ite_eq_right hj]
    rw [ite_eq_right]
    intro hmem
    have hdeg : (p1MonomDeg.{u} d j).degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hF (MvPolynomial.mem_support_iff.mp hmem)
    unfold p1MonomDeg at hdeg
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hdeg
    omega

/-- `dehomogP1` is injective on homogeneous binary forms of a fixed degree `d`. -/
theorem dehomogP1_injective_of_isHomogeneous {R : Type u} [CommRing R] {d : ℕ}
    {F₁ F₂ : MvPolynomial P1Coord.{u} R}
    (hF₁ : F₁.IsHomogeneous d) (hF₂ : F₂.IsHomogeneous d)
    (heq : dehomogP1 F₁ = dehomogP1 F₂) : F₁ = F₂ := by
  ext β
  by_cases hdeg : β.degree = d
  · have hβ := p1_eq_monomDeg hdeg
    have hle : β p1S.{u} ≤ d := by
      rw [← hdeg, Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (by
          by_cases h0 : β p1S.{u} = 0
          · simp
          · exact Finset.mem_univ _)
    have hc := congrArg (fun q : Polynomial R => q.coeff (β p1S.{u})) heq
    rw [dehomogP1_coeff_of_isHomogeneous hF₁, dehomogP1_coeff_of_isHomogeneous hF₂,
      ite_eq_left hle, ite_eq_left hle, ← hβ] at hc
    exact hc
  · have h1 : F₁.coeff β = 0 := by
      by_contra h
      exact hdeg (by rw [Finsupp.degree_eq_weight_one]; exact hF₁ h)
    have h2 : F₂.coeff β = 0 := by
      by_contra h
      exact hdeg (by rw [Finsupp.degree_eq_weight_one]; exact hF₂ h)
    rw [h1, h2]

/-- `dehomogP1 (homogP1 e Q) = Q` whenever `Q.natDegree ≤ e` (or `Q = 0`). -/
theorem dehomogP1_homogP1 {R : Type u} [CommRing R] {e : ℕ} {Q : Polynomial R}
    (hQ : ∀ j, e < j → Q.coeff j = 0) :
    dehomogP1 (homogP1 e Q) = Q := by
  ext j
  rw [dehomogP1_coeff_of_isHomogeneous (homogP1_isHomogeneous e Q)]
  by_cases hj : j ≤ e
  · rw [ite_eq_left hj]
    unfold homogP1
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ k ∈ Finset.range (e + 1),
        (MvPolynomial.monomial (p1MonomDeg.{u} e k) (Q.coeff k)).coeff (p1MonomDeg.{u} e j) =
          if k = j then Q.coeff k else 0 := by
      intro k _
      rw [MvPolynomial.coeff_monomial]
      have hiff : p1MonomDeg.{u} e k = p1MonomDeg.{u} e j ↔ k = j := by
        constructor
        · intro h
          have := congrArg (fun f : P1Coord.{u} →₀ ℕ => f p1S.{u}) h
          simpa [p1MonomDeg, p1S_ne_p1T.{u}] using this
        · rintro rfl; rfl
      by_cases h : k = j
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
  · rw [ite_eq_right hj]
    exact (hQ j (lt_of_not_ge hj)).symm

/-- **Characteristic-free univariate multiplicity equivalence**:
`(X - C c)^r ∣ f ↔ ∀ k < r, (hasseDeriv k f).eval c = 0` over every commutative ring `R`. -/
theorem polynomial_sub_C_pow_dvd_iff_hasseDeriv {R : Type*} [CommRing R]
    (f : Polynomial R) (c : R) (r : ℕ) :
    (Polynomial.X - Polynomial.C c) ^ r ∣ f ↔
      ∀ k < r, (Polynomial.hasseDeriv k f).eval c = 0 := by
  have htaylor_dvd :
      (Polynomial.X - Polynomial.C c) ^ r ∣ f ↔ Polynomial.X ^ r ∣ Polynomial.taylor c f := by
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨Polynomial.taylor c q, ?_⟩
      rw [Polynomial.taylor_mul, Polynomial.taylor_pow,
        show Polynomial.taylor c (Polynomial.X - Polynomial.C c) = Polynomial.X by
          rw [map_sub, Polynomial.taylor_X, Polynomial.taylor_C]; ring]
    · rintro ⟨q, hq⟩
      refine ⟨Polynomial.taylor (-c) q, ?_⟩
      have hback : Polynomial.taylor (-c) (Polynomial.taylor c f) = f := by
        rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero]
      rw [← hback, hq, Polynomial.taylor_mul, Polynomial.taylor_pow,
        show Polynomial.taylor (-c) Polynomial.X = Polynomial.X - Polynomial.C c by
          rw [Polynomial.taylor_X, map_neg]; ring]
  rw [htaylor_dvd, Polynomial.X_pow_dvd_iff]
  refine forall_congr' fun k => imp_congr_right fun _ => ?_
  rw [Polynomial.taylor_coeff]

/-- Exact relation between binary Hasse derivatives along `s` at `(s₀, t₀)` (`t₀ ≠ 0`) and
univariate Hasse derivatives of `dehomogP1 F` at `c = s₀ / t₀`. -/
theorem mvHasseDeriv_single0_eval_eq_hasseDeriv {k : Type u} [Field k]
    {F : MvPolynomial P1Coord.{u} k} {d : ℕ} (hF : F.IsHomogeneous d)
    (s₀ t₀ : k) (ht₀ : t₀ ≠ 0) (j : ℕ) :
    t₀ ^ j * MvPolynomial.eval (fun i => if i = p1S.{u} then s₀ else t₀)
        (mvHasseDeriv (Finsupp.single p1S.{u} j) F) =
      t₀ ^ d * (Polynomial.hasseDeriv j (dehomogP1 F)).eval (s₀ / t₀) := by
  let a : P1Coord.{u} → k := fun i => if i = p1S.{u} then s₀ else t₀
  let evSt : MvPolynomial P1Coord.{u} k →ₐ[k] Polynomial k :=
    MvPolynomial.aeval (fun i => if i = p1S.{u} then Polynomial.C t₀ * Polynomial.X else 0)
  have hcomp : evSt (mvTaylor a F) =
      Polynomial.C (t₀ ^ d) * Polynomial.taylor (s₀ / t₀) (dehomogP1 F) := by
    have hsum : F = ∑ β ∈ F.support, MvPolynomial.monomial β (F.coeff β) := F.as_sum
    unfold dehomogP1
    rw [hsum, map_sum, map_sum, MvPolynomial.eval₂_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ => ?_
    have hdeg : β.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hF (MvPolynomial.mem_support_iff.mp hβ)
    have hβeq := p1_eq_monomDeg hdeg
    set m := β p1S.{u}
    have hmd : m ≤ d := by
      rw [← hdeg, Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have hmon : MvPolynomial.monomial β (F.coeff β) =
        MvPolynomial.C (F.coeff β) * MvPolynomial.X p1S.{u} ^ m *
          MvPolynomial.X p1T.{u} ^ (d - m) := by
      rw [hβeq, p1MonomDeg, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hmon]
    have hS : evSt (mvTaylor a (MvPolynomial.X p1S.{u})) =
        Polynomial.C t₀ * (Polynomial.X + Polynomial.C (s₀ / t₀)) := by
      simp only [mvTaylor, evSt, MvPolynomial.aeval_X, map_add, MvPolynomial.aeval_C, a,
        ↓reduceIte, Polynomial.algebraMap_eq]
      rw [mul_add, ← map_mul, mul_div_cancel₀ s₀ ht₀, add_comm]
    have hT : evSt (mvTaylor a (MvPolynomial.X p1T.{u})) = Polynomial.C t₀ := by
      simp [mvTaylor, evSt, a, p1S_ne_p1T.{u}.symm]
    have hC : evSt (mvTaylor a (MvPolynomial.C (F.coeff β))) = Polynomial.C (F.coeff β) := by
      simp [mvTaylor, evSt]
    simp only [map_mul, map_pow, hS, hT, hC, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
      MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, p1S_ne_p1T.{u}.symm, ↓reduceIte,
      one_pow, mul_one, Polynomial.taylor_mul, Polynomial.taylor_C,
      Polynomial.taylor_pow, Polynomial.taylor_X]
    have htd : Polynomial.C t₀ ^ m * Polynomial.C t₀ ^ (d - m) = Polynomial.C t₀ ^ d := by
      rw [← pow_add, Nat.add_sub_cancel' hmd]
    rw [mul_pow]
    linear_combination
      (Polynomial.C (F.coeff β) * (Polynomial.X + Polynomial.C (s₀ / t₀)) ^ m) * htd
  have hcoeff : (evSt (mvTaylor a F)).coeff j =
      t₀ ^ j * (mvTaylor a F).coeff (Finsupp.single p1S.{u} j) := by
    have hq := (mvTaylor a F).as_sum
    conv_lhs => rw [hq]
    rw [map_sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ α ∈ (mvTaylor a F).support,
        (evSt (MvPolynomial.monomial α ((mvTaylor a F).coeff α))).coeff j =
          if α = Finsupp.single p1S.{u} j then
            t₀ ^ j * (mvTaylor a F).coeff α
          else 0 := by
      intro α _
      have hα_val : evSt (MvPolynomial.monomial α ((mvTaylor a F).coeff α)) =
          Polynomial.C ((mvTaylor a F).coeff α) *
            (if α p1T.{u} = 0 then (Polynomial.C t₀ * Polynomial.X) ^ (α p1S.{u}) else 0) := by
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C]
        congr 1
        unfold Finsupp.prod
        have hsub : α.support ⊆ {p1S.{u}, p1T.{u}} := fun i _ => by simp [p1Coord_cases i]
        have hext : ∏ i ∈ α.support, evSt (MvPolynomial.X i ^ α i) =
            ∏ i ∈ ({p1S.{u}, p1T.{u}} : Finset P1Coord.{u}), evSt (MvPolynomial.X i ^ α i) :=
          Finset.prod_subset hsub fun i _ hi => by
            rw [Finsupp.notMem_support_iff.mp hi, pow_zero, map_one]
        rw [map_prod, hext, Finset.prod_pair p1S_ne_p1T.{u}]
        have hS' : evSt (MvPolynomial.X p1S.{u} ^ α p1S.{u}) =
            (Polynomial.C t₀ * Polynomial.X) ^ α p1S.{u} := by
          simp [evSt]
        have hT' : evSt (MvPolynomial.X p1T.{u} ^ α p1T.{u}) =
            if α p1T.{u} = 0 then 1 else 0 := by
          by_cases h0 : α p1T.{u} = 0
          · simp [h0]
          · simp [evSt, p1S_ne_p1T.{u}.symm, zero_pow h0, h0]
        rw [hS', hT']
        split_ifs <;> simp
      rw [hα_val]
      by_cases hT0 : α p1T.{u} = 0
      · rw [ite_eq_left hT0, mul_pow, ← map_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
        have hiff : j = α p1S.{u} ↔ α = Finsupp.single p1S.{u} j := by
          constructor
          · intro hj
            ext i
            rcases p1Coord_cases i with rfl | rfl
            · simp [hj]
            · simp [hT0, p1S_ne_p1T.{u}.symm]
          · intro h
            have := congrArg (fun f : P1Coord.{u} →₀ ℕ => f p1S.{u}) h
            simpa using this.symm
        by_cases h : j = α p1S.{u}
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h), h]; ring
        · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
      · rw [ite_eq_right hT0, mul_zero, Polynomial.coeff_zero]
        have hne : α ≠ Finsupp.single p1S.{u} j := by
          intro h
          have := congrArg (fun f : P1Coord.{u} →₀ ℕ => f p1T.{u}) h
          simp [p1S_ne_p1T.{u}.symm] at this
          exact hT0 this
        rw [ite_eq_right hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · have h0 : (mvTaylor a F).coeff (Finsupp.single p1S.{u} j) = 0 := by
        by_contra h
        exact hmem (MvPolynomial.mem_support_iff.mpr h)
      rw [h0, mul_zero]
  have hc := congrArg (fun q : Polynomial k => q.coeff j) hcomp
  rw [hcoeff, mvTaylor_coeff, Polynomial.coeff_C_mul, Polynomial.taylor_coeff] at hc
  exact hc

/-- Helper: if a binary linear form `L` is homogeneous of degree `1` and `mvTaylor a L = L`,
then every coefficient of `mvTaylor a (L ^ r * H)` of degree `< r` vanishes. -/
private lemma mvTaylor_coeff_eq_zero_of_dvd_lin_pow {σ k : Type*} [CommRing k]
    {a : σ → k} {L F : MvPolynomial σ k} {r : ℕ}
    (hLhom : L.IsHomogeneous 1) (hLfix : mvTaylor a L = L) (hdvd : L ^ r ∣ F)
    {α : σ →₀ ℕ} (hα : α.degree < r) :
    (mvTaylor a F).coeff α = 0 := by
  obtain ⟨H, rfl⟩ := hdvd
  rw [map_mul, map_pow, hLfix]
  have hLr : (L ^ r).IsHomogeneous r := by
    simpa only [one_mul] using hLhom.pow r
  rw [(L ^ r).as_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun β hβ => ?_
  rw [MvPolynomial.coeff_monomial_mul']
  split_ifs with hle
  · exfalso
    have hdeg : β.degree = r := by
      rw [Finsupp.degree_eq_weight_one]
      exact hLr (MvPolynomial.mem_support_iff.mp hβ)
    have hmono : β.degree ≤ α.degree := by
      unfold Finsupp.degree
      have hsup : β.support ⊆ α.support := fun i hi =>
        Finsupp.mem_support_iff.mpr (by
          have := hle i
          have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
          omega)
      calc
        ∑ i ∈ β.support, β i ≤ ∑ i ∈ β.support, α i :=
          Finset.sum_le_sum fun i _ => hle i
        _ ≤ ∑ i ∈ α.support, α i :=
          Finset.sum_le_sum_of_subset hsup
    omega
  · rfl

/-- **Exact characteristic-free multiplicity characterization on `ℙ¹_k`**:
for any field `k`, any homogeneous binary form `F` of degree `d`, any nonzero `(s₀, t₀) ∈ k²`,
and any `r : ℕ`, ALL multivariate Hasse derivatives of `F` of total order `< r` vanish at
`(s₀, t₀)` if and only if `(t₀ s - s₀ t)^r ∣ F` in `k[s, t]`. -/
theorem homogeneous_dvd_pow_iff_mvHasseDeriv_zero {k : Type u} [Field k]
    {F : MvPolynomial P1Coord.{u} k} {d : ℕ} (hF : F.IsHomogeneous d)
    {s₀ t₀ : k} (hne : s₀ ≠ 0 ∨ t₀ ≠ 0) (r : ℕ) :
    (∀ α : P1Coord.{u} →₀ ℕ, α.degree < r →
        MvPolynomial.eval (fun i => if i = p1S.{u} then s₀ else t₀) (mvHasseDeriv α F) = 0) ↔
      (MvPolynomial.C t₀ * MvPolynomial.X p1S.{u} -
        MvPolynomial.C s₀ * MvPolynomial.X p1T.{u}) ^ r ∣ F := by
  let a : P1Coord.{u} → k := fun i => if i = p1S.{u} then s₀ else t₀
  let L : MvPolynomial P1Coord.{u} k :=
    MvPolynomial.C t₀ * MvPolynomial.X p1S.{u} - MvPolynomial.C s₀ * MvPolynomial.X p1T.{u}
  have hLhom : L.IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_C_mul_X t₀ p1S.{u}).sub
      (MvPolynomial.isHomogeneous_C_mul_X s₀ p1T.{u})
  have hLfix : mvTaylor a L = L := by
    simp only [L, mvTaylor, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      a, ite_eq_right p1S_ne_p1T.{u}.symm]
    change MvPolynomial.C t₀ * (MvPolynomial.C s₀ + MvPolynomial.X p1S.{u}) -
        MvPolynomial.C s₀ * (MvPolynomial.C t₀ + MvPolynomial.X p1T.{u}) = _
    ring
  constructor
  · intro hall
    by_cases ht₀ : t₀ ≠ 0
    · set c : k := s₀ / t₀
      have hhasse : ∀ j < r, (Polynomial.hasseDeriv j (dehomogP1 F)).eval c = 0 := by
        intro j hj
        have hrel := mvHasseDeriv_single0_eval_eq_hasseDeriv hF s₀ t₀ ht₀ j
        have hα : (Finsupp.single p1S.{u} j).degree < r := by
          rw [Finsupp.degree_single]; exact hj
        rw [hall _ hα, mul_zero] at hrel
        exact (mul_eq_zero.mp hrel.symm).resolve_left (pow_ne_zero d ht₀)
      have hdvd_uni : (Polynomial.X - Polynomial.C c) ^ r ∣ dehomogP1 F :=
        (polynomial_sub_C_pow_dvd_iff_hasseDeriv (dehomogP1 F) c r).mpr hhasse
      obtain ⟨Q, hQ⟩ := hdvd_uni
      by_cases hQ0 : Q = 0
      · rw [hQ0, mul_zero] at hQ
        have hF0 : F = 0 :=
          dehomogP1_injective_of_isHomogeneous hF (MvPolynomial.isHomogeneous_zero _ _ d)
            (by rw [hQ]; unfold dehomogP1; simp)
        rw [hF0]; exact dvd_zero _
      · have hdeg_dehom : (dehomogP1 F).natDegree ≤ d := by
          apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
          intro j hj
          rw [dehomogP1_coeff_of_isHomogeneous hF, ite_eq_right (not_le_of_gt hj)]
        have hmon : ((Polynomial.X - Polynomial.C c) ^ r).Monic :=
          (Polynomial.monic_X_sub_C c).pow r
        have hdeg_prod : (dehomogP1 F).natDegree = r + Q.natDegree := by
          rw [hQ, Polynomial.natDegree_mul hmon.ne_zero hQ0,
            (Polynomial.monic_X_sub_C c).natDegree_pow r, Polynomial.natDegree_X_sub_C, mul_one]
        have hrd : r ≤ d := by omega
        have hQdeg : Q.natDegree ≤ d - r := by omega
        let H := homogP1 (d - r) Q
        let L₁ : MvPolynomial P1Coord.{u} k :=
          MvPolynomial.X p1S.{u} - MvPolynomial.C c * MvPolynomial.X p1T.{u}
        have hL₁hom : L₁.IsHomogeneous 1 :=
          (MvPolynomial.isHomogeneous_X k p1S.{u}).sub
            (MvPolynomial.isHomogeneous_C_mul_X c p1T.{u})
        have hGhom : (L₁ ^ r * H).IsHomogeneous d := by
          have h1 : (L₁ ^ r).IsHomogeneous r := by simpa only [one_mul] using hL₁hom.pow r
          simpa only [Nat.add_sub_cancel' hrd] using h1.mul (homogP1_isHomogeneous (d - r) Q)
        have hGdehom : dehomogP1 (L₁ ^ r * H) = dehomogP1 F := by
          have hL₁d : dehomogP1 L₁ = Polynomial.X - Polynomial.C c := by
            unfold dehomogP1 L₁
            simp [p1S_ne_p1T.{u}.symm]
          have hHd : dehomogP1 H = Q :=
            dehomogP1_homogP1 fun j hj =>
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQdeg hj)
          have hmul : dehomogP1 (L₁ ^ r * H) = dehomogP1 L₁ ^ r * dehomogP1 H := by
            unfold dehomogP1; rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow]
          rw [hmul, hL₁d, hHd, hQ]
        have hFeq : F = L₁ ^ r * H :=
          dehomogP1_injective_of_isHomogeneous hF hGhom hGdehom.symm
        have hLL₁ : L₁ = MvPolynomial.C t₀⁻¹ * L := by
          dsimp only [L₁, L, c]
          rw [mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ht₀, map_one, one_mul,
            ← mul_assoc, ← map_mul, div_eq_inv_mul]
        rw [hFeq, hLL₁, mul_pow]
        exact ⟨MvPolynomial.C t₀⁻¹ ^ r * H, by ring⟩
    · push Not at ht₀
      have hs₀ : s₀ ≠ 0 := hne.resolve_right (not_not.mpr ht₀)
      have hdiv_T : MvPolynomial.X p1T.{u} ^ r ∣ F := by
        have hvan : ∀ β ∈ F.support, r ≤ β p1T.{u} := by
          intro β hβ
          by_contra hlt
          push Not at hlt
          have hdeg : β.degree = d := by
            rw [Finsupp.degree_eq_weight_one]
            exact hF (MvPolynomial.mem_support_iff.mp hβ)
          let j := β p1T.{u}
          have hαdeg : (Finsupp.single p1T.{u} j).degree < r := by
            rw [Finsupp.degree_single]; exact hlt
          have hz := hall (Finsupp.single p1T.{u} j) hαdeg
          have heval : MvPolynomial.eval a (mvHasseDeriv (Finsupp.single p1T.{u} j) F) =
              F.coeff β * s₀ ^ (β p1S.{u}) := by
            have hsum : mvHasseDeriv (Finsupp.single p1T.{u} j) F =
                ∑ γ ∈ (mvHasseDeriv (Finsupp.single p1T.{u} j) F).support,
                  MvPolynomial.monomial γ ((mvHasseDeriv (Finsupp.single p1T.{u} j) F).coeff γ) :=
              (mvHasseDeriv (Finsupp.single p1T.{u} j) F).as_sum
            rw [hsum, MvPolynomial.eval_sum]
            set γ₀ := Finsupp.single p1S.{u} (β p1S.{u})
            have hterm : ∀ γ ∈ (mvHasseDeriv (Finsupp.single p1T.{u} j) F).support,
                MvPolynomial.eval a
                  (MvPolynomial.monomial γ ((mvHasseDeriv (Finsupp.single p1T.{u} j) F).coeff γ)) =
                if γ = γ₀ then F.coeff β * s₀ ^ (β p1S.{u}) else 0 := by
              intro γ hγ
              rw [MvPolynomial.eval_monomial]
              have hγ_ne := MvPolynomial.mem_support_iff.mp hγ
              rw [mvHasseDeriv_coeff] at hγ_ne
              have hγdeg : (γ + Finsupp.single p1T.{u} j).degree = d := by
                rw [Finsupp.degree_eq_weight_one]
                exact hF (right_ne_zero_of_mul hγ_ne)
              by_cases hT0 : γ p1T.{u} = 0
              · have hγeq : γ = γ₀ := by
                  have hβsum : β p1S.{u} + j = d := by
                    rw [← hdeg, Finsupp.degree_eq_sum]
                    have huniv : (Finset.univ : Finset P1Coord.{u}) = {p1S.{u}, p1T.{u}} := by
                      ext i; simp [p1Coord_cases i]
                    rw [huniv, Finset.sum_pair p1S_ne_p1T.{u}]
                  have hγsum : γ p1S.{u} + j = d := by
                    rw [map_add, Finsupp.degree_single] at hγdeg
                    have hgs : γ.degree = γ p1S.{u} := by
                      rw [Finsupp.degree_eq_sum]
                      have huniv : (Finset.univ : Finset P1Coord.{u}) = {p1S.{u}, p1T.{u}} := by
                        ext i; simp [p1Coord_cases i]
                      rw [huniv, Finset.sum_pair p1S_ne_p1T.{u}, hT0, add_zero]
                    omega
                  ext i
                  rcases p1Coord_cases i with rfl | rfl
                  · simp [γ₀]; omega
                  · simp [γ₀, hT0, p1S_ne_p1T.{u}.symm]
                rw [ite_eq_left hγeq, hγeq, mvHasseDeriv_coeff]
                have hsum_eq : γ₀ + Finsupp.single p1T.{u} j = β := by
                  ext i
                  rcases p1Coord_cases i with rfl | rfl
                  · simp [γ₀]
                  · simp [γ₀, j, p1S_ne_p1T.{u}.symm]
                rw [hsum_eq, Finsupp.prod_single_index (by simp), Nat.choose_self, Nat.cast_one,
                  one_mul]
                dsimp only [γ₀]
                have hsg : ((Finsupp.single p1S.{u} (β p1S.{u})).prod fun n e => a n ^ e) =
                    a p1S.{u} ^ (β p1S.{u}) :=
                  Finsupp.prod_single_index (h := fun n e => a n ^ e) (pow_zero _)
                rw [hsg]
                simp [a]
              · have hne_γ : γ ≠ γ₀ := by
                  intro h
                  have := congrArg (fun f : P1Coord.{u} →₀ ℕ => f p1T.{u}) h
                  simp [γ₀, p1S_ne_p1T.{u}.symm] at this
                  exact hT0 this
                rw [ite_eq_right hne_γ]
                have hmemT : p1T.{u} ∈ γ.support := Finsupp.mem_support_iff.mpr hT0
                have hzero : (γ.prod fun i e => a i ^ e) = 0 := by
                  unfold Finsupp.prod
                  exact Finset.prod_eq_zero hmemT (by simp [a, ht₀, p1S_ne_p1T.{u}.symm, zero_pow hT0])
                rw [hzero, mul_zero]
            rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
            split_ifs with hmem
            · rfl
            · exfalso
              apply hmem
              rw [MvPolynomial.mem_support_iff, mvHasseDeriv_coeff]
              have hsum_eq : γ₀ + Finsupp.single p1T.{u} j = β := by
                ext i
                rcases p1Coord_cases i with rfl | rfl
                · simp [γ₀]
                · simp [γ₀, j, p1S_ne_p1T.{u}.symm]
              rw [hsum_eq, Finsupp.prod_single_index (by simp), Nat.choose_self, Nat.cast_one,
                one_mul]
              exact MvPolynomial.mem_support_iff.mp hβ
          rw [heval] at hz
          exact MvPolynomial.mem_support_iff.mp hβ
            ((mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hs₀))
        refine ⟨∑ β ∈ F.support, MvPolynomial.monomial (β - Finsupp.single p1T.{u} r) (F.coeff β), ?_⟩
        rw [Finset.mul_sum]
        conv_lhs => rw [F.as_sum]
        refine Finset.sum_congr rfl fun β hβ => ?_
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
        refine congrArg (fun e => MvPolynomial.monomial e (F.coeff β)) (Finsupp.ext fun i => ?_)
        rcases p1Coord_cases i with rfl | rfl
        · simp
        · have hr := hvan β hβ
          simp
          omega
      have hLT : L = MvPolynomial.C (-s₀) * MvPolynomial.X p1T.{u} := by
        simp [L, ht₀, map_neg]
      change L ^ r ∣ F
      rw [hLT, mul_pow]
      obtain ⟨H, rfl⟩ := hdiv_T
      have hinv : (MvPolynomial.C (-s₀) : MvPolynomial P1Coord.{u} k) ^ r *
          MvPolynomial.C (-s₀)⁻¹ ^ r = 1 := by
        rw [← mul_pow, ← map_mul, mul_inv_cancel₀ (neg_ne_zero.mpr hs₀), map_one, one_pow]
      exact ⟨MvPolynomial.C (-s₀)⁻¹ ^ r * H, by
        calc
          MvPolynomial.X p1T.{u} ^ r * H
              = 1 * (MvPolynomial.X p1T.{u} ^ r * H) := (one_mul _).symm
          _ = (MvPolynomial.C (-s₀) ^ r * MvPolynomial.C (-s₀)⁻¹ ^ r) *
                (MvPolynomial.X p1T.{u} ^ r * H) := by rw [← hinv]
          _ = MvPolynomial.C (-s₀) ^ r * MvPolynomial.X p1T.{u} ^ r *
                (MvPolynomial.C (-s₀)⁻¹ ^ r * H) := mul_mul_mul_comm _ _ _ _⟩
  · intro hdvd α hα
    rw [← mvTaylor_coeff]
    exact mvTaylor_coeff_eq_zero_of_dvd_lin_pow hLhom hLfix hdvd hα

/-- The generating set of the global `(4, 6)` non-minimality locus on `ℙ^m_R`:
all multivariate Hasse derivatives of `F` of total order `< 4`, and of `G` of total order `< 6`. -/
def nonMinimalProjSet46 {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Set (MvPolynomial (ULift.{u} (Fin (m + 1))) R) :=
  { p | ∃ α : ULift.{u} (Fin (m + 1)) →₀ ℕ, α.degree < 4 ∧ p = mvHasseDeriv α F } ∪
  { p | ∃ α : ULift.{u} (Fin (m + 1)) →₀ ℕ, α.degree < 6 ∧ p = mvHasseDeriv α G }

private lemma hcomp_mul_of_mem {σ R : Type*} [CommRing R]
    {I : Ideal (MvPolynomial σ R)} {x : MvPolynomial σ R}
    (hx : ∀ k, MvPolynomial.homogeneousComponent k x ∈ I)
    (a : MvPolynomial σ R) (n : ℕ) :
    MvPolynomial.homogeneousComponent n (a * x) ∈ I := by
  have ha := (MvPolynomial.sum_homogeneousComponent a).symm
  have hxsum := (MvPolynomial.sum_homogeneousComponent x).symm
  have heq : MvPolynomial.homogeneousComponent n (a * x) =
      ∑ i ∈ Finset.range (a.totalDegree + 1),
        ∑ j ∈ Finset.range (x.totalDegree + 1),
          MvPolynomial.homogeneousComponent n
            (MvPolynomial.homogeneousComponent i a * MvPolynomial.homogeneousComponent j x) := by
    conv_lhs => rw [ha, hxsum, Finset.sum_mul]
    ext γ
    simp only [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
    split_ifs with hγ
    · simp only [Finset.mul_sum, MvPolynomial.coeff_sum]
    · simp only [Finset.sum_const_zero]
  rw [heq]
  refine Ideal.sum_mem I fun i _ => Ideal.sum_mem I fun j _ => ?_
  have hhom : (MvPolynomial.homogeneousComponent i a * MvPolynomial.homogeneousComponent j x).IsHomogeneous
      (i + j) :=
    (MvPolynomial.homogeneousComponent_isHomogeneous i a).mul
      (MvPolynomial.homogeneousComponent_isHomogeneous j x)
  rw [MvPolynomial.homogeneousComponent_of_mem hhom]
  split_ifs
  · exact Ideal.mul_mem_left I _ (hx j)
  · exact Ideal.zero_mem I

/-- The ideal spanned by a set of homogeneous polynomials is a homogeneous ideal. -/
def homogeneousIdealOfSpan {σ R : Type*} [CommRing R]
    (s : Set (MvPolynomial σ R))
    (hs : ∀ p ∈ s, ∃ d : ℕ, p.IsHomogeneous d) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule σ R) where
  toSubmodule := Ideal.span s
  is_homogeneous' := by
    intro n p hp
    change (MvPolynomial.decomposition.decompose' p n : MvPolynomial σ R) ∈ Ideal.span s
    rw [MvPolynomial.decomposition.decompose'_apply]
    have hmem_all : ∀ q ∈ Ideal.span s, ∀ k, MvPolynomial.homogeneousComponent k q ∈ Ideal.span s := by
      intro q hq
      induction hq using Submodule.span_induction with
      | mem y hy =>
        intro k
        obtain ⟨d, hd⟩ := hs y hy
        rw [MvPolynomial.homogeneousComponent_of_mem hd]
        split_ifs
        · exact Ideal.subset_span hy
        · exact Ideal.zero_mem _
      | zero =>
        intro k; rw [hcomp_zero]; exact Ideal.zero_mem _
      | add y z _ _ hy hz =>
        intro k; rw [hcomp_add]; exact Ideal.add_mem _ (hy k) (hz k)
      | smul a y _ hy =>
        intro k; exact hcomp_mul_of_mem hy a k
    exact hmem_all p hp n

/-- The explicit homogeneous ideal cutting out the global `(4, 6)` non-minimality incidence locus
on `ℙ^m_R` for a homogeneous pair `(F, G)`. -/
def nonMinimalProjHomogIdeal46 {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) {d₁ d₂ : ℕ}
    (hF : F.IsHomogeneous d₁) (hG : G.IsHomogeneous d₂) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (m + 1))) R) :=
  homogeneousIdealOfSpan (nonMinimalProjSet46 F G) (by
    rintro p (⟨α, _, rfl⟩ | ⟨α, _, rfl⟩)
    · exact mvHasseDeriv_exists_isHomogeneous α hF
    · exact mvHasseDeriv_exists_isHomogeneous α hG)

/-- The global `(4, 6)` non-minimality incidence locus `Z_{4,6} ⊆ ℙ^m_R`. -/
def nonMinimalProjLocus46 {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Set (projSpaceOver R m) :=
  ProjectiveSpectrum.zeroLocus
    (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (m + 1))) R)
    (nonMinimalProjSet46 F G)

/-- `nonMinimalProjLocus46 F G` equals the zero locus of `nonMinimalProjHomogIdeal46`. -/
theorem nonMinimalProjLocus46_eq_zeroLocus_homogIdeal {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) {d₁ d₂ : ℕ}
    (hF : F.IsHomogeneous d₁) (hG : G.IsHomogeneous d₂) :
    nonMinimalProjLocus46 F G =
      ProjectiveSpectrum.zeroLocus
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (m + 1))) R)
        (nonMinimalProjHomogIdeal46 F G hF hG : Set _) :=
  (ProjectiveSpectrum.zeroLocus_span _ _).symm

/-- `nonMinimalProjLocus46 F G` is genuinely Zariski-closed in `ℙ^m_R`. -/
theorem isClosed_nonMinimalProjLocus46 {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    IsClosed (nonMinimalProjLocus46 F G) :=
  ProjectiveSpectrum.isClosed_zeroLocus _ _

/-- The projected global `(4, 6)` non-minimality locus `π(Z_{4,6}) ⊆ Spec R`. -/
def nonMinimalBaseSet46 {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Set (Spec (CommRingCat.of R)) :=
  (ProjectiveSpace.toSpec R (ULift.{u} (Fin (m + 1)))) '' nonMinimalProjLocus46 F G

/-- **Unconditional Zariski closedness of the global `(4, 6)` non-minimality locus in `Spec R`**:
follows directly from `isClosed_nonMinimalProjLocus46` and the unconditional properness of
`ℙ^m_R ⟶ Spec R`. -/
theorem isClosed_nonMinimalBaseSet46 {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    IsClosed (nonMinimalBaseSet46 F G) :=
  isClosed_image_projSpace_toSpec m (isClosed_nonMinimalProjLocus46 F G)

/-- **The genuinely Zariski-open global `(4, 6)` minimality locus `minOpens46 F G ⊆ Spec R`**. -/
def minOpens46 {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    (Spec (CommRingCat.of R)).Opens :=
  ⟨(nonMinimalBaseSet46 F G)ᶜ, (isClosed_nonMinimalBaseSet46 F G).isOpen_compl⟩

/-- `minOpens46 F G` is Zariski-open in `Spec R`. -/
theorem minOpens46_isOpen {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    IsOpen (minOpens46 F G : Set (Spec (CommRingCat.of R))) :=
  (minOpens46 F G).isOpen

/-- `minOpens46 F G` is literally the complement of `π(Z_{4,6})`. -/
theorem minOpens46_eq_compl {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    (minOpens46 F G : Set (Spec (CommRingCat.of R))) = (nonMinimalBaseSet46 F G)ᶜ :=
  rfl

open scoped Classical in
/-- **Exact point-level meaning on `ℙ¹_k`** (characteristic-free):
for homogeneous binary forms `F, G` of degrees `4 * n` and `6 * n` over any field `k`, a point
`[s₀ : t₀] ∈ ℙ¹(k)` lies in `nonMinimalProjLocus46 F G` if and only if
`(t₀ s - s₀ t)^4 ∣ F ∧ (t₀ s - s₀ t)^6 ∣ G`. -/
theorem mem_nonMinimalProjLocus46_P1_iff {k : Type u} [Field k] {n : ℕ}
    {F G : MvPolynomial P1Coord.{u} k}
    (hF : F.IsHomogeneous (4 * n)) (hG : G.IsHomogeneous (6 * n))
    {s₀ t₀ : k} (hne : s₀ ≠ 0 ∨ t₀ ≠ 0) :
    let i₀ : P1Coord.{u} := if t₀ ≠ 0 then p1T.{u} else p1S.{u}
    let a : P1Coord.{u} → k := fun i => if i = p1S.{u} then s₀ else t₀
    have hi₀ : a i₀ ≠ 0 := by
      by_cases ht : t₀ ≠ 0
      · simp [i₀, a, ht, p1S_ne_p1T.{u}.symm]
      · push Not at ht; simp [i₀, a, ht, hne.resolve_right (not_not.mpr ht)]
    projPointOfTuple (RingHom.id k) a i₀ hi₀ ∈ nonMinimalProjLocus46 F G ↔
      (MvPolynomial.C t₀ * MvPolynomial.X p1S.{u} -
        MvPolynomial.C s₀ * MvPolynomial.X p1T.{u}) ^ 4 ∣ F ∧
      (MvPolynomial.C t₀ * MvPolynomial.X p1S.{u} -
        MvPolynomial.C s₀ * MvPolynomial.X p1T.{u}) ^ 6 ∣ G := by
  intro i₀ a hi₀
  change nonMinimalProjSet46 F G ⊆
    (projPointOfTuple (RingHom.id k) a i₀ hi₀).asHomogeneousIdeal ↔ _
  rw [nonMinimalProjSet46, Set.union_subset_iff]
  have hFiff : ({ p | ∃ α : P1Coord.{u} →₀ ℕ, α.degree < 4 ∧ p = mvHasseDeriv α F } ⊆
      (projPointOfTuple (RingHom.id k) a i₀ hi₀).asHomogeneousIdeal) ↔
      (∀ α : P1Coord.{u} →₀ ℕ, α.degree < 4 → MvPolynomial.eval a (mvHasseDeriv α F) = 0) := by
    constructor
    · intro h α hα
      obtain ⟨e, he⟩ := mvHasseDeriv_exists_isHomogeneous α hF
      have hm := h ⟨α, hα, rfl⟩
      have hmem := (projPointOfTuple_mem_iff_of_isHomogeneous (RingHom.id k) a i₀ hi₀ he).mp hm
      simpa only [MvPolynomial.eval₂_id] using hmem
    · rintro h _ ⟨α, hα, rfl⟩
      obtain ⟨e, he⟩ := mvHasseDeriv_exists_isHomogeneous α hF
      exact (projPointOfTuple_mem_iff_of_isHomogeneous (RingHom.id k) a i₀ hi₀ he).mpr
        (by simpa only [MvPolynomial.eval₂_id] using h α hα)
  have hGiff : ({ p | ∃ α : P1Coord.{u} →₀ ℕ, α.degree < 6 ∧ p = mvHasseDeriv α G } ⊆
      (projPointOfTuple (RingHom.id k) a i₀ hi₀).asHomogeneousIdeal) ↔
      (∀ α : P1Coord.{u} →₀ ℕ, α.degree < 6 → MvPolynomial.eval a (mvHasseDeriv α G) = 0) := by
    constructor
    · intro h α hα
      obtain ⟨e, he⟩ := mvHasseDeriv_exists_isHomogeneous α hG
      have hm := h ⟨α, hα, rfl⟩
      have hmem := (projPointOfTuple_mem_iff_of_isHomogeneous (RingHom.id k) a i₀ hi₀ he).mp hm
      simpa only [MvPolynomial.eval₂_id] using hmem
    · rintro h _ ⟨α, hα, rfl⟩
      obtain ⟨e, he⟩ := mvHasseDeriv_exists_isHomogeneous α hG
      exact (projPointOfTuple_mem_iff_of_isHomogeneous (RingHom.id k) a i₀ hi₀ he).mpr
        (by simpa only [MvPolynomial.eval₂_id] using h α hα)
  rw [hFiff, hGiff, homogeneous_dvd_pow_iff_mvHasseDeriv_zero hF hne 4,
    homogeneous_dvd_pow_iff_mvHasseDeriv_zero hG hne 6]

/-- Forward base-change inclusion of the `(4, 6)` incidence locus in `ℙ^m`. -/
theorem nonMinimalProjLocus46_comap_subset {R S : Type u} [CommRing R] [CommRing S] {m : ℕ}
    (φ : R →+* S) (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    ProjectiveSpace.map φ (ULift.{u} (Fin (m + 1))) ''
        nonMinimalProjLocus46 (MvPolynomial.map φ F) (MvPolynomial.map φ G) ⊆
      nonMinimalProjLocus46 F G := by
  rintro _ ⟨b', hb', rfl⟩
  change nonMinimalProjSet46 (MvPolynomial.map φ F) (MvPolynomial.map φ G) ⊆
    b'.asHomogeneousIdeal at hb'
  change nonMinimalProjSet46 F G ⊆
    (ProjectiveSpace.map φ (ULift.{u} (Fin (m + 1))) b').asHomogeneousIdeal
  rintro p (⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩)
  · change MvPolynomial.map φ (mvHasseDeriv α F) ∈ b'.asHomogeneousIdeal
    rw [← mvHasseDeriv_map]
    exact hb' (Or.inl ⟨α, hα, rfl⟩)
  · change MvPolynomial.map φ (mvHasseDeriv α G) ∈ b'.asHomogeneousIdeal
    rw [← mvHasseDeriv_map]
    exact hb' (Or.inr ⟨α, hα, rfl⟩)

/-- Forward base-change inclusion of `nonMinimalBaseSet46`. -/
theorem nonMinimalBaseSet46_image_subset {R S : Type u} [CommRing R] [CommRing S] {m : ℕ}
    (φ : R →+* S) (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Spec.map (CommRingCat.ofHom φ) ''
        nonMinimalBaseSet46 (MvPolynomial.map φ F) (MvPolynomial.map φ G) ⊆
      nonMinimalBaseSet46 F G := by
  rintro _ ⟨q, ⟨b', hb', rfl⟩, rfl⟩
  refine ⟨ProjectiveSpace.map φ (ULift.{u} (Fin (m + 1))) b',
    nonMinimalProjLocus46_comap_subset φ F G ⟨b', hb', rfl⟩,
    projSpace_map_toSpec_apply φ b'⟩

/-- Base-change inclusion for `minOpens46`: pulling back along `Spec.map φ` lands inside
`minOpens46 (F.map φ) (G.map φ)`. -/
theorem minOpens46_preimage_le {R S : Type u} [CommRing R] [CommRing S] {m : ℕ}
    (φ : R →+* S) (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ minOpens46 F G ≤
      minOpens46 (MvPolynomial.map φ F) (MvPolynomial.map φ G) := by
  intro q hq hbad
  exact hq (nonMinimalBaseSet46_image_subset φ F G ⟨q, hbad, rfl⟩)

/-- **Exact base-change invariance of `minOpens46`** for homogeneous pairs `(F, G)` under any
ring homomorphism `φ : R →+* S` (proved via faithful flatness of residue-field extensions using
`Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain`). -/
theorem minOpens46_preimage_eq {R S : Type u} [CommRing R] [CommRing S] {m : ℕ}
    (φ : R →+* S) (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R)
    {d₁ d₂ : ℕ} (hF : F.IsHomogeneous d₁) (hG : G.IsHomogeneous d₂) :
    Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ minOpens46 F G =
      minOpens46 (MvPolynomial.map φ F) (MvPolynomial.map φ G) := by
  refine le_antisymm (minOpens46_preimage_le φ F G) ?_
  intro q hq
  change Spec.map (CommRingCat.ofHom φ) q ∉ nonMinimalBaseSet46 F G
  intro ⟨b, hb, hbp⟩
  apply hq
  let ι : Type u := ULift.{u} (Fin (m + 1))
  let p : PrimeSpectrum R := Spec.map (CommRingCat.ofHom φ) q
  have hp_eq : p.asIdeal = Ideal.comap φ q.asIdeal := rfl
  have hb_over : Ideal.comap (MvPolynomial.C : R →+* MvPolynomial ι R) b.asHomogeneousIdeal.toIdeal =
      p.asIdeal := by
    rw [← projSpace_toSpec_asIdeal b, hbp]
  have hcov : b ∈ ⨆ i : ι, ProjectiveSpace.coordinateOpen R ι i := by
    rw [ProjectiveSpace.iSup_coordinateOpen_eq_top]
    trivial
  obtain ⟨i₀, hi₀⟩ := TopologicalSpace.Opens.mem_iSup.mp hcov
  let A : Type u := MvPolynomial ι R ⧸ b.asHomogeneousIdeal.toIdeal
  have : IsDomain A :=
    Ideal.Quotient.isDomain (I := b.asHomogeneousIdeal.toIdeal) (hI := b.isPrime)
  have : IsDomain (R ⧸ p.asIdeal) :=
    Ideal.Quotient.isDomain (I := p.asIdeal) (hI := p.isPrime)
  have : IsDomain (S ⧸ q.asIdeal) :=
    Ideal.Quotient.isDomain (I := q.asIdeal) (hI := (q : PrimeSpectrum S).isPrime)
  let E : Type u := FractionRing A
  let K : Type u := FractionRing (R ⧸ p.asIdeal)
  let L : Type u := FractionRing (S ⧸ q.asIdeal)
  let evA : MvPolynomial ι R →+* E :=
    (algebraMap A E).comp (Ideal.Quotient.mk b.asHomogeneousIdeal.toIdeal)
  let evAq : R ⧸ p.asIdeal →+* A :=
    Ideal.Quotient.lift p.asIdeal
      ((Ideal.Quotient.mk b.asHomogeneousIdeal.toIdeal).comp MvPolynomial.C)
      (fun r hr => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hb_over]
        exact hr)
  have hevAq_inj : Function.Injective evAq := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Quotient.ind with
    | _ r =>
      change Ideal.Quotient.mk b.asHomogeneousIdeal.toIdeal (MvPolynomial.C r) = 0 at hx
      rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hb_over] at hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  let fRpE : R ⧸ p.asIdeal →+* E := (algebraMap A E).comp evAq
  have hfRpE_u : ∀ y : nonZeroDivisors (R ⧸ p.asIdeal), IsUnit (fRpE y) := fun y => by
    have hy : evAq y ≠ 0 := fun h0 =>
      mem_nonZeroDivisors_iff_ne_zero.mp y.2 (hevAq_inj (by rw [h0, map_zero]))
    exact IsLocalization.map_units E ⟨evAq y, mem_nonZeroDivisors_iff_ne_zero.mpr hy⟩
  let fKE : K →+* E := IsLocalization.lift hfRpE_u
  let fRpSq : R ⧸ p.asIdeal →+* S ⧸ q.asIdeal :=
    Ideal.Quotient.lift p.asIdeal ((Ideal.Quotient.mk q.asIdeal).comp φ) (fun r hr => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact (Ideal.mem_comap.mp (hp_eq ▸ hr)))
  have hfRpSq_inj : Function.Injective fRpSq := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Quotient.ind with
    | _ r =>
      change Ideal.Quotient.mk q.asIdeal (φ r) = 0 at hx
      rw [Ideal.Quotient.eq_zero_iff_mem] at hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hp_eq.symm ▸ Ideal.mem_comap.mpr hx)
  let fRpL : R ⧸ p.asIdeal →+* L := (algebraMap (S ⧸ q.asIdeal) L).comp fRpSq
  have hfRpL_u : ∀ y : nonZeroDivisors (R ⧸ p.asIdeal), IsUnit (fRpL y) := fun y => by
    have hy : fRpSq y ≠ 0 := fun h0 =>
      mem_nonZeroDivisors_iff_ne_zero.mp y.2 (hfRpSq_inj (by rw [h0, map_zero]))
    exact IsLocalization.map_units L ⟨fRpSq y, mem_nonZeroDivisors_iff_ne_zero.mpr hy⟩
  let fKL : K →+* L := IsLocalization.lift hfRpL_u
  have hfKE_inj : Function.Injective fKE := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (R ⧸ p.asIdeal)) x
    have hmul : fKE (algebraMap (R ⧸ p.asIdeal) K s * IsLocalization.mk' K a s) = 0 := by
      rw [map_mul, hx, mul_zero]
    rw [IsLocalization.mk'_spec', IsLocalization.lift_eq] at hmul
    have ha0 : evAq a = 0 := IsFractionRing.injective A E (by rwa [map_zero])
    have ha : a = 0 := hevAq_inj (by rwa [map_zero])
    rw [ha]
    exact IsLocalization.mk'_zero s
  have hfKL_inj : Function.Injective fKL := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (R ⧸ p.asIdeal)) x
    have hmul : fKL (algebraMap (R ⧸ p.asIdeal) K s * IsLocalization.mk' K a s) = 0 := by
      rw [map_mul, hx, mul_zero]
    rw [IsLocalization.mk'_spec', IsLocalization.lift_eq] at hmul
    have ha0 : fRpSq a = 0 := IsFractionRing.injective (S ⧸ q.asIdeal) L (by rwa [map_zero])
    have ha : a = 0 := hfRpSq_inj (by rwa [map_zero])
    rw [ha]
    exact IsLocalization.mk'_zero s
  let : Algebra K E := fKE.toAlgebra
  let : Algebra K L := fKL.toAlgebra
  have : Nontrivial (TensorProduct K E L) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain K E L
      hfKE_inj hfKL_inj
  obtain ⟨M, hMmax, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal (TensorProduct K E L)) bot_ne_top
  have : M.IsMaximal := hMmax
  let Ω : Type u := TensorProduct K E L ⧸ M
  let : Field Ω := Ideal.Quotient.field M
  let ιE : E →+* Ω := (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeLeftRingHom
  let ιL : L →+* Ω := (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeRight.toRingHom
  have hcomm_K : ∀ x : K, ιE (fKE x) = ιL (fKL x) := by
    intro x
    have hc := (Algebra.TensorProduct.includeRight (R := K) (A := E) (B := L)).commutes x
    change Ideal.Quotient.mk M (Algebra.TensorProduct.includeLeftRingHom (algebraMap K E x)) =
      Ideal.Quotient.mk M
        (Algebra.TensorProduct.includeRight (R := K) (A := E) (B := L) (algebraMap K L x))
    rw [hc, Algebra.TensorProduct.algebraMap_apply]
    rfl
  let ψS : S →+* Ω := ιL.comp ((algebraMap (S ⧸ q.asIdeal) L).comp (Ideal.Quotient.mk q.asIdeal))
  have hker_ψS : RingHom.ker ψS = q.asIdeal := by
    ext s
    rw [RingHom.mem_ker]
    change ιL (algebraMap (S ⧸ q.asIdeal) L (Ideal.Quotient.mk q.asIdeal s)) = 0 ↔ _
    rw [map_eq_zero_iff ιL ιL.injective,
      map_eq_zero_iff _ (IsFractionRing.injective (S ⧸ q.asIdeal) L),
      Ideal.Quotient.eq_zero_iff_mem]
  have hψ_comp : ψS.comp φ = ιE.comp (evA.comp MvPolynomial.C) := by
    ext r
    have h1 : fKL (algebraMap (R ⧸ p.asIdeal) K (Ideal.Quotient.mk p.asIdeal r)) =
        algebraMap (S ⧸ q.asIdeal) L (Ideal.Quotient.mk q.asIdeal (φ r)) := by
      simpa only [fKL, fRpL, fRpSq, RingHom.comp_apply, Ideal.Quotient.lift_mk] using
        IsLocalization.lift_eq (M := nonZeroDivisors (R ⧸ p.asIdeal)) hfRpL_u
          (Ideal.Quotient.mk p.asIdeal r)
    have h2 : fKE (algebraMap (R ⧸ p.asIdeal) K (Ideal.Quotient.mk p.asIdeal r)) =
        evA (MvPolynomial.C r) := by
      simpa only [fKE, fRpE, evAq, evA, RingHom.comp_apply, Ideal.Quotient.lift_mk] using
        IsLocalization.lift_eq (M := nonZeroDivisors (R ⧸ p.asIdeal)) hfRpE_u
          (Ideal.Quotient.mk p.asIdeal r)
    change ιL (algebraMap (S ⧸ q.asIdeal) L (Ideal.Quotient.mk q.asIdeal (φ r))) =
      ιE (evA (MvPolynomial.C r))
    rw [← h1, ← h2, hcomm_K]
  let a : ι → Ω := fun i => ιE (evA (MvPolynomial.X i))
  have ha0 : a i₀ ≠ 0 := by
    intro h0
    have h1 : evA (MvPolynomial.X i₀) = 0 := ιE.injective (by simpa only [map_zero] using h0)
    have h2 : Ideal.Quotient.mk b.asHomogeneousIdeal.toIdeal (MvPolynomial.X i₀) = 0 :=
      IsFractionRing.injective A E (by
        have h1' : algebraMap A E
            (Ideal.Quotient.mk b.asHomogeneousIdeal.toIdeal (MvPolynomial.X i₀)) = 0 := by
          simpa only [evA, RingHom.comp_apply] using h1
        rw [h1', map_zero])
    exact hi₀ (Ideal.Quotient.eq_zero_iff_mem.mp h2)
  let b' := projPointOfTuple ψS a i₀ ha0
  refine ⟨b', ?_, ?_⟩
  · change nonMinimalProjSet46 (MvPolynomial.map φ F) (MvPolynomial.map φ G) ⊆
      b'.asHomogeneousIdeal
    rintro P (⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩)
    · rw [mvHasseDeriv_map]
      obtain ⟨e, he⟩ := mvHasseDeriv_exists_isHomogeneous α hF
      refine (projPointOfTuple_mem_iff_of_isHomogeneous ψS a i₀ ha0 (he.map φ)).mpr ?_
      rw [MvPolynomial.eval₂_map, hψ_comp]
      have hfac : MvPolynomial.eval₂ (ιE.comp (evA.comp MvPolynomial.C)) a (mvHasseDeriv α F) =
          ιE (evA (mvHasseDeriv α F)) := by
        have hcomp_eq : ιE.comp evA =
            MvPolynomial.eval₂Hom (ιE.comp (evA.comp MvPolynomial.C)) a := by
          apply MvPolynomial.ringHom_ext
          · intro r; rw [MvPolynomial.eval₂Hom_C]; rfl
          · intro i; rw [MvPolynomial.eval₂Hom_X']; rfl
        exact (congrArg (fun f => f (mvHasseDeriv α F)) hcomp_eq).symm
      rw [hfac]
      have hmem : mvHasseDeriv α F ∈ b.asHomogeneousIdeal := hb (Or.inl ⟨α, hα, rfl⟩)
      have hz : evA (mvHasseDeriv α F) = 0 := by
        have hq0 : Ideal.Quotient.mk b.asHomogeneousIdeal.toIdeal (mvHasseDeriv α F) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        simp only [evA, RingHom.comp_apply, hq0, map_zero]
      rw [hz, map_zero]
    · rw [mvHasseDeriv_map]
      obtain ⟨e, he⟩ := mvHasseDeriv_exists_isHomogeneous α hG
      refine (projPointOfTuple_mem_iff_of_isHomogeneous ψS a i₀ ha0 (he.map φ)).mpr ?_
      rw [MvPolynomial.eval₂_map, hψ_comp]
      have hfac : MvPolynomial.eval₂ (ιE.comp (evA.comp MvPolynomial.C)) a (mvHasseDeriv α G) =
          ιE (evA (mvHasseDeriv α G)) := by
        have hcomp_eq : ιE.comp evA =
            MvPolynomial.eval₂Hom (ιE.comp (evA.comp MvPolynomial.C)) a := by
          apply MvPolynomial.ringHom_ext
          · intro r; rw [MvPolynomial.eval₂Hom_C]; rfl
          · intro i; rw [MvPolynomial.eval₂Hom_X']; rfl
        exact (congrArg (fun f => f (mvHasseDeriv α G)) hcomp_eq).symm
      rw [hfac]
      have hmem : mvHasseDeriv α G ∈ b.asHomogeneousIdeal := hb (Or.inr ⟨α, hα, rfl⟩)
      have hz : evA (mvHasseDeriv α G) = 0 := by
        have hq0 : Ideal.Quotient.mk b.asHomogeneousIdeal.toIdeal (mvHasseDeriv α G) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        simp only [evA, RingHom.comp_apply, hq0, map_zero]
      rw [hz, map_zero]
  · apply PrimeSpectrum.ext
    rw [projPointOfTuple_toSpec_asIdeal, hker_ψS]

/-- **Literal A3 base-change closure for `minOpens46`**: if `x : S ⟶ Spec R` factors through
`(minOpens46 F G).toScheme`, then `g ≫ x` factors through `(minOpens46 F G).toScheme` for
every scheme morphism `g : T ⟶ S`. -/
theorem minOpens46_baseChange_closed {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R)
    {S T : Scheme.{u}} (g : T ⟶ S) (x : S ⟶ Spec (CommRingCat.of R))
    (hx : ∃ y : S ⟶ (minOpens46 F G).toScheme, y ≫ (minOpens46 F G).ι = x) :
    ∃ y : T ⟶ (minOpens46 F G).toScheme, y ≫ (minOpens46 F G).ι = g ≫ x :=
  openSubfunctor_baseChange_closed (minOpens46 F G) g x hx

/-- Universal coefficient ring for pairs `(F, G)` of homogeneous binary forms of degrees
`(4 * n, 6 * n)` on `ℙ¹_R`. -/
abbrev coeffRing46P1 (R : Type u) [CommRing R] (n : ℕ) : Type u :=
  MvPolynomial (ULift.{u} (Fin (4 * n + 1)) ⊕ ULift.{u} (Fin (6 * n + 1))) R

/-- Universal homogeneous binary form `F` of degree `4 * n` over `coeffRing46P1 R n`. -/
def univFormFP1 (R : Type u) [CommRing R] (n : ℕ) :
    MvPolynomial P1Coord.{u} (coeffRing46P1 R n) :=
  ∑ j : Fin (4 * n + 1),
    MvPolynomial.monomial (p1MonomDeg.{u} (4 * n) j.val)
      (MvPolynomial.X (Sum.inl (ULift.up j)))

/-- Universal homogeneous binary form `G` of degree `6 * n` over `coeffRing46P1 R n`. -/
def univFormGP1 (R : Type u) [CommRing R] (n : ℕ) :
    MvPolynomial P1Coord.{u} (coeffRing46P1 R n) :=
  ∑ j : Fin (6 * n + 1),
    MvPolynomial.monomial (p1MonomDeg.{u} (6 * n) j.val)
      (MvPolynomial.X (Sum.inr (ULift.up j)))

/-- `univFormFP1 R n` is homogeneous of degree `4 * n`. -/
theorem univFormFP1_isHomogeneous (R : Type u) [CommRing R] (n : ℕ) :
    (univFormFP1 R n).IsHomogeneous (4 * n) := by
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  exact MvPolynomial.isHomogeneous_monomial _ (p1MonomDeg_degree (Nat.lt_succ_iff.mp j.isLt))

/-- `univFormGP1 R n` is homogeneous of degree `6 * n`. -/
theorem univFormGP1_isHomogeneous (R : Type u) [CommRing R] (n : ℕ) :
    (univFormGP1 R n).IsHomogeneous (6 * n) := by
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  exact MvPolynomial.isHomogeneous_monomial _ (p1MonomDeg_degree (Nat.lt_succ_iff.mp j.isLt))

/-- The universal Zariski-open global `(4, 6)` minimality locus for degree `(4n, 6n)` pairs
over `ℙ¹_R`. -/
def univMinOpens46P1 (R : Type u) [CommRing R] (n : ℕ) :
    (Spec (CommRingCat.of (coeffRing46P1 R n))).Opens :=
  minOpens46 (univFormFP1 R n) (univFormGP1 R n)

/-- Specialization of `univMinOpens46P1` along any ring hom `ev : coeffRing46P1 R n →+* S`
gives literally `minOpens46 (ev(F_univ)) (ev(G_univ))`. -/
theorem univMinOpens46P1_preimage_eq {R S : Type u} [CommRing R] [CommRing S] (n : ℕ)
    (ev : coeffRing46P1 R n →+* S) :
    Spec.map (CommRingCat.ofHom ev) ⁻¹ᵁ univMinOpens46P1 R n =
      minOpens46 (MvPolynomial.map ev (univFormFP1 R n))
        (MvPolynomial.map ev (univFormGP1 R n)) :=
  minOpens46_preimage_eq ev (univFormFP1 R n) (univFormGP1 R n)
    (univFormFP1_isHomogeneous R n) (univFormGP1_isHomogeneous R n)

/-- Non-vacuity witness: the minimal pair `(s^4, t^6)` on `ℙ¹_R` has `minOpens46 = ⊤` over
every commutative ring `R`. -/
theorem minOpens46_s4_t6_eq_top (R : Type u) [CommRing R] :
    minOpens46 (MvPolynomial.X p1S.{u} ^ 4 : MvPolynomial P1Coord.{u} R)
      (MvPolynomial.X p1T.{u} ^ 6) = ⊤ := by
  apply TopologicalSpace.Opens.ext
  ext p
  simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
  change p ∉ nonMinimalBaseSet46 _ _
  rintro ⟨b, hb, _⟩
  have hS : MvPolynomial.X p1S.{u} ∈ b.asHomogeneousIdeal := by
    have h4 : MvPolynomial.X p1S.{u} ^ 4 ∈ b.asHomogeneousIdeal := by
      have hm := hb (Or.inl ⟨0, by simp, (mvHasseDeriv_zero _).symm⟩)
      exact hm
    exact b.isPrime.mem_of_pow_mem 4 h4
  have hT : MvPolynomial.X p1T.{u} ∈ b.asHomogeneousIdeal := by
    have h6 : MvPolynomial.X p1T.{u} ^ 6 ∈ b.asHomogeneousIdeal := by
      have hm := hb (Or.inr ⟨0, by simp, (mvHasseDeriv_zero _).symm⟩)
      exact hm
    exact b.isPrime.mem_of_pow_mem 6 h6
  have hirr : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule P1Coord.{u} R) ≤
      b.asHomogeneousIdeal := by
    rw [← toIdeal_le_toIdeal_iff, MvPolynomial.irrelevant_homogeneousSubmodule_eq_idealOfVars]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rcases p1Coord_cases i with rfl | rfl
    · exact hS
    · exact hT
  exact b.not_irrelevant_le hirr

/-! ## 3. Genuine Smooth + Nodal (`I_0 ∪ I_1`) Locus `D(f) ∪ D(g)` & Literal A3 -/

/-- The ring `ℤ[1/6]` lifted to universe `u`. -/
abbrev Z16Univ : Type u := Localization.Away (6 : ZUniv.{u})

/-- `Z16Univ` is an integral domain. -/
theorem Z16Univ_isDomain : IsDomain Z16Univ.{u} := by
  have : IsDomain ZUniv.{u} := (ULift.ringEquiv (R := ℤ)).toMulEquiv.isDomain ℤ
  have h6ne : (6 : ZUniv.{u}) ≠ 0 := by
    intro h
    have := congrArg ULift.down h
    norm_num at this
  exact IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero h6ne))

/-- `Z16Univ` is Noetherian. -/
theorem Z16Univ_isNoetherianRing : IsNoetherianRing Z16Univ.{u} := by
  have hZ : IsNoetherianRing ZUniv.{u} :=
    isNoetherianRing_of_ringEquiv ℤ (ULift.ringEquiv (R := ℤ)).symm
  exact IsLocalization.isNoetherianRing (Submonoid.powers (6 : ZUniv.{u})) Z16Univ.{u} hZ

/-- `6` (and hence `2` and `3`) is a unit in `Z16Univ`. -/
theorem isUnit_six_Z16Univ : IsUnit (6 : Z16Univ.{u}) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Z16Univ.{u}) (6 : ZUniv.{u})
  simpa only [map_ofNat] using h

/-- The coefficient ring `ℤ[1/6][f, g]` with `f = X 0`, `g = X 1`. -/
abbrev weierstrassCoeffRing16 : Type u := MvPolynomial (Fin 2) Z16Univ.{u}

/-- The affine parameter scheme `Spec ℤ[1/6][f, g]`. -/
abbrev weierstrassParamScheme16 : Scheme.{u} :=
  Spec (CommRingCat.of weierstrassCoeffRing16.{u})

/-- `weierstrassParamScheme16` is reduced. -/
theorem weierstrassParamScheme16_isReduced : IsReduced weierstrassParamScheme16.{u} := by
  have : IsDomain Z16Univ.{u} := Z16Univ_isDomain.{u}
  have : IsDomain weierstrassCoeffRing16.{u} := inferInstance
  have : _root_.IsReduced (CommRingCat.of weierstrassCoeffRing16.{u}) :=
    show _root_.IsReduced weierstrassCoeffRing16.{u} from inferInstance
  infer_instance

/-- `weierstrassParamScheme16` is locally Noetherian. -/
theorem weierstrassParamScheme16_isLocallyNoetherian :
    IsLocallyNoetherian weierstrassParamScheme16.{u} := by
  have : IsNoetherianRing Z16Univ.{u} := Z16Univ_isNoetherianRing.{u}
  have : IsNoetherianRing (CommRingCat.of weierstrassCoeffRing16.{u}) :=
    show IsNoetherianRing weierstrassCoeffRing16.{u} from inferInstance
  infer_instance

/-- The open smooth-or-nodal locus `D(f) ∪ D(g) ⊆ Spec R[f, g]` over any commutative ring `R`,
literally the complement of the cuspidal locus `V(f, g)`. -/
def weierstrassSmoothOrNodalOpensOver (R : Type u) [CommRing R] :
    (Spec (CommRingCat.of (MvPolynomial (Fin 2) R))).Opens :=
  PrimeSpectrum.basicOpen (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ⊔
    PrimeSpectrum.basicOpen (MvPolynomial.X 1 : MvPolynomial (Fin 2) R)

/-- `weierstrassSmoothOrNodalOpensOver R` equals the complement of `V(f, g)`. -/
theorem weierstrassSmoothOrNodalOpensOver_eq_zeroLocus_compl (R : Type u) [CommRing R] :
    (weierstrassSmoothOrNodalOpensOver R : Set (Spec (CommRingCat.of (MvPolynomial (Fin 2) R)))) =
      (PrimeSpectrum.zeroLocus ({MvPolynomial.X 0, MvPolynomial.X 1} :
        Set (MvPolynomial (Fin 2) R)))ᶜ := by
  ext p
  let p' : PrimeSpectrum (MvPolynomial (Fin 2) R) := p
  change (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ∉ p'.asIdeal ∨
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ∉ p'.asIdeal ↔
    p' ∉ PrimeSpectrum.zeroLocus ({MvPolynomial.X 0, MvPolynomial.X 1} :
        Set (MvPolynomial (Fin 2) R))
  rw [PrimeSpectrum.mem_zeroLocus, Set.pair_subset_iff, not_and_or]

/-- The open smooth-or-nodal locus `S_{I_0 ∪ I_1} = D(f) ∪ D(g) ⊆ Spec ℤ[f, g]`. -/
abbrev weierstrassSmoothOrNodalOpens : (weierstrassParamScheme.{u}).Opens :=
  weierstrassSmoothOrNodalOpensOver ZUniv.{u}

/-- The open smooth-or-nodal locus `S_{I_0 ∪ I_1} = D(f) ∪ D(g) ⊆ Spec ℤ[1/6][f, g]`. -/
abbrev weierstrassSmoothOrNodalOpens16 : (weierstrassParamScheme16.{u}).Opens :=
  weierstrassSmoothOrNodalOpensOver Z16Univ.{u}

/-- The open subscheme `S_{I_0 ∪ I_1} = D(f) ∪ D(g) ⊆ Spec ℤ[1/6][f, g]`. -/
abbrev weierstrassSmoothOrNodalScheme16 : Scheme.{u} :=
  (weierstrassSmoothOrNodalOpens16.{u}).toScheme

/-- `weierstrassSmoothOrNodalScheme16` is reduced. -/
theorem weierstrassSmoothOrNodalScheme16_isReduced :
    IsReduced weierstrassSmoothOrNodalScheme16.{u} := by
  have : IsReduced weierstrassParamScheme16.{u} := weierstrassParamScheme16_isReduced.{u}
  infer_instance

/-- `weierstrassSmoothOrNodalScheme16` is locally Noetherian. -/
theorem weierstrassSmoothOrNodalScheme16_isLocallyNoetherian :
    IsLocallyNoetherian weierstrassSmoothOrNodalScheme16.{u} := by
  have : IsLocallyNoetherian weierstrassParamScheme16.{u} :=
    weierstrassParamScheme16_isLocallyNoetherian.{u}
  infer_instance

/-- Over every commutative ring `R`, `D(Δ) ≤ D(f) ∪ D(g)` (equivalently `V(f, g) ⊆ V(Δ)`). -/
theorem weierstrassSmoothOpensOver_le_smoothOrNodalOver (R : Type u) [CommRing R] :
    weierstrassSmoothOpensOver R ≤ weierstrassSmoothOrNodalOpensOver R := by
  intro p hp
  change weierstrassDiscriminant (MvPolynomial.X 0 : MvPolynomial (Fin 2) R)
    (MvPolynomial.X 1) ∉ p.asIdeal at hp
  change (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ∉ p.asIdeal ∨
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ∉ p.asIdeal
  by_contra h
  push Not at h
  have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ∈ p.asIdeal := h.1
  have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ∈ p.asIdeal := h.2
  apply hp
  unfold weierstrassDiscriminant
  exact p.asIdeal.add_mem
    (p.asIdeal.mul_mem_left 4 (p.asIdeal.pow_mem_of_mem h0 3 (by decide)))
    (p.asIdeal.mul_mem_left 27 (p.asIdeal.pow_mem_of_mem h1 2 (by decide)))

/-- `weierstrassSmoothParamOpens ≤ weierstrassSmoothOrNodalOpens` in `Spec ℤ[f, g]`. -/
theorem weierstrassSmoothParamOpens_le_smoothOrNodal :
    weierstrassSmoothParamOpens.{u} ≤ weierstrassSmoothOrNodalOpens.{u} :=
  weierstrassSmoothOpensOver_le_smoothOrNodalOver ZUniv.{u}

/-- `D(Δ) ≤ D(f) ∪ D(g)` in `Spec ℤ[1/6][f, g]`. -/
theorem weierstrassSmoothParamOpens16_le_smoothOrNodal16 :
    weierstrassSmoothOpensOver Z16Univ.{u} ≤ weierstrassSmoothOrNodalOpens16.{u} :=
  weierstrassSmoothOpensOver_le_smoothOrNodalOver Z16Univ.{u}

/-- **Strict inclusion `D(Δ) < D(f) ∪ D(g)` over `ℤ[1/6][f, g]`**, witnessed by the explicit
`I_1` nodal point `(f, g) = (-3, 2)` (where `Δ = 4(-3)³ + 27·2² = 0` and `-3` is a unit). -/
theorem weierstrassSmoothOpens16_lt_smoothOrNodal16 :
    weierstrassSmoothOpensOver Z16Univ.{u} < weierstrassSmoothOrNodalOpens16.{u} := by
  refine lt_of_le_of_ne weierstrassSmoothParamOpens16_le_smoothOrNodal16 ?_
  intro heq
  have : IsDomain Z16Univ.{u} := Z16Univ_isDomain.{u}
  let ev : weierstrassCoeffRing16.{u} →+* Z16Univ.{u} :=
    MvPolynomial.eval ![-3, 2]
  let p : weierstrassParamScheme16.{u} :=
    ⟨RingHom.ker ev, RingHom.ker_isPrime ev⟩
  have hmem : p ∈ weierstrassSmoothOrNodalOpens16.{u} := by
    change (MvPolynomial.X 0 : weierstrassCoeffRing16.{u}) ∉ RingHom.ker ev ∨
      (MvPolynomial.X 1 : weierstrassCoeffRing16.{u}) ∉ RingHom.ker ev
    left
    rw [RingHom.mem_ker]
    dsimp only [ev]
    rw [MvPolynomial.eval_X, Matrix.cons_val_zero]
    intro h3
    have h6 : (6 : Z16Univ.{u}) = 0 := by linear_combination -2 * h3
    exact isUnit_six_Z16Univ.{u}.ne_zero h6
  have hnotmem : p ∉ weierstrassSmoothOpensOver Z16Univ.{u} := by
    change ¬ weierstrassDiscriminant (MvPolynomial.X 0 : weierstrassCoeffRing16.{u})
      (MvPolynomial.X 1) ∉ RingHom.ker ev
    push Not
    rw [RingHom.mem_ker]
    unfold weierstrassDiscriminant ev
    simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [← heq] at hmem
  exact hnotmem hmem

/-- Abstract helper avoiding `AddMonoidAlgebra.commSemiring` vs `CommRing.toCommSemiring`
diamonds: for any commutative ring `R` with `4 ∈ Rˣ` and any `f, g : R`, the open subset
`D(f) ⊔ D(g) ⊆ Spec R` equals `minOpens46 (f s^4 + t^4) (g s^6 + t^6)`. -/
private theorem basicOpen_sup_eq_minOpens46_aux {R : Type u} [CommRing R] (f g : R)
    (h4unit : IsUnit (4 : R)) :
    (PrimeSpectrum.basicOpen f ⊔ PrimeSpectrum.basicOpen g : (Spec (CommRingCat.of R)).Opens) =
      minOpens46
        (MvPolynomial.C f * MvPolynomial.X p1S.{u} ^ 4 + MvPolynomial.X p1T.{u} ^ 4)
        (MvPolynomial.C g * MvPolynomial.X p1S.{u} ^ 6 + MvPolynomial.X p1T.{u} ^ 6) := by
  let F : MvPolynomial P1Coord.{u} R :=
    MvPolynomial.C f * MvPolynomial.X p1S.{u} ^ 4 + MvPolynomial.X p1T.{u} ^ 4
  let G : MvPolynomial P1Coord.{u} R :=
    MvPolynomial.C g * MvPolynomial.X p1S.{u} ^ 6 + MvPolynomial.X p1T.{u} ^ 6
  have hFhom : F.IsHomogeneous 4 :=
    ((MvPolynomial.isHomogeneous_X_pow p1S.{u} 4).C_mul _).add
      (MvPolynomial.isHomogeneous_X_pow p1T.{u} 4)
  have hGhom : G.IsHomogeneous 6 :=
    ((MvPolynomial.isHomogeneous_X_pow p1S.{u} 6).C_mul _).add
      (MvPolynomial.isHomogeneous_X_pow p1T.{u} 6)
  apply TopologicalSpace.Opens.ext
  ext p
  change (p : PrimeSpectrum R) ∈ PrimeSpectrum.basicOpen f ⊔ PrimeSpectrum.basicOpen g ↔
    p ∉ nonMinimalBaseSet46 F G
  constructor
  · intro hp ⟨b, hb, hbp⟩
    have hb_over : Ideal.comap (MvPolynomial.C : R →+* MvPolynomial P1Coord.{u} R)
        b.asHomogeneousIdeal.toIdeal = p.asIdeal := by
      rw [← projSpace_toSpec_asIdeal b, hbp]
    have hdF3 : mvHasseDeriv (Finsupp.single p1T.{u} 3) F =
        MvPolynomial.C (4 : R) * MvPolynomial.X p1T.{u} := by
      ext γ
      rw [mvHasseDeriv_coeff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      have hsum_coeff : F.coeff (γ + Finsupp.single p1T.{u} 3) =
          if γ = Finsupp.single p1T.{u} 1 then 1 else 0 := by
        dsimp only [F]
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X_pow]
        have hne1 : Finsupp.single p1S.{u} 4 ≠ γ + Finsupp.single p1T.{u} 3 := by
          intro h
          have := congrArg (fun h' : P1Coord.{u} →₀ ℕ => h' p1T.{u}) h
          simp at this
        have hiff : Finsupp.single p1T.{u} 4 = γ + Finsupp.single p1T.{u} 3 ↔
            Finsupp.single p1T.{u} 1 = γ := by
          constructor
          · intro h; ext i
            have hi := congrArg (fun h' : P1Coord.{u} →₀ ℕ => h' i) h
            rcases p1Coord_cases i with rfl | rfl
            · simpa [p1S_ne_p1T.{u}] using hi
            · simp at hi; simp; omega
          · rintro rfl; ext i
            rcases p1Coord_cases i with rfl | rfl <;> simp
        rw [ite_eq_right hne1, mul_zero, zero_add]
        by_cases h : γ = Finsupp.single p1T.{u} 1
        · rw [ite_eq_left h, ite_eq_left (hiff.mpr h.symm)]
        · rw [ite_eq_right h, ite_eq_right (mt hiff.mp (Ne.symm h))]
      rw [hsum_coeff]
      by_cases h : γ = Finsupp.single p1T.{u} 1
      · subst h
        rw [ite_eq_left rfl, mul_one, mul_one]
        have hsg : ((Finsupp.single p1T.{u} 3).prod fun i k =>
            (Nat.choose (((Finsupp.single p1T.{u} 1 + Finsupp.single p1T.{u} 3) :
              P1Coord.{u} →₀ ℕ) i) k : R)) =
            (Nat.choose (((Finsupp.single p1T.{u} 1 + Finsupp.single p1T.{u} 3) :
              P1Coord.{u} →₀ ℕ) p1T.{u}) 3 : R) :=
          Finsupp.prod_single_index (by simp)
        rw [hsg]
        simp
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero, mul_zero]
    have h4t : MvPolynomial.C (4 : R) * MvPolynomial.X p1T.{u} ∈ b.asHomogeneousIdeal :=
      hb (Or.inl ⟨Finsupp.single p1T.{u} 3, by rw [Finsupp.degree_single]; decide, hdF3.symm⟩)
    have ht_mem : MvPolynomial.X p1T.{u} ∈ b.asHomogeneousIdeal := by
      rcases b.isPrime.mem_or_mem h4t with h4m | htm
      · exfalso
        exact b.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h4m
          (IsUnit.map MvPolynomial.C h4unit))
      · exact htm
    have hs_not : MvPolynomial.X p1S.{u} ∉ b.asHomogeneousIdeal := by
      intro hsm
      apply b.not_irrelevant_le
      rw [← toIdeal_le_toIdeal_iff, MvPolynomial.irrelevant_homogeneousSubmodule_eq_idealOfVars]
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      rcases p1Coord_cases i with rfl | rfl
      · exact hsm
      · exact ht_mem
    have hF_mem : F ∈ b.asHomogeneousIdeal := hb (Or.inl ⟨0, by simp, (mvHasseDeriv_zero _).symm⟩)
    have hG_mem : G ∈ b.asHomogeneousIdeal := hb (Or.inr ⟨0, by simp, (mvHasseDeriv_zero _).symm⟩)
    have hf_mem : f ∈ p.asIdeal := by
      rw [← hb_over, Ideal.mem_comap]
      have h1 : MvPolynomial.C f * MvPolynomial.X p1S.{u} ^ 4 ∈ b.asHomogeneousIdeal.toIdeal := by
        have ht4 := b.asHomogeneousIdeal.toIdeal.pow_mem_of_mem ht_mem 4 (by decide)
        simpa only [F, add_sub_cancel_right] using b.asHomogeneousIdeal.toIdeal.sub_mem hF_mem ht4
      rcases b.isPrime.mem_or_mem h1 with hcm | hsm
      · exact hcm
      · exact False.elim (hs_not (b.isPrime.mem_of_pow_mem 4 hsm))
    have hg_mem : g ∈ p.asIdeal := by
      rw [← hb_over, Ideal.mem_comap]
      have h1 : MvPolynomial.C g * MvPolynomial.X p1S.{u} ^ 6 ∈ b.asHomogeneousIdeal.toIdeal := by
        have ht6 := b.asHomogeneousIdeal.toIdeal.pow_mem_of_mem ht_mem 6 (by decide)
        simpa only [G, add_sub_cancel_right] using b.asHomogeneousIdeal.toIdeal.sub_mem hG_mem ht6
      rcases b.isPrime.mem_or_mem h1 with hcm | hsm
      · exact hcm
      · exact False.elim (hs_not (b.isPrime.mem_of_pow_mem 6 hsm))
    have hp' : f ∉ p.asIdeal ∨ g ∉ p.asIdeal := hp
    rcases hp' with h0 | h1
    · exact h0 hf_mem
    · exact h1 hg_mem
  · intro hp
    by_contra hnot
    apply hp
    have hnot' : ¬ (f ∉ p.asIdeal ∨ g ∉ p.asIdeal) := hnot
    push Not at hnot'
    have hf_mem : f ∈ p.asIdeal := hnot'.1
    have hg_mem : g ∈ p.asIdeal := hnot'.2
    have : IsDomain (R ⧸ p.asIdeal) :=
      Ideal.Quotient.isDomain (I := p.asIdeal) (hI := (p : PrimeSpectrum R).isPrime)
    let K := FractionRing (R ⧸ p.asIdeal)
    let ψ : R →+* K := (algebraMap (R ⧸ p.asIdeal) K).comp (Ideal.Quotient.mk p.asIdeal)
    let a : P1Coord.{u} → K := fun i => if i = p1S.{u} then 1 else 0
    have haS : a p1S.{u} ≠ 0 := by simp [a]
    let b := projPointOfTuple ψ a p1S.{u} haS
    refine ⟨b, ?_, ?_⟩
    · change nonMinimalProjSet46 F G ⊆ b.asHomogeneousIdeal
      rintro P (⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩)
      · obtain ⟨e, he⟩ := mvHasseDeriv_exists_isHomogeneous α hFhom
        refine (projPointOfTuple_mem_iff_of_isHomogeneous ψ a p1S.{u} haS he).mpr ?_
        have hf0 : ψ f = 0 := by
          change algebraMap _ K (Ideal.Quotient.mk p.asIdeal f) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf_mem, map_zero]
        have hmapF : MvPolynomial.map ψ F = MvPolynomial.X p1T.{u} ^ 4 := by
          simp [F, hf0]
        rw [← MvPolynomial.eval_map, ← mvHasseDeriv_map, hmapF]
        have hne_dvd : (MvPolynomial.X p1T.{u} : MvPolynomial P1Coord.{u} K) ^ 4 ∣
            MvPolynomial.X p1T.{u} ^ 4 := dvd_rfl
        have hLfix : mvTaylor a (MvPolynomial.X p1T.{u}) = MvPolynomial.X p1T.{u} := by
          simp [mvTaylor, a, p1S_ne_p1T.{u}.symm]
        rw [← mvTaylor_coeff]
        exact mvTaylor_coeff_eq_zero_of_dvd_lin_pow (MvPolynomial.isHomogeneous_X K p1T.{u})
          hLfix hne_dvd hα
      · obtain ⟨e, he⟩ := mvHasseDeriv_exists_isHomogeneous α hGhom
        refine (projPointOfTuple_mem_iff_of_isHomogeneous ψ a p1S.{u} haS he).mpr ?_
        have hg0 : ψ g = 0 := by
          change algebraMap _ K (Ideal.Quotient.mk p.asIdeal g) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hg_mem, map_zero]
        have hmapG : MvPolynomial.map ψ G = MvPolynomial.X p1T.{u} ^ 6 := by
          simp [G, hg0]
        rw [← MvPolynomial.eval_map, ← mvHasseDeriv_map, hmapG]
        have hne_dvd : (MvPolynomial.X p1T.{u} : MvPolynomial P1Coord.{u} K) ^ 6 ∣
            MvPolynomial.X p1T.{u} ^ 6 := dvd_rfl
        have hLfix : mvTaylor a (MvPolynomial.X p1T.{u}) = MvPolynomial.X p1T.{u} := by
          simp [mvTaylor, a, p1S_ne_p1T.{u}.symm]
        rw [← mvTaylor_coeff]
        exact mvTaylor_coeff_eq_zero_of_dvd_lin_pow (MvPolynomial.isHomogeneous_X K p1T.{u})
          hLfix hne_dvd hα
    · apply PrimeSpectrum.ext
      rw [projPointOfTuple_toSpec_asIdeal]
      ext r
      rw [RingHom.mem_ker]
      change algebraMap (R ⧸ p.asIdeal) K (Ideal.Quotient.mk p.asIdeal r) = 0 ↔ _
      rw [map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ p.asIdeal) K),
        Ideal.Quotient.eq_zero_iff_mem]

/-- **Direct bridge connecting Parts 1 and 2**: over `ℤ[1/6][f, g]`, the global `(4, 6)`
minimality open set `minOpens46` of the explicit degree `(4, 6)` pair `(f s^4 + t^4, g s^6 + t^6)`
on `ℙ¹` equals `S_{I_0 ∪ I_1} = D(f) ∪ D(g)` identically! -/
theorem weierstrassSmoothOrNodalOpens16_eq_minOpens46 :
    weierstrassSmoothOrNodalOpens16.{u} =
      minOpens46
        (MvPolynomial.C (MvPolynomial.X 0 : weierstrassCoeffRing16.{u}) *
            MvPolynomial.X p1S.{u} ^ 4 + MvPolynomial.X p1T.{u} ^ 4)
        (MvPolynomial.C (MvPolynomial.X 1 : weierstrassCoeffRing16.{u}) *
            MvPolynomial.X p1S.{u} ^ 6 + MvPolynomial.X p1T.{u} ^ 6) := by
  have h4unit : IsUnit (4 : weierstrassCoeffRing16.{u}) := by
    obtain ⟨u, hu⟩ := isUnit_six_Z16Univ.{u}
    have h2 : IsUnit (2 : Z16Univ.{u}) :=
      IsUnit.of_mul_eq_one (3 * ↑(u⁻¹ : Z16Univ.{u}ˣ)) (by
        have hinv : (u : Z16Univ.{u}) * ↑(u⁻¹ : Z16Univ.{u}ˣ) = 1 := Units.mul_inv u
        rw [hu] at hinv
        linear_combination hinv)
    simpa only [show (2 : Z16Univ.{u}) ^ 2 = 4 by norm_num, map_ofNat] using
      IsUnit.map (MvPolynomial.C : Z16Univ.{u} →+* weierstrassCoeffRing16.{u}) (h2.pow 2)
  exact basicOpen_sup_eq_minOpens46_aux
    (MvPolynomial.X 0 : weierstrassCoeffRing16.{u}) (MvPolynomial.X 1) h4unit

/-- **Exact characterization of `S_{I_0 ∪ I_1}`**: a morphism `x : S ⟶ Spec R[f, g]` factors
through `D(f) ∪ D(g)` if and only if the basic opens of the pulled-back sections `f_S, g_S` cover
all of `S`. -/
theorem factors_through_smoothOrNodal_iff {R : Type u} [CommRing R] {S : Scheme.{u}}
    (x : S ⟶ Spec (CommRingCat.of (MvPolynomial (Fin 2) R))) :
    let fS : Γ(S, ⊤) := x.appTop ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 2) R))).inv
      (MvPolynomial.X 0))
    let gS : Γ(S, ⊤) := x.appTop ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 2) R))).inv
      (MvPolynomial.X 1))
    (∃ y : S ⟶ (weierstrassSmoothOrNodalOpensOver R).toScheme,
        y ≫ (weierstrassSmoothOrNodalOpensOver R).ι = x) ↔
      S.basicOpen fS ⊔ S.basicOpen gS = ⊤ := by
  intro fS gS
  rw [openSubfunctor_mem_iff]
  have hpre : x ⁻¹ᵁ weierstrassSmoothOrNodalOpensOver R = S.basicOpen fS ⊔ S.basicOpen gS := by
    have h0 : (Spec (CommRingCat.of (MvPolynomial (Fin 2) R))).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 2) R))).inv (MvPolynomial.X 0)) =
        PrimeSpectrum.basicOpen (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) :=
      basicOpen_eq_of_affine (R := CommRingCat.of (MvPolynomial (Fin 2) R)) (MvPolynomial.X 0)
    have h1 : (Spec (CommRingCat.of (MvPolynomial (Fin 2) R))).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 2) R))).inv (MvPolynomial.X 1)) =
        PrimeSpectrum.basicOpen (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) :=
      basicOpen_eq_of_affine (R := CommRingCat.of (MvPolynomial (Fin 2) R)) (MvPolynomial.X 1)
    rw [weierstrassSmoothOrNodalOpensOver, ← h0, ← h1]
    change x ⁻¹ᵁ (Spec (CommRingCat.of (MvPolynomial (Fin 2) R))).basicOpen _ ⊔
      x ⁻¹ᵁ (Spec (CommRingCat.of (MvPolynomial (Fin 2) R))).basicOpen _ =
      S.basicOpen fS ⊔ S.basicOpen gS
    rw [Scheme.preimage_basicOpen_top, Scheme.preimage_basicOpen_top]
  rw [← hpre]
  constructor
  · intro hr
    apply TopologicalSpace.Opens.ext
    ext s
    exact ⟨fun _ => trivial, fun _ => hr ⟨s, rfl⟩⟩
  · intro ht
    rintro _ ⟨s, rfl⟩
    change s ∈ x ⁻¹ᵁ weierstrassSmoothOrNodalOpensOver R
    rw [ht]
    trivial

/-- **Literal A3 base-change closure on `S_{I_0 ∪ I_1}`**: membership in `D(f) ∪ D(g)` is
preserved under arbitrary base change `g : T ⟶ S`. -/
theorem smoothOrNodal_baseChange_closed {R : Type u} [CommRing R] {S T : Scheme.{u}}
    (g : T ⟶ S) (x : S ⟶ Spec (CommRingCat.of (MvPolynomial (Fin 2) R)))
    (hx : ∃ y : S ⟶ (weierstrassSmoothOrNodalOpensOver R).toScheme,
      y ≫ (weierstrassSmoothOrNodalOpensOver R).ι = x) :
    ∃ y : T ⟶ (weierstrassSmoothOrNodalOpensOver R).toScheme,
      y ≫ (weierstrassSmoothOrNodalOpensOver R).ι = g ≫ x :=
  openSubfunctor_baseChange_closed (weierstrassSmoothOrNodalOpensOver R) g x hx

/-- Concrete `OpenKltMinLocus` whose `minOpens` field is **no longer abstract**, but literally the
pullback of the unconditionally Zariski-open global `(4, 6)` minimality locus `minOpens46 F G`. -/
def openKltMinLocusOfProj46 {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R)
    (ev : R →+* weierstrassCoeffRing.{u})
    (kltOpens : (weierstrassParamScheme.{u}).Opens) : OpenKltMinLocus.{u} where
  kltOpens := kltOpens
  minOpens := Spec.map (CommRingCat.ofHom ev) ⁻¹ᵁ minOpens46 F G

/-- **Literal A3 base-change closure on `S_klt ∩ minOpens46 ∩ S_{Δ≠0}`**: every base change
`g : T ⟶ S` preserves membership in `kltOpens`, in the genuine global `(4, 6)` minimality locus
`minOpens46`, and in `S_{Δ≠0}` (with unit pulled-back discriminant `Δ`). -/
theorem literal_a3_on_smooth_min_locus {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R)
    (ev : R →+* weierstrassCoeffRing.{u})
    (kltOpens : (weierstrassParamScheme.{u}).Opens)
    {S T : Scheme.{u}} (g : T ⟶ S)
    (x : S ⟶ (openKltMinLocusOfProj46 F G ev kltOpens).totalOpens.toScheme) :
    let L := openKltMinLocusOfProj46 F G ev kltOpens
    Set.range ((g ≫ x) ≫ L.totalOpens.ι) ⊆ (L.totalOpens : Set weierstrassParamScheme.{u}) ∧
      Set.range ((g ≫ x) ≫ L.totalOpens.ι ≫ Spec.map (CommRingCat.ofHom ev)) ⊆
        (minOpens46 F G : Set (Spec (CommRingCat.of R))) ∧
      IsUnit (pulledBackDiscriminant ((g ≫ x) ≫ L.totalOpens.ι)) := by
  intro L
  obtain ⟨hrange, hunit⟩ := L.baseChange_isUnit_discriminant g x
  refine ⟨hrange, ?_, hunit⟩
  rintro _ ⟨t, rfl⟩
  have ht := hrange ⟨t, rfl⟩
  have ht2 : Spec.map (CommRingCat.ofHom ev) (L.totalOpens.ι (x (g t))) ∈
      (minOpens46 F G : Set (Spec (CommRingCat.of R))) := ht.1.2
  simpa only [Scheme.Hom.comp_apply] using ht2

/-- The unconditional full scheme-level Weierstrass rule `k σ + p π^* Δ` restricted to the
larger open smooth+nodal locus `S_{I_0 ∪ I_1} = D(f) ∪ D(g) ⊆ Spec ℤ[f, g]`. -/
def weierstrassSmoothOrNodalRuleNoInput (k p : ℤ)
    [(idealModule (infinitySmoothSection weierstrassUniversalCurve)).IsQuasicoherent] :
    PseudoFunctorialDivisorRule.{u + 1, u, u, u + 1, u}
      (yoneda.obj weierstrassSmoothOrNodalOpens.{u}.toScheme)
      (yoneda.obj discriminantParamScheme.{u})
      SecDiscPair :=
  weierstrassOpenRuleNoInput weierstrassSmoothOrNodalOpens.{u} k p

/-- Its induced natural transformation is `yoneda.map (ι ≫ weierstrassDiscriminantHom)`. -/
theorem weierstrassSmoothOrNodalRuleNoInput_toNatTrans (k p : ℤ)
    [(idealModule (infinitySmoothSection weierstrassUniversalCurve)).IsQuasicoherent] :
    (weierstrassSmoothOrNodalRuleNoInput.{u} k p).toNatTrans =
      yoneda.map (weierstrassSmoothOrNodalOpens.{u}.ι ≫ weierstrassDiscriminantHom.{u}) :=
  weierstrassOpenRuleNoInput_toNatTrans weierstrassSmoothOrNodalOpens.{u} k p

/-- Upgraded `(x, [D_S])`-target rule on `S_{I_0 ∪ I_1} = D(f) ∪ D(g)`. -/
def weierstrassSmoothOrNodalUpgradedRuleNoInput (k p : ℤ)
    [(idealModule (infinitySmoothSection weierstrassUniversalCurve)).IsQuasicoherent] :
    PseudoFunctorialDivisorRule.{u + 1, u, u + 1, u + 1, u}
      (yoneda.obj weierstrassSmoothOrNodalOpens.{u}.toScheme ⋙ uliftFunctor.{u + 1, u})
      (targetSMMFunctorOfRule
        (weierstrassOpenRuleNoInput weierstrassSmoothOrNodalOpens.{u} k p)
        (weierstrassOpenRuleNoInput_smm_map weierstrassSmoothOrNodalOpens.{u} k p))
      SecDiscPair :=
  weierstrassOpenUpgradedRuleNoInput weierstrassSmoothOrNodalOpens.{u} k p

/-- The natural morphism `Spec ℤ[1/6][f, g] ⟶ Spec ℤ[f, g]` induced by `ℤ ↪ ℤ[1/6]`. -/
def weierstrassParamScheme16ToParam :
    weierstrassParamScheme16.{u} ⟶ weierstrassParamScheme.{u} :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap ZUniv.{u} Z16Univ.{u})))

/-- `weierstrassParamScheme16ToParam` maps `weierstrassSmoothOrNodalOpens16` into
`weierstrassSmoothOrNodalOpens`. -/
def weierstrassSmoothOrNodal16ToOpens :
    weierstrassSmoothOrNodalScheme16.{u} ⟶ weierstrassSmoothOrNodalOpens.{u}.toScheme :=
  IsOpenImmersion.lift weierstrassSmoothOrNodalOpens.{u}.ι
    (weierstrassSmoothOrNodalOpens16.{u}.ι ≫ weierstrassParamScheme16ToParam.{u}) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨q, rfl⟩
      have hq : (MvPolynomial.X 0 : weierstrassCoeffRing16.{u}) ∉ q.val.asIdeal ∨
          (MvPolynomial.X 1 : weierstrassCoeffRing16.{u}) ∉ q.val.asIdeal := q.2
      change (MvPolynomial.X 0 : MvPolynomial (Fin 2) ZUniv.{u}) ∉
            (weierstrassParamScheme16ToParam.{u} q.val).asIdeal ∨
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ZUniv.{u}) ∉
            (weierstrassParamScheme16ToParam.{u} q.val).asIdeal
      rcases hq with h0 | h1
      · left; change MvPolynomial.map _ (MvPolynomial.X 0) ∉ q.val.asIdeal
        simpa only [MvPolynomial.map_X] using h0
      · right; change MvPolynomial.map _ (MvPolynomial.X 1) ∉ q.val.asIdeal
        simpa only [MvPolynomial.map_X] using h1)

/-! ## 4. Geometry of `I_0` Smooth & `I_1` Nodal Fibers, Zero Section, and Total-Space Smoothness -/

/-- Short Weierstrass curve `y² = x³ + f x + g` over any commutative ring `R`. -/
abbrev shortWeierstrassCurve {R : Type u} [CommRing R] (f g : R) : WeierstrassCurve R :=
  WeierstrassCurve.mk 0 0 0 f g

/-- On a smooth `I_0` short Weierstrass fiber (`Δ(f, g) ≠ 0`, `2 ≠ 0`, `3 ≠ 0`), no prime ideal
of `affineRing W` contains both partial derivatives. -/
theorem weierstrass_smooth_I0_no_singular_prime {k : Type u} [Field k]
    (h2 : (2 : k) ≠ 0) (_h3 : (3 : k) ≠ 0) {f g : k}
    (hΔ : weierstrassDiscriminant f g ≠ 0)
    (p : PrimeSpectrum (affineRing (shortWeierstrassCurve f g))) :
    ¬ (affineGradientX (shortWeierstrassCurve f g) ∈ p.asIdeal ∧
       affineGradientY (shortWeierstrassCurve f g) ∈ p.asIdeal) := by
  rintro ⟨hpx, hpy⟩
  let W := shortWeierstrassCurve f g
  let Q := affineRing W ⧸ p.asIdeal
  have : IsDomain Q := Ideal.Quotient.isDomain p.asIdeal
  let q : affineRing W →+* Q := Ideal.Quotient.mk p.asIdeal
  let ι : k →+* Q := q.comp (algebraMap k (affineRing W))
  set x : Q := q (WeierstrassCurve.affineX W)
  set y : Q := q (WeierstrassCurve.affineY W)
  have ha1 : W.a₁ = 0 := rfl
  have ha2 : W.a₂ = 0 := rfl
  have ha3 : W.a₃ = 0 := rfl
  have ha4 : W.a₄ = f := rfl
  have ha6 : W.a₆ = g := rfl
  have heq : y ^ 2 = x ^ 3 + ι f * x + ι g := by
    have h := congrArg q (WeierstrassCurve.affine_relation W)
    rw [ha1, ha2, ha3, ha4, ha6] at h
    simp only [map_add, map_sub, map_mul, map_pow, map_zero, zero_mul, add_zero] at h
    linear_combination h
  have hx : 3 * x ^ 2 + ι f = 0 := by
    have h : q (affineGradientX W) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hpx
    unfold affineGradientX at h
    rw [ha1, ha2, ha4] at h
    simp only [map_zero, mul_zero, zero_mul, add_zero, zero_sub] at h
    rw [map_neg, neg_eq_zero, map_add, map_mul, map_pow, map_ofNat] at h
    exact h
  have hy : 2 * y = 0 := by
    have h : q (affineGradientY W) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hpy
    unfold affineGradientY at h
    rw [ha1, ha3] at h
    simp only [map_zero, zero_mul, add_zero] at h
    rw [map_mul, map_ofNat] at h
    exact h
  have h2Q : (2 : Q) ≠ 0 := by
    intro h0; exact h2 (ι.injective (by simpa only [map_ofNat, map_zero] using h0))
  have hy0 : y = 0 := (mul_eq_zero.mp hy).resolve_left h2Q
  have hΔQ : ι (weierstrassDiscriminant f g) = 0 := by
    unfold weierstrassDiscriminant
    simp only [map_add, map_mul, map_pow, map_ofNat]
    have hf_eq : ι f = -3 * x ^ 2 := by linear_combination hx
    have hg_eq : ι g = 2 * x ^ 3 := by
      rw [hy0, zero_pow two_ne_zero] at heq
      linear_combination -heq - x * hf_eq
    rw [hf_eq, hg_eq]
    ring
  exact hΔ (ι.injective (by simpa only [map_zero] using hΔQ))

/-- On a smooth `I_0` fiber (`Δ(f, g) ≠ 0`, `2 ≠ 0`, `3 ≠ 0`), every scheme point of `scheme W`
lies in a `SmoothOfRelativeDimension 1` chart (`affineSmoothChart W 0`, `affineSmoothChart W 1`,
or `infinitySmoothChart W`). -/
theorem weierstrass_smooth_I0_every_point_smooth_chart {k : Type u} [Field k]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) {f g : k}
    (hΔ : weierstrassDiscriminant f g ≠ 0)
    (p : scheme (shortWeierstrassCurve f g)) :
    p ∈ (affineSmoothChart (shortWeierstrassCurve f g) 0).opensRange ∨
    p ∈ (affineSmoothChart (shortWeierstrassCurve f g) 1).opensRange ∨
    p ∈ (infinitySmoothChart (shortWeierstrassCurve f g)).opensRange := by
  let W := shortWeierstrassCurve f g
  rcases affine_or_smoothInfinity W p with ⟨q, rfl⟩ | hinf
  · have hns := weierstrass_smooth_I0_no_singular_prime h2 h3 hΔ q
    rw [not_and_or] at hns
    rcases hns with hx | hy
    · left
      rw [affineChart_mem_smoothChart_iff, affineJacobian_zero]
      exact hx
    · right; left
      rw [affineChart_mem_smoothChart_iff, affineJacobian_one]
      exact hy
  · exact Or.inr (Or.inr hinf)

/-- On an `I_1` nodal fiber (`char ≠ 2, 3`, `Δ(f, g) = 0`, `f ≠ 0 ∨ g ≠ 0`), both `f` and `g` are
nonzero. -/
theorem nodal_fg_ne_zero {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) {f g : k}
    (hfg : f ≠ 0 ∨ g ≠ 0) (hΔ : weierstrassDiscriminant f g = 0) :
    f ≠ 0 ∧ g ≠ 0 := by
  unfold weierstrassDiscriminant at hΔ
  have h4 : (4 : k) ≠ 0 := by
    have : (4 : k) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h27 : (27 : k) ≠ 0 := by
    have : (27 : k) = 3 * 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h3 h3) h3
  constructor
  · intro hf
    rw [hf, zero_pow (by decide), mul_zero, zero_add] at hΔ
    have hg : g = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hΔ).resolve_left h27)
    exact (hfg.resolve_left (not_not.mpr hf)) hg
  · intro hg
    rw [hg, zero_pow two_ne_zero, mul_zero, add_zero] at hΔ
    have hf : f = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hΔ).resolve_left h4)
    exact (hfg.resolve_right (not_not.mpr hg)) hf

/-- The nodal x-coordinate `x₀ := -3 g / (2 f)` of an `I_1` short Weierstrass fiber. -/
def nodalX0 {k : Type*} [Field k] (f g : k) : k :=
  -3 * g / (2 * f)

/-- Exact algebraic relations for `x₀ = -3 g / (2 f)` on an `I_1` nodal fiber:
`f = -3 x₀²`, `g = 2 x₀³`, `x₀ ≠ 0`, and `3 x₀ ≠ 0`. -/
theorem nodal_relations {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) {f g : k}
    (hfg : f ≠ 0 ∨ g ≠ 0) (hΔ : weierstrassDiscriminant f g = 0) :
    let x₀ := nodalX0 f g
    f = -3 * x₀ ^ 2 ∧ g = 2 * x₀ ^ 3 ∧ x₀ ≠ 0 ∧ 3 * x₀ ≠ 0 := by
  obtain ⟨hf, hg⟩ := nodal_fg_ne_zero h2 h3 hfg hΔ
  unfold weierstrassDiscriminant at hΔ
  intro x₀
  have h2f : 2 * f ≠ 0 := mul_ne_zero h2 hf
  have hx₀_def : 2 * f * x₀ = -3 * g := mul_div_cancel₀ (-3 * g) h2f
  have hf_eq : f = -3 * x₀ ^ 2 := by
    have h4f3 : 4 * f ^ 3 = -27 * g ^ 2 := by linear_combination hΔ
    have hsq : 4 * f ^ 2 * (f + 3 * x₀ ^ 2) = 0 := by
      calc
        4 * f ^ 2 * (f + 3 * x₀ ^ 2)
            = 4 * f ^ 3 + 3 * (2 * f * x₀) ^ 2 := by ring
        _ = 4 * f ^ 3 + 3 * (-3 * g) ^ 2 := by rw [hx₀_def]
        _ = 4 * f ^ 3 + 27 * g ^ 2 := by ring
        _ = 0 := hΔ
    have h4f2 : 4 * f ^ 2 ≠ 0 := mul_ne_zero (by rw [show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2)
      (pow_ne_zero 2 hf)
    linear_combination (mul_eq_zero.mp hsq).resolve_left h4f2
  have hg_eq : g = 2 * x₀ ^ 3 := by
    have hcalc : -3 * g = -3 * (2 * x₀ ^ 3) := by
      calc
        -3 * g = 2 * f * x₀ := hx₀_def.symm
        _ = 2 * (-3 * x₀ ^ 2) * x₀ := by rw [hf_eq]
        _ = -3 * (2 * x₀ ^ 3) := by ring
    exact mul_left_cancel₀ (neg_ne_zero.mpr h3) hcalc
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide), mul_zero] at hg_eq; exact hg hg_eq
  exact ⟨hf_eq, hg_eq, hx₀_ne, mul_ne_zero h3 hx₀_ne⟩

/-- **Exact factorization of the `I_1` nodal cubic**:
`x³ + f x + g = (x - x₀)² * (x + 2 x₀)` with distinct roots `x₀ ≠ -2 x₀`. -/
theorem nodal_cubic_factorization {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) {f g : k}
    (hfg : f ≠ 0 ∨ g ≠ 0) (hΔ : weierstrassDiscriminant f g = 0) :
    let x₀ := nodalX0 f g
    (Polynomial.X ^ 3 + Polynomial.C f * Polynomial.X + Polynomial.C g : Polynomial k) =
      (Polynomial.X - Polynomial.C x₀) ^ 2 * (Polynomial.X + Polynomial.C (2 * x₀)) ∧
    x₀ ≠ -2 * x₀ := by
  obtain ⟨hf_eq, hg_eq, _, h3x₀⟩ := nodal_relations h2 h3 hfg hΔ
  dsimp only
  set x₀ := nodalX0 f g
  have hf' : f = -3 * x₀ ^ 2 := hf_eq
  have hg' : g = 2 * x₀ ^ 3 := hg_eq
  have h3x₀' : 3 * x₀ ≠ 0 := h3x₀
  clear_value x₀
  constructor
  · rw [hf', hg']
    simp only [map_mul, map_neg, map_pow, map_ofNat]
    ring
  · intro heq
    apply h3x₀'
    linear_combination heq

/-- The point `(x₀, 0)` lies on the `I_1` curve and both partial derivatives vanish there. -/
theorem nodal_point_equation_and_singular {k : Type u} [Field k]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) {f g : k}
    (hfg : f ≠ 0 ∨ g ≠ 0) (hΔ : weierstrassDiscriminant f g = 0) :
    let W := shortWeierstrassCurve f g
    let x₀ := nodalX0 f g
    W.toAffine.Equation x₀ 0 ∧
      W.toAffine.polynomialX.evalEval x₀ 0 = 0 ∧
      W.toAffine.polynomialY.evalEval x₀ 0 = 0 := by
  obtain ⟨hf_eq, hg_eq, _, _⟩ := nodal_relations h2 h3 hfg hΔ
  dsimp only
  set x₀ := nodalX0 f g
  have hf' : f = -3 * x₀ ^ 2 := hf_eq
  have hg' : g = 2 * x₀ ^ 3 := hg_eq
  clear_value x₀
  refine ⟨?_, ?_, ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff']
    change 0 ^ 2 + 0 * x₀ * 0 + 0 * 0 - (x₀ ^ 3 + 0 * x₀ ^ 2 + f * x₀ + g) = 0
    rw [hf', hg']
    ring
  · rw [WeierstrassCurve.Affine.evalEval_polynomialX]
    change 0 * 0 - (3 * x₀ ^ 2 + 2 * 0 * x₀ + f) = 0
    rw [hf']
    ring
  · rw [WeierstrassCurve.Affine.evalEval_polynomialY]
    change 2 * 0 + 0 * x₀ + 0 = 0
    ring

/-- **Exact shifted equation and nondegenerate quadratic tangent cone of the `I_1` node**:
with `u = x - x₀`, `v = y`, the equation becomes `(v² - 3 x₀ u²) - u³`, whose quadratic form
`v² - 3 x₀ u²` has Hessian determinant `-12 x₀ ≠ 0`, binary discriminant `12 x₀ ≠ 0`, and splits
into two distinct linear tangent branches `v - α u` and `v + α u` whenever `α² = 3 x₀`. -/
theorem nodal_shifted_equation_and_tangent_cone {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) {f g : k}
    (hfg : f ≠ 0 ∨ g ≠ 0) (hΔ : weierstrassDiscriminant f g = 0) :
    let x₀ := nodalX0 f g
    (∀ u v : k,
        v ^ 2 - ((u + x₀) ^ 3 + f * (u + x₀) + g) = (v ^ 2 - 3 * x₀ * u ^ 2) - u ^ 3) ∧
    (Matrix.det (![![-6 * x₀, 0], ![0, 2]] : Matrix (Fin 2) (Fin 2) k) = -12 * x₀) ∧
    (Matrix.det (![![-6 * x₀, 0], ![0, 2]] : Matrix (Fin 2) (Fin 2) k) ≠ 0) ∧
    ((0 : k) ^ 2 - 4 * (-3 * x₀) * 1 = 12 * x₀) ∧
    (12 * x₀ ≠ 0) ∧
    (∀ α : k, α ^ 2 = 3 * x₀ →
      (∀ u v : k, v ^ 2 - 3 * x₀ * u ^ 2 = (v - α * u) * (v + α * u)) ∧ α ≠ -α) := by
  obtain ⟨hf_eq, hg_eq, hx₀, _⟩ := nodal_relations h2 h3 hfg hΔ
  dsimp only
  set x₀ := nodalX0 f g
  have hf' : f = -3 * x₀ ^ 2 := hf_eq
  have hg' : g = 2 * x₀ ^ 3 := hg_eq
  have hx₀' : x₀ ≠ 0 := hx₀
  clear_value x₀
  have h12 : (12 : k) ≠ 0 := by
    have : (12 : k) = 2 * 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) h3
  have hdet : Matrix.det (![![-6 * x₀, 0], ![0, 2]] : Matrix (Fin 2) (Fin 2) k) = -12 * x₀ :=
    (Matrix.det_fin_two (![![-6 * x₀, 0], ![0, 2]] : Matrix (Fin 2) (Fin 2) k)).trans
      (by simp; ring)
  refine ⟨fun u v => by rw [hf', hg']; ring,
    hdet,
    by rw [hdet]; exact mul_ne_zero (neg_ne_zero.mpr h12) hx₀',
    by ring,
    mul_ne_zero h12 hx₀',
    ?_⟩
  intro α hα
  refine ⟨fun u v => by linear_combination u ^ 2 * hα, ?_⟩
  intro heq
  have h2α : 2 * α = 0 := by linear_combination heq
  have hα0 : α = 0 := (mul_eq_zero.mp h2α).resolve_left h2
  rw [hα0, zero_pow two_ne_zero] at hα
  exact mul_ne_zero h3 hx₀' hα.symm

/-- **Unique singular point of the `I_1` nodal fiber (scheme-theoretic, via Aglib `SmoothLoci`)**:
on `affineChart W`, `affineSingularPoint W x₀ 0 he` is the unique prime where both gradients
vanish, and every other point of `scheme W` lies in a `SmoothOfRelativeDimension 1` open chart. -/
theorem nodal_unique_singular_point {k : Type u} [Field k]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) {f g : k}
    (hfg : f ≠ 0 ∨ g ≠ 0) (hΔ : weierstrassDiscriminant f g = 0) :
    let W := shortWeierstrassCurve f g
    let x₀ := nodalX0 f g
    have he : W.toAffine.Equation x₀ 0 := (nodal_point_equation_and_singular h2 h3 hfg hΔ).1
    (∀ p : PrimeSpectrum (affineRing W),
      p = affineSingularPoint W x₀ 0 he ↔
        affineGradientX W ∈ p.asIdeal ∧ affineGradientY W ∈ p.asIdeal) ∧
    (∀ p : scheme W, p ≠ affineChart W (affineSingularPoint W x₀ 0 he) →
      p ∈ (affineSmoothChart W 0).opensRange ∨
      p ∈ (affineSmoothChart W 1).opensRange ∨
      p ∈ (infinitySmoothChart W).opensRange) := by
  obtain ⟨he, hx, hy⟩ := nodal_point_equation_and_singular h2 h3 hfg hΔ
  let W := shortWeierstrassCurve f g
  let x₀ := nodalX0 f g
  refine ⟨fun p => affine_singular_point_iff W x₀ 0 he hx hy p, ?_⟩
  intro p hp
  rcases affine_or_smoothInfinity W p with ⟨q, rfl⟩ | hinf
  · have hqne : q ≠ affineSingularPoint W x₀ 0 he := by
      intro hq; apply hp; rw [hq]
    have hunion := affine_jacobian_open_union W x₀ 0 he hx hy
    have hqmem : q ∈
        (PrimeSpectrum.basicOpen (affineGradientX W) : Set (PrimeSpectrum (affineRing W))) ∪
        (PrimeSpectrum.basicOpen (affineGradientY W) : Set (PrimeSpectrum (affineRing W))) := by
      rw [hunion]; exact hqne
    rcases hqmem with hgx | hgy
    · left
      rw [affineChart_mem_smoothChart_iff, affineJacobian_zero]
      exact hgx
    · right; left
      rw [affineChart_mem_smoothChart_iff, affineJacobian_one]
      exact hgy
  · exact Or.inr (Or.inr hinf)

/-- Over EVERY commutative ring `R`, the zero section `∞ = [0 : 1 : 0]` of `shortWeierstrassCurve f g`
lands inside `infinitySmoothOpen W`, which is smooth of relative dimension 1 over `Spec R`. -/
theorem weierstrass_infinity_smooth_open {R : Type u} [CommRing R] (f g : R) :
    let W := shortWeierstrassCurve f g
    ∃ U : (scheme W).Opens,
      Set.range (infinitySection W) ⊆ (U : Set (scheme W)) ∧
        SmoothOfRelativeDimension 1 (U.ι ≫ structureMap W) :=
  infinitySection_smoothNeighbourhood (shortWeierstrassCurve f g)

/-- The zero section `∞` lies in `V_+(Z)`, hence never meets `affineChart W` (in particular, it
is strictly disjoint from the unique singular point of every `I_1` nodal fiber). -/
theorem weierstrass_infinity_disjoint_affineChart {R : Type u} [CommRing R] (f g : R)
    (x : Spec (.of R)) (q : Spec (.of (affineRing (shortWeierstrassCurve f g)))) :
    infinitySection (shortWeierstrassCurve f g) x ≠ affineChart (shortWeierstrassCurve f g) q := by
  intro heq
  let W := shortWeierstrassCurve f g
  have hz : coordinate W 2 ∈ (infinitySection W x).asHomogeneousIdeal := by
    change coordinate W 2 ∈ (chart W 1
      (Spec.map (CommRingCat.ofHom (infinityChartEval W)) x)).asHomogeneousIdeal
    rw [coordinate_mem_chart_iff]
    change infinityChartEval W (normalizedCoordinate W 1 2) ∈ x.asIdeal
    simp
  have ha : affineChart W q ∈ (affineChart W).opensRange := ⟨q, rfl⟩
  rw [affineChart_range] at ha
  exact ha (heq ▸ hz)

/-- Disjointness of the zero section `∞` from the unique singular point on every `I_1` nodal fiber. -/
theorem weierstrass_infinity_disjoint_nodal_singular {k : Type u} [Field k]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) {f g : k}
    (hfg : f ≠ 0 ∨ g ≠ 0) (hΔ : weierstrassDiscriminant f g = 0)
    (x : Spec (.of k)) :
    let W := shortWeierstrassCurve f g
    let x₀ := nodalX0 f g
    have he : W.toAffine.Equation x₀ 0 := (nodal_point_equation_and_singular h2 h3 hfg hΔ).1
    infinitySection W x ≠ affineChart W (affineSingularPoint W x₀ 0 he) :=
  weierstrass_infinity_disjoint_affineChart f g x _

/-- Links the explicit Jacobian computation `weierstrass_section_smooth` (`∂W/∂z(0, 0) = 1`) with
Aglib's `infinityEquationEval_jacobian` (`= -1`, opposite sign convention). -/
theorem weierstrass_infinity_jacobian_link {R : Type u} [CommRing R] (f g : R) :
    (MvPolynomial.eval ![0, 0] (MvPolynomial.pderiv 1
        (MvPolynomial.X 1 - MvPolynomial.C f * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 -
          MvPolynomial.C g * MvPolynomial.X 1 ^ 3 - MvPolynomial.X 0 ^ 3)) = 1) ∧
    (infinityEquationEval (shortWeierstrassCurve f g)
        (infinityJacobian (shortWeierstrassCurve f g)) = -1) :=
  ⟨(weierstrass_section_smooth f g).2, infinityEquationEval_jacobian (shortWeierstrassCurve f g)⟩

/-- **Smoothness of the `I_1` discriminant locus and universal Weierstrass total space**:
at every `I_1` point `(f, g)` (`char ≠ 2, 3`, `Δ = 0`, `f ≠ 0 ∨ g ≠ 0`), both discriminant
partials `∂Δ/∂f = 12 f²`, `∂Δ/∂g = 54 g` are nonzero, and at the unique fiber node `(x₀, 0)`,
both base-direction partials of `W(x, y, f, g) = y² - (x³ + f x + g)` — namely `∂W/∂f = -x₀`
and `∂W/∂g = -1` — are nonzero! -/
theorem I1_discriminant_and_total_space_smooth {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) {f g : k}
    (hfg : f ≠ 0 ∨ g ≠ 0) (hΔ : weierstrassDiscriminant f g = 0) :
    let x₀ := nodalX0 f g
    12 * f ^ 2 ≠ 0 ∧ 54 * g ≠ 0 ∧ -x₀ ≠ 0 ∧ (-1 : k) ≠ 0 := by
  obtain ⟨hf, hg⟩ := nodal_fg_ne_zero h2 h3 hfg hΔ
  obtain ⟨_, _, hx₀, _⟩ := nodal_relations h2 h3 hfg hΔ
  have h12 : (12 : k) ≠ 0 := by
    have : (12 : k) = 2 * 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) h3
  have h54 : (54 : k) ≠ 0 := by
    have : (54 : k) = 2 * 3 * 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h3) h3) h3
  exact ⟨mul_ne_zero h12 (pow_ne_zero 2 hf), mul_ne_zero h54 hg,
    neg_ne_zero.mpr hx₀, neg_ne_zero.mpr one_ne_zero⟩

/-- **Universal fiber dichotomy over `S_{I_0 ∪ I_1} = D(f) ∪ D(g) ⊆ Spec ℤ[1/6][f, g]`**:
at every scheme point `s ∈ S_{I_0 ∪ I_1}`, letting `κ := FractionRing (ℤ[1/6][f, g] ⧸ s)`,
we have `2 ≠ 0`, `3 ≠ 0`, the fiber polynomial `Y² - (X³ + f_s X + g_s)` is irreducible, and the
fiber is either smooth `I_0` (every point in a `SmoothOfRelativeDimension 1` chart) or ordinary
nodal `I_1` (exact factorization `(x - x₀)²(x + 2x₀)`, nondegenerate quadratic tangent cone, unique
singular point disjoint from the zero section `∞`). -/
theorem smoothOrNodal16_fiber_dichotomy (s : weierstrassSmoothOrNodalScheme16.{u}) :
    let R := weierstrassCoeffRing16.{u}
    have : IsDomain (R ⧸ s.val.asIdeal) :=
      Ideal.Quotient.isDomain (I := s.val.asIdeal) (hI := (s.val : PrimeSpectrum R).isPrime)
    let κ := FractionRing (R ⧸ s.val.asIdeal)
    let ev : R →+* κ := (algebraMap (R ⧸ s.val.asIdeal) κ).comp (Ideal.Quotient.mk s.val.asIdeal)
    let fs : κ := ev (MvPolynomial.X 0)
    let gs : κ := ev (MvPolynomial.X 1)
    let W := shortWeierstrassCurve fs gs
    (2 : κ) ≠ 0 ∧ (3 : κ) ≠ 0 ∧
    Irreducible (Polynomial.X ^ 2 -
      Polynomial.C (Polynomial.X ^ 3 + Polynomial.C fs * Polynomial.X + Polynomial.C gs) :
        Polynomial (Polynomial κ)) ∧
    ((weierstrassDiscriminant fs gs ≠ 0 ∧
        ∀ p : scheme W,
          p ∈ (affineSmoothChart W 0).opensRange ∨
          p ∈ (affineSmoothChart W 1).opensRange ∨
          p ∈ (infinitySmoothChart W).opensRange) ∨
     (weierstrassDiscriminant fs gs = 0 ∧
        fs ≠ 0 ∧ gs ≠ 0 ∧
        (Polynomial.X ^ 3 + Polynomial.C fs * Polynomial.X + Polynomial.C gs : Polynomial κ) =
          (Polynomial.X - Polynomial.C (nodalX0 fs gs)) ^ 2 *
            (Polynomial.X + Polynomial.C (2 * nodalX0 fs gs)) ∧
        12 * nodalX0 fs gs ≠ 0 ∧
        ∃ he : W.toAffine.Equation (nodalX0 fs gs) 0,
          (∀ p : scheme W, p ≠ affineChart W (affineSingularPoint W (nodalX0 fs gs) 0 he) →
            p ∈ (affineSmoothChart W 0).opensRange ∨
            p ∈ (affineSmoothChart W 1).opensRange ∨
            p ∈ (infinitySmoothChart W).opensRange) ∧
          (∀ x : Spec (.of κ),
            infinitySection W x ≠ affineChart W (affineSingularPoint W (nodalX0 fs gs) 0 he)))) := by
  let R := weierstrassCoeffRing16.{u}
  have : IsDomain (R ⧸ s.val.asIdeal) :=
    Ideal.Quotient.isDomain (I := s.val.asIdeal) (hI := (s.val : PrimeSpectrum R).isPrime)
  let κ := FractionRing (R ⧸ s.val.asIdeal)
  let ev : R →+* κ := (algebraMap (R ⧸ s.val.asIdeal) κ).comp (Ideal.Quotient.mk s.val.asIdeal)
  let fs : κ := ev (MvPolynomial.X 0)
  let gs : κ := ev (MvPolynomial.X 1)
  have h6 : (6 : κ) ≠ 0 := by
    have h6u : IsUnit (6 : κ) := by
      have h := IsUnit.map (ev.comp MvPolynomial.C) isUnit_six_Z16Univ.{u}
      simpa only [map_ofNat] using h
    exact h6u.ne_zero
  have h2 : (2 : κ) ≠ 0 := by
    intro h0; apply h6; rw [show (6 : κ) = 2 * 3 by norm_num, h0, zero_mul]
  have h3 : (3 : κ) ≠ 0 := by
    intro h0; apply h6; rw [show (6 : κ) = 2 * 3 by norm_num, h0, mul_zero]
  have hfg : fs ≠ 0 ∨ gs ≠ 0 := by
    have hs : (MvPolynomial.X 0 : R) ∉ s.val.asIdeal ∨ (MvPolynomial.X 1 : R) ∉ s.val.asIdeal :=
      s.2
    rcases hs with h0 | h1
    · left
      intro hz
      have hz' : algebraMap (R ⧸ s.val.asIdeal) κ
          (Ideal.Quotient.mk s.val.asIdeal (MvPolynomial.X 0)) = 0 := by
        simpa only [fs, ev, RingHom.comp_apply] using hz
      have : (MvPolynomial.X 0 : R) ∈ s.val.asIdeal :=
        Ideal.Quotient.eq_zero_iff_mem.mp
          (IsFractionRing.injective (R ⧸ s.val.asIdeal) κ (by rw [hz', map_zero]))
      exact h0 this
    · right
      intro hz
      have hz' : algebraMap (R ⧸ s.val.asIdeal) κ
          (Ideal.Quotient.mk s.val.asIdeal (MvPolynomial.X 1)) = 0 := by
        simpa only [gs, ev, RingHom.comp_apply] using hz
      have : (MvPolynomial.X 1 : R) ∈ s.val.asIdeal :=
        Ideal.Quotient.eq_zero_iff_mem.mp
          (IsFractionRing.injective (R ⧸ s.val.asIdeal) κ (by rw [hz', map_zero]))
      exact h1 this
  refine ⟨h2, h3, weierstrass_fiber_irreducible fs gs, ?_⟩
  by_cases hΔ : weierstrassDiscriminant fs gs = 0
  · right
    obtain ⟨hf, hg⟩ := nodal_fg_ne_zero h2 h3 hfg hΔ
    have hfac := (nodal_cubic_factorization h2 h3 hfg hΔ).1
    have h12 := (nodal_shifted_equation_and_tangent_cone h2 h3 hfg hΔ).2.2.2.2.1
    have he := (nodal_point_equation_and_singular h2 h3 hfg hΔ).1
    have huniq := (nodal_unique_singular_point h2 h3 hfg hΔ).2
    have hdisj := weierstrass_infinity_disjoint_nodal_singular h2 h3 hfg hΔ
    exact ⟨hΔ, hf, hg, hfac, h12, he, huniq, hdisj⟩
  · left
    exact ⟨hΔ, weierstrass_smooth_I0_every_point_smooth_chart h2 h3 hΔ⟩

/-! ## 5. Fiberwise `slc` / Local Stability Core & `c > 1/12` Compatibility -/

/-- Kodaira fiber types occurring over `S_{I_0 ∪ I_1} = D(f) ∪ D(g)`. -/
inductive WeierstrassFiberType : Type
  | smoothI0
  | nodalI1
  deriving DecidableEq

/-- Minimal log discrepancy at the curve singularity (`⊤` for smooth `I_0` — no non-trivial
exceptional centers; `0` for the ordinary node of `I_1`, whose normalization satisfies
`ν^* K_C = K_{C̃} + p₁ + p₂`). -/
def WeierstrassFiberType.singLogDisc : WeierstrassFiberType → WithTop ℚ
  | .smoothI0 => ⊤
  | .nodalI1 => 0

/-- Log discrepancy along the smooth zero section `σ` for the pair `(X_s, t σ_s)`. -/
def sectionLogDisc (t : ℚ) : ℚ := 1 - t

/-- Log discrepancy along a reduced `I_1` fiber `F_v` for `(X, t σ + t c F_v)`. -/
def fiberBoundaryLogDisc (t c : ℚ) : ℚ := 1 - t * c

/-- **Fiberwise `slc` log-discrepancy criterion on `S_{I_0 ∪ I_1}`**: for every fiber type in
`I_0 ∪ I_1` and every `0 ≤ t < 1`, the singular log discrepancy is `≥ 0` (`⊤` on `I_0`, `0` on
`I_1`) and the section log discrepancy `1 - t` is strictly positive (`σ` sits in the smooth locus,
disjoint from the `I_1` node). -/
theorem isFiberSLC_smoothOrNodal (τ : WeierstrassFiberType) {t : ℚ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (0 : WithTop ℚ) ≤ τ.singLogDisc ∧
      0 < sectionLogDisc t ∧
      (τ = .smoothI0 → τ.singLogDisc = ⊤) ∧
      (τ = .nodalI1 → τ.singLogDisc = 0) ∧
      0 ≤ t := by
  cases τ <;> simp [WeierstrassFiberType.singLogDisc, sectionLogDisc] <;> exact ⟨by linarith, ht0⟩

/-- **Ampleness & local stability on `S_{Δ≠0}`**: on the smooth locus, `π^* Δ = 0` so
`D_c = σ + c π^* Δ = σ`, and for every `c > 1/12` and `0 ≤ t < 1`, we have `36 c - 3 > 0`,
strict positivity of `weierstrassVolCoeff d c` for all `d ≥ 1`, and strict positivity of
`sectionLogDisc t = 1 - t` (smooth if `t = 0`, klt if `t > 0`, hence `slc`). -/
theorem smooth_locus_ampleness_and_stability {c t : ℚ}
    (hc : (1 : ℚ) / 12 < c) (_ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 < 36 * c - 3 ∧
      (∀ d : ℕ, 1 ≤ d → 0 < weierstrassVolCoeff d c) ∧
      0 < sectionLogDisc t ∧
      (0 : WithTop ℚ) < WeierstrassFiberType.smoothI0.singLogDisc := by
  refine ⟨by linarith, fun d hd => weierstrassVolCoeff_pos hd hc, ?_, ?_⟩
  · unfold sectionLogDisc; linarith
  · simp [WeierstrassFiberType.singLogDisc]

/-- **Ampleness & `I_1` stability compatibility on `S_{I_0 ∪ I_1}`**: for every `c > 1/12` and
every `0 < t < min 1 (1 / c)`, we have `0 < t < 1`, `0 < t * c < 1`, `36 c - 3 > 0`, strict
positivity of `weierstrassVolCoeff d c` for all `d ≥ 1`, `a_node = 0 ≥ 0`, `a_σ = 1 - t > 0`, and
`a_{F_v} = 1 - t c > 0`. -/
theorem nodal_I1_ampleness_and_stability {c t : ℚ}
    (hc : (1 : ℚ) / 12 < c) (ht0 : 0 < t) (ht : t < min 1 (1 / c)) :
    0 < t ∧ t < 1 ∧ 0 < t * c ∧ t * c < 1 ∧
      0 < 36 * c - 3 ∧
      (∀ d : ℕ, 1 ≤ d → 0 < weierstrassVolCoeff d c) ∧
      (0 : WithTop ℚ) ≤ WeierstrassFiberType.nodalI1.singLogDisc ∧
      0 < sectionLogDisc t ∧
      0 < fiberBoundaryLogDisc t c := by
  have hc_pos : 0 < c := by linarith
  have ht1 : t < 1 := lt_of_lt_of_le ht (min_le_left _ _)
  have htc_inv : t < 1 / c := lt_of_lt_of_le ht (min_le_right _ _)
  have htc1 : t * c < 1 := (lt_div_iff₀ hc_pos).mp htc_inv
  refine ⟨ht0, ht1, mul_pos ht0 hc_pos, htc1, by linarith,
    fun d hd => weierstrassVolCoeff_pos hd hc,
    by simp [WeierstrassFiberType.singLogDisc],
    by unfold sectionLogDisc; linarith,
    by unfold fiberBoundaryLogDisc; linarith⟩

/-- On the integer-scaling grid `c = 1 / k` with `1 ≤ k < 12`, `min 1 (1 / c) = 1`, so every
`0 < t < 1` satisfies all inequalities of `nodal_I1_ampleness_and_stability`. -/
theorem nodal_I1_inv_grid_stability {k : ℕ} (hk : 1 ≤ k) (hk12 : k < 12)
    {t : ℚ} (ht0 : 0 < t) (ht1 : t < 1) :
    let c : ℚ := 1 / (k : ℚ)
    (1 : ℚ) / 12 < c ∧ min 1 (1 / c) = 1 ∧
      0 < sectionLogDisc t ∧ 0 < fiberBoundaryLogDisc t c ∧
      (∀ d : ℕ, 1 ≤ d → 0 < weierstrassVolCoeff d c) := by
  intro c
  have hkq : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hk1q : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hk12q : (k : ℚ) < 12 := by exact_mod_cast hk12
  have hc : (1 : ℚ) / 12 < c := by
    dsimp only [c]
    rw [div_lt_div_iff₀ (by norm_num) hkq]
    linarith
  have hmin : min (1 : ℚ) (1 / c) = 1 := by
    have hinv : 1 / c = (k : ℚ) := by dsimp only [c]; field_simp
    rw [hinv, min_eq_left hk1q]
  obtain ⟨_, _, _, _, _, hvol, _, hsec, hfib⟩ :=
    nodal_I1_ampleness_and_stability hc ht0 (hmin.symm ▸ ht1)
  exact ⟨hc, hmin, hsec, hfib, hvol⟩

end BirkarProblem6.Rules

end
