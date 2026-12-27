import Mathlib
import Aglib.AlgebraicGeometry.EllipticCurve.Weierstrass.Projective
import Aglib.AlgebraicGeometry.EllipticCurve.Weierstrass.InfinityChart
import Aglib.AlgebraicGeometry.EllipticCurve.Weierstrass.SmoothLoci
import Aglib.AlgebraicGeometry.Modules.Differentials.Relative.Basic
import Aglib.AlgebraicGeometry.Modules.Differentials.Relative.Affine
import Aglib.AlgebraicGeometry.Modules.Differentials.Relative.SmoothRank
import Aglib.RingTheory.Kaehler.StandardSmooth
import Aglib.AlgebraicGeometry.Modules.QuasiCoherent.Affine.Free
import Aglib.AlgebraicGeometry.Modules.ExteriorPower.Restriction
import Aglib.AlgebraicGeometry.Modules.ExteriorPower.LocallyFree
import Aglib.AlgebraicGeometry.Modules.ExteriorPower.Affine
import Aglib.AlgebraicGeometry.Modules.Invertible.Basic
import Aglib.AlgebraicGeometry.Modules.Invertible.Dual
import Aglib.AlgebraicGeometry.Modules.Invertible.Gluing
import Aglib.AlgebraicGeometry.Modules.Invertible.Gluing.Frames
import Aglib.AlgebraicGeometry.Modules.Invertible.Gluing.Cohomologous
import BirkarProblem6.StringTheory.WeierstrassRelativeStructure

/-!
# Gluing the chart trivializations of the relative canonical sheaf (`ω_{X/B} ≅ O_X`, §4 boundary)

`WeierstrassRelativeStructure.lean` proves the relative canonical triviality `ω_{X/B} ≅ O_X`
(`smoothChart_omega_iso_unit`, Picard form `smoothChart_relativeCanonical_classOf_eq_zero`) **on
the single smooth infinity chart** `Spec (infinitySmoothRing W)` of Aglib's projective Weierstrass
model `scheme W = Proj (grading W)` over `Spec R`. This module advances the §4 boundary from that
one chart to the **cover-level / global** statement.

## What is proved here

* **The chart-frame gluing principle for a rank-one sheaf.** Let `X` be a scheme, `U : ι → X.Opens`
an open cover with `⨆ i, U i = ⊤`, `M : X.Modules` a module sheaf, and
`e i : M|_{U i} ≅ O_{U i}` local trivializations. The frames `e i` determine the *intrinsic*
transition units `transitionUnitOn` of `Aglib` (`LocalFrames.cocycle U M e : UnitCocycle U`).
`iso_unit_of_chartFrame_coboundary` proves: if those transition units are a **Čech coboundary**
(`UnitCocycle.Cohomologous 1 (LocalFrames.cocycle U M e) s` for units `s i ∈ Γ(X, U i)ˣ`, i.e.
`c_{ij} · s_j = s_i` on every overlap `U i ⊓ U j`), then `M ≅ O_X` globally. This is the exact
gluing-consistency statement requested for the chart isomorphisms: the chart trivializations are
compatible on overlaps precisely when the transition 1-cocycle is null-cohomologous.
`classOf_eq_zero_of_chartFrame_coboundary` is the Picard-group form (`classOf X L = 0`), and
`classOf_eq_zero_of_chartFrame_one` the special case in which all transition units are already
`1`.

* **The smooth affine charts of the Weierstrass model carry the same triviality.** The projective
Weierstrass model has two further affine charts that are standard smooth of relative dimension
one over `Spec R` and **contain the singular fibres' complement**: the Jacobian localizations
`affineSmoothRing W i = Localization.Away (affineJacobian W i)`, `i : Fin 2`
(`affineSmoothRing_standardSmooth`). `affineSmoothChart_omega_iso_unit` proves
`ω_{X/B} ≅ O_X` on each of them (the exact analogue of `smoothChart_omega_iso_unit`), and
`affineSmoothChart_relativeCanonical_classOf_eq_zero` gives the Picard form. Together with the
infinity chart of `WeierstrassRelativeStructure.lean` this covers **three** smooth charts of the
model.

* **The chart cover.** `RelativeCanonicalChart` indexes the three charts
(`affineZero`, `affineOne`, `infinity`), `relativeCanonicalChartOpen` is the corresponding family
of opens of `scheme W`, and `mem_relativeCanonicalChartOpen_or_affineSingular` records that every
point of `scheme W` either lies in one of these three smooth charts or is a point of the affine
chart where **both** affine partial derivatives vanish (`affineJacobian W 0` and
`affineJacobian W 1` in the prime), i.e. a point of the singular locus of the affine plane cubic.
The literal zero section is entirely inside the cover
(`infinitySection_mem_relativeCanonicalChartOpen`).

* **The Weierstrass-level global statements.**
`weierstrass_relativeCanonical_iso_unit_of_chartCoboundary` and
`weierstrass_relativeCanonical_classOf_eq_zero_of_chartCoboundary` instantiate the gluing
principle for `X = scheme W` and `M = ⋀¹ Ω_{X/Spec R}` on the three-chart family: given the chart
frames `e c : ω_X|_{U c} ≅ O_{U c}` and units `s c` whose ratio is the transition cocycle, the
relative canonical sheaf of the Weierstrass model is **globally** trivial and its Picard class is
`0`.

## Honest scope note (what is *not* proved here)

1. `ω_{X/B} = ⋀¹ Ω_{X/Spec R}` is **not** locally rank one on all of `scheme W`: at a singular
   point of a singular fibre `Ω` has rank `2` (or is not free), so a global triviality statement
   must be made on the **smooth open subscheme**. The cover condition `⨆ c, U c = ⊤` is therefore
   stated as a hypothesis of the two Weierstrass-level theorems; it holds on the open subscheme
   cut out by the three charts and fails for the total space (the missing piece is exactly the
   affine singular locus of `mem_relativeCanonicalChartOpen_or_affineSingular`), and
   `IsLocallyRankOne (scheme W) ω` is likewise carried as an explicit hypothesis
   (`hM`/`hM'`) rather than proved. Passing to the open subscheme `U.toScheme` and pulling the
   chart frames back along `U.ι` (`Aglib`'s `Opens.opensRestrict`,
   `Differentials.Relative.Restriction.relativeDifferentialPullbackOpenSquareIso`) is the mechanical
   step left to a follow-up module.
2. The chart frames `e c` themselves are **not** assembled here from the chart-level isomorphisms
   `smoothChart_omega_iso_unit` / `affineSmoothChart_omega_iso_unit`. Doing so needs the
   restriction comparisons `moduleExteriorPowerRestrictionIso`,
   `relativeDifferentialRestrictIso` and `LocalFrames.overFrameOfChart` for the open immersions
   `infinitySmoothChart W` and `affineSmoothChart W i`; both sides are available in `Aglib` at the
   pinned revision, but their assembly is a separate, purely mechanical iso chase which is not
   claimed here.
3. The **explicit** coboundary units `s c` are not computed. Classically the trivializing global
   1-form is the invariant differential `dx / (2y + a₁x + a₃)` (a unit multiple of `dY` on the
   chart `affineJacobian W 0 ≠ 0`, of `dX` on `affineJacobian W 1 ≠ 0`, and expressed in the
   infinity coordinate `du` / `dv` through `infinityEquation_relation`), so the transition units are
   the unit ratios of partial derivatives; verifying that Čech identity in Lean — the polynomial
   relations inside `Localization.Away (infinityJacobian W)` and the two `affineSmoothRing`s — is
   the remaining analytic content. Until it is supplied, the triviality statements of this module
   are honest *conditionals*: triviality follows from the gluing datum, and the gluing datum's
   existence reduces to that single Čech computation.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.Differentials
open AlgebraicGeometry.Scheme.Modules.Invertible
open WeierstrassCurve.Projective

universe u

namespace BirkarProblem6.StringTheory

variable {R : Type u} [CommRing R]

/-! ## 1. The chart-frame gluing principle for a rank-one module sheaf -/

section ChartFrameGluing

variable {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens}

/-- **Gluing chart trivializations of a rank-one module sheaf.** On a scheme `X` with an open
cover `U : ι → X.Opens` whose union is everything, a module sheaf `M` with local trivializations
`e i : M|_{U i} ≅ O_{U i}` is globally trivial as soon as the intrinsic chart transition units
`c_{ij}` of `Aglib`'s `LocalFrames.cocycle` are a Čech coboundary, i.e. as soon as there are units
`s i ∈ Γ(X, U i)ˣ` with `c_{ij} · s_j = s_i` on every overlap `U i ⊓ U j`. -/
theorem iso_unit_of_chartFrame_coboundary (hU : iSup U = ⊤) (M : X.Modules)
    (e : ∀ i, M.over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i)))
    (s : ∀ i, (Γ(X, U i))ˣ)
    (h : UnitCocycle.Cohomologous (1 : UnitCocycle U) (LocalFrames.cocycle U M e) s) :
    Nonempty (M ≅ SheafOfModules.unit X.ringCatSheaf) :=
  ⟨(LocalFrames.sheafIso U M e hU).symm ≪≫
    (UnitCocycle.sheafIsoOfCohomologous hU h).symm ≪≫ UnitCocycle.oneSheafIso hU⟩

/-- **Picard-group form of the chart gluing principle.** A line bundle `L` on `X` whose chart
frames `e i : L|_{U i} ≅ O_{U i}` have coboundary transition units has class `0` in
`PicardGroup X`. -/
theorem classOf_eq_zero_of_chartFrame_coboundary (hU : iSup U = ⊤) (L : LineBundle X)
    (e : ∀ i, L.val.over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i)))
    (s : ∀ i, (Γ(X, U i))ˣ)
    (h : UnitCocycle.Cohomologous (1 : UnitCocycle U) (LocalFrames.cocycle U L.val e) s) :
    classOf X L = 0 := by
  obtain ⟨eM⟩ := iso_unit_of_chartFrame_coboundary hU L.val e s h
  exact classOf_eq_zero_of_iso_unit L eM

/-- Special case of the chart gluing principle: if all chart transition units are already `1`
(the chart trivializations agree literally on overlaps), the glued line bundle is trivial. -/
theorem classOf_eq_zero_of_chartFrame_one (hU : iSup U = ⊤) (L : LineBundle X)
    (e : ∀ i, L.val.over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i)))
    (h : ∀ i j, (LocalFrames.cocycle U L.val e).transition i j = 1) :
    classOf X L = 0 := by
  refine classOf_eq_zero_of_chartFrame_coboundary hU L e (fun _ => 1) ?_
  intro i j
  apply Units.ext
  simp [h i j]

end ChartFrameGluing

/-! ## 2. The smooth chart cover of the projective Weierstrass model -/

/-- The three smooth affine charts of the projective Weierstrass model `scheme W`: the two
Jacobian localizations `affineSmoothRing W i` (`i : Fin 2`) of the affine chart ring, and the
smooth infinity chart `infinitySmoothRing W` of `WeierstrassRelativeStructure`. -/
inductive RelativeCanonicalChart where
  | affineZero
  | affineOne
  | infinity

/-- The open of `scheme W` cut out by each smooth chart. -/
def relativeCanonicalChartOpen (W : WeierstrassCurve R) :
    RelativeCanonicalChart → (scheme W).Opens
  | .affineZero => (affineSmoothChart W 0).opensRange
  | .affineOne => (affineSmoothChart W 1).opensRange
  | .infinity => (infinitySmoothChart W).opensRange

/-- Universe-lifted index type of the chart cover. `Aglib`'s unit cocycles over a scheme in
`Type u` are indexed by a type in `Type u` (the same convention as
`AlgebraicGeometry.ProjectiveSpace.coordinateUnitCocycle` with its `ULift.{u} (Fin _)` index), so
the three-chart family is indexed by `ULift.{u} RelativeCanonicalChart`. -/
abbrev RelativeCanonicalChartIdx : Type u := ULift.{u} RelativeCanonicalChart

/-- The three smooth charts of the Weierstrass model, as a family of opens of `scheme W` indexed
in `Type u` so that it can carry `Aglib` unit cocycles. The index universe is pinned to `u`
explicitly as `RelativeCanonicalChartIdx.{u}`: `Aglib`'s `UnitCocycle`/`LocalFrames` lemmas are
stated for `{X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens}`, so the cover must live in `Type u`
and not in a free universe level. -/
def relativeCanonicalChartCover (W : WeierstrassCurve R) :
    RelativeCanonicalChartIdx.{u} → (scheme W).Opens :=
  fun c => relativeCanonicalChartOpen W c.down

/-- The infinity member of the chart cover is Aglib's `infinitySmoothOpen`. -/
theorem relativeCanonicalChartOpen_infinity (W : WeierstrassCurve R) :
    relativeCanonicalChartOpen W .infinity = infinitySmoothOpen W := rfl

/-- The `i`-th smooth affine Jacobian chart `Spec (affineSmoothRing W i)` of the Weierstrass
model, as a scheme. -/
abbrev affineSmoothChartW (W : WeierstrassCurve R) (i : Fin 2) : Scheme.{u} :=
  Spec (CommRingCat.of (affineSmoothRing W i))

/-- The structure morphism of the `i`-th smooth affine Jacobian chart down to `Spec R`. -/
abbrev affineSmoothChartMap (W : WeierstrassCurve R) (i : Fin 2) :
    affineSmoothChartW W i ⟶ Spec (CommRingCat.of R) :=
  affineSmoothChart W i ≫ structureMap W

/-- Each smooth affine Jacobian chart of the Weierstrass model is smooth of relative dimension
one over `Spec R`. -/
theorem affineSmoothChartMap_smoothOne (W : WeierstrassCurve R) (i : Fin 2) :
    SmoothOfRelativeDimension 1 (affineSmoothChartMap W i) :=
  inferInstance

/-- On `Spec (affineSmoothRing W i)` with the structure map induced by `algebraMap R _`, the
relative differential sheaf `Ω¹` is the free sheaf on `ULift (Fin 1)`. -/
noncomputable def affineSmoothChart_omegaFreeIsoSpec (W : WeierstrassCurve R) (i : Fin 2) :
    SheafOfModules.free (R := (affineSmoothChartW W i).ringCatSheaf)
        (ULift.{u} (Fin 1)) ≅
      relativeDifferentialSheaf
        (Spec.map (CommRingCat.ofHom (algebraMap R (affineSmoothRing W i)))) := by
  let f : CommRingCat.of R ⟶ CommRingCat.of (affineSmoothRing W i) :=
    CommRingCat.ofHom (algebraMap R (affineSmoothRing W i))
  have hf : RingHom.IsStandardSmoothOfRelativeDimension 1 f.hom := by
    change RingHom.IsStandardSmoothOfRelativeDimension 1
      (algebraMap R (affineSmoothRing W i))
    exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := 1)).mpr inferInstance
  letI : Algebra (CommRingCat.of R) (CommRingCat.of (affineSmoothRing W i)) := f.hom.toAlgebra
  letI : Algebra.IsStandardSmoothOfRelativeDimension 1 (CommRingCat.of R)
      (CommRingCat.of (affineSmoothRing W i)) := hf.toAlgebra
  let b : Module.Basis (ULift.{u} (Fin 1)) (CommRingCat.of (affineSmoothRing W i))
      (CommRingCat.KaehlerDifferential f) := by
    change Module.Basis (ULift.{u} (Fin 1)) (CommRingCat.of (affineSmoothRing W i))
      (_root_.KaehlerDifferential (CommRingCat.of R)
        (CommRingCat.of (affineSmoothRing W i)))
    exact (_root_.KaehlerDifferential.standardSmoothBasis (CommRingCat.of R)
      (CommRingCat.of (affineSmoothRing W i)) 1).reindex Equiv.ulift.symm
  exact (Scheme.Modules.tildeBasisIso _ b).symm ≪≫ (relativeDifferentialAffineIso f).symm

/-- **Relative canonical triviality on each smooth affine Jacobian chart (`K_{X/S} = 0`):**
for `i : Fin 2`, `ω_{X/B} = ⋀¹ Ω_{X/B}` is isomorphic to the structure sheaf `unit` on
`Spec (affineSmoothRing W i)`. This is the affine-chart analogue of
`smoothChart_omega_iso_unit` of `WeierstrassRelativeStructure.lean`. -/
noncomputable def affineSmoothChart_omega_iso_unit (W : WeierstrassCurve R) (i : Fin 2) :
    moduleExteriorPower (affineSmoothChartW W i)
        (relativeDifferentialSheaf (affineSmoothChartMap W i)) 1 ≅
      SheafOfModules.unit (affineSmoothChartW W i).ringCatSheaf := by
  have eOmegaSrc : relativeDifferentialSheaf (affineSmoothChartMap W i) ≅
      SheafOfModules.free (R := (affineSmoothChartW W i).ringCatSheaf)
        (ULift.{u} (Fin 1)) :=
    eqToIso (congrArg (fun g => relativeDifferentialSheaf g)
      (affineSmoothChart_structure W i)) ≪≫ (affineSmoothChart_omegaFreeIsoSpec W i).symm
  have e1 : moduleExteriorPower (affineSmoothChartW W i)
      (relativeDifferentialSheaf (affineSmoothChartMap W i)) 1 ≅
      moduleExteriorPower (affineSmoothChartW W i)
        (SheafOfModules.free (R := (affineSmoothChartW W i).ringCatSheaf)
          (ULift.{u} (Fin 1))) 1 :=
    (moduleExteriorPowerFunctor (affineSmoothChartW W i) 1).mapIso eOmegaSrc
  have e2 : moduleExteriorPower (affineSmoothChartW W i)
        (SheafOfModules.free (R := (affineSmoothChartW W i).ringCatSheaf)
          (ULift.{u} (Fin 1))) 1 ≅
      SheafOfModules.unit (affineSmoothChartW W i).ringCatSheaf :=
    SheafOfModulesOfCommRing.exteriorTopFreeIso (affineSmoothChartW W i).sheaf 1
  exact e1 ≪≫ e2

/-- Picard-group form of relative canonical triviality on a smooth affine Jacobian chart: the
class of `ω_{X/B}` is `0` in `PicardGroup (Spec (affineSmoothRing W i))`. -/
theorem affineSmoothChart_relativeCanonical_classOf_eq_zero (W : WeierstrassCurve R) (i : Fin 2) :
    classOf (affineSmoothChartW W i)
      (⟨moduleExteriorPower (affineSmoothChartW W i)
          (relativeDifferentialSheaf (affineSmoothChartMap W i)) 1,
        BirkarProblem6.Ports.canonicalModule_isLocallyRankOne
          (affineSmoothChartMap W i) 1⟩ : LineBundle (affineSmoothChartW W i)) = 0 :=
  classOf_eq_zero_of_iso_unit _ (affineSmoothChart_omega_iso_unit W i)

/-- **Coverage of the smooth chart cover up to the affine singular locus.** Every point of
`scheme W` lies in one of the three smooth charts, or is a prime of the affine chart ring at which
both affine partial derivatives `affineJacobian W 0` and `affineJacobian W 1` vanish — precisely
the points where `Ω_{X/Spec R}` is not a line bundle, so the relative canonical sheaf cannot be
trivialized in a neighbourhood. -/
theorem mem_relativeCanonicalChartOpen_or_affineSingular (W : WeierstrassCurve R)
    (p : scheme W) :
    (∃ c : RelativeCanonicalChart, p ∈ relativeCanonicalChartOpen W c) ∨
      ∃ q : Spec (CommRingCat.of (affineRing W)),
        affineChart W q = p ∧ affineJacobian W 0 ∈ q.asIdeal ∧ affineJacobian W 1 ∈ q.asIdeal := by
  by_cases hz : p ∈ (infinitySmoothChart W).opensRange
  · exact Or.inl ⟨RelativeCanonicalChart.infinity, hz⟩
  · obtain ⟨q, rfl⟩ : ∃ q, affineChart W q = p :=
      (affine_or_smoothInfinity W p).resolve_right hz
    by_cases h0 : affineJacobian W 0 ∈ q.asIdeal
    · by_cases h1 : affineJacobian W 1 ∈ q.asIdeal
      · exact Or.inr ⟨q, rfl, h0, h1⟩
      · exact Or.inl ⟨RelativeCanonicalChart.affineOne,
          (affineChart_mem_smoothChart_iff W 1 q).mpr h1⟩
    · exact Or.inl ⟨RelativeCanonicalChart.affineZero,
        (affineChart_mem_smoothChart_iff W 0 q).mpr h0⟩

/-- The literal zero section of the Weierstrass model lies entirely in the infinity member of the
smooth chart cover, hence in the cover. -/
theorem infinitySection_mem_relativeCanonicalChartOpen (W : WeierstrassCurve R)
    {p : scheme W} (hp : p ∈ Set.range (infinitySection W)) :
    p ∈ relativeCanonicalChartOpen W .infinity :=
  infinitySection_range_subset_smoothOpen W hp

/-! ## 3. Global statements on the Weierstrass model -/

/-- **Global triviality of `ω_{X/B}` from the gluing datum on the smooth chart cover.** For Aglib's
projective Weierstrass model `scheme W` over `Spec R`, if the three smooth charts cover (as
hypothesis `hU`; this holds on the smooth open subscheme) and the relative canonical sheaf
`⋀¹ Ω_{X/Spec R}` carries chart trivializations `e c` whose transition units are a Čech
coboundary through units `s c`, then the relative canonical sheaf is globally trivial:
`ω_{X/B} ≅ O_X`. -/
theorem weierstrass_relativeCanonical_iso_unit_of_chartCoboundary (W : WeierstrassCurve R)
    (hU : iSup (relativeCanonicalChartCover W) = ⊤)
    (e : ∀ c : RelativeCanonicalChartIdx.{u},
      (moduleExteriorPower (scheme W) (relativeDifferentialSheaf (structureMap W)) 1).over
          (relativeCanonicalChartCover W c) ≅
        SheafOfModules.unit ((scheme W).ringCatSheaf.over (relativeCanonicalChartCover W c)))
    (s : ∀ c : RelativeCanonicalChartIdx.{u}, (Γ(scheme W, relativeCanonicalChartCover W c))ˣ)
    (h : UnitCocycle.Cohomologous (1 : UnitCocycle (relativeCanonicalChartCover W))
      (LocalFrames.cocycle (relativeCanonicalChartCover W)
        (moduleExteriorPower (scheme W) (relativeDifferentialSheaf (structureMap W)) 1) e) s) :
    Nonempty (moduleExteriorPower (scheme W) (relativeDifferentialSheaf (structureMap W)) 1 ≅
      SheafOfModules.unit (scheme W).ringCatSheaf) :=
  iso_unit_of_chartFrame_coboundary (X := scheme W) (ι := RelativeCanonicalChartIdx.{u})
    (U := relativeCanonicalChartCover W) hU
    (moduleExteriorPower (scheme W) (relativeDifferentialSheaf (structureMap W)) 1) e s h

/-- **Global vanishing of the relative canonical Picard class from the gluing datum.** Picard-group
form of `weierstrass_relativeCanonical_iso_unit_of_chartCoboundary`: with the same cover and Čech
coboundary hypotheses, plus local rank one of `ω_{X/B}` on the covered locus (hypothesis `hM`; this
is exactly smoothness of the relative curve there and fails at the affine singular locus), the class
of the relative canonical line bundle in `PicardGroup (scheme W)` is `0`. -/
theorem weierstrass_relativeCanonical_classOf_eq_zero_of_chartCoboundary (W : WeierstrassCurve R)
    (hU : iSup (relativeCanonicalChartCover W) = ⊤)
    (hM : IsLocallyRankOne (scheme W)
      (moduleExteriorPower (scheme W) (relativeDifferentialSheaf (structureMap W)) 1))
    (e : ∀ c : RelativeCanonicalChartIdx.{u},
      (moduleExteriorPower (scheme W) (relativeDifferentialSheaf (structureMap W)) 1).over
          (relativeCanonicalChartCover W c) ≅
        SheafOfModules.unit ((scheme W).ringCatSheaf.over (relativeCanonicalChartCover W c)))
    (s : ∀ c : RelativeCanonicalChartIdx.{u}, (Γ(scheme W, relativeCanonicalChartCover W c))ˣ)
    (h : UnitCocycle.Cohomologous (1 : UnitCocycle (relativeCanonicalChartCover W))
      (LocalFrames.cocycle (relativeCanonicalChartCover W)
        (moduleExteriorPower (scheme W) (relativeDifferentialSheaf (structureMap W)) 1) e) s) :
    classOf (scheme W)
      (⟨moduleExteriorPower (scheme W) (relativeDifferentialSheaf (structureMap W)) 1,
        hM⟩ : LineBundle (scheme W)) = 0 :=
  classOf_eq_zero_of_chartFrame_coboundary (X := scheme W) (ι := RelativeCanonicalChartIdx.{u})
    (U := relativeCanonicalChartCover W) hU
    (⟨moduleExteriorPower (scheme W) (relativeDifferentialSheaf (structureMap W)) 1, hM⟩ :
      LineBundle (scheme W)) e s h

end BirkarProblem6.StringTheory
