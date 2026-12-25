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
import Aglib.AlgebraicGeometry.Modules.Invertible.Tensor
import Aglib.AlgebraicGeometry.Modules.Invertible.Pullback
import Aglib.AlgebraicGeometry.Modules.Tensor.Basic
import Aglib.AlgebraicGeometry.Modules.Pullback.Free
import Aglib.AlgebraicGeometry.IdealSheaf.Modules
import Aglib.AlgebraicGeometry.IdealSheaf.Cartier.Product
import Aglib.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
import BirkarProblem6.Rules.WeierstrassUnconditional
import BirkarProblem6.Rules.WeierstrassCommonAmbientRule
import BirkarProblem6.StringTheory.WeierstrassProjective
import BirkarProblem6.Ports.Adjunction
import BirkarProblem6.Ports.Kodaira

/-!
# Relative structural identities of the Weierstrass fibration (manuscript §2)

This module formalizes, on Aglib's projective Weierstrass model `W : WeierstrassCurve R`
(`scheme W = Proj (grading W)`, `structureMap W : scheme W ⟶ Spec R`, zero section
`infinitySection W : Spec R ⟶ scheme W`) and its smooth infinity chart
`Spec (infinitySmoothRing W)`, three of the four relative structural identities discussed in
prose in §2 of the manuscript.

## What `L`, `ω_B`, `O_P(σ)` and `K_{X/S}` mean in this model

* Over the affine coefficient ring `R` the Weierstrass coefficients `f = W.a₄` and `g = W.a₆`
  are global functions on `B = Spec R`, so the line bundle `L` with `f ∈ L⁴`, `g ∈ L⁶` is the
  **trivial line bundle** `L = O_B` (`SheafOfModules.unit`), and `ω_B = L⁻¹` is likewise trivial
  on `Spec R`. For a base morphism `q : B ⟶ S` of relative dimension `d`, the relative canonical
  module is `moduleExteriorPower B (relativeDifferentialSheaf q) d` (the convention fixed in
  `Ports/Adjunction.lean` and `Ports/Kodaira.lean`); for `B = Spec R` over `S = B` (`d = 0`,
  `q = 𝟙 B`) it is `⋀⁰` of relative differentials and is isomorphic to `unit`
  (`omegaBaseId_iso_unit` / `moduleExteriorPowerZeroAffineIso`).
* For a closed immersion `i` with locally rank-one ideal sheaf, `idealModule i` is `O_X(-D)` and
  `dualSheaf X (idealModule i)` (the underlying sheaf of `dualLineBundle`) is `O_X(D)` (see
  `Ports/Adjunction.lean`). Thus for `i = infinitySmoothSection W` the pullback
  `(Scheme.Modules.pullback i).obj (dualSheaf ... (idealModule i))` is `σ^* O_X(σ)` — the normal
  bundle `N_{σ/X}` on `σ ≅ Spec R` (the restriction `σ|_σ` of the divisor class to `σ`).

## Proved here (no extra hypothesis on items 2 and 3; item 1 assumes `[IsNoetherianRing R]`)

1. **`σ|_σ ≅ ω_B` (adjunction for the section), on the smooth infinity chart.**
   On `P = Spec (infinitySmoothRing W)` the relative differential sheaf of
   `weierstrassSmoothChartMap W = infinitySmoothChart W ≫ structureMap W` is free of rank `1`
   (standard smooth presentation `infinitySmoothRing_standardSmooth`, via
   `KaehlerDifferential.standardSmoothBasis`, `tildeBasisIso` and `relativeDifferentialAffineIso`).
   Hence `ω_{P/B} = ⋀¹ Ω_{P/B}` is isomorphic to `unit` (`smoothChart_omega_iso_unit`).
   Canonical adjunction (`Ports.nonempty_pullbackTensor_canonical_twist_iso`, applicable since
   `P` is smooth of relative dimension `1` over `Spec R`, `infinitySmoothSection W` is closed
   with rank-one ideal sheaf by `Rules.infinitySmoothSection_isRelativeEffectiveCartierNoInput`,
   and `infinitySmoothSection W ≫ weierstrassSmoothChartMap W = 𝟙 (Spec R)` by Aglib's
   `infinitySmoothSection_structure`) with `i^* ω_{P/B} ≅ O_σ` gives:
   * `σ^* O_P(σ) ≅ ω_{B/B} = ⋀⁰ Ω_{B/B}` (`infinitySmoothSection_normal_nonempty_iso_canonical`),
   * `σ^* O_P(σ) ≅ unit = O_B = ω_B = L⁻¹` (`infinitySmoothSection_normal_iso_unit`),
   * Picard class `classOf` of `N_{σ/X}` is `0` (`infinitySmoothSection_normal_classOf_eq_zero`).
   General section-adjunction statements are also given as
   `section_normal_iso_canonical_of_pullback_omega_unit` and
   `sectionAdjunction_classOf_pullback_add_canonical` (additive Picard-group identity).

2. **`3σ ∼ O_P(1)|_X` (chart version), as ring and `IdealSheafData` divisor identities.**
   On the smooth infinity chart with `u = chartU W` (`X/Y`) and `v = chartV W` (`Z/Y`, the
   dehomogenization of the line `z = Z` on `D(Y)`; cf. Aglib's `infinityEquationChart_coordinate_two`
   and `infinityEquationChart_coordinate_zero`), the zero section is `(u, v) = (0, 0)`. For short
   `y² = x³ + f x + g` (`W = shortCurve f g`) the cubic relation gives the exact ring identity
   `v * (1 - f u v - g v²) = u³` (`shortCurve_chartV_mul_factor`; general `W` relation
   `infinitySmoothRing_relation`). The section ideal on `infinitySmoothRing W` is
   `RingHom.ker (infinitySmoothEval W) = Ideal.span {chartU, chartV}` (`infinitySmoothEval_ker`).
   On the open affine neighborhood `T := Localization.Away (shortCurveChartFactor f g)` (`D(h)`),
   `h` is a unit and `h ≡ 1 mod (u, v)` (so `D(h)` contains all of `σ`), giving:
   * `Ideal.span {v_T} = (Ideal.span {u_T}) ^ 3` (`shortCurve_localized_span_V_eq_pow`) and
     `Ideal.span {u_T, v_T} = Ideal.span {u_T}` (`shortCurve_localized_span_pair_eq`);
   * the lifted section map `shortCurveLocalEval f g : T →+* R` has kernel `Ideal.span {u_T}`
     (`shortCurveLocalEval_ker`), so on `Spec T` the principal divisor `V(u)` equals `σ`:
     `iu.ker = iσ.ker` (`shortCurveLocalDivU_ker_eq`);
   * **`div(z) = 3 · σ` and `div(v) = 3 · div(u)` as Cartier `Scheme.IdealSheafData` identities**
     on `Spec T`: `iv.ker = iu.ker ^ 3` (`shortCurveLocalDivV_ker_eq_pow`) and
     `iv.ker = iσ.ker ^ 3` (`shortCurveLocalDivV_ker_eq_sigma_ker_pow`), where `^ 3` is the
     cube in the ideal-sheaf monoid (i.e. `3 •` the Cartier divisor class of the ideal sheaf).

3. **`K_{X/S} = 0` (relative canonical triviality).**
   On the smooth infinity chart `P` over `Spec R`, the relative canonical module
   `ω_{P/B} = moduleExteriorPower P (relativeDifferentialSheaf p) 1` is isomorphic to the unit
   sheaf `unit` (`smoothChart_omega_iso_unit`: `ω_{X/B} ≅ O_X`), and its line-bundle class in
   `PicardGroup P` is `0` (`smoothChart_relativeCanonical_classOf_eq_zero`). Also, the
   degree-zero canonical module `⋀⁰` on any affine scheme is `unit`
   (`moduleExteriorPowerZeroAffineIso`), which gives `ω_{B/B} ≅ unit` used in item 1.

## Prose left open (honest scope note): item 4 `π_* O(1) ≅ O ⊕ L⁻² ⊕ L⁻³`

The global pushforward decomposition `π_* O(1) ≅ O ⊕ L⁻² ⊕ L⁻³` is **not** proved here. What is
missing in the current repository / Aglib pin:
* Aglib's `twistingSheaf` / `twistingLineBundle` are defined for `ProjectiveSpace R ι` (polynomial
  grading), whereas the Weierstrass model in the repo is `scheme W = Proj (grading W)` over
  `Spec R` (where `L` is trivial); no relative `Proj` construction `P(O_B ⊕ L² ⊕ L³)` over a
  general base scheme `B` with non-trivial `L` is built here.
* Computing the relative pushforward `π_*` of a Serre twist `O(1)` on such a relative `Proj`
  and identifying it with a direct sum of line bundles on `B` requires relative Proj
  pushforward / graded-piece comparison over a general base, which is not available as a theorem
  in Mathlib v4.34.1 or Aglib at the pinned revision. Item 2 proves the chart divisor identity
  behind `3σ ∼ O(1)|_X` instead.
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

/-! ## 0. Line-bundle, module-sheaf and ideal helpers -/

/-- A line bundle isomorphic to the structure sheaf has Picard class `0`. -/
theorem classOf_eq_zero_of_iso_unit {X : Scheme.{u}} (L : LineBundle X)
    (e : L.val ≅ SheafOfModules.unit X.ringCatSheaf) : classOf X L = 0 := by
  have hfree : SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1} ≅
      SheafOfModules.unit X.ringCatSheaf :=
    CategoryTheory.Limits.coproductUniqueIso
      (fun _ : PUnit.{u + 1} => SheafOfModules.unit X.ringCatSheaf)
  have h : classOf X L = classOf X (trivialLineBundle X) :=
    (class_eq_iff X L (trivialLineBundle X)).mpr ⟨e ≪≫ hfree.symm⟩
  rw [h, classOf_trivial]

/-- On an affine scheme, the `0`-th exterior power of any quasi-coherent module sheaf is the
structure sheaf (the relative canonical sheaf `K_{B/S} = 0` of a relative dimension `0` base). -/
noncomputable def moduleExteriorPowerZeroAffineIso {A : CommRingCat.{u}}
    (N : (Spec A).Modules) [N.IsQuasicoherent] :
    moduleExteriorPower (Spec A) N 0 ≅
      SheafOfModules.unit (Spec A).ringCatSheaf :=
  moduleExteriorPowerAffineIso (N := N) (n := 0) ≪≫
    (tilde.functor A).mapIso
      (_root_.exteriorPower.zeroEquiv (A : Type u)
        (moduleSpecΓFunctor.obj N)).toModuleIso ≪≫
      tildeSelf

private theorem ideal_mul_unit_mem_iff {T : Type u} [CommRing T] (I : Ideal T) {x c : T}
    (hc : IsUnit c) : x * c ∈ I ↔ x ∈ I := by
  constructor
  · intro h
    obtain ⟨u, rfl⟩ := hc
    have hx : x = (x * (u : T)) * (↑u⁻¹ : T) := by
      rw [mul_assoc]
      simp
    rw [hx, mul_comm]
    exact Ideal.mul_mem_left I _ h
  · intro h
    rw [mul_comm]
    exact Ideal.mul_mem_left I _ h

private theorem map_span_pair {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (a b : A) :
    (Ideal.span ({a, b} : Set A)).map f = Ideal.span ({f a, f b} : Set B) := by
  rw [Ideal.map_span]
  congr 1
  ext x
  simp [eq_comm]

/-- Transport equality of mapped global-section ideals on an affine `Spec` back to equality of
ideal sheaves. -/
private theorem idealSheafData_eq_of_top_map (A : CommRingCat.{u})
    {I J : (Spec A).IdealSheafData}
    (h : (I.ideal ⟨⊤, isAffineOpen_top (Spec A)⟩).map (Scheme.ΓSpecIso A).hom.hom =
      (J.ideal ⟨⊤, isAffineOpen_top (Spec A)⟩).map (Scheme.ΓSpecIso A).hom.hom) : I = J := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  have hc := congrArg (Ideal.comap (Scheme.ΓSpecIso A).hom.hom) h
  rw [Ideal.comap_map_of_bijective (Scheme.ΓSpecIso A).hom.hom
      (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.bijective,
    Ideal.comap_map_of_bijective (Scheme.ΓSpecIso A).hom.hom
      (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.bijective] at hc
  exact hc

/-- Global-sections kernel ideal of `Spec.map g` on an affine `Spec`, for surjective `g` with
given kernel. Adapted from `BirkarProblem6.Rules.specQuotient_ker_ideal_top_map`. -/
private theorem specMap_ker_ideal_top_map {A B : CommRingCat.{u}} (g : A →+* B)
    (J : Ideal A) (hg : RingHom.ker g = J) (hsurj : Function.Surjective g) :
    ((Spec.map (CommRingCat.ofHom g)).ker.ideal
      ⟨⊤, isAffineOpen_top (Spec A)⟩).map (Scheme.ΓSpecIso A).hom.hom = J := by
  let q : A ⟶ B := CommRingCat.ofHom g
  haveI : IsClosedImmersion (Spec.map q) :=
    IsClosedImmersion.spec_of_surjective _ hsurj
  have htop : (Spec.map q).ker.ideal ⟨⊤, isAffineOpen_top (Spec A)⟩ =
      RingHom.ker (Spec.map q).appTop.hom :=
    Scheme.Hom.ker_apply (Spec.map q) ⟨⊤, isAffineOpen_top (Spec A)⟩
  rw [htop]
  have hker : RingHom.ker (Spec.map q).appTop.hom =
      J.comap (Scheme.ΓSpecIso A).hom.hom := by
    ext a
    change (Spec.map q).appTop a = 0 ↔ (Scheme.ΓSpecIso A).hom a ∈ J
    have hinj := (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv.injective
    have h0 : (Spec.map q).appTop a = 0 ↔
        (Scheme.ΓSpecIso B).hom ((Spec.map q).appTop a) = 0 := by
      constructor
      · intro ha
        simp [ha]
      · intro ha
        apply hinj
        exact ha.trans (map_zero _).symm
    rw [h0]
    have hnat := congrArg (fun k : Γ(Spec A, ⊤) ⟶ B => k a)
      (Scheme.ΓSpecIso_naturality q)
    change (Scheme.ΓSpecIso B).hom ((Spec.map q).appTop a) =
      q ((Scheme.ΓSpecIso A).hom a) at hnat
    rw [hnat]
    change g ((Scheme.ΓSpecIso A).hom a) = 0 ↔ (Scheme.ΓSpecIso A).hom a ∈ J
    rw [← RingHom.mem_ker, hg]
  rw [hker]
  exact Ideal.map_comap_of_surjective (Scheme.ΓSpecIso A).hom.hom
    (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.surjective J

/-- For a section `i : B ⟶ P` of a smooth relative curve (`p : P ⟶ S`, `q : B ⟶ S`,
`i ≫ p = q`), if the pulled-back relative canonical line bundle is trivial (`i^* ω_{P/S} ≅ O_B`),
canonical adjunction identifies the normal bundle `i^* O_P(σ)` with `ω_{B/S}`. -/
theorem section_normal_iso_canonical_of_pullback_omega_unit
    {B P S : Scheme.{u}} (i : B ⟶ P) (p : P ⟶ S) (q : B ⟶ S) [IsClosedImmersion i]
    [IsLocallyNoetherian P] (d : ℕ) [SmoothOfRelativeDimension (d + 1) p]
    [SmoothOfRelativeDimension d q] (hcomp : i ≫ p = q)
    (hI : IsLocallyRankOne P (idealModule i))
    (eω : (Scheme.Modules.pullback i).obj
        (moduleExteriorPower P (relativeDifferentialSheaf p) (d + 1)) ≅
      SheafOfModules.unit B.ringCatSheaf) :
    Nonempty ((Scheme.Modules.pullback i).obj (dualSheaf P (idealModule i)) ≅
      moduleExteriorPower B (relativeDifferentialSheaf q) d) := by
  haveI : SmoothOfRelativeDimension d (i ≫ p) := by
    rw [hcomp]
    infer_instance
  obtain ⟨eAdj⟩ := BirkarProblem6.Ports.nonempty_pullbackTensor_canonical_twist_iso i p d hI
  exact ⟨(tensorSheafLeftUnit B ((Scheme.Modules.pullback i).obj
      (dualSheaf P (idealModule i)))).symm ≪≫
    tensorSheafIso B eω.symm (Iso.refl ((Scheme.Modules.pullback i).obj
      (dualSheaf P (idealModule i)))) ≪≫ eAdj ≪≫
      eqToIso (congrArg (fun f => moduleExteriorPower B (relativeDifferentialSheaf f) d) hcomp)⟩

/-- Additive Picard-class form of section adjunction for a smooth relative curve:
`classOf (i^* ω_{P/S}) + classOf (i^* O_P(σ)) = classOf (ω_{B/S})` in `PicardGroup B`. -/
theorem sectionAdjunction_classOf_pullback_add_canonical
    {B P S : Scheme.{u}} (i : B ⟶ P) (p : P ⟶ S) (q : B ⟶ S) [IsClosedImmersion i]
    [IsLocallyNoetherian P] (d : ℕ) [SmoothOfRelativeDimension (d + 1) p]
    [SmoothOfRelativeDimension d q] (hcomp : i ≫ p = q)
    (hI : IsLocallyRankOne P (idealModule i)) :
    classOf B (pullbackLineBundle i
        (⟨moduleExteriorPower P (relativeDifferentialSheaf p) (d + 1),
          BirkarProblem6.Ports.canonicalModule_isLocallyRankOne p (d + 1)⟩ : LineBundle P)) +
      classOf B (pullbackLineBundle i
        (dualLineBundle P ⟨idealModule i, hI⟩)) =
      classOf B
        (⟨moduleExteriorPower B (relativeDifferentialSheaf q) d,
          BirkarProblem6.Ports.canonicalModule_isLocallyRankOne q d⟩ : LineBundle B) := by
  haveI : SmoothOfRelativeDimension d (i ≫ p) := by
    rw [hcomp]
    infer_instance
  obtain ⟨eAdj⟩ := BirkarProblem6.Ports.nonempty_pullbackTensor_canonical_twist_iso i p d hI
  let L1 : LineBundle B := pullbackLineBundle i
    (⟨moduleExteriorPower P (relativeDifferentialSheaf p) (d + 1),
      BirkarProblem6.Ports.canonicalModule_isLocallyRankOne p (d + 1)⟩ : LineBundle P)
  let L2 : LineBundle B := pullbackLineBundle i (dualLineBundle P ⟨idealModule i, hI⟩)
  let L3 : LineBundle B :=
    ⟨moduleExteriorPower B (relativeDifferentialSheaf q) d,
      BirkarProblem6.Ports.canonicalModule_isLocallyRankOne q d⟩
  have eIso : (tensorLineBundle B L1 L2).val ≅ L3.val :=
    eAdj ≪≫ eqToIso (congrArg (fun f => moduleExteriorPower B (relativeDifferentialSheaf f) d) hcomp)
  have hmk : classOf B (tensorLineBundle B L1 L2) = classOf B L3 :=
    (class_eq_iff B (tensorLineBundle B L1 L2) L3).mpr ⟨eIso⟩
  rw [classOf_tensor] at hmk
  exact hmk

/-! ## 1 & 3. Smooth infinity chart: relative canonical triviality and `σ|_σ ≅ ω_B` -/

/-- The smooth infinity chart `Spec (infinitySmoothRing W)` of a Weierstrass curve. -/
abbrev weierstrassSmoothChartW (W : WeierstrassCurve R) : Scheme.{u} :=
  Spec (CommRingCat.of (infinitySmoothRing W))

/-- The structure morphism of the smooth infinity chart down to `Spec R`. -/
abbrev weierstrassSmoothChartMap (W : WeierstrassCurve R) :
    weierstrassSmoothChartW W ⟶ Spec (CommRingCat.of R) :=
  infinitySmoothChart W ≫ structureMap W

/-- On `Spec (infinitySmoothRing W)` with structure map `Spec.map (algebraMap R ...)`, the
relative differential sheaf `Ω¹` is the free sheaf on `ULift (Fin 1)`. -/
noncomputable def smoothChart_omegaFreeIsoSpec (W : WeierstrassCurve R) :
    SheafOfModules.free (R := (weierstrassSmoothChartW W).ringCatSheaf)
        (ULift.{u} (Fin 1)) ≅
      relativeDifferentialSheaf
        (Spec.map (CommRingCat.ofHom (algebraMap R (infinitySmoothRing W)))) := by
  let f : CommRingCat.of R ⟶ CommRingCat.of (infinitySmoothRing W) :=
    CommRingCat.ofHom (algebraMap R (infinitySmoothRing W))
  have hf : RingHom.IsStandardSmoothOfRelativeDimension 1 f.hom := by
    change RingHom.IsStandardSmoothOfRelativeDimension 1
      (algebraMap R (infinitySmoothRing W))
    exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := 1)).mpr inferInstance
  letI : Algebra (CommRingCat.of R) (CommRingCat.of (infinitySmoothRing W)) := f.hom.toAlgebra
  letI : Algebra.IsStandardSmoothOfRelativeDimension 1 (CommRingCat.of R)
      (CommRingCat.of (infinitySmoothRing W)) := hf.toAlgebra
  let b : Module.Basis (ULift.{u} (Fin 1)) (CommRingCat.of (infinitySmoothRing W))
      (CommRingCat.KaehlerDifferential f) := by
    change Module.Basis (ULift.{u} (Fin 1)) (CommRingCat.of (infinitySmoothRing W))
      (_root_.KaehlerDifferential (CommRingCat.of R)
        (CommRingCat.of (infinitySmoothRing W)))
    exact (_root_.KaehlerDifferential.standardSmoothBasis (CommRingCat.of R)
      (CommRingCat.of (infinitySmoothRing W)) 1).reindex Equiv.ulift.symm
  exact (Scheme.Modules.tildeBasisIso _ b).symm ≪≫ (relativeDifferentialAffineIso f).symm

/-- **Relative canonical triviality on the smooth infinity chart (`K_{X/S} = 0`):**
`ω_{P/B} = ⋀¹ Ω_{P/B}` is isomorphic to the structure sheaf `unit` on
`P = Spec (infinitySmoothRing W)`. -/
noncomputable def smoothChart_omega_iso_unit (W : WeierstrassCurve R) :
    moduleExteriorPower (weierstrassSmoothChartW W)
        (relativeDifferentialSheaf (weierstrassSmoothChartMap W)) 1 ≅
      SheafOfModules.unit (weierstrassSmoothChartW W).ringCatSheaf := by
  have eOmegaSrc : relativeDifferentialSheaf (weierstrassSmoothChartMap W) ≅
      SheafOfModules.free (R := (weierstrassSmoothChartW W).ringCatSheaf)
        (ULift.{u} (Fin 1)) :=
    eqToIso (congrArg (fun g => relativeDifferentialSheaf g)
      (infinitySmoothChart_structure W)) ≪≫ (smoothChart_omegaFreeIsoSpec W).symm
  have e1 : moduleExteriorPower (weierstrassSmoothChartW W)
      (relativeDifferentialSheaf (weierstrassSmoothChartMap W)) 1 ≅
      moduleExteriorPower (weierstrassSmoothChartW W)
        (SheafOfModules.free (R := (weierstrassSmoothChartW W).ringCatSheaf)
          (ULift.{u} (Fin 1))) 1 :=
    (moduleExteriorPowerFunctor (weierstrassSmoothChartW W) 1).mapIso eOmegaSrc
  have e2 : moduleExteriorPower (weierstrassSmoothChartW W)
        (SheafOfModules.free (R := (weierstrassSmoothChartW W).ringCatSheaf)
          (ULift.{u} (Fin 1))) 1 ≅
      SheafOfModules.unit (weierstrassSmoothChartW W).ringCatSheaf :=
    SheafOfModulesOfCommRing.exteriorTopFreeIso (weierstrassSmoothChartW W).sheaf 1
  exact e1 ≪≫ e2

/-- Picard-group form of relative canonical triviality on the smooth infinity chart:
the class of the relative canonical line bundle `ω_{P/B}` is `0` in `PicardGroup P`. -/
theorem smoothChart_relativeCanonical_classOf_eq_zero (W : WeierstrassCurve R) :
    classOf (weierstrassSmoothChartW W)
      (⟨moduleExteriorPower (weierstrassSmoothChartW W)
          (relativeDifferentialSheaf (weierstrassSmoothChartMap W)) 1,
        BirkarProblem6.Ports.canonicalModule_isLocallyRankOne
          (weierstrassSmoothChartMap W) 1⟩ : LineBundle (weierstrassSmoothChartW W)) = 0 :=
  classOf_eq_zero_of_iso_unit
    (⟨moduleExteriorPower (weierstrassSmoothChartW W)
        (relativeDifferentialSheaf (weierstrassSmoothChartMap W)) 1,
      BirkarProblem6.Ports.canonicalModule_isLocallyRankOne
        (weierstrassSmoothChartMap W) 1⟩ : LineBundle (weierstrassSmoothChartW W))
    (smoothChart_omega_iso_unit W)

private theorem infinitySmoothSection_hI (W : WeierstrassCurve R) :
    IsLocallyRankOne (weierstrassSmoothChartW W)
      (idealModule (infinitySmoothSection W)) :=
  (BirkarProblem6.Rules.infinitySmoothSection_isRelativeEffectiveCartierNoInput W).isLocallyRankOne

private theorem infinitySmoothSection_isClosed (W : WeierstrassCurve R) :
    IsClosedImmersion (infinitySmoothSection W) :=
  (BirkarProblem6.Rules.infinitySmoothSection_isRelativeEffectiveCartierNoInput W).isClosedImmersion

/-- The divisor line bundle `O_P(σ)` on the smooth infinity chart (dual of the ideal module of
the lifted zero section). -/
noncomputable def infinitySmoothSection_divisorLineBundle (W : WeierstrassCurve R) :
    LineBundle (weierstrassSmoothChartW W) :=
  dualLineBundle (weierstrassSmoothChartW W)
    ⟨idealModule (infinitySmoothSection W), infinitySmoothSection_hI W⟩

/-- **`σ^* O_P(σ)` = the normal bundle `N_{σ/X}` on `σ ≅ Spec R`**, as a line bundle on
`Spec R`. This is the line-bundle incarnation of `σ|_σ` in Picard language. -/
noncomputable def infinitySmoothSection_normalLineBundle (W : WeierstrassCurve R) :
    LineBundle (Spec (CommRingCat.of R)) :=
  pullbackLineBundle (infinitySmoothSection W)
    (infinitySmoothSection_divisorLineBundle W)

private theorem weierstrassSmoothChartMap_smooth (W : WeierstrassCurve R) :
    SmoothOfRelativeDimension 1 (weierstrassSmoothChartMap W) :=
  infinitySmoothChart_smoothOne W

private theorem infinitySmoothSection_comp_map (W : WeierstrassCurve R) :
    infinitySmoothSection W ≫ weierstrassSmoothChartMap W = 𝟙 (Spec (CommRingCat.of R)) :=
  infinitySmoothSection_structure W

private theorem isLocallyNoetherian_smoothChart [IsNoetherianRing R]
    (W : WeierstrassCurve R) : IsLocallyNoetherian (weierstrassSmoothChartW W) := by
  haveI hsm : Algebra.IsStandardSmoothOfRelativeDimension 1 R (infinitySmoothRing W) :=
    infinitySmoothRing_standardSmooth W
  haveI hs0 : Algebra.IsStandardSmooth R (infinitySmoothRing W) := by
    apply Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (n := 1)
  haveI hnoe : IsNoetherianRing (infinitySmoothRing W) :=
    Algebra.FiniteType.isNoetherianRing R (infinitySmoothRing W)
  exact inferInstanceAs (IsLocallyNoetherian
    (Spec (CommRingCat.of (infinitySmoothRing W))))

private theorem specMap_algebraMap_self_eq_id (R : Type u) [CommRing R] :
    Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 (Spec (CommRingCat.of R)) := by
  have h1 : CommRingCat.ofHom (algebraMap R R) = 𝟙 (CommRingCat.of R) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change algebraMap R R r = r
    rw [Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one]
  rw [h1, Spec.map_id]

/-- **Adjunction for the zero section (`σ|_σ ≅ ω_B`), relative-canonical-sheaf form**:
on `B = Spec R`, the pullback to the section of `O_P(σ)` is isomorphic to the relative
canonical module `ω_{B/B} = ⋀⁰ Ω_{B/B}` of the base. -/
theorem infinitySmoothSection_normal_nonempty_iso_canonical [IsNoetherianRing R]
    (W : WeierstrassCurve R) :
    Nonempty ((Scheme.Modules.pullback (infinitySmoothSection W)).obj
        (dualSheaf (weierstrassSmoothChartW W) (idealModule (infinitySmoothSection W))) ≅
      moduleExteriorPower (Spec (CommRingCat.of R))
        (relativeDifferentialSheaf (𝟙 (Spec (CommRingCat.of R)))) 0) := by
  haveI : IsClosedImmersion (infinitySmoothSection W) := infinitySmoothSection_isClosed W
  haveI : IsLocallyNoetherian (weierstrassSmoothChartW W) := isLocallyNoetherian_smoothChart W
  have hcomp := infinitySmoothSection_comp_map W
  haveI : SmoothOfRelativeDimension (0 + 1) (weierstrassSmoothChartMap W) := by
    show SmoothOfRelativeDimension 1 (weierstrassSmoothChartMap W)
    exact weierstrassSmoothChartMap_smooth W
  haveI : SmoothOfRelativeDimension 0
      (infinitySmoothSection W ≫ weierstrassSmoothChartMap W) := by
    rw [hcomp]
    infer_instance
  have eω : (Scheme.Modules.pullback (infinitySmoothSection W)).obj
        (moduleExteriorPower (weierstrassSmoothChartW W)
          (relativeDifferentialSheaf (weierstrassSmoothChartMap W)) (0 + 1)) ≅
      SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf :=
    (Scheme.Modules.pullback (infinitySmoothSection W)).mapIso (smoothChart_omega_iso_unit W) ≪≫
      Scheme.Modules.pullbackUnitIso (infinitySmoothSection W)
  exact section_normal_iso_canonical_of_pullback_omega_unit (infinitySmoothSection W)
    (weierstrassSmoothChartMap W) (𝟙 (Spec (CommRingCat.of R))) 0 hcomp
    (infinitySmoothSection_hI W) eω

private def omegaBaseId_iso_unit (R : Type u) [CommRing R] :
    moduleExteriorPower (Spec (CommRingCat.of R))
        (relativeDifferentialSheaf (𝟙 (Spec (CommRingCat.of R)))) 0 ≅
      SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf := by
  have hq : 𝟙 (Spec (CommRingCat.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R R)) :=
    (specMap_algebraMap_self_eq_id R).symm
  haveI : (relativeDifferentialSheaf (𝟙 (Spec (CommRingCat.of R)))).IsQuasicoherent := by
    rw [hq]
    infer_instance
  exact moduleExteriorPowerZeroAffineIso (relativeDifferentialSheaf (𝟙 (Spec (CommRingCat.of R))))

/-- **`σ|_σ ≅ ω_B` as a module-sheaf isomorphism on `Spec R`**: on the smooth infinity chart of
the Weierstrass fibration, the restriction to `σ` of `O_X(σ)` (equivalently the normal bundle
`N_{σ/X}` on `σ`) is isomorphic to `unit` = `O_{Spec R}` = `L⁻¹` = `ω_B` in this model (where
`L = O_B` and `ω_{B/B} ≅ unit` via `moduleExteriorPowerZeroAffineIso`). -/
noncomputable def infinitySmoothSection_normal_iso_unit [IsNoetherianRing R]
    (W : WeierstrassCurve R) :
    (Scheme.Modules.pullback (infinitySmoothSection W)).obj
        (dualSheaf (weierstrassSmoothChartW W) (idealModule (infinitySmoothSection W))) ≅
      SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf :=
  Classical.choice (infinitySmoothSection_normal_nonempty_iso_canonical W) ≪≫
    omegaBaseId_iso_unit R

/-- Picard-group form of `σ|_σ ≅ ω_B` in the `Spec R` model (`ω_B = L⁻¹ = O_B` has class `0`):
the Picard class of `σ^* O_P(σ)` (`N_{σ/X}`) is `0` in `PicardGroup (Spec R)`. -/
theorem infinitySmoothSection_normal_classOf_eq_zero [IsNoetherianRing R]
    (W : WeierstrassCurve R) :
    classOf (Spec (CommRingCat.of R)) (infinitySmoothSection_normalLineBundle W) = 0 :=
  classOf_eq_zero_of_iso_unit (infinitySmoothSection_normalLineBundle W)
    (infinitySmoothSection_normal_iso_unit W)

/-! ## 2. Ring and `IdealSheafData` form of `div(z) = 3 · σ` on the chart -/

/-- The coordinate `u = X/Y` in the smooth infinity ring. -/
def chartU (W : WeierstrassCurve R) : infinitySmoothRing W :=
  algebraMap (infinityEquationRing W) (infinitySmoothRing W) (infinityEquationU W)

/-- The coordinate `v = Z/Y` (dehomogenized `z = Z` on `D(Y)`) in the smooth infinity ring. -/
def chartV (W : WeierstrassCurve R) : infinitySmoothRing W :=
  algebraMap (infinityEquationRing W) (infinitySmoothRing W) (infinityEquationV W)

/-- The cubic relation in `infinitySmoothRing W` for a general Weierstrass curve `W`. -/
theorem infinitySmoothRing_relation (W : WeierstrassCurve R) :
    chartU W ^ 3 + algebraMap R (infinitySmoothRing W) W.a₂ * chartU W ^ 2 * chartV W +
        algebraMap R (infinitySmoothRing W) W.a₄ * chartU W * chartV W ^ 2 +
        algebraMap R (infinitySmoothRing W) W.a₆ * chartV W ^ 3 -
        algebraMap R (infinitySmoothRing W) W.a₁ * chartU W * chartV W -
        algebraMap R (infinitySmoothRing W) W.a₃ * chartV W ^ 2 - chartV W = 0 := by
  have h := congrArg (algebraMap (infinityEquationRing W) (infinitySmoothRing W))
    (infinityEquation_relation W)
  simp only [map_add, map_sub, map_mul, map_pow, map_zero,
    ← IsScalarTower.algebraMap_apply R (infinityEquationRing W) (infinitySmoothRing W)] at h
  simp only [chartU, chartV]
  exact h

private theorem infinitySmoothEval_algebraMap_R (W : WeierstrassCurve R) (r : R) :
    infinitySmoothEval W (algebraMap R (infinitySmoothRing W) r) = r := by
  rw [IsScalarTower.algebraMap_apply R (infinityEquationRing W) (infinitySmoothRing W),
    infinitySmoothEval_algebraMap, infinityEquationEval_constant]

private theorem infinitySmoothEval_chartU (W : WeierstrassCurve R) :
    infinitySmoothEval W (chartU W) = 0 := by
  have hcu : chartU W = algebraMap (infinityEquationRing W) (infinitySmoothRing W)
      (infinityEquationU W) := rfl
  rw [hcu, infinitySmoothEval_algebraMap, infinityEquationEval_u]

private theorem infinitySmoothEval_chartV (W : WeierstrassCurve R) :
    infinitySmoothEval W (chartV W) = 0 := by
  have hcv : chartV W = algebraMap (infinityEquationRing W) (infinitySmoothRing W)
      (infinityEquationV W) := rfl
  rw [hcv, infinitySmoothEval_algebraMap, infinityEquationEval_v]

/-- Membership in `(X 0, X 1)` inside `R[X 0, X 1]` is evaluation at `(0, 0)` vanishing. -/
private theorem mem_span_X01_iff (p : MvPolynomial (Fin 2) R) :
    p ∈ Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) R)) ↔
      MvPolynomial.eval (fun _ : Fin 2 => 0) p = 0 := by
  have hsub : ∀ q : MvPolynomial (Fin 2) R,
      q - MvPolynomial.C (MvPolynomial.eval (fun _ : Fin 2 => 0) q) ∈
        Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) R)) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
        simp only [MvPolynomial.eval_C, sub_self]
        exact Ideal.zero_mem _
    | add q r hq hr =>
        have heq : q + r - MvPolynomial.C (MvPolynomial.eval (fun _ : Fin 2 => 0) (q + r)) =
            (q - MvPolynomial.C (MvPolynomial.eval (fun _ : Fin 2 => 0) q)) +
              (r - MvPolynomial.C (MvPolynomial.eval (fun _ : Fin 2 => 0) r)) := by
          simp only [map_add]
          ring
        rw [heq]
        exact add_mem hq hr
    | mul_X q n _hq =>
        have hev : MvPolynomial.eval (fun _ : Fin 2 => 0)
            (q * MvPolynomial.X n) = 0 := by
          simp [MvPolynomial.eval_mul, MvPolynomial.eval_X]
        rw [hev]
        simp only [map_zero, sub_zero]
        have hxn : (MvPolynomial.X n : MvPolynomial (Fin 2) R) ∈
            Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) R)) := by
          apply Ideal.subset_span
          fin_cases n <;> simp
        exact Ideal.mul_mem_left _ q hxn
  have hJle : Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} :
      Set (MvPolynomial (Fin 2) R)) ≤
      RingHom.ker (MvPolynomial.eval (fun _ : Fin 2 => 0)) := by
    rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [RingHom.mem_ker]
  constructor
  · intro hp
    exact RingHom.mem_ker.mp (hJle hp)
  · intro hp
    have h := hsub p
    rw [hp] at h
    simpa using h

/-- Kernel of evaluation at `(u, v) = (0, 0)` in `infinityEquationRing W` is `(u, v)`. -/
private theorem infinityEquationEval_ker (W : WeierstrassCurve R) :
    RingHom.ker (infinityEquationEval W) =
      Ideal.span ({infinityEquationU W, infinityEquationV W} : Set (infinityEquationRing W)) := by
  let I : Ideal (MvPolynomial (Fin 2) R) :=
    Ideal.span (Set.range (fun _ : Unit => infinityEquation W))
  have hval0 : ∀ p : MvPolynomial (Fin 2) R,
      infinityEquationEval W (Ideal.Quotient.mk I p) =
        MvPolynomial.eval (fun _ : Fin 2 => 0) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
        rw [MvPolynomial.eval_C, ← MvPolynomial.algebraMap_eq,
          Ideal.Quotient.mk_algebraMap, infinityEquationEval_constant]
    | add p q hp hq =>
        simp only [map_add, hp, hq]
    | mul_X p n hp =>
        have hX0 : Ideal.Quotient.mk I (MvPolynomial.X 0) = infinityEquationU W := rfl
        have hX1 : Ideal.Quotient.mk I (MvPolynomial.X 1) = infinityEquationV W := rfl
        simp only [map_mul, hp]
        fin_cases n <;> simp [hX0, hX1]
  have hIle : I ≤ Ideal.span
      ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) R)) := by
    rw [Ideal.span_le]
    rintro _ ⟨unit, rfl⟩
    cases unit
    have hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ∈
        Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) R)) :=
      Ideal.subset_span (by simp)
    have hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ∈
        Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) R)) :=
      Ideal.subset_span (by simp)
    have hfact : infinityEquation W =
        (MvPolynomial.X 0 ^ 2 +
            MvPolynomial.C W.a₂ * MvPolynomial.X 0 * MvPolynomial.X 1 +
            MvPolynomial.C W.a₄ * MvPolynomial.X 1 ^ 2 -
            MvPolynomial.C W.a₁ * MvPolynomial.X 1) * MvPolynomial.X 0 +
          (MvPolynomial.C W.a₆ * MvPolynomial.X 1 ^ 2 -
            MvPolynomial.C W.a₃ * MvPolynomial.X 1 - 1) * MvPolynomial.X 1 := by
      simp only [infinityEquation]
      ring
    rw [hfact]
    exact add_mem (Ideal.mul_mem_left _ _ hx0) (Ideal.mul_mem_left _ _ hx1)
  have hJmap : (Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} :
      Set (MvPolynomial (Fin 2) R))).map (Ideal.Quotient.mk I) =
      Ideal.span ({infinityEquationU W, infinityEquationV W} :
        Set (infinityEquationRing W)) := by
    rw [map_span_pair]
    rfl
  have hmemq (p : MvPolynomial (Fin 2) R) :
      (Ideal.Quotient.mk I) p ∈
          (Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} :
            Set (MvPolynomial (Fin 2) R))).map (Ideal.Quotient.mk I) ↔
        p ∈ Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} :
            Set (MvPolynomial (Fin 2) R)) := by
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · rintro ⟨c, hc, hcp⟩
      have h0 : (Ideal.Quotient.mk I) (p - c) = 0 := by
        rw [map_sub, hcp, sub_self]
      have hmemI : p - c ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h0
      have hsubJ := hIle hmemI
      have hadd := add_mem hsubJ hc
      simpa using hadd
    · intro hp
      exact ⟨p, hp, rfl⟩
  ext a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [RingHom.mem_ker, hval0 p, ← mem_span_X01_iff p, ← hmemq p, hJmap]

/-- The ideal of the lifted zero section `σ` on `infinitySmoothRing W` is generated by the two
chart coordinates `u` and `v`. -/
theorem infinitySmoothEval_ker (W : WeierstrassCurve R) :
    RingHom.ker (infinitySmoothEval W) =
      Ideal.span ({chartU W, chartV W} : Set (infinitySmoothRing W)) := by
  have hcu : chartU W = algebraMap (infinityEquationRing W) (infinitySmoothRing W)
      (infinityEquationU W) := rfl
  have hcv : chartV W = algebraMap (infinityEquationRing W) (infinitySmoothRing W)
      (infinityEquationV W) := rfl
  have hmapI : (Ideal.span ({infinityEquationU W, infinityEquationV W} :
        Set (infinityEquationRing W))).map
      (algebraMap (infinityEquationRing W) (infinitySmoothRing W)) =
      Ideal.span ({chartU W, chartV W} : Set (infinitySmoothRing W)) := by
    rw [map_span_pair, ← hcu, ← hcv]
  have hunitj : IsUnit (algebraMap (infinityEquationRing W) (infinitySmoothRing W)
      (infinityJacobian W)) :=
    IsLocalization.Away.algebraMap_isUnit (infinityJacobian W)
  apply le_antisymm
  · intro s hs_mem
    obtain ⟨n, a, hs⟩ := IsLocalization.Away.surj (x := infinityJacobian W) s
    have happ := congrArg (infinitySmoothEval W) hs
    simp only [map_mul, map_pow, infinitySmoothEval_algebraMap,
      infinityEquationEval_jacobian] at happ
    rw [RingHom.mem_ker.mp hs_mem, zero_mul] at happ
    have ha0 : infinityEquationEval W a = 0 := happ.symm
    have ha_span : a ∈ Ideal.span ({infinityEquationU W, infinityEquationV W} :
        Set (infinityEquationRing W)) := by
      rw [← infinityEquationEval_ker W, RingHom.mem_ker]
      exact ha0
    have hmap_a := Ideal.mem_map_of_mem
      (algebraMap (infinityEquationRing W) (infinitySmoothRing W)) ha_span
    rw [hmapI] at hmap_a
    rw [← hs] at hmap_a
    exact (ideal_mul_unit_mem_iff _ (hunitj.pow n)).mp hmap_a
  · apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · have h0 : infinitySmoothEval W (chartU W) = 0 := infinitySmoothEval_chartU W
      exact (RingHom.mem_ker).mpr h0
    · have h0 : infinitySmoothEval W (chartV W) = 0 := infinitySmoothEval_chartV W
      exact (RingHom.mem_ker).mpr h0

/-- The factor `h = 1 - f u v - g v²` in `infinitySmoothRing (shortCurve f g)`. -/
def shortCurveChartFactor (f g : R) :
    infinitySmoothRing (shortCurve f g) :=
  1 - algebraMap R (infinitySmoothRing (shortCurve f g)) f *
      chartU (shortCurve f g) * chartV (shortCurve f g) -
    algebraMap R (infinitySmoothRing (shortCurve f g)) g *
      chartV (shortCurve f g) ^ 2

/-- **Exact cubic multiplicity-3 identity on the chart**: `z * (1 - f x z - g z²) = x³`, i.e.
`v * h = u³` with `h = 1 - f u v - g v²` in `infinitySmoothRing (shortCurve f g)`. -/
theorem shortCurve_chartV_mul_factor (f g : R) :
    chartV (shortCurve f g) * shortCurveChartFactor f g =
      chartU (shortCurve f g) ^ 3 := by
  have h := infinitySmoothRing_relation (shortCurve f g)
  simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
    map_zero, zero_mul, mul_zero, zero_add, add_zero, sub_zero] at h
  simp only [shortCurveChartFactor]
  linear_combination -h

/-- The chosen infinity Jacobian evaluates to `2 f u v + 3 g v² - 1` on the short smooth
infinity chart and is a unit there. -/
theorem shortCurve_jacobian_isUnit (f g : R) :
    IsUnit (2 * algebraMap R (infinitySmoothRing (shortCurve f g)) f *
        chartU (shortCurve f g) * chartV (shortCurve f g) +
      3 * algebraMap R (infinitySmoothRing (shortCurve f g)) g *
        chartV (shortCurve f g) ^ 2 - 1) := by
  have hU : IsUnit (algebraMap (infinityEquationRing (shortCurve f g))
      (infinitySmoothRing (shortCurve f g))
      (infinityJacobian (shortCurve f g))) :=
    IsLocalization.Away.algebraMap_isUnit (infinityJacobian (shortCurve f g))
  have hform := congrArg (algebraMap (infinityEquationRing (shortCurve f g))
    (infinitySmoothRing (shortCurve f g))) (infinityJacobian_formula (shortCurve f g))
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, map_one,
    ← IsScalarTower.algebraMap_apply R (infinityEquationRing (shortCurve f g))
      (infinitySmoothRing (shortCurve f g)), shortCurve_a₁, shortCurve_a₂, shortCurve_a₃,
    shortCurve_a₄, shortCurve_a₆, zero_mul, mul_zero, zero_add, add_zero, sub_zero] at hform
  rw [hform] at hU
  simpa only [chartU, chartV] using hU

private theorem shortCurve_factor_eval (f g : R) :
    infinitySmoothEval (shortCurve f g) (shortCurveChartFactor f g) = 1 := by
  simp [shortCurveChartFactor, infinitySmoothEval_algebraMap_R, infinitySmoothEval_chartU,
    infinitySmoothEval_chartV]

/-- In `Localization.Away h` (the open neighborhood `D(h)` of `σ` inside the smooth infinity
chart), `h` is a unit and `v` is associated to `u³`, so `Ideal.span {v} = Ideal.span {u} ^ 3`. -/
theorem shortCurve_localized_span_V_eq_pow (f g : R) :
    Ideal.span ({algebraMap (infinitySmoothRing (shortCurve f g))
        (Localization.Away (shortCurveChartFactor f g)) (chartV (shortCurve f g))} :
        Set (Localization.Away (shortCurveChartFactor f g))) =
      (Ideal.span ({algebraMap (infinitySmoothRing (shortCurve f g))
        (Localization.Away (shortCurveChartFactor f g)) (chartU (shortCurve f g))} :
        Set (Localization.Away (shortCurveChartFactor f g))) ^ 3) := by
  have hmap := congrArg (algebraMap (infinitySmoothRing (shortCurve f g))
    (Localization.Away (shortCurveChartFactor f g))) (shortCurve_chartV_mul_factor f g)
  simp only [map_mul, map_pow] at hmap
  have hunitT : IsUnit (algebraMap (infinitySmoothRing (shortCurve f g))
      (Localization.Away (shortCurveChartFactor f g)) (shortCurveChartFactor f g)) :=
    IsLocalization.Away.algebraMap_isUnit (shortCurveChartFactor f g)
  have h1 := Ideal.span_singleton_mul_right_unit hunitT
    (algebraMap (infinitySmoothRing (shortCurve f g))
      (Localization.Away (shortCurveChartFactor f g)) (chartV (shortCurve f g)))
  rw [hmap] at h1
  rw [← h1, ← Ideal.span_singleton_pow]

/-- In `D(h)` the pair ideal `(u, v)` defining `σ` is generated by the single element `u`. -/
theorem shortCurve_localized_span_pair_eq (f g : R) :
    Ideal.span ({algebraMap (infinitySmoothRing (shortCurve f g))
        (Localization.Away (shortCurveChartFactor f g)) (chartU (shortCurve f g)),
        algebraMap (infinitySmoothRing (shortCurve f g))
        (Localization.Away (shortCurveChartFactor f g)) (chartV (shortCurve f g))} :
        Set (Localization.Away (shortCurveChartFactor f g))) =
      Ideal.span ({algebraMap (infinitySmoothRing (shortCurve f g))
        (Localization.Away (shortCurveChartFactor f g)) (chartU (shortCurve f g))} :
        Set (Localization.Away (shortCurveChartFactor f g))) := by
  have hmap := congrArg (algebraMap (infinitySmoothRing (shortCurve f g))
    (Localization.Away (shortCurveChartFactor f g))) (shortCurve_chartV_mul_factor f g)
  simp only [map_mul, map_pow] at hmap
  have hunitT : IsUnit (algebraMap (infinitySmoothRing (shortCurve f g))
      (Localization.Away (shortCurveChartFactor f g)) (shortCurveChartFactor f g)) :=
    IsLocalization.Away.algebraMap_isUnit (shortCurveChartFactor f g)
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Ideal.mem_span_singleton_self _
    · have hu3 : (algebraMap (infinitySmoothRing (shortCurve f g))
          (Localization.Away (shortCurveChartFactor f g)) (chartU (shortCurve f g))) ^ 3 ∈
          Ideal.span ({algebraMap (infinitySmoothRing (shortCurve f g))
            (Localization.Away (shortCurveChartFactor f g)) (chartU (shortCurve f g))} :
            Set (Localization.Away (shortCurveChartFactor f g))) := by
        refine (Ideal.mem_span_singleton).mpr ⟨?_, ?_⟩
        · exact (algebraMap (infinitySmoothRing (shortCurve f g))
            (Localization.Away (shortCurveChartFactor f g)) (chartU (shortCurve f g))) ^ 2
        · ring
      have hmul : (algebraMap (infinitySmoothRing (shortCurve f g))
          (Localization.Away (shortCurveChartFactor f g)) (chartV (shortCurve f g))) *
          (algebraMap (infinitySmoothRing (shortCurve f g))
            (Localization.Away (shortCurveChartFactor f g))
            (shortCurveChartFactor f g)) ∈
          Ideal.span ({algebraMap (infinitySmoothRing (shortCurve f g))
            (Localization.Away (shortCurveChartFactor f g)) (chartU (shortCurve f g))} :
            Set (Localization.Away (shortCurveChartFactor f g))) := by
        rw [hmap]
        exact hu3
      exact (ideal_mul_unit_mem_iff _ hunitT).mp hmul
  · rw [Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact (Ideal.mem_span_pair).mpr ⟨1, 0, by ring⟩

/-- The section evaluation map `T = Localization.Away h → R` extending `infinitySmoothEval`
on the neighborhood `D(h)` of `σ`. -/
noncomputable def shortCurveLocalEval (f g : R) :
    Localization.Away (shortCurveChartFactor f g) →+* R :=
  Localization.awayLift (infinitySmoothEval (shortCurve f g))
    (shortCurveChartFactor f g)
    (by rw [shortCurve_factor_eval]; exact isUnit_one)

private theorem shortCurveLocalEval_algebraMap_S (f g : R)
    (a : infinitySmoothRing (shortCurve f g)) :
    shortCurveLocalEval f g (algebraMap (infinitySmoothRing (shortCurve f g))
      (Localization.Away (shortCurveChartFactor f g)) a) =
      infinitySmoothEval (shortCurve f g) a := by
  simp only [shortCurveLocalEval, Localization.awayLift, IsLocalization.Away.lift_eq]

private theorem shortCurveLocalEval_algebraMap_R (f g : R) (r : R) :
    shortCurveLocalEval f g (algebraMap R
      (Localization.Away (shortCurveChartFactor f g)) r) = r := by
  rw [IsScalarTower.algebraMap_apply R (infinitySmoothRing (shortCurve f g))
    (Localization.Away (shortCurveChartFactor f g)), shortCurveLocalEval_algebraMap_S]
  exact infinitySmoothEval_algebraMap_R (shortCurve f g) r

private theorem shortCurveLocalEval_surjective (f g : R) :
    Function.Surjective (shortCurveLocalEval f g) := by
  intro r
  exact ⟨algebraMap R (Localization.Away (shortCurveChartFactor f g)) r,
    shortCurveLocalEval_algebraMap_R f g r⟩

/-- On `T = Localization.Away h`, the ideal of `σ` (`ker` of the section ring map) is generated
by the single element `u_T`. -/
theorem shortCurveLocalEval_ker (f g : R) :
    RingHom.ker (shortCurveLocalEval f g) =
      Ideal.span ({algebraMap (infinitySmoothRing (shortCurve f g))
        (Localization.Away (shortCurveChartFactor f g)) (chartU (shortCurve f g))} :
        Set (Localization.Away (shortCurveChartFactor f g))) := by
  have hunitT : IsUnit (algebraMap (infinitySmoothRing (shortCurve f g))
      (Localization.Away (shortCurveChartFactor f g)) (shortCurveChartFactor f g)) :=
    IsLocalization.Away.algebraMap_isUnit (shortCurveChartFactor f g)
  have hspan := shortCurve_localized_span_pair_eq f g
  have hmapI : (Ideal.span ({chartU (shortCurve f g), chartV (shortCurve f g)} :
        Set (infinitySmoothRing (shortCurve f g)))).map
      (algebraMap (infinitySmoothRing (shortCurve f g))
        (Localization.Away (shortCurveChartFactor f g))) =
      Ideal.span ({algebraMap (infinitySmoothRing (shortCurve f g))
        (Localization.Away (shortCurveChartFactor f g)) (chartU (shortCurve f g)),
        algebraMap (infinitySmoothRing (shortCurve f g))
        (Localization.Away (shortCurveChartFactor f g)) (chartV (shortCurve f g))} :
        Set (Localization.Away (shortCurveChartFactor f g))) :=
    map_span_pair _ _ _
  apply le_antisymm
  · intro s hs_mem
    obtain ⟨n, a, hs⟩ := IsLocalization.Away.surj
      (x := shortCurveChartFactor f g) s
    have happ := congrArg (shortCurveLocalEval f g) hs
    simp only [map_mul, map_pow, shortCurveLocalEval_algebraMap_S,
      shortCurve_factor_eval, one_pow] at happ
    simp only [mul_one, RingHom.mem_ker.mp hs_mem] at happ
    have ha0 : infinitySmoothEval (shortCurve f g) a = 0 := happ.symm
    have ha_span : a ∈ Ideal.span ({chartU (shortCurve f g), chartV (shortCurve f g)} :
        Set (infinitySmoothRing (shortCurve f g))) := by
      rw [← infinitySmoothEval_ker (shortCurve f g), RingHom.mem_ker]
      exact ha0
    have hmap_a := Ideal.mem_map_of_mem
      (algebraMap (infinitySmoothRing (shortCurve f g))
        (Localization.Away (shortCurveChartFactor f g))) ha_span
    rw [hmapI, hspan] at hmap_a
    rw [← hs] at hmap_a
    exact (ideal_mul_unit_mem_iff _ (hunitT.pow n)).mp hmap_a
  · rw [Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have h0 : shortCurveLocalEval f g (algebraMap (infinitySmoothRing (shortCurve f g))
        (Localization.Away (shortCurveChartFactor f g)) (chartU (shortCurve f g))) = 0 := by
      rw [shortCurveLocalEval_algebraMap_S]
      exact infinitySmoothEval_chartU (shortCurve f g)
    exact (RingHom.mem_ker).mpr h0

/-- The section `σ` as a morphism on the affine chart open `Spec (Localization.Away h)`. -/
noncomputable def shortCurveLocalSigma (f g : R) :=
  Spec.map (CommRingCat.ofHom (shortCurveLocalEval f g))

private def principalIdealComm (T : Type u) [CommRing T] (d : T) : Ideal T :=
  Ideal.span ({d} : Set T)

private noncomputable def specQuotientInclComm (T : Type u) [CommRing T] (J : Ideal T) :
    Spec (CommRingCat.of (T ⧸ J)) ⟶ Spec (CommRingCat.of T) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))

/-- The principal divisor `Z(u)` on the affine chart open `Spec (Localization.Away h)`. -/
noncomputable def shortCurveLocalDivU (f g : R) :=
  specQuotientInclComm (Localization.Away (shortCurveChartFactor f g))
    (principalIdealComm (Localization.Away (shortCurveChartFactor f g))
      (algebraMap (infinitySmoothRing (shortCurve f g))
        (Localization.Away (shortCurveChartFactor f g)) (chartU (shortCurve f g))))

/-- The principal divisor `Z(v)` (restriction of the homogeneous line `z = Z` to the smooth
infinity chart, localized to `D(h)`) on `Spec (Localization.Away h)`. -/
noncomputable def shortCurveLocalDivV (f g : R) :=
  specQuotientInclComm (Localization.Away (shortCurveChartFactor f g))
    (principalIdealComm (Localization.Away (shortCurveChartFactor f g))
      (algebraMap (infinitySmoothRing (shortCurve f g))
        (Localization.Away (shortCurveChartFactor f g)) (chartV (shortCurve f g))))

/-- On `Spec (Localization.Away h)` the Cartier ideal sheaf of `Z(u)` equals the ideal sheaf of
the section `σ` (`div(u) = σ` on `D(h)`). -/
theorem shortCurveLocalDivU_ker_eq (f g : R) :
    (shortCurveLocalDivU f g).ker = (shortCurveLocalSigma f g).ker := by
  apply idealSheafData_eq_of_top_map
  calc _ = Ideal.span ({algebraMap (infinitySmoothRing (shortCurve f g))
        (Localization.Away (shortCurveChartFactor f g)) (chartU (shortCurve f g))} :
        Set (Localization.Away (shortCurveChartFactor f g))) := by
      exact BirkarProblem6.Rules.specQuotient_ker_ideal_top_map _ _
    _ = _ := by
      exact (specMap_ker_ideal_top_map
        (A := CommRingCat.of (Localization.Away (shortCurveChartFactor f g)))
        (B := CommRingCat.of R)
        (shortCurveLocalEval f g) _ (shortCurveLocalEval_ker f g)
        (shortCurveLocalEval_surjective f g)).symm

/-- **`div(z) = 3 · div(u)`** on `D(h)`: the kernel ideal sheaf of `Z(v)` is the cube of the
kernel ideal sheaf of `Z(u)` in `Scheme.IdealSheafData`. -/
theorem shortCurveLocalDivV_ker_eq_pow (f g : R) :
    (shortCurveLocalDivV f g).ker = ((shortCurveLocalDivU f g).ker) ^ 3 := by
  apply idealSheafData_eq_of_top_map
  let U₀ : (Spec (CommRingCat.of (Localization.Away (shortCurveChartFactor f g)))).affineOpens :=
    ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of (Localization.Away (shortCurveChartFactor f g))))⟩
  let gΓ := (Scheme.ΓSpecIso
    (CommRingCat.of (Localization.Away (shortCurveChartFactor f g)))).hom.hom
  let Ku : Ideal (CommRingCat.of (Localization.Away (shortCurveChartFactor f g))) :=
    (shortCurveLocalDivU f g).ker.ideal U₀
  have hku : (Ku.map gΓ) =
      Ideal.span ({algebraMap (infinitySmoothRing (shortCurve f g))
        (Localization.Away (shortCurveChartFactor f g)) (chartU (shortCurve f g))} :
        Set (Localization.Away (shortCurveChartFactor f g))) := by
    exact BirkarProblem6.Rules.specQuotient_ker_ideal_top_map _ _
  have e1 : (((shortCurveLocalDivU f g).ker ^ 3).ideal U₀).map gΓ =
      (Ku ^ 3).map gΓ := rfl
  have e2 : (Ku ^ 3).map gΓ = (Ku.map gΓ) ^ 3 := by
    simp only [Ideal.map_pow]
  have e3 : (Ku.map gΓ) ^ 3 =
      (Ideal.span ({algebraMap (infinitySmoothRing (shortCurve f g))
        (Localization.Away (shortCurveChartFactor f g)) (chartU (shortCurve f g))} :
        Set (Localization.Away (shortCurveChartFactor f g)))) ^ 3 :=
    congrArg (fun J : Ideal (CommRingCat.of (Localization.Away (shortCurveChartFactor f g))) =>
      J ^ 3) hku
  calc _ = Ideal.span ({algebraMap (infinitySmoothRing (shortCurve f g))
        (Localization.Away (shortCurveChartFactor f g)) (chartV (shortCurve f g))} :
        Set (Localization.Away (shortCurveChartFactor f g))) := by
      exact BirkarProblem6.Rules.specQuotient_ker_ideal_top_map _ _
    _ = (Ideal.span ({algebraMap (infinitySmoothRing (shortCurve f g))
        (Localization.Away (shortCurveChartFactor f g)) (chartU (shortCurve f g))} :
        Set (Localization.Away (shortCurveChartFactor f g)))) ^ 3 :=
      shortCurve_localized_span_V_eq_pow f g
    _ = _ := (e1.trans (e2.trans e3)).symm

/-- **`div(z) = 3 · σ`** on `D(h)`: the Cartier ideal sheaf of the line `z` (`v = Z/Y`) equals
the cube of the ideal sheaf of the section `σ` in `Scheme.IdealSheafData`. -/
theorem shortCurveLocalDivV_ker_eq_sigma_ker_pow (f g : R) :
    (shortCurveLocalDivV f g).ker = ((shortCurveLocalSigma f g).ker) ^ 3 := by
  rw [shortCurveLocalDivV_ker_eq_pow, shortCurveLocalDivU_ker_eq]

end BirkarProblem6.StringTheory

end
