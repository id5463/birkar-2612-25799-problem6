import Mathlib
import Aglib.AlgebraicGeometry.EllipticCurve.Weierstrass.Projective
import Aglib.AlgebraicGeometry.EllipticCurve.Weierstrass.AffineChart
import Aglib.AlgebraicGeometry.EllipticCurve.Weierstrass.SmoothLoci
import BirkarProblem6.StringTheory.WeierstrassHigherDim

/-!
# The projective Weierstrass cubic over a general base (globalizing `weierstrassScheme`)

`docs/WeierstrassHigherDim.md`, §5-2: globalize the affine Weierstrass family
`weierstrassScheme f g = Spec (R[x, y] / ⟨y² - x³ - f x - g⟩)` of
`BirkarProblem6.StringTheory.WeierstrassHigherDim` to a projective hypersurface in
`ℙ_B(O_B ⊕ L⁻² ⊕ L⁻³)`, using Mathlib's `Proj`.

The projective object is Aglib's (`kangxyz/aglib`, same toolchain v4.34.1):

* `WeierstrassCurve.Projective.scheme W = Proj (grading W)`, the literal projective cubic
  `V(W(X, Y, Z)) ⊂ ℙ²_B` with `W(X, Y, Z) = Y²Z + a₁XYZ + a₃YZ² - (X³ + a₂X²Z + a₄XZ² + a₆Z³)`
  and homogeneous coordinate ring
  `MvPolynomial (Fin 3) R ⧸ WeierstrassCurve.Projective.cubicIdeal W`;
* `WeierstrassCurve.Projective.structureMap W : scheme W ⟶ Spec R`, which is **proper**
  (`WeierstrassCurve.Projective.structureMap_proper`);
* `WeierstrassCurve.Projective.chart W i : Spec (chartRing W i) ⟶ scheme W`, the open
  immersion `Proj.awayι` of the standard chart `D₊(coordinate W i)`, with range
  `Proj.basicOpen (grading W) (coordinate W i)` (`chart_range`), and the canonical affine
  `z`-chart
  `WeierstrassCurve.Projective.affineChart W : Spec (affineRing W) ⟶ scheme W`
  (`affineChart_open`, `affineChart_range`, `affineChart_structure`) where
  `affineRing W = W.toAffine.CoordinateRing = AdjoinRoot W.toAffine.polynomial` and
  `affineChartRingEquiv W : affineRing W ≃+* chartRing W 2`.

Here we specialize to the *short* Weierstrass equation `y² = x³ + f x + g`
(`a₁ = a₂ = a₃ = 0`, `a₄ = f`, `a₆ = g`), which is exactly `weierstrassPoly f g = 0` of
`WeierstrassHigherDim.lean`.

## Contents

* `shortCurve f g : WeierstrassCurve R` — the short Weierstrass curve from `(f g : R)`;
* `shortCurveScheme f g` — the projective model `Proj (grading (shortCurve f g))`;
* `shortCurveStructureMap f g` — its structure morphism to `Spec R`;
* `shortCurveScheme_isProper` — **properness** of the projective model over `Spec R`
  (Aglib's `structureMap_proper`), valid over every commutative base ring `R`
  (e.g. `R = ℂ[b₀, …, b_{n-1}]`, a projective Weierstrass family over any projective base);
* `shortCurve_affineChart_open`, `shortCurve_affineChart_structure`,
  `shortCurve_affineChart_range`: the `z`-chart of the projective model is the spectrum of the
  affine coordinate ring `affineRing (shortCurve f g)`, it is an open immersion, its open
  range is the basic open `D₊` of the third projective coordinate, and its map to `Spec R` is
  `Spec` of the algebra structure map of that affine ring;
* `shortCurve_chart_open` — the canonical chart `D₊(coordinate W 2)` is an open immersion;
* `shortCurve_affineChartRingEquiv` — the degree-zero localization `chartRing W 2` of the
  `z`-chart is the affine Weierstrass ring `affineRing W = AdjoinRoot W.toAffine.polynomial`.

## The link to `weierstrassRing f g` (formalized here)

The affine ring of `WeierstrassHigherDim.lean`,
`weierstrassRing f g = R[x, y] / ⟨y² - x³ - f x - g⟩` (variables `0 = x`, `1 = y`), is Aglib's
two-variable affine Weierstrass ring `affineEquationRing (shortCurve f g)`: Aglib's literal affine
equation `affineEquation (shortCurve f g)` is *literally* `weierstrassPoly f g`
(`affineEquation_shortCurve`), hence the defining ideals agree (`weierstrassIdeal_eq`) and
Mathlib's `Ideal.quotientEquivAlgOfEq` gives the `R`-algebra equivalence
`weierstrassRing f g ≃ₐ[R] affineEquationRing (shortCurve f g)`
(`weierstrassRingAffineEquationRingAlgEquiv`). Composing with Aglib's `affineEquationEquiv`
(`affineEquationRing W ≃ₐ[R] affineRing W`) yields
`weierstrassRing f g ≃ₐ[R] affineRing (shortCurve f g)`
(`weierstrassRingAffineRingAlgEquiv`, and its `.toRingEquiv`
`weierstrassRingAffineRingEquiv : weierstrassRing f g ≃+* affineRing (shortCurve f g)` where
`affineRing W = W.toAffine.CoordinateRing = AdjoinRoot W.toAffine.polynomial`); composing further
with Aglib's `affineChartRingEquiv` gives
`weierstrassRingChartRingEquiv : weierstrassRing f g ≃+* chartRing (shortCurve f g) 2`.

Transporting Aglib's `affineChart (shortCurve f g)` along `weierstrassRingAffineRingEquiv` gives the
chart morphism

* `weierstrassChart f g : weierstrassScheme f g ⟶ shortCurveScheme f g`,

i.e. the affine Weierstrass scheme `weierstrassScheme f g = Spec (weierstrassRing f g)` is presented
as the `z`-chart of the projective model `shortCurveScheme f g`: it is an open immersion
(`weierstrassChart_open`) whose open range is the basic open
`Proj.basicOpen (grading (shortCurve f g)) (coordinate (shortCurve f g) 2)` of the third projective
coordinate (`weierstrassChart_range`), and it respects the structure morphisms to `Spec R`:
`weierstrassChart f g ≫ shortCurveStructureMap f g = Spec.map (CommRingCat.ofHom (weierstrassAlgMap f g))`
(`weierstrassChart_structure`), where `weierstrassAlgMap f g : R →+* weierstrassRing f g` is the
`R`-algebra structure map of the affine model (`weierstrassAlgMap_eq_algebraMap`). The projective
model is proper over `Spec R` (`shortCurveScheme_isProper`).
-/

namespace BirkarProblem6.StringTheory

open CategoryTheory AlgebraicGeometry MvPolynomial

open scoped AlgebraicGeometry

universe u

/-- The short Weierstrass curve `y² = x³ + f x + g` over `R`: the Weierstrass curve with
`a₁ = a₂ = a₃ = 0`, `a₄ = f`, `a₆ = g`. -/
def shortCurve {R : Type u} [CommRing R] (f g : R) : WeierstrassCurve R :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := f, a₆ := g }

@[simp] lemma shortCurve_a₁ {R : Type u} [CommRing R] (f g : R) :
    (shortCurve f g).a₁ = 0 := rfl
@[simp] lemma shortCurve_a₂ {R : Type u} [CommRing R] (f g : R) :
    (shortCurve f g).a₂ = 0 := rfl
@[simp] lemma shortCurve_a₃ {R : Type u} [CommRing R] (f g : R) :
    (shortCurve f g).a₃ = 0 := rfl
@[simp] lemma shortCurve_a₄ {R : Type u} [CommRing R] (f g : R) :
    (shortCurve f g).a₄ = f := rfl
@[simp] lemma shortCurve_a₆ {R : Type u} [CommRing R] (f g : R) :
    (shortCurve f g).a₆ = g := rfl

/-- The projective Weierstrass cubic over `R` cut out by the short equation `y² = x³ + f x + g`:
Aglib's `Proj` of the graded homogeneous coordinate ring, i.e. the closed hypersurface
`V(Y²Z - X³ - f XZ² - g Z³) ⊂ ℙ²_R`. -/
noncomputable abbrev shortCurveScheme {R : Type u} [CommRing R] (f g : R) :=
  WeierstrassCurve.Projective.scheme (shortCurve f g)

/-- The structure morphism `shortCurveScheme f g ⟶ Spec R` of the projective Weierstrass model. -/
noncomputable abbrev shortCurveStructureMap {R : Type u} [CommRing R] (f g : R) :=
  WeierstrassCurve.Projective.structureMap (shortCurve f g)

/-- **Properness of the projective Weierstrass model** over `Spec R`: Aglib's
`structureMap_proper`, valid over every commutative base ring. -/
theorem shortCurveScheme_isProper {R : Type u} [CommRing R] (f g : R) :
    IsProper (shortCurveStructureMap f g) :=
  WeierstrassCurve.Projective.structureMap_proper (shortCurve f g)

/-- The `z`-chart `Spec (affineRing (shortCurve f g))` of the projective cubic is an open
immersion into the projective model (Aglib's `affineChart_open`). -/
theorem shortCurve_affineChart_open {R : Type u} [CommRing R] (f g : R) :
    IsOpenImmersion (WeierstrassCurve.Projective.affineChart (shortCurve f g)) :=
  WeierstrassCurve.Projective.affineChart_open (shortCurve f g)

/-- The `z`-chart `Spec (affineRing (shortCurve f g))` of the projective cubic maps to `Spec R`
by `Spec` of the algebra structure map `R → affineRing (shortCurve f g)` of the affine
coordinate ring (Aglib's `affineChart_structure`). -/
theorem shortCurve_affineChart_structure {R : Type u} [CommRing R] (f g : R) :
    WeierstrassCurve.Projective.affineChart (shortCurve f g) ≫
        WeierstrassCurve.Projective.structureMap (shortCurve f g) =
      Spec.map (CommRingCat.ofHom
        (algebraMap R (WeierstrassCurve.Projective.affineRing (shortCurve f g)))) :=
  WeierstrassCurve.Projective.affineChart_structure (shortCurve f g)

/-- The open range of the `z`-chart of the projective model is the basic open of the third
projective coordinate `D₊(coordinate W 2)` (Aglib's `affineChart_range`). -/
theorem shortCurve_affineChart_range {R : Type u} [CommRing R] (f g : R) :
    (WeierstrassCurve.Projective.affineChart (shortCurve f g)).opensRange =
      Proj.basicOpen (WeierstrassCurve.Projective.grading (shortCurve f g))
        (WeierstrassCurve.Projective.coordinate (shortCurve f g) 2) :=
  WeierstrassCurve.Projective.affineChart_range (shortCurve f g)

/-- The same `z`-chart, as Aglib's canonical chart `D₊(coordinate W 2)` into the projective
model: an open immersion (Aglib's `chart_open`). -/
theorem shortCurve_chart_open {R : Type u} [CommRing R] (f g : R) :
    IsOpenImmersion (WeierstrassCurve.Projective.chart (shortCurve f g) 2) :=
  WeierstrassCurve.Projective.chart_open (shortCurve f g) 2

/-- The graded coordinate ring of the `z`-chart is canonically the affine Weierstrass coordinate
ring `affineRing (shortCurve f g) = AdjoinRoot (shortCurve f g).toAffine.polynomial`
(Aglib's `affineChartRingEquiv`). -/
noncomputable def shortCurve_affineChartRingEquiv {R : Type u} [CommRing R] (f g : R) :
    WeierstrassCurve.Projective.affineRing (shortCurve f g) ≃+*
      WeierstrassCurve.Projective.chartRing (shortCurve f g) 2 :=
  WeierstrassCurve.Projective.affineChartRingEquiv (shortCurve f g)

/-! ### The ring isomorphism with `weierstrassRing f g` -/

/-- Aglib's literal short affine Weierstrass equation `affineEquation (shortCurve f g)` is the
repo's `weierstrassPoly f g = x₁² - x₀³ - f x₀ - g`. -/
lemma affineEquation_shortCurve {R : Type u} [CommRing R] (f g : R) :
    WeierstrassCurve.Projective.affineEquation (shortCurve f g) = weierstrassPoly f g := by
  simp only [WeierstrassCurve.Projective.affineEquation, weierstrassPoly, shortCurve_a₁,
    shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆, MvPolynomial.C_0,
    zero_mul, add_zero]
  ring

/-- The defining principal ideal of `weierstrassRing f g` is Aglib's defining ideal of the
two-variable affine Weierstrass ring `affineEquationRing (shortCurve f g)`. -/
lemma weierstrassIdeal_eq {R : Type u} [CommRing R] (f g : R) :
    Ideal.span ({weierstrassPoly f g} : Set (MvPolynomial (Fin 2) R)) =
      Ideal.span (Set.range (fun _ : Unit =>
        WeierstrassCurve.Projective.affineEquation (shortCurve f g))) := by
  rw [affineEquation_shortCurve, Set.range_const]

/-- **The affine Weierstrass ring `weierstrassRing f g` is Aglib's two-variable affine Weierstrass
ring `affineEquationRing (shortCurve f g)`**, as `R`-algebras. -/
noncomputable def weierstrassRingAffineEquationRingAlgEquiv {R : Type u} [CommRing R] (f g : R) :
    weierstrassRing f g ≃ₐ[R]
      WeierstrassCurve.Projective.affineEquationRing (shortCurve f g) :=
  Ideal.quotientEquivAlgOfEq R (weierstrassIdeal_eq f g)

/-- **The affine Weierstrass ring `weierstrassRing f g` is Aglib's affine Weierstrass coordinate
ring `affineRing (shortCurve f g) = AdjoinRoot (shortCurve f g).toAffine.polynomial`**, as
`R`-algebras (Aglib's `affineEquationEquiv`). -/
noncomputable def weierstrassRingAffineRingAlgEquiv {R : Type u} [CommRing R] (f g : R) :
    weierstrassRing f g ≃ₐ[R] WeierstrassCurve.Projective.affineRing (shortCurve f g) :=
  (weierstrassRingAffineEquationRingAlgEquiv f g).trans
    (WeierstrassCurve.Projective.affineEquationEquiv (shortCurve f g))

/-- **The affine Weierstrass ring `weierstrassRing f g` is the affine Weierstrass coordinate ring
`affineRing (shortCurve f g)`**, as a ring equivalence. -/
noncomputable def weierstrassRingAffineRingEquiv {R : Type u} [CommRing R] (f g : R) :
    weierstrassRing f g ≃+* WeierstrassCurve.Projective.affineRing (shortCurve f g) :=
  (weierstrassRingAffineRingAlgEquiv f g).toRingEquiv

/-- **The affine Weierstrass ring `weierstrassRing f g` is the degree-zero localization
`chartRing (shortCurve f g) 2` of the `z`-chart of the projective model** (Aglib's
`affineChartRingEquiv`). -/
noncomputable def weierstrassRingChartRingEquiv {R : Type u} [CommRing R] (f g : R) :
    weierstrassRing f g ≃+* WeierstrassCurve.Projective.chartRing (shortCurve f g) 2 :=
  (weierstrassRingAffineRingEquiv f g).trans
    (WeierstrassCurve.Projective.affineChartRingEquiv (shortCurve f g))

/-- `weierstrassAlgMap f g` is the `R`-algebra structure map `R →+* weierstrassRing f g`. -/
lemma weierstrassAlgMap_eq_algebraMap {R : Type u} [CommRing R] (f g : R) :
    weierstrassAlgMap f g = algebraMap R (weierstrassRing f g) := by
  apply RingHom.ext
  intro r
  rfl

/-- The inverse of the ring equivalence `weierstrassRing f g ≃+* affineRing (shortCurve f g)` sends
base-ring constants to base-ring constants. -/
lemma weierstrassRingAffineRingEquiv_symm_algebraMap {R : Type u} [CommRing R] (f g : R) (r : R) :
    (weierstrassRingAffineRingEquiv f g).symm
        (algebraMap R (WeierstrassCurve.Projective.affineRing (shortCurve f g)) r) =
      algebraMap R (weierstrassRing f g) r := by
  have h : (weierstrassRingAffineRingEquiv f g) (algebraMap R (weierstrassRing f g) r) =
      algebraMap R (WeierstrassCurve.Projective.affineRing (shortCurve f g)) r :=
    (weierstrassRingAffineRingAlgEquiv f g).commutes r
  rw [← h]
  exact (weierstrassRingAffineRingEquiv f g).symm_apply_apply _

/-- The inverse ring homomorphism of `weierstrassRingAffineRingEquiv f g`, composed with the
structure map of the affine coordinate ring, is the `R`-algebra structure map
`algebraMap R (weierstrassRing f g)`. -/
lemma weierstrassRingAffineRingEquiv_symm_comp_algebraMap {R : Type u} [CommRing R] (f g : R) :
    (weierstrassRingAffineRingEquiv f g).symm.toRingHom.comp
        (algebraMap R (WeierstrassCurve.Projective.affineRing (shortCurve f g))) =
      algebraMap R (weierstrassRing f g) := by
  apply RingHom.ext
  intro r
  rw [RingHom.comp_apply]
  exact weierstrassRingAffineRingEquiv_symm_algebraMap f g r

/-! ### The `z`-chart of the projective model with domain `weierstrassScheme f g` -/

/-- **The affine Weierstrass scheme `weierstrassScheme f g` as the `z`-chart of the projective
model `shortCurveScheme f g`**: `Spec` of the ring equivalence `weierstrassRingAffineRingEquiv`,
composed with Aglib's `affineChart (shortCurve f g)`. -/
noncomputable def weierstrassChart {R : Type u} [CommRing R] (f g : R) :
    weierstrassScheme f g ⟶ shortCurveScheme f g :=
  Spec.map (CommRingCat.ofHom
      (weierstrassRingAffineRingEquiv f g).symm.toRingHom) ≫
    WeierstrassCurve.Projective.affineChart (shortCurve f g)

/-- **The affine Weierstrass scheme `weierstrassScheme f g` is an open subscheme of the projective
Weierstrass model `shortCurveScheme f g`.** -/
instance weierstrassChart_open {R : Type u} [CommRing R] (f g : R) :
    IsOpenImmersion (weierstrassChart f g) := by
  dsimp only [weierstrassChart, weierstrassScheme]
  have hIso : IsIso (Spec.map (CommRingCat.ofHom
      (weierstrassRingAffineRingEquiv f g).symm.toRingHom)) :=
    (Scheme.Spec.mapIso
      (RingEquiv.toCommRingCatIso (weierstrassRingAffineRingEquiv f g).symm).op).isIso_hom
  have h1 : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (weierstrassRingAffineRingEquiv f g).symm.toRingHom)) :=
    @IsOpenImmersion.of_isIso _ _ _ hIso
  have h2 : IsOpenImmersion (WeierstrassCurve.Projective.affineChart (shortCurve f g)) :=
    WeierstrassCurve.Projective.affineChart_open (shortCurve f g)
  exact @IsOpenImmersion.comp _ _ _ _ _ h1 h2

/-- **The open range of the chart is the basic open `D₊(coordinate W 2)`** of the third projective
coordinate. -/
theorem weierstrassChart_range {R : Type u} [CommRing R] (f g : R) :
    (weierstrassChart f g).opensRange =
      Proj.basicOpen (WeierstrassCurve.Projective.grading (shortCurve f g))
        (WeierstrassCurve.Projective.coordinate (shortCurve f g) 2) := by
  dsimp only [weierstrassChart, weierstrassScheme]
  have hIso : IsIso (Spec.map (CommRingCat.ofHom
      (weierstrassRingAffineRingEquiv f g).symm.toRingHom)) :=
    (Scheme.Spec.mapIso
      (RingEquiv.toCommRingCatIso (weierstrassRingAffineRingEquiv f g).symm).op).isIso_hom
  exact (@Scheme.Hom.opensRange_comp_of_isIso _ _ _ _ _ hIso).trans
    (WeierstrassCurve.Projective.affineChart_range (shortCurve f g))

/-- **The chart map is compatible with the structure morphisms to `Spec R`**: composing it with
the structure map of the projective model recovers the affine structure map
`Spec.map (weierstrassAlgMap f g)` of `weierstrassScheme f g`. -/
theorem weierstrassChart_structure {R : Type u} [CommRing R] (f g : R) :
    weierstrassChart f g ≫ shortCurveStructureMap f g =
      Spec.map (CommRingCat.ofHom (weierstrassAlgMap f g)) := by
  dsimp only [weierstrassChart, weierstrassScheme, shortCurveStructureMap]
  rw [Category.assoc, WeierstrassCurve.Projective.affineChart_structure, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, weierstrassRingAffineRingEquiv_symm_comp_algebraMap,
    weierstrassAlgMap_eq_algebraMap]

end BirkarProblem6.StringTheory
