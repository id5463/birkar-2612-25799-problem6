import Mathlib
import Aglib.AlgebraicGeometry.EllipticCurve.Weierstrass.Projective
import Aglib.AlgebraicGeometry.EllipticCurve.Weierstrass.AffineChart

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

## The remaining link to `weierstrassRing f g` (stated in prose, not formalized here)

The affine ring of `WeierstrassHigherDim.lean`,
`weierstrassRing f g = R[x, y] / ⟨y² - x³ - f x - g⟩` (variables `0 = x`, `1 = y`), and Aglib's
`affineRing (shortCurve f g) = AdjoinRoot (shortCurve f g).toAffine.polynomial` are isomorphic:
`Polynomial.Bivariate.equivMvPolynomial R : R[X][Y] ≃ₐ[R] MvPolynomial (Fin 2) R`
(`C X ↦ X 0`, `Y ↦ X 1`, `C (C a) ↦ C a`) sends
`(shortCurve f g).toAffine.polynomial = Y² - C (X³ + C f * X + C g)` (for `a₁ = a₂ = a₃ = 0`)
to `X 1 ^ 2 - (X 0 ^ 3 + C f * X 0 + C g)`, which is `weierstrassPoly f g` up to ring
re-association; hence it induces a ring equivalence on the quotients,
`weierstrassRing f g ≃+* affineRing (shortCurve f g) = (shortCurve f g).toAffine.CoordinateRing`.
Composing with `affineChart (shortCurve f g)` presents the affine `weierstrassScheme f g` as the
`z`-chart of the projective `shortCurveScheme f g`, whose open range is
`Proj.basicOpen (grading (shortCurve f g)) (coordinate (shortCurve f g) 2)`.
That quotient computation could not be machine-checked where this file was written, so it is
*not* asserted here; every declaration below is complete.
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

end BirkarProblem6.StringTheory
