import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Aglib.AlgebraicGeometry.Modules.ZeroLocus
import Aglib.AlgebraicGeometry.Modules.ZeroLocus.Pullback
import Aglib.AlgebraicGeometry.Modules.Invertible.ZeroLocus.Regular
import Aglib.AlgebraicGeometry.Modules.Invertible.ZeroLocus.Uniqueness
import Aglib.AlgebraicGeometry.Modules.Invertible.ZeroLocus.IntegralFibre
import Aglib.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
import Aglib.AlgebraicGeometry.EffectiveCartierDivisor.Relative.ZeroScheme
import Aglib.AlgebraicGeometry.IdealSheaf.Comap

/-!
# The Cartier zero-locus divisor rule

A scheme-level "Cartier zero-locus" divisor rule: the zero scheme of a
module-to-unit map `φ : M ⟶ O_X` (in the orientation of Aglib's `sectionImageIdeal` /
`imageIdealData` / `zeroScheme` / `zeroInclusion`) is a **relative effective Cartier
divisor** of `X` over a base `T`.  This file packages Aglib's zero locus of a section
of a line bundle as a divisor object and proves the structural properties demanded of
a divisor rule:

* `IsCartierZeroDivisor p φ` — the predicate: `p : X ⟶ T` and `φ : M ⟶ O_X` such
  that `zeroInclusion φ : zeroScheme φ ⟶ X` is a relative effective Cartier divisor
  over `p` (Aglib's `Scheme.Hom.IsRelativeEffectiveCartier`).
* `isEffectiveCartier_zeroInclusion` — for a **line bundle** `L` and a monic
  `φ : L ⟶ O_X`, the zero locus is an effective Cartier divisor: its ideal module
  `idealModule (zeroInclusion φ)` is isomorphic to `L`
  (`AlgebraicGeometry.Scheme.Modules.Invertible.zeroIdealLineBundleIso`), hence
  locally rank one (`zeroIdealLineBundle`).
* `zeroInclusion_idealModule_iso_lineBundle` — that isomorphism, exposed.
* `isCartierZeroDivisor_of_mono_flat` — monic `φ` on a line bundle plus flatness of
  `zeroInclusion φ ≫ p` gives the relative Cartier condition.
* `classOf_idealModule_zeroInclusion` — the Cartier ideal sheaf has the class of `L`.
* `isCartierZeroDivisor_pullbackToUnit` — **base change**: along any cartesian square
  `IsPullback b p' p g`, the pulled-back map
  `pullbackToUnit b φ : b^* M ⟶ O_{X'}` (`Scheme.Modules.Hom.pullbackToUnit`) has
  again a Cartier zero locus over `p'`.  Proof: `imageIdealData_pullback` identifies
  the pulled-back image ideal with `(imageIdealData φ).comap b`, the subschemes form a
  cartesian square (`Scheme.IdealSheafData.isPullback_subschemeMap_comap`), Aglib's
  `Scheme.Hom.IsRelativeEffectiveCartier.of_isPullback` gives the Cartier property for
  `(I.comap b).subschemeι`, and `zeroSchemeIsoOfImageIdealDataEq` +
  `zeroIdealInclusionIso` + `IsRelativeEffectiveCartier.of_iso` transport it to
  `zeroInclusion (pullbackToUnit b φ)`.
* `isCartierZeroDivisor_precomp_iso`, `isCartierZeroDivisor_precomp_iso_iff` —
  **isomorphism invariance**: replacing `φ` by `e.hom ≫ φ` for an isomorphism
  `e : M ≅ N` does not change whether the zero locus is a Cartier divisor (Aglib's
  `imageIdealData_precomp_iso`, `zeroSchemeIsoOfImageIdealDataEq`).
* `IsCartierZeroSection p L σ` — the same rule for a **section** `σ : O_X ⟶ L` of a
  line bundle, via the dual contraction `sectionContraction L σ : L^∨ ⟶ O_X`;
  `isCartierZeroSection_of_geometricallyIntegral` — over a flat, locally finitely
  presented, geometrically integral morphism, a section nonzero on every geometric
  fibre defines a Cartier zero divisor
  (`isRelativeEffectiveCartier_zeroInclusion_sectionContraction_of_geometricallyIntegral`,
  Kleiman, *The Picard scheme*, Thm 3.13 / Lemma 3.4); and
  `isCartierZeroSection_of_mono_flat` — the monic + flat form.

## Roadmap: an instance of `BirkarProblem6.Core.FunctorialDivisorRule`

The optional `FunctorialDivisorRule` instance with `Div` = Aglib's Cartier zero-locus
divisor is *not* attempted here; the obstruction is structural.  In

`FunctorialDivisorRule {Base : Type u} [Category.{v} Base] (F S' : Baseᵒᵖ ⥤ Type v) (Div : Base → Type v)`

the *same* universe `v` is used for the categorical level of `Base` and for the values
`Div S`.  Taking `Base := Scheme.{u}ᵒᵖ` (objects are schemes, so `divPullback` is
pullback of the divisor) puts `Base : Type (u + 1)` with `Category.{u} Base`, but a
`Div S` carrying a scheme — a pair `(p : X ⟶ S, φ)` with `IsCartierZeroDivisor p φ` —
is `Type (u + 1)`-valued, not `Type u`-valued.  Passing to affine bases
`Base := (CommRingCat.{0})ᵒᵖ` avoids the universe clash only by replacing schemes with
rings: `Div S : Type 0` cannot carry `(X, φ)`, and a Cartier zero locus is a scheme,
not a ring element.  A faithful instance therefore needs one of: (a) a
universe-polymorphic `FunctorialDivisorRule` separating the category level from the
value level, or (b) a `Base` built from a small full subcategory of affine bases with
`Div S` = principal data over `Spec R`.  With the definitions below in place, the
instance data would be:

* `divPullback g D` — pullback of the divisor along `g`, supplied at the level of
  predicates by `isCartierZeroDivisor_pullbackToUnit` (the pulled-back map is
  `pullbackToUnit`), together with chosen pullbacks along `Spec`-maps and the coherence
  isomorphism `Scheme.Modules.pullbackUnitIso`;
* `assign S x` — the Cartier zero locus of the section attached to the moduli point
  `x : F.obj (op S)`;
* `assign_baseChange` — a *definitional* equality of divisor objects requires choosing
  the pulled-back zero scheme to *be* `zeroScheme (pullbackToUnit b φ)`; the two are
  canonically isomorphic (`zeroSchemeIsoOfImageIdealDataEq` ≫ `zeroIdealInclusionIso`),
  not literally equal.

## Conventions

Everything is stated in Aglib's notation: for
`φ : M ⟶ (show X.Modules from SheafOfModules.unit X.ringCatSheaf)`,
`zeroScheme φ := (imageIdealData φ).subscheme` and
`zeroInclusion φ := (imageIdealData φ).subschemeι : zeroScheme φ ⟶ X`.
-/

noncomputable section

set_option autoImplicit false

-- NOTE: Aglib's files set `backward.isDefEq.respectTransparency false` (a performance
-- workaround).  We deliberately keep Lean's default transparency here, because the proofs
-- below identify Aglib's `zeroInclusion φ` with its unfolding
-- `(imageIdealData φ).subschemeι` definitionally (e.g. when feeding `h : IsCartierZeroDivisor p φ`
-- to `IsRelativeEffectiveCartier.of_isPullback`, whose cartesian square is stated for
-- `((imageIdealData φ).comap b).subschemeι`).

namespace BirkarProblem6.Rules

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Modules.Hom
open AlgebraicGeometry.Scheme.Modules.Invertible

universe u

/-! ## The predicate -/

/-- **The Cartier zero-locus predicate.**  A module-to-unit map `φ : M ⟶ O_X` has
*Cartier zero locus* over `p : X ⟶ T` if the zero scheme `zeroScheme φ`, included in
`X` by `zeroInclusion φ`, is a relative effective Cartier divisor of `X` over `T`
(Aglib's `Scheme.Hom.IsRelativeEffectiveCartier`): a closed immersion whose actual
kernel ideal module is locally free of rank one and flat over `T`. -/
abbrev IsCartierZeroDivisor {X T : Scheme.{u}} (p : X ⟶ T) {M : X.Modules}
    (φ : M ⟶ (show X.Modules from SheafOfModules.unit X.ringCatSheaf)) : Prop :=
  IsRelativeEffectiveCartier (zeroInclusion φ) p

/-! ## Effective Cartier for monic line-bundle maps -/

/-- **The zero scheme of a monic line-bundle-to-unit map is an effective Cartier
divisor.**  `zeroIdealFactor` identifies `L` with `idealModule (zeroInclusion φ)`
(`AlgebraicGeometry.Scheme.Modules.Invertible.zeroIdealLineBundleIso`), so the Cartier
ideal module is locally free of rank one
(`AlgebraicGeometry.Scheme.Modules.Invertible.zeroIdealLineBundle`). -/
theorem isEffectiveCartier_zeroInclusion {X : Scheme.{u}} (L : LineBundle X)
    (φ : (show X.Modules from L.val) ⟶
      (show X.Modules from SheafOfModules.unit X.ringCatSheaf)) [Mono φ] :
    IsEffectiveCartier (zeroInclusion φ) where
  isClosedImmersion := inferInstance
  isLocallyRankOne := (zeroIdealLineBundle L φ).property

/-- The zero-locus ideal module of a monic line-bundle map is the line bundle `L`
itself, as an isomorphism of module sheaves. -/
def zeroInclusion_idealModule_iso_lineBundle {X : Scheme.{u}} (L : LineBundle X)
    (φ : (show X.Modules from L.val) ⟶
      (show X.Modules from SheafOfModules.unit X.ringCatSheaf)) [Mono φ] :
    L.val ≅ idealModule (zeroInclusion φ) :=
  zeroIdealLineBundleIso L φ

/-- **Relative effective Cartier from monicity and flatness.**  If `φ : L ⟶ O_X` is
monic on a line bundle and `zeroInclusion φ ≫ p` is flat, then the zero locus of `φ`
is a relative effective Cartier divisor over `p`. -/
theorem isCartierZeroDivisor_of_mono_flat {X T : Scheme.{u}} {p : X ⟶ T}
    (L : LineBundle X)
    (φ : (show X.Modules from L.val) ⟶
      (show X.Modules from SheafOfModules.unit X.ringCatSheaf)) [Mono φ]
    (hflat : Flat (zeroInclusion φ ≫ p)) :
    IsCartierZeroDivisor p φ :=
  { isClosedImmersion := inferInstance
    isLocallyRankOne := (zeroIdealLineBundle L φ).property
    flat := hflat }

/-- The class of the Cartier ideal sheaf of the zero locus of a monic line-bundle map
is the class of the line bundle `L` (`zeroIdealLineBundle_class`, restated as a
corollary of the Aglib interface). -/
theorem classOf_idealModule_zeroInclusion {X : Scheme.{u}}
    (L : LineBundle X)
    (φ : (show X.Modules from L.val) ⟶
      (show X.Modules from SheafOfModules.unit X.ringCatSheaf)) [Mono φ] :
    classOf X (zeroIdealLineBundle L φ) = classOf X L :=
  zeroIdealLineBundle_class L φ

/-! ## Base change -/

/-- **Base change of the Cartier zero-locus.**  Given a cartesian square

```
X' --b--> X
|         |
p'        p
v         v
T' --g--> T
```

(`IsPullback b p' p g`), the pulled-back map `pullbackToUnit b φ : b^*M ⟶ O_{X'}`
again has a relative effective Cartier zero locus over `p'`. -/
theorem isCartierZeroDivisor_pullbackToUnit {X T X' T' : Scheme.{u}} {p : X ⟶ T}
    {g : T' ⟶ T} {p' : X' ⟶ T'} {b : X' ⟶ X} (H : IsPullback b p' p g)
    {M : X.Modules} [M.IsQuasicoherent]
    (φ : M ⟶ (show X.Modules from SheafOfModules.unit X.ringCatSheaf))
    (h : IsCartierZeroDivisor p φ) :
    IsCartierZeroDivisor p' (pullbackToUnit b φ) := by
  -- `h` is literally `IsRelativeEffectiveCartier (zeroInclusion φ) p`, and
  -- `zeroInclusion φ = (imageIdealData φ).subschemeι` by definition.
  have h' : IsRelativeEffectiveCartier (imageIdealData φ).subschemeι p := h
  have hcart : IsRelativeEffectiveCartier ((imageIdealData φ).comap b).subschemeι p' :=
    IsRelativeEffectiveCartier.of_isPullback H
      (AlgebraicGeometry.Scheme.IdealSheafData.isPullback_subschemeMap_comap
        (imageIdealData φ) b) h'
  have hdata : imageIdealData (pullbackToUnit b φ) =
      imageIdealData (idealInclusion ((imageIdealData φ).comap b).subschemeι) := by
    rw [imageIdealData_pullback b φ,
      imageIdealData_idealInclusion (i := ((imageIdealData φ).comap b).subschemeι),
      AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι ((imageIdealData φ).comap b)]
  have hzi : (zeroIdealInclusionIso ((imageIdealData φ).comap b).subschemeι).hom ≫
      ((imageIdealData φ).comap b).subschemeι =
      zeroInclusion (idealInclusion ((imageIdealData φ).comap b).subschemeι) :=
    zeroIdealInclusionIso_inclusion ((imageIdealData φ).comap b).subschemeι
  have hzo : (zeroSchemeIsoOfImageIdealDataEq hdata).hom ≫
      zeroInclusion (idealInclusion ((imageIdealData φ).comap b).subschemeι) =
      zeroInclusion (pullbackToUnit b φ) :=
    zeroSchemeIso_of_imageIdealData_eq_inclusion hdata
  have hi : zeroInclusion (pullbackToUnit b φ) ≫ (Iso.refl X').hom =
      (zeroSchemeIsoOfImageIdealDataEq hdata ≪≫
          zeroIdealInclusionIso ((imageIdealData φ).comap b).subschemeι).hom ≫
        ((imageIdealData φ).comap b).subschemeι := by
    rw [Iso.refl_hom, Category.comp_id, Iso.trans_hom, hzi, hzo]
  have hp : p' ≫ (Iso.refl T').hom = (Iso.refl X').hom ≫ p' := by
    rw [Iso.refl_hom, Category.comp_id, Category.id_comp]
  -- `of_iso` with the unprimed data `((imageIdealData φ).comap b).subschemeι` over `p'`
  -- (supplied by `hcart`) and the primed data `zeroInclusion (pullbackToUnit b φ)` over `p'`.
  exact IsRelativeEffectiveCartier.of_iso
    (D := ((imageIdealData φ).comap b).subscheme)
    (D' := zeroScheme (pullbackToUnit b φ))
    (X := X') (T := T') (X' := X') (T' := T')
    (i := ((imageIdealData φ).comap b).subschemeι) (p := p')
    (i' := zeroInclusion (pullbackToUnit b φ)) (p' := p')
    (zeroSchemeIsoOfImageIdealDataEq hdata ≪≫
      zeroIdealInclusionIso ((imageIdealData φ).comap b).subschemeι)
    (Iso.refl X') (Iso.refl T') hi hp hcart

/-! ## Isomorphism invariance -/

/-- **Isomorphism invariance of the Cartier zero-locus predicate.**  Precomposing
`φ : N ⟶ O_X` with an isomorphism `e : M ≅ N` does not change its zero scheme up to
isomorphism (`imageIdealData_precomp_iso`, `zeroSchemeIsoOfImageIdealDataEq`), hence
does not change whether the zero locus is a relative effective Cartier divisor. -/
theorem isCartierZeroDivisor_precomp_iso {X T : Scheme.{u}} {p : X ⟶ T}
    {M N : X.Modules} (e : M ≅ N)
    {φ : N ⟶ (show X.Modules from SheafOfModules.unit X.ringCatSheaf)}
    (h : IsCartierZeroDivisor p φ) :
    IsCartierZeroDivisor p (e.hom ≫ φ) := by
  have hI : imageIdealData (e.hom ≫ φ) = imageIdealData φ :=
    imageIdealData_precomp_iso e φ
  have hi : zeroInclusion (e.hom ≫ φ) ≫ (Iso.refl X).hom =
      (zeroSchemeIsoOfImageIdealDataEq hI).hom ≫ zeroInclusion φ := by
    rw [Iso.refl_hom, Category.comp_id]
    exact (zeroSchemeIso_of_imageIdealData_eq_inclusion hI).symm
  have hp : p ≫ (Iso.refl T).hom = (Iso.refl X).hom ≫ p := by
    rw [Iso.refl_hom, Category.comp_id, Category.id_comp]
  exact IsRelativeEffectiveCartier.of_iso
    (D := zeroScheme φ) (D' := zeroScheme (e.hom ≫ φ))
    (X := X) (X' := X) (T := T) (T' := T)
    (i := zeroInclusion φ) (p := p)
    (i' := zeroInclusion (e.hom ≫ φ)) (p' := p)
    (zeroSchemeIsoOfImageIdealDataEq hI) (Iso.refl X) (Iso.refl T) hi hp h

/-- **Isomorphism invariance, iff form**:
`IsCartierZeroDivisor p (e.hom ≫ φ) ↔ IsCartierZeroDivisor p φ`. -/
theorem isCartierZeroDivisor_precomp_iso_iff {X T : Scheme.{u}} {p : X ⟶ T}
    {M N : X.Modules} (e : M ≅ N)
    {φ : N ⟶ (show X.Modules from SheafOfModules.unit X.ringCatSheaf)} :
    IsCartierZeroDivisor p (e.hom ≫ φ) ↔ IsCartierZeroDivisor p φ := by
  constructor
  · intro h
    have h' := isCartierZeroDivisor_precomp_iso e.symm h
    have he : e.symm.hom ≫ (e.hom ≫ φ) = φ := by
      rw [← Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.id_comp]
    rwa [he] at h'
  · exact isCartierZeroDivisor_precomp_iso e

/-! ## Sections of a line bundle -/

/-- **The Cartier zero-locus predicate for a section of a line bundle.**  A section
`σ : O_X ⟶ L` is contracted to the line-bundle-to-unit map
`sectionContraction L σ : L^∨ ⟶ O_X` (Kleiman, *The Picard scheme*, 3.1; Aglib's
`AlgebraicGeometry.Scheme.Modules.Invertible.sectionContraction`), and the zero locus
of `σ` is by definition the zero locus of that contraction. -/
abbrev IsCartierZeroSection {X T : Scheme.{u}} (p : X ⟶ T) (L : LineBundle X)
    (σ : (show X.Modules from SheafOfModules.unit X.ringCatSheaf) ⟶
      (show X.Modules from L.val)) : Prop :=
  IsCartierZeroDivisor p (sectionContraction L σ)

/-- **Existence: a section nonzero on every geometric fibre.**  For a flat, locally
finitely presented, geometrically integral morphism `f : X ⟶ S` and a section
`σ : O_X ⟶ L` of a line bundle that is nonzero on every algebraically closed geometric
fibre, the zero locus of `σ` is a relative effective Cartier divisor of `X/S`
(Kleiman, *The Picard scheme*, Thm 3.13, p. 26, with Lemma 3.4, p. 22; Aglib's
`isRelativeEffectiveCartier_zeroInclusion_sectionContraction_of_geometricallyIntegral`). -/
theorem isCartierZeroSection_of_geometricallyIntegral {X S : Scheme.{u}} (f : X ⟶ S)
    [Flat f] [LocallyOfFinitePresentation f] [GeometricallyIntegral f]
    (L : LineBundle X)
    (σ : (show X.Modules from SheafOfModules.unit X.ringCatSheaf) ⟶
      (show X.Modules from L.val))
    (hσ : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S),
      (Scheme.Modules.pullback (Limits.pullback.fst f t)).map σ ≠ 0) :
    IsCartierZeroSection f L σ :=
  isRelativeEffectiveCartier_zeroInclusion_sectionContraction_of_geometricallyIntegral
    f L σ hσ

/-- The monic + flat form of `IsCartierZeroSection`: a section of a line bundle whose
contraction is monic and whose zero inclusion is flat over the base. -/
theorem isCartierZeroSection_of_mono_flat {X T : Scheme.{u}} {p : X ⟶ T}
    (L : LineBundle X)
    (σ : (show X.Modules from SheafOfModules.unit X.ringCatSheaf) ⟶
      (show X.Modules from L.val))
    [Mono (sectionContraction L σ)]
    (hflat : Flat (zeroInclusion (sectionContraction L σ) ≫ p)) :
    IsCartierZeroSection p L σ :=
  isCartierZeroDivisor_of_mono_flat (dualLineBundle X L) (sectionContraction L σ) hflat

end BirkarProblem6.Rules

end
