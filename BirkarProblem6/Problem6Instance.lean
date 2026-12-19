import Mathlib
import BirkarProblem6.Core.DivisorRule
import BirkarProblem6.StringTheory.Weierstrass7Brane

/-!
# A Concrete `FunctorialDivisorRule` Instance: the Weierstrass Discriminant Rule

This file gives the first **concrete instance** of `Core.FunctorialDivisorRule`
(Birkar, arXiv:2612.25799v1, §3.1) — the affine Weierstrass discriminant rule.

* Base category: `BaseCat := (CommRingCat.{0})ᵒᵖ` (affine schemes).
* Moduli functor `F = weierstrassDataFunctor : BaseCatᵒᵖ ⥤ Type`:
  at a base ring `R` it is `R × R` (pairs `(f, g)`); base change along
  `g : T ⟶ S` is `(f, g) ↦ (φ f, φ g)`.
* Target `S' = discriminantTarget : BaseCatᵒᵖ ⥤ Type`: `R ↦ R`.
* Divisor object `affDiv`: `S ↦ O(S)`.
* `assign (f, g) = Δ(f, g) = 4 f³ + 27 g²` — the F-theory 7-brane divisor
  `div(Δ)` = `Fitt₀(coker (sylvesterCubic f g))` (`maxMinorIdeal_sylvesterCubic`).
* `assign_baseChange` is the existing theorem `map_weierstrassDiscriminant`.
-/

namespace BirkarProblem6.Problem6Instance

open CategoryTheory
open BirkarProblem6.Core
open BirkarProblem6.StringTheory
open BirkarProblem6.Rules

/-- The base category: affine schemes `(CommRingCat.{0})ᵒᵖ`. -/
abbrev BaseCat : Type 1 := (CommRingCat.{0})ᵒᵖ

/-- The underlying ring of an object of `BaseCatᵒᵖ`. -/
abbrev ringOf (X : BaseCatᵒᵖ) : Type := X.unop.unop.carrier

instance (X : BaseCatᵒᵖ) : CommRing (ringOf X) := X.unop.unop.commRing

/-- The underlying ring of an object of `BaseCat`. -/
abbrev ringAt (S : BaseCat) : Type := S.unop.carrier

instance (S : BaseCat) : CommRing (ringAt S) := S.unop.commRing

/-- The ring homomorphism attached to a morphism of `BaseCatᵒᵖ`. -/
def ringMapOf {X Y : BaseCatᵒᵖ} (φ : X ⟶ Y) : ringOf X →+* ringOf Y :=
  φ.unop.unop.hom

/-- The moduli functor of affine Weierstrass data: over a base ring `R` the
families are the pairs `(f, g) ∈ R × R`. -/
def weierstrassDataFunctor : BaseCatᵒᵖ ⥤ Type where
  obj := fun X => ringOf X × ringOf X
  map := fun {X Y} (φ : X ⟶ Y) =>
    TypeCat.ofHom fun p : ringOf X × ringOf X => (ringMapOf φ p.1, ringMapOf φ p.2)
  map_id := fun X => by
    apply ConcreteCategory.hom_ext
    intro p
    exact Prod.ext rfl rfl
  map_comp := fun {X Y Z} φ ψ => by
    apply ConcreteCategory.hom_ext
    intro p
    exact Prod.ext rfl rfl

/-- The target functor: the base ring itself (carrying the discriminant). -/
def discriminantTarget : BaseCatᵒᵖ ⥤ Type where
  obj := fun X => ringOf X
  map := fun {X Y} (φ : X ⟶ Y) => TypeCat.ofHom fun a : ringOf X => ringMapOf φ a
  map_id := fun X => by
    apply ConcreteCategory.hom_ext
    intro a
    rfl
  map_comp := fun {X Y Z} φ ψ => by
    apply ConcreteCategory.hom_ext
    intro a
    rfl

/-- A principal divisor over `S`, given by its defining element. -/
abbrev affDiv (S : BaseCat) : Type := ringAt S

/-- The discriminant lies in `Fitt₀(coker (sylvesterCubic f g))`. -/
theorem weierstrassDiscriminant_mem_maxMinorIdeal {R : Type} [CommRing R] (f g : R) :
    weierstrassDiscriminant f g ∈ (maxMinorIdeal (sylvesterCubic f g) : Set R) := by
  rw [maxMinorIdeal_sylvesterCubic]
  exact Ideal.subset_span (Set.mem_singleton _)



/-! ## 2. The maximal-minor (Fitt₀) version of the rule

Problem (6) of `arXiv:2612.25799v1` states: "the divisorial part of the zero
scheme of its maximal minors gives a canonical effective divisor."  The rule
below is the literal instance of that sentence: `Div S := Ideal O(S)` and
`assign (f, g) := maxMinorIdeal (sylvesterCubic f g) = ⟨Δ(f, g)⟩`. -/

/-- An ideal of the base ring, used as the "maximal-minor divisor" over `S`. -/
abbrev affIdealDiv (S : BaseCat) : Type := Ideal (ringAt S)

/-- The maximal-minor rule: `assign (f, g) = Fitt₀(coker sylvesterCubic f g)`,
the `0`-th Fitting ideal of the sylvester matrix of `(f, g)`. -/
noncomputable def weierstrassFittRule :
    FunctorialDivisorRule (Base := BaseCat) weierstrassDataFunctor
      (discriminantTarget) affIdealDiv where
  divPullback := fun {S T} (g : T ⟶ S) (D : affIdealDiv S) => Ideal.map g.unop.hom D
  smmObj := fun {S} (x : weierstrassDataFunctor.obj (Opposite.op S)) (D : affIdealDiv S) =>
    D = maxMinorIdeal (sylvesterCubic x.1 x.2)
  toSMM := fun {S} (x : weierstrassDataFunctor.obj (Opposite.op S)) (D : affIdealDiv S) _ => by
    change ringOf (Opposite.op S)
    exact weierstrassDiscriminant x.1 x.2
  toSMM_map := by
    intro S T g x D _h _h'
    change ringMapOf g.op (weierstrassDiscriminant x.1 x.2) =
      weierstrassDiscriminant (ringMapOf g.op x.1) (ringMapOf g.op x.2)
    exact map_weierstrassDiscriminant (ringMapOf g.op) x.1 x.2
  assign := fun S (x : weierstrassDataFunctor.obj (Opposite.op S)) =>
    maxMinorIdeal (sylvesterCubic x.1 x.2)
  assign_smm := by intro S x; rfl
  assign_baseChange := by
    intro S T g x
    change maxMinorIdeal (sylvesterCubic (g.unop.hom x.1) (g.unop.hom x.2)) =
      Ideal.map g.unop.hom (maxMinorIdeal (sylvesterCubic x.1 x.2))
    rw [maxMinorIdeal_sylvesterCubic, maxMinorIdeal_sylvesterCubic, Ideal.map_span]
    simp [map_weierstrassDiscriminant]

/-- **The Weierstrass discriminant rule**: a concrete `FunctorialDivisorRule`
instance. `assign (f, g) = Δ(f, g)` is the F-theory 7-brane divisor. -/
noncomputable def weierstrassDiscriminantRule :
    FunctorialDivisorRule (Base := BaseCat) weierstrassDataFunctor
      discriminantTarget affDiv where
  divPullback := fun {S T} (g : T ⟶ S) (D : affDiv S) => g.unop.hom D
  smmObj := fun {S} (x : weierstrassDataFunctor.obj (Opposite.op S)) (D : affDiv S) =>
    D = weierstrassDiscriminant x.1 x.2 ∧
      D ∈ (maxMinorIdeal (sylvesterCubic x.1 x.2) : Set (ringAt S))
  toSMM := fun {S} _ (D : affDiv S) _ => D
  toSMM_map := by
    intro S T g x D _h _h'
    simp [discriminantTarget, ringMapOf]
    rfl
  assign := fun S (x : weierstrassDataFunctor.obj (Opposite.op S)) =>
    weierstrassDiscriminant x.1 x.2
  assign_smm := by
    intro S x
    refine ⟨rfl, ?_⟩
    exact weierstrassDiscriminant_mem_maxMinorIdeal x.1 x.2
  assign_baseChange := by
    intro S T g x
    exact (map_weierstrassDiscriminant g.unop.hom x.1 x.2).symm

/-- The induced natural transformation `F ⟶ S'` (instance of
`FunctorialDivisorRule.toNatTrans`). -/
noncomputable def weierstrassDiscriminantNatTrans :
    weierstrassDataFunctor ⟶ discriminantTarget :=
  FunctorialDivisorRule.toNatTrans weierstrassDiscriminantRule

/-- The assignment on `(f, g)` is literally `weierstrassDiscriminant f g`. -/
theorem weierstrassDiscriminantRule_assign (S : BaseCat)
    (x : weierstrassDataFunctor.obj (Opposite.op S)) :
    weierstrassDiscriminantRule.assign S x = weierstrassDiscriminant x.1 x.2 := rfl

end BirkarProblem6.Problem6Instance
