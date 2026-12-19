import Mathlib
import BirkarProblem6.Core.DivisorRule
import BirkarProblem6.StringTheory.Weierstrass7Brane

/-!
# A Concrete `FunctorialDivisorRule` Instance: the Weierstrass Discriminant Rule

This file gives the first **concrete instance** of `Core.FunctorialDivisorRule`
(Birkar, arXiv:2612.25799v1, §3.1) — the affine Weierstrass discriminant rule.

* Base category: `BaseCat := (CommRingCat.{0})ᵒᵖ` (affine schemes).
* Moduli functor `F = weierstrassDataFunctor`: `X ↦ X₀ × X₀`, the pairs `(f, g)`
  over the base ring `X₀`; base change is `(f, g) ↦ (φ f, φ g)`.
* Target `S' = discriminantTarget`: `X ↦ X₀`, the discriminant class.
* Divisor object `Div = affDiv`: `S ↦ S₀`, a principal divisor by its defining
  element.
* `assign (f, g) = Δ(f, g) = 4 f³ + 27 g²` — the F-theory 7-brane divisor
  `div(Δ)`, which is also `Fitt₀(coker (sylvesterCubic f g))`
  (`maxMinorIdeal_sylvesterCubic`).
* `assign_baseChange` is the existing theorem `map_weierstrassDiscriminant`.
-/

namespace BirkarProblem6.Problem6Instance

open CategoryTheory
open BirkarProblem6.Core
open BirkarProblem6.StringTheory

/-- The base category: affine schemes `(CommRingCat.{0})ᵒᵖ`. -/
abbrev BaseCat : Type 1 := (CommRingCat.{0})ᵒᵖ

/-- The moduli functor of affine Weierstrass data: a family over `X₀` is a pair
`(f, g) ∈ X₀ × X₀`; a morphism in `BaseCatᵒᵖ` (a ring map `X₀ →+* Y₀`) acts by
`(f, g) ↦ (φ f, φ g)`. -/
def weierstrassDataFunctor : BaseCatᵒᵖ ⥤ Type where
  obj X := (X.unop.unop : Type) × (X.unop.unop : Type)
  map {X Y} φ p := (φ.unop.unop.hom p.1, φ.unop.unop.hom p.2)
  map_id X := by funext p; exact Prod.ext rfl rfl
  map_comp {X Y Z} φ ψ := by funext p; exact Prod.ext rfl rfl

/-- The target functor: the base ring itself (carrying the discriminant element). -/
def discriminantTarget : BaseCatᵒᵖ ⥤ Type where
  obj X := (X.unop.unop : Type)
  map {X Y} φ a := φ.unop.unop.hom a
  map_id X := by funext a; rfl
  map_comp {X Y Z} φ ψ := by funext a; rfl

/-- An "affine divisor" over `S`: the defining element of a principal divisor. -/
def affDiv : BaseCat → Type := fun S => (S.unop : Type)

/-- **The Weierstrass discriminant rule**: a concrete `FunctorialDivisorRule`
instance (`assign (f, g) = Δ(f, g)`, the F-theory 7-brane divisor). -/
noncomputable def weierstrassDiscriminantRule :
    FunctorialDivisorRule (Base := BaseCat) weierstrassDataFunctor
      discriminantTarget affDiv where
  divPullback := fun {S T} g D => g.unop.hom D
  smmObj := fun {S} x D => D = weierstrassDiscriminant x.1 x.2
  toSMM := fun {S} x D _ => D
  toSMM_map := by intro S T g x D h h'; rfl
  assign := fun S x => weierstrassDiscriminant x.1 x.2
  assign_smm := by intro S x; rfl
  assign_baseChange := by
    intro S T g x
    exact (map_weierstrassDiscriminant g.unop.hom x.1 x.2).symm

/-- The induced natural transformation `F ⟶ S'` (instance of
`FunctorialDivisorRule.toNatTrans`). -/
noncomputable def weierstrassDiscriminantNatTrans :
    weierstrassDataFunctor ⟶ discriminantTarget :=
  FunctorialDivisorRule.toNatTrans weierstrassDiscriminantRule

/-- On affine rings the assigned divisor is exactly `Δ(f, g)`. -/
theorem weierstrassDiscriminantRule_assign {R : Type} [CommRing R] (f g : R) :
    weierstrassDiscriminantRule.assign (Opposite.op (CommRingCat.of R)) (f, g)
      = weierstrassDiscriminant f g := rfl

/-- The assigned element lies in `Fitt₀(coker (sylvesterCubic f g))`. -/
theorem weierstrassDiscriminantRule_mem_maxMinorIdeal {R : Type} [CommRing R] (f g : R) :
    weierstrassDiscriminantRule.assign (Opposite.op (CommRingCat.of R)) (f, g)
      ∈ (maxMinorIdeal (sylvesterCubic f g) : Set R) := by
  have h := weierstrassDiscriminantRule_assign (R := R) f g
  rw [h, maxMinorIdeal_sylvesterCubic]
  exact Ideal.subset_span (Set.mem_singleton _)

end BirkarProblem6.Problem6Instance
