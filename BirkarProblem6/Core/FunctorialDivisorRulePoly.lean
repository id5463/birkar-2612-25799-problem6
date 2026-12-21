import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Tactic
import BirkarProblem6.Core.DivisorRule

/-!
# Universe-Polymorphic and Pseudofunctorial Divisor Rules

Resolves the structural universe and strict-equality obstructions documented in
`BirkarProblem6/Rules/CartierZeroRule.lean` (lines 60–90) for formalizing
Birkar `arXiv:2612.25799v1` §3.1 at scheme level:

1. **`FunctorialDivisorRulePoly`**: separates the four universe parameters
   - `Base : Type u`, `[Category.{v} Base]`
   - `F S' : Baseᵒᵖ ⥤ Type w`
   - `Div : Base → Type d`
   so that, for example, `Base := Scheme.{u}` (`Type (u + 1)`, `Category.{u}`),
   representable functors `F, S' : Scheme.{u}ᵒᵖ ⥤ Type u`, and scheme-valued
   divisor families `Div : Scheme.{u} → Type (u + 1)` all fit without clash.
2. **`PseudoFunctorialDivisorRule`**: replaces strict equality
   `assign T (F.map g.op x) = divPullback g (assign S x)` with data-level
   canonical isomorphisms `DivIso : ∀ {S}, Div S → Div S → Type e`, together
   with pseudofunctorial pullback coherence (`divPullbackId`, `divPullbackComp`,
   `divPullbackMapIso`), which is what fiber products of relative effective
   Cartier divisors `D_T ≅ D ×_S T` satisfy in `Scheme`.
3. **Natural transformations and moduli morphisms**:
   - `FunctorialDivisorRulePoly.toNatTrans : F ⟶ S'`
   - `PseudoFunctorialDivisorRule.toNatTrans : F ⟶ S'`
   - `PseudoFunctorialDivisorRule.divFunctor : Baseᵒᵖ ⥤ Type d` (isomorphism
     classes of divisors) and `toStrictQuotient` (strict rule on `DivQ`)
   - `moduli_morphism_exists_unique_poly` and
     `pseudo_moduli_morphism_exists_unique` using `Core.CoarseModuliSpace`
     when `w = v`
   - `CoarseModuliSpaceULift`, `moduli_morphism_exists_unique_ulift`, and
     `pseudo_moduli_morphism_exists_unique_ulift` for arbitrary `max v w`
4. **Exact embedding** from `Core.FunctorialDivisorRule`:
   - `FunctorialDivisorRulePoly.ofDivisorRule`, `toDivisorRule`, and
     `functorialDivisorRuleEquivPoly` (with `ofDivisorRule_toNatTrans`)
   - `PseudoFunctorialDivisorRule.ofStrict` and `ofDivisorRule` (for strict
     rules whose `divPullback` satisfies literal `id` and `comp` equations).
   - `FunctorialDivisorRulePoly.whiskerLeft` and
     `PseudoFunctorialDivisorRule.whiskerLeft` for base restriction along a
     functor `ι : Base' ⥤ Base` (e.g., affine charts `Scheme.Spec`).
-/

namespace BirkarProblem6.Core

open CategoryTheory Opposite

universe u v w d e u' v'

/-! ## 1. Universe-Polymorphic Strict Functorial Divisor Rules -/

/-- Universe-polymorphic version of `Core.FunctorialDivisorRule`, separating the
object universe `u` and hom universe `v` of `Base`, the moduli-functor value
universe `w` of `F, S' : Baseᵒᵖ ⥤ Type w`, and the divisor value universe `d`
of `Div : Base → Type d`. -/
structure FunctorialDivisorRulePoly {Base : Type u} [Category.{v} Base]
    (F S' : Baseᵒᵖ ⥤ Type w)
    (Div : Base → Type d) where
  /-- Divisorial pullback along `g : T ⟶ S`. -/
  divPullback : ∀ {S T : Base}, (T ⟶ S) → Div S → Div T
  /-- Compatibility of `S'` with a divisor over `S`. -/
  smmObj : ∀ {S : Base}, F.obj (op S) → Div S → Prop
  /-- Pairing map into the target stable-minimal-model functor `S'`. -/
  toSMM : ∀ {S : Base} (x : F.obj (op S)) (D : Div S), smmObj x D → S'.obj (op S)
  /-- Naturality of `toSMM` under base change `g : T ⟶ S`. -/
  toSMM_map : ∀ {S T : Base} (g : T ⟶ S) (x : F.obj (op S)) (D : Div S)
    (h : smmObj x D) (h' : smmObj (F.map g.op x) (divPullback g D)),
    S'.map g.op (toSMM x D h) = toSMM (F.map g.op x) (divPullback g D) h'
  /-- The assigned effective relative divisor `D_R(X/S, B, A)`. -/
  assign : ∀ (S : Base), F.obj (op S) → Div S
  /-- Axiom (1): `(X, B), D_R → S` belongs to `S_{Ξ'}(S)`. -/
  assign_smm : ∀ (S : Base) (x : F.obj (op S)), smmObj x (assign S x)
  /-- Axiom (3): strict base-change compatibility under divisorial pullback. -/
  assign_baseChange : ∀ {S T : Base} (g : T ⟶ S) (x : F.obj (op S)),
    assign T (F.map g.op x) = divPullback g (assign S x)

namespace FunctorialDivisorRulePoly

/-- **Proposition 3.2 (`prop-rule-natural-transformation`)**, universe-polymorphic:
every `FunctorialDivisorRulePoly` induces a natural transformation `F ⟶ S'`. -/
def toNatTrans {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : FunctorialDivisorRulePoly F S' Div) : F ⟶ S' where
  app S := TypeCat.ofHom fun x => R.toSMM x (R.assign S.unop x) (R.assign_smm S.unop x)
  naturality := by
    intro S T g
    ext x
    change R.toSMM (F.map g x) (R.assign T.unop (F.map g x)) (R.assign_smm T.unop (F.map g x)) =
      S'.map g (R.toSMM x (R.assign S.unop x) (R.assign_smm S.unop x))
    have hbc : R.assign T.unop (F.map g x) = R.divPullback g.unop (R.assign S.unop x) :=
      R.assign_baseChange g.unop x
    have hsmm' : R.smmObj (F.map g x) (R.divPullback g.unop (R.assign S.unop x)) := by
      rw [← hbc]
      exact R.assign_smm T.unop (F.map g x)
    have hcongr : ∀ {D₁ D₂ : Div T.unop} (hD : D₁ = D₂)
        (h₁ : R.smmObj (F.map g x) D₁) (h₂ : R.smmObj (F.map g x) D₂),
        R.toSMM (F.map g x) D₁ h₁ = R.toSMM (F.map g x) D₂ h₂ := by
      rintro _ _ rfl _ _; rfl
    calc
      R.toSMM (F.map g x) (R.assign T.unop (F.map g x)) (R.assign_smm T.unop (F.map g x))
          = R.toSMM (F.map g x) (R.divPullback g.unop (R.assign S.unop x)) hsmm' :=
              hcongr hbc _ _
      _ = S'.map g (R.toSMM x (R.assign S.unop x) (R.assign_smm S.unop x)) :=
            (R.toSMM_map g.unop x (R.assign S.unop x) (R.assign_smm S.unop x) hsmm').symm

/-- Embed a `Core.FunctorialDivisorRule` (where `w = d = v`) into
`FunctorialDivisorRulePoly`. -/
def ofDivisorRule {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type v} {Div : Base → Type v}
    (R : FunctorialDivisorRule F S' Div) :
    FunctorialDivisorRulePoly.{u, v, v, v} F S' Div where
  divPullback := R.divPullback
  smmObj := R.smmObj
  toSMM := R.toSMM
  toSMM_map := R.toSMM_map
  assign := R.assign
  assign_smm := R.assign_smm
  assign_baseChange := R.assign_baseChange

/-- Recover a `Core.FunctorialDivisorRule` when `w = d = v`. -/
def toDivisorRule {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type v} {Div : Base → Type v}
    (R : FunctorialDivisorRulePoly.{u, v, v, v} F S' Div) :
    FunctorialDivisorRule F S' Div where
  divPullback := R.divPullback
  smmObj := R.smmObj
  toSMM := R.toSMM
  toSMM_map := R.toSMM_map
  assign := R.assign
  assign_smm := R.assign_smm
  assign_baseChange := R.assign_baseChange

/-- Exact equivalence between `Core.FunctorialDivisorRule` and the specialized
instance `FunctorialDivisorRulePoly.{u, v, v, v}`. -/
def functorialDivisorRuleEquivPoly {Base : Type u} [Category.{v} Base]
    (F S' : Baseᵒᵖ ⥤ Type v) (Div : Base → Type v) :
    FunctorialDivisorRule F S' Div ≃ FunctorialDivisorRulePoly.{u, v, v, v} F S' Div where
  toFun := ofDivisorRule
  invFun := toDivisorRule
  left_inv _ := rfl
  right_inv _ := rfl

/-- The embedding `ofDivisorRule` preserves the induced natural transformation `F ⟶ S'`. -/
theorem ofDivisorRule_toNatTrans {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type v} {Div : Base → Type v}
    (R : FunctorialDivisorRule F S' Div) :
    (ofDivisorRule R).toNatTrans = R.toNatTrans :=
  rfl

/-- Restrict a strict universe-polymorphic divisor rule along a functor `ι : Base' ⥤ Base`. -/
def whiskerLeft {Base : Type u} [Category.{v} Base]
    {Base' : Type u'} [Category.{v'} Base']
    (ι : Base' ⥤ Base)
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : FunctorialDivisorRulePoly F S' Div) :
    FunctorialDivisorRulePoly (ι.op ⋙ F) (ι.op ⋙ S') (fun S => Div (ι.obj S)) where
  divPullback g D := R.divPullback (ι.map g) D
  smmObj x D := R.smmObj x D
  toSMM x D h := R.toSMM x D h
  toSMM_map g x D h h' := R.toSMM_map (ι.map g) x D h h'
  assign S x := R.assign (ι.obj S) x
  assign_smm S x := R.assign_smm (ι.obj S) x
  assign_baseChange g x := R.assign_baseChange (ι.map g) x

/-- Restriction along `ι` whiskered onto `toNatTrans`. -/
theorem whiskerLeft_toNatTrans {Base : Type u} [Category.{v} Base]
    {Base' : Type u'} [Category.{v'} Base']
    (ι : Base' ⥤ Base)
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : FunctorialDivisorRulePoly F S' Div) :
    (R.whiskerLeft ι).toNatTrans = Functor.whiskerLeft ι.op R.toNatTrans :=
  rfl

end FunctorialDivisorRulePoly

/-! ## 2. Pseudofunctorial Divisor Rules (Up to Canonical Isomorphism) -/

/-- A pseudofunctorial divisor rule on `F, S' : Baseᵒᵖ ⥤ Type w` with divisor
objects `Div : Base → Type d` and data-level divisor isomorphisms
`DivIso : ∀ {S}, Div S → Div S → Type e`.

This matches Birkar §3.1 for relative effective Cartier divisors on schemes,
where base change is given by fiber products and therefore satisfies
`D_T ≅ D ×_S T`, `(𝟙 S)^* D ≅ D`, and `(f ≫ g)^* D ≅ f^* (g^* D)` up to
canonical isomorphism rather than literal equality. -/
structure PseudoFunctorialDivisorRule {Base : Type u} [Category.{v} Base]
    (F S' : Baseᵒᵖ ⥤ Type w)
    (Div : Base → Type d) where
  /-- Canonical isomorphisms between divisors over the same base `S`. -/
  DivIso : ∀ {S : Base}, Div S → Div S → Type e
  /-- Reflexivity of divisor isomorphisms. -/
  divIsoRefl : ∀ {S : Base} (D : Div S), DivIso D D
  /-- Symmetry of divisor isomorphisms. -/
  divIsoSymm : ∀ {S : Base} {D₁ D₂ : Div S}, DivIso D₁ D₂ → DivIso D₂ D₁
  /-- Transitivity of divisor isomorphisms. -/
  divIsoTrans : ∀ {S : Base} {D₁ D₂ D₃ : Div S}, DivIso D₁ D₂ → DivIso D₂ D₃ → DivIso D₁ D₃
  /-- Divisorial pullback along `g : T ⟶ S`. -/
  divPullback : ∀ {S T : Base}, (T ⟶ S) → Div S → Div T
  /-- Pullback along `𝟙 S` is canonically isomorphic to the identity. -/
  divPullbackId : ∀ {S : Base} (D : Div S), DivIso (divPullback (𝟙 S) D) D
  /-- Pullback preserves composition up to canonical isomorphism. -/
  divPullbackComp : ∀ {S T U : Base} (f : U ⟶ T) (g : T ⟶ S) (D : Div S),
    DivIso (divPullback (f ≫ g) D) (divPullback f (divPullback g D))
  /-- Pullback carries divisor isomorphisms to divisor isomorphisms. -/
  divPullbackMapIso : ∀ {S T : Base} (g : T ⟶ S) {D₁ D₂ : Div S},
    DivIso D₁ D₂ → DivIso (divPullback g D₁) (divPullback g D₂)
  /-- Compatibility of `S'` with a divisor over `S`. -/
  smmObj : ∀ {S : Base}, F.obj (op S) → Div S → Prop
  /-- `smmObj` is invariant under divisor isomorphism. -/
  smmObj_of_iso : ∀ {S : Base} {x : F.obj (op S)} {D₁ D₂ : Div S},
    DivIso D₁ D₂ → smmObj x D₁ → smmObj x D₂
  /-- Pairing map into the target stable-minimal-model functor `S'`. -/
  toSMM : ∀ {S : Base} (x : F.obj (op S)) (D : Div S), smmObj x D → S'.obj (op S)
  /-- `toSMM` depends only on the isomorphism class of the divisor. -/
  toSMM_congr : ∀ {S : Base} (x : F.obj (op S)) {D₁ D₂ : Div S},
    DivIso D₁ D₂ → ∀ (h₁ : smmObj x D₁) (h₂ : smmObj x D₂),
    toSMM x D₁ h₁ = toSMM x D₂ h₂
  /-- Naturality of `toSMM` under base change `g : T ⟶ S`. -/
  toSMM_map : ∀ {S T : Base} (g : T ⟶ S) (x : F.obj (op S)) (D : Div S)
    (h : smmObj x D) (h' : smmObj (F.map g.op x) (divPullback g D)),
    S'.map g.op (toSMM x D h) = toSMM (F.map g.op x) (divPullback g D) h'
  /-- The assigned effective relative divisor `D_R(X/S, B, A)`. -/
  assign : ∀ (S : Base), F.obj (op S) → Div S
  /-- Axiom (1): `(X, B), D_R → S` belongs to `S_{Ξ'}(S)`. -/
  assign_smm : ∀ (S : Base) (x : F.obj (op S)), smmObj x (assign S x)
  /-- Axiom (3): base-change compatibility up to canonical isomorphism `D_T ≅ D ×_S T`. -/
  assign_baseChange : ∀ {S T : Base} (g : T ⟶ S) (x : F.obj (op S)),
    DivIso (assign T (F.map g.op x)) (divPullback g (assign S x))

namespace PseudoFunctorialDivisorRule

/-- Proof-irrelevance corollary of `toSMM_congr`. -/
theorem toSMM_irrel {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, w, d, e} F S' Div)
    {S : Base} (x : F.obj (op S)) (D : Div S) (h₁ h₂ : R.smmObj x D) :
    R.toSMM x D h₁ = R.toSMM x D h₂ :=
  R.toSMM_congr x (R.divIsoRefl D) h₁ h₂

/-- The setoid on `Div S` identifying canonically isomorphic divisors. -/
def divSetoid {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, w, d, e} F S' Div) (S : Base) :
    Setoid (Div S) where
  r D₁ D₂ := Nonempty (R.DivIso D₁ D₂)
  iseqv :=
    ⟨fun D => ⟨R.divIsoRefl D⟩,
     fun ⟨α⟩ => ⟨R.divIsoSymm α⟩,
     fun ⟨α⟩ ⟨β⟩ => ⟨R.divIsoTrans α β⟩⟩

/-- Isomorphism classes of divisors over `S`. -/
abbrev DivQuot {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, w, d, e} F S' Div) (S : Base) : Type d :=
  Quotient (R.divSetoid S)

/-- Pullback of divisor isomorphism classes along `g : T ⟶ S`. -/
def divPullbackQuot {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, w, d, e} F S' Div)
    {S T : Base} (g : T ⟶ S) : R.DivQuot S → R.DivQuot T :=
  Quotient.map (R.divPullback g) fun _ _ ⟨α⟩ => ⟨R.divPullbackMapIso g α⟩

/-- The contravariant functor `S ↦ DivQuot S` of divisor isomorphism classes,
built from the pseudofunctorial coherence data `divPullbackId`, `divPullbackComp`,
and `divPullbackMapIso`. -/
def divFunctor {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, w, d, e} F S' Div) :
    Baseᵒᵖ ⥤ Type d where
  obj S := R.DivQuot S.unop
  map g := TypeCat.ofHom (R.divPullbackQuot g.unop)
  map_id S := by
    ext q
    induction q using Quotient.ind with
    | _ D =>
      exact Quotient.sound ⟨R.divPullbackId D⟩
  map_comp f g := by
    ext q
    induction q using Quotient.ind with
    | _ D =>
      exact Quotient.sound ⟨R.divPullbackComp g.unop f.unop D⟩

/-- Passing to divisor isomorphism classes yields a strict
`FunctorialDivisorRulePoly` with values in `R.DivQuot`. -/
def toStrictQuotient {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, w, d, e} F S' Div) :
    FunctorialDivisorRulePoly.{u, v, w, d} F S' R.DivQuot where
  divPullback g q := R.divPullbackQuot g q
  smmObj x q :=
    Quotient.liftOn q (R.smmObj x) fun _ _ ⟨α⟩ =>
      propext ⟨R.smmObj_of_iso α, R.smmObj_of_iso (R.divIsoSymm α)⟩
  toSMM x q h :=
    @Quotient.hrecOn (Div _) (R.divSetoid _)
      (fun q =>
        Quotient.liftOn q (R.smmObj x) (fun _ _ ⟨α⟩ =>
          propext ⟨R.smmObj_of_iso α, R.smmObj_of_iso (R.divIsoSymm α)⟩) → S'.obj (op _))
      q (fun D hD => R.toSMM x D hD) (fun D₁ D₂ hrel => by
        obtain ⟨α⟩ := hrel
        refine Function.hfunext ?_ ?_
        · exact congrArg id (propext ⟨R.smmObj_of_iso α, R.smmObj_of_iso (R.divIsoSymm α)⟩)
        · intro h₁ h₂ _
          exact heq_of_eq (R.toSMM_congr x α h₁ h₂)) h
  toSMM_map g x q h h' := by
    induction q using Quotient.ind with
    | _ D =>
      exact R.toSMM_map g x D h h'
  assign S x := Quotient.mk (R.divSetoid S) (R.assign S x)
  assign_smm S x := R.assign_smm S x
  assign_baseChange g x := Quotient.sound ⟨R.assign_baseChange g x⟩

/-- **Proposition 3.2 (`prop-rule-natural-transformation`)**, pseudofunctorial
and universe-polymorphic: every `PseudoFunctorialDivisorRule` induces a
natural transformation `F ⟶ S'`. -/
def toNatTrans {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, w, d, e} F S' Div) : F ⟶ S' where
  app S := TypeCat.ofHom fun x => R.toSMM x (R.assign S.unop x) (R.assign_smm S.unop x)
  naturality := by
    intro S T g
    ext x
    change R.toSMM (F.map g x) (R.assign T.unop (F.map g x)) (R.assign_smm T.unop (F.map g x)) =
      S'.map g (R.toSMM x (R.assign S.unop x) (R.assign_smm S.unop x))
    let α := R.assign_baseChange g.unop x
    have hsmm' : R.smmObj (F.map g x) (R.divPullback g.unop (R.assign S.unop x)) :=
      R.smmObj_of_iso α (R.assign_smm T.unop (F.map g x))
    calc
      R.toSMM (F.map g x) (R.assign T.unop (F.map g x)) (R.assign_smm T.unop (F.map g x))
          = R.toSMM (F.map g x) (R.divPullback g.unop (R.assign S.unop x)) hsmm' :=
              R.toSMM_congr (F.map g x) α _ hsmm'
      _ = S'.map g (R.toSMM x (R.assign S.unop x) (R.assign_smm S.unop x)) :=
            (R.toSMM_map g.unop x (R.assign S.unop x) (R.assign_smm S.unop x) hsmm').symm

/-- Passing to divisor isomorphism classes leaves the induced natural
transformation `F ⟶ S'` unchanged. -/
theorem toStrictQuotient_toNatTrans {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, w, d, e} F S' Div) :
    R.toStrictQuotient.toNatTrans = R.toNatTrans :=
  rfl

/-- View a strict `FunctorialDivisorRulePoly` whose `divPullback` satisfies
literal identity and composition laws as a `PseudoFunctorialDivisorRule` with
equality isomorphisms `PLift (D₁ = D₂)`. -/
def ofStrict {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : FunctorialDivisorRulePoly.{u, v, w, d} F S' Div)
    (h_id : ∀ {S : Base} (D : Div S), R.divPullback (𝟙 S) D = D)
    (h_comp : ∀ {S T U : Base} (f : U ⟶ T) (g : T ⟶ S) (D : Div S),
      R.divPullback (f ≫ g) D = R.divPullback f (R.divPullback g D)) :
    PseudoFunctorialDivisorRule.{u, v, w, d, 0} F S' Div where
  DivIso D₁ D₂ := PLift (D₁ = D₂)
  divIsoRefl _ := ⟨rfl⟩
  divIsoSymm h := ⟨h.down.symm⟩
  divIsoTrans h₁ h₂ := ⟨h₁.down.trans h₂.down⟩
  divPullback := R.divPullback
  divPullbackId D := ⟨h_id D⟩
  divPullbackComp f g D := ⟨h_comp f g D⟩
  divPullbackMapIso := by
    intro S T g D₁ D₂ h
    exact ⟨congrArg (R.divPullback g) h.down⟩
  smmObj := R.smmObj
  smmObj_of_iso h hsmm := h.down ▸ hsmm
  toSMM := R.toSMM
  toSMM_congr := by
    intro S x D₁ D₂ h h₁ h₂
    cases h with
    | up heq =>
      cases heq
      rfl
  toSMM_map := R.toSMM_map
  assign := R.assign
  assign_smm := R.assign_smm
  assign_baseChange g x := ⟨R.assign_baseChange g x⟩

/-- `ofStrict` preserves the induced natural transformation `F ⟶ S'`. -/
theorem ofStrict_toNatTrans {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : FunctorialDivisorRulePoly.{u, v, w, d} F S' Div)
    (h_id : ∀ {S : Base} (D : Div S), R.divPullback (𝟙 S) D = D)
    (h_comp : ∀ {S T U : Base} (f : U ⟶ T) (g : T ⟶ S) (D : Div S),
      R.divPullback (f ≫ g) D = R.divPullback f (R.divPullback g D)) :
    (ofStrict R h_id h_comp).toNatTrans = R.toNatTrans :=
  rfl

/-- View a `Core.FunctorialDivisorRule` whose `divPullback` satisfies literal
identity and composition laws as a `PseudoFunctorialDivisorRule`. -/
def ofDivisorRule {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type v} {Div : Base → Type v}
    (R : FunctorialDivisorRule F S' Div)
    (h_id : ∀ {S : Base} (D : Div S), R.divPullback (𝟙 S) D = D)
    (h_comp : ∀ {S T U : Base} (f : U ⟶ T) (g : T ⟶ S) (D : Div S),
      R.divPullback (f ≫ g) D = R.divPullback f (R.divPullback g D)) :
    PseudoFunctorialDivisorRule.{u, v, v, v, 0} F S' Div :=
  ofStrict (FunctorialDivisorRulePoly.ofDivisorRule R) h_id h_comp

/-- Restrict a pseudofunctorial divisor rule along a functor `ι : Base' ⥤ Base`. -/
def whiskerLeft {Base : Type u} [Category.{v} Base]
    {Base' : Type u'} [Category.{v'} Base']
    (ι : Base' ⥤ Base)
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, w, d, e} F S' Div) :
    PseudoFunctorialDivisorRule.{u', v', w, d, e} (ι.op ⋙ F) (ι.op ⋙ S')
      (fun S => Div (ι.obj S)) where
  DivIso D₁ D₂ := R.DivIso D₁ D₂
  divIsoRefl D := R.divIsoRefl D
  divIsoSymm α := R.divIsoSymm α
  divIsoTrans α β := R.divIsoTrans α β
  divPullback g D := R.divPullback (ι.map g) D
  divPullbackId D := by
    rw [ι.map_id]
    exact R.divPullbackId D
  divPullbackComp f g D := by
    rw [ι.map_comp]
    exact R.divPullbackComp (ι.map f) (ι.map g) D
  divPullbackMapIso := by
    intro S T g D₁ D₂ α
    exact R.divPullbackMapIso (ι.map g) α
  smmObj x D := R.smmObj x D
  smmObj_of_iso α h := R.smmObj_of_iso α h
  toSMM x D h := R.toSMM x D h
  toSMM_congr := by
    intro S x D₁ D₂ α h₁ h₂
    exact R.toSMM_congr x α h₁ h₂
  toSMM_map g x D h h' := R.toSMM_map (ι.map g) x D h h'
  assign S x := R.assign (ι.obj S) x
  assign_smm S x := R.assign_smm (ι.obj S) x
  assign_baseChange g x := R.assign_baseChange (ι.map g) x

/-- Restriction along `ι` whiskered onto `toNatTrans`. -/
theorem whiskerLeft_toNatTrans {Base : Type u} [Category.{v} Base]
    {Base' : Type u'} [Category.{v'} Base']
    (ι : Base' ⥤ Base)
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, w, d, e} F S' Div) :
    (R.whiskerLeft ι).toNatTrans = Functor.whiskerLeft ι.op R.toNatTrans :=
  rfl

end PseudoFunctorialDivisorRule

/-! ## 3. Coarse Moduli Space Morphisms (`prop-rule-moduli-morphism`) -/

/-- **Proposition 3.7 (`prop-rule-moduli-morphism`)**, divisor-universe-polymorphic:
for `F, S' : Baseᵒᵖ ⥤ Type v` and divisors in ANY universe `Type d`, a strict
`FunctorialDivisorRulePoly` induces a unique morphism `ρ : M_F ⟶ M_{Ξ'}`
between `Core.CoarseModuliSpace`s. -/
theorem moduli_morphism_exists_unique_poly {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type v} {Div : Base → Type d}
    (R : FunctorialDivisorRulePoly.{u, v, v, d} F S' Div)
    (MF : CoarseModuliSpace F)
    (MS' : CoarseModuliSpace S') :
    ∃! ρ : MF.space ⟶ MS'.space,
      MF.classify ≫ yoneda.map ρ = R.toNatTrans ≫ MS'.classify :=
  MF.factor MS'.space (R.toNatTrans ≫ MS'.classify)

/-- **Proposition 3.7 (`prop-rule-moduli-morphism`)**, pseudofunctorial and
divisor-universe-polymorphic: for `F, S' : Baseᵒᵖ ⥤ Type v` and divisors in ANY
universe `Type d` with isomorphisms in `Type e`, a `PseudoFunctorialDivisorRule`
induces a unique morphism `ρ : M_F ⟶ M_{Ξ'}` between `Core.CoarseModuliSpace`s. -/
theorem pseudo_moduli_morphism_exists_unique {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type v} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, v, d, e} F S' Div)
    (MF : CoarseModuliSpace F)
    (MS' : CoarseModuliSpace S') :
    ∃! ρ : MF.space ⟶ MS'.space,
      MF.classify ≫ yoneda.map ρ = R.toNatTrans ≫ MS'.classify :=
  MF.factor MS'.space (R.toNatTrans ≫ MS'.classify)

/-- Coarse moduli space universal property for functors `F : Baseᵒᵖ ⥤ Type (max v w)`
whose values may live strictly above the hom universe `v` of `Base` (using
`uliftFunctor.{w, v}` on `yoneda`). -/
structure CoarseModuliSpaceULift {Base : Type u} [Category.{v} Base]
    (F : Baseᵒᵖ ⥤ Type (max v w)) where
  /-- The coarse moduli object in `Base`. -/
  space : Base
  /-- The classifying natural transformation to the lifted Yoneda functor. -/
  classify : F ⟶ yoneda.obj space ⋙ uliftFunctor.{w, v}
  /-- Universal property for natural transformations to lifted representables. -/
  factor : ∀ (N : Base) (η : F ⟶ yoneda.obj N ⋙ uliftFunctor.{w, v}),
    ∃! ρ : space ⟶ N,
      classify ≫ Functor.whiskerRight (yoneda.map ρ) uliftFunctor.{w, v} = η

/-- `prop-rule-moduli-morphism` for strict rules with `F, S' : Baseᵒᵖ ⥤ Type (max v w)`
and `Div : Base → Type d`. -/
theorem moduli_morphism_exists_unique_ulift {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type (max v w)} {Div : Base → Type d}
    (R : FunctorialDivisorRulePoly.{u, v, max v w, d} F S' Div)
    (MF : CoarseModuliSpaceULift.{u, v, w} F)
    (MS' : CoarseModuliSpaceULift.{u, v, w} S') :
    ∃! ρ : MF.space ⟶ MS'.space,
      MF.classify ≫ Functor.whiskerRight (yoneda.map ρ) uliftFunctor.{w, v} =
        R.toNatTrans ≫ MS'.classify :=
  MF.factor MS'.space (R.toNatTrans ≫ MS'.classify)

/-- `prop-rule-moduli-morphism` for pseudofunctorial rules with
`F, S' : Baseᵒᵖ ⥤ Type (max v w)` and `Div : Base → Type d`. -/
theorem pseudo_moduli_morphism_exists_unique_ulift {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type (max v w)} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, max v w, d, e} F S' Div)
    (MF : CoarseModuliSpaceULift.{u, v, w} F)
    (MS' : CoarseModuliSpaceULift.{u, v, w} S') :
    ∃! ρ : MF.space ⟶ MS'.space,
      MF.classify ≫ Functor.whiskerRight (yoneda.map ρ) uliftFunctor.{w, v} =
        R.toNatTrans ≫ MS'.classify :=
  MF.factor MS'.space (R.toNatTrans ≫ MS'.classify)

end BirkarProblem6.Core
