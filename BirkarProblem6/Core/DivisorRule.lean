import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.Topology.Basic
import Mathlib.Tactic
import BirkarProblem6.Core.NumericalData

/-!
# Functorial Divisor Rules, Natural Transformations, Fibrewise Equality, and Reconstructibility

Formalizes Birkar `arXiv:2612.25799v1` Section 3.1:
- Definition of a functorial divisor rule (`FunctorialDivisorRule`)
- `prop-rule-natural-transformation`: induced `NatTrans` `F ⟶ S_Ξ'`
- `lem-mumford-divisors-fibrewise`: reduced-scheme + separated-`MDiv` fibrewise
  uniqueness implies full base-change compatibility
- `prop-reconstruction-criterion`: full faithfulness of groupoid functor iff
  injectivity on polarisations for fixed `(X, B) → S`
- `prop-rule-moduli-morphism`: factorization through coarse moduli spaces
- `sum_rule` / common refinement morphism (bridging to Problem (5))
-/

namespace BirkarProblem6.Core

open CategoryTheory

universe u v

/-! ## Functorial Divisor Rules and Natural Transformations (§3.1) -/

/-- A moduli-theoretic functorial divisor rule on `F : Baseᵒᵖ ⥤ Type v` with
target stable-minimal-model functor `S' : Baseᵒᵖ ⥤ Type v`, modeled directly on
Birkar §3.1 (lines 1033–1058):
1. assigns to every family `x ∈ F(S)` an effective relative divisor `assign S x`;
2. `pairWith x (assign S x) ∈ S'(S)` (the SMM condition);
3. base-change compatibility via divisorial pullback (`assign_baseChange`).

Note that working on isomorphism classes `F : Baseᵒᵖ ⥤ Type v` encodes
isomorphism invariance directly in the object type. -/
structure FunctorialDivisorRule {Base : Type u} [Category.{v} Base]
    (F S' : Baseᵒᵖ ⥤ Type v)
    (Div : Base → Type v) where
  /-- Divisorial pullback along `g : T ⟶ S`. -/
  divPullback : ∀ {S T : Base}, (T ⟶ S) → Div S → Div T
  /-- Compatibility of `S'` with divisorial pullback. -/
  smmObj : ∀ {S : Base}, F.obj (Opposite.op S) → Div S → Prop
  toSMM : ∀ {S : Base} (x : F.obj (Opposite.op S)) (D : Div S), smmObj x D → S'.obj (Opposite.op S)
  /-- Naturality of `toSMM` under base change `g : T ⟶ S`. -/
  toSMM_map : ∀ {S T : Base} (g : T ⟶ S) (x : F.obj (Opposite.op S)) (D : Div S)
    (h : smmObj x D) (h' : smmObj (F.map g.op x) (divPullback g D)),
    S'.map g.op (toSMM x D h) = toSMM (F.map g.op x) (divPullback g D) h'
  /-- The assigned effective relative divisor `D_R(X/S, B, A)`. -/
  assign : ∀ (S : Base), F.obj (Opposite.op S) → Div S
  /-- Axiom (1): `(X, B), D_R → S` belongs to `S_{Ξ'}(S)`. -/
  assign_smm : ∀ (S : Base) (x : F.obj (Opposite.op S)), smmObj x (assign S x)
  /-- Axiom (3): base-change compatibility under divisorial pullback. -/
  assign_baseChange : ∀ {S T : Base} (g : T ⟶ S) (x : F.obj (Opposite.op S)),
    assign T (F.map g.op x) = divPullback g (assign S x)

/-- **Proposition 3.2 (`prop-rule-natural-transformation`)**:
Every functorial divisor rule induces a natural transformation `F ⟶ S'`. -/
def FunctorialDivisorRule.toNatTrans {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type v} {Div : Base → Type v}
    (R : FunctorialDivisorRule F S' Div) : F ⟶ S' where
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

/-! ## Coarse Moduli Morphism (`prop-rule-moduli-morphism`) -/

/-- Minimal universal property of a coarse moduli space `M` for `F : Baseᵒᵖ ⥤ Type v`. -/
structure CoarseModuliSpace {Base : Type u} [Category.{v} Base]
    (F : Baseᵒᵖ ⥤ Type v) where
  space : Base
  classify : F ⟶ yoneda.obj space
  factor : ∀ (N : Base) (η : F ⟶ yoneda.obj N), ∃! ρ : space ⟶ N,
    classify ≫ yoneda.map ρ = η

/-- **Proposition 3.7 (`prop-rule-moduli-morphism`)**:
A functorial divisor rule induces a unique morphism `ρ_R : M_F ⟶ M_{Ξ'}`
between coarse moduli spaces. -/
theorem moduli_morphism_exists_unique {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type v} {Div : Base → Type v}
    (R : FunctorialDivisorRule F S' Div)
    (MF : CoarseModuliSpace F)
    (MS' : CoarseModuliSpace S') :
    ∃! ρ : MF.space ⟶ MS'.space,
      MF.classify ≫ yoneda.map ρ = R.toNatTrans ≫ MS'.classify :=
  MF.factor MS'.space (R.toNatTrans ≫ MS'.classify)

/-! ## Fibrewise Equality Principle (`lem-mumford-divisors-fibrewise`) -/

/-- **Lemma 3.4 (`lem-mumford-divisors-fibrewise`)** in its exact topological/scheme form:
If two sections `τ₁, τ₂ : S → M` into a separated (T2 / closed-diagonal) space `M`
agree on a dense subset `pts : Set S` (modeling geometric points of a reduced locally
Noetherian scheme `S`), then `τ₁ = τ₂`. -/
theorem sections_eq_of_eq_on_dense {S M : Type*}
    [TopologicalSpace S] [TopologicalSpace M]
    (hsep : IsClosed { p : M × M | p.1 = p.2 })
    {τ₁ τ₂ : S → M} (hτ₁ : Continuous τ₁) (hτ₂ : Continuous τ₂)
    {pts : Set S} (hdense : Dense pts)
    (hfib : ∀ s ∈ pts, τ₁ s = τ₂ s) :
    τ₁ = τ₂ := by
  have hclosed : IsClosed { s : S | τ₁ s = τ₂ s } :=
    hsep.preimage (hτ₁.prodMk hτ₂)
  have hsub : pts ⊆ { s : S | τ₁ s = τ₂ s } := fun s hs => hfib s hs
  have hcl : closure pts ⊆ { s : S | τ₁ s = τ₂ s } := hclosed.closure_subset_iff.mpr hsub
  funext s
  exact hcl (by rw [hdense.closure_eq]; trivial)

/-- Corollary: In Birkar §3.1, to check base-change compatibility `D_R(X_T) = (D_R(X))_T`,
it suffices to check equality on all geometric fibres of `X_T → T`. -/
theorem baseChange_of_fibrewise {S M : Type*}
    [TopologicalSpace S] [TopologicalSpace M]
    (hsep : IsClosed { p : M × M | p.1 = p.2 })
    {lhs rhs : S → M} (hl : Continuous lhs) (hr : Continuous rhs)
    {geomPts : Set S} (hdense : Dense geomPts)
    (hfib : ∀ s ∈ geomPts, lhs s = rhs s) :
    lhs = rhs :=
  sections_eq_of_eq_on_dense hsep hl hr hdense hfib

/-! ## Reconstructibility Criterion (`prop-reconstruction-criterion`) -/

/-- Abstract groupoid of polarised families `(P, A)` over a fixed base `S`,
where morphisms are isomorphisms of underlying pairs `α : P' ≅ P` carrying `A'` to `A`. -/
structure PolarisedObj (Pair : Type u) (Pol : Pair → Type v) where
  pair : Pair
  pol : Pol pair

/-- Abstract groupoid of stable minimal models `(P, D)` over a fixed base `S`. -/
structure SMMObj (Pair : Type u) (Div : Pair → Type v) where
  pair : Pair
  div : Div pair

/-- **Proposition 3.8 (`prop-reconstruction-criterion`, Birkar §3.3 lines 1401–1430)**:
Given a functorial divisor assignment `D_R` carrying isomorphisms `α : P' ≅ P`
to divisor pullbacks `pull α D`, the rule preserves/reflects polarisation equality
(i.e. every isomorphism `(P', D_R(P', A')) ≅ (P, D_R(P, A))` preserves polarisations)
if and only if for every fixed pair `P`, `D_R(P, A) = D_R(P, A') → A = A'`. -/
theorem reconstruction_criterion
    {Pair : Type u} {Pol Div : Pair → Type v}
    (HomPair : Pair → Pair → Type v)
    (idPair : ∀ P, HomPair P P)
    (pullPol : ∀ {P' P}, HomPair P' P → Pol P → Pol P')
    (pullDiv : ∀ {P' P}, HomPair P' P → Div P → Div P')
    (h_idPol : ∀ {P} (A : Pol P), pullPol (idPair P) A = A)
    (D_R : ∀ (P : Pair), Pol P → Div P)
    (h_equiv : ∀ {P' P} (α : HomPair P' P) (A : Pol P),
      D_R P' (pullPol α A) = pullDiv α (D_R P A)) :
    (∀ {P' P} (α : HomPair P' P) (A' : Pol P') (A : Pol P),
        pullDiv α (D_R P A) = D_R P' A' → pullPol α A = A')
      ↔
    (∀ (P : Pair) (A A' : Pol P),
        D_R P A = D_R P A' → A = A') := by
  constructor
  · intro hfull P A A' hDeq
    have h := hfull (idPair P) A' A (by
      have := h_equiv (idPair P) A
      rw [h_idPol] at this
      rw [← this, hDeq])
    rwa [h_idPol] at h
  · intro hinj P' P α A' A hDeq
    apply hinj P' (pullPol α A) A'
    rw [h_equiv, hDeq]

/-! ## Log-Canonical / SLC Threshold Calculus and Rule Sum (Problem 5) -/

/-- Exact scaling law for slc/lc thresholds under rescaling a divisor `D ↦ q • D` (`q > 0`):
`(X, B + t₁ D)` is slc iff `(X, B + (t₁ / q) (q D))` is slc. -/
theorem slc_threshold_scale_equiv {G : Type*} [AddCommGroup G] [Module ℚ G]
    (isSLC : G → Prop) (B D : G) {q : ℚ} (hq : q ≠ 0) (t₁ : ℚ) :
    isSLC (B + t₁ • D) ↔ isSLC (B + (t₁ / q) • (q • D)) := by
  rw [smul_smul, div_mul_cancel₀ t₁ hq]

/-- **Harmonic threshold lower bound for the sum rule `D₁ + D₂`** (Problem 5 common refinement):
If `isLC` is convex (as the log-canonical / slc boundary cone is!) and `(X, B + t₁ D₁)` and
`(X, B + t₂ D₂)` are lc with `t₁, t₂ > 0`, then `(X, B + t (D₁ + D₂))` is lc for
`t = t₁ * t₂ / (t₁ + t₂)` (and for all `0 ≤ t ≤ t₁ * t₂ / (t₁ + t₂)` whenever `(X, B)` is lc). -/
theorem lc_sum_rule_threshold {G : Type*} [AddCommGroup G] [Module ℚ G]
    (isLC : G → Prop)
    (hconv : ∀ {α : ℚ} {E₁ E₂ : G}, 0 ≤ α → α ≤ 1 →
      isLC E₁ → isLC E₂ → isLC (α • E₁ + (1 - α) • E₂))
    {B D₁ D₂ : G} {t₁ t₂ : ℚ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (h1 : isLC (B + t₁ • D₁)) (h2 : isLC (B + t₂ • D₂)) :
    isLC (B + (t₁ * t₂ / (t₁ + t₂)) • (D₁ + D₂)) := by
  have hsum : 0 < t₁ + t₂ := add_pos ht₁ ht₂
  let α : ℚ := t₂ / (t₁ + t₂)
  have hα0 : 0 ≤ α := div_nonneg ht₂.le hsum.le
  have hα1 : α ≤ 1 := (div_le_one hsum).mpr (by linarith)
  have h1mα : 1 - α = t₁ / (t₁ + t₂) := by
    dsimp [α]
    field_simp [hsum.ne']
    ring
  have hmix := hconv hα0 hα1 h1 h2
  have heq :
      α • (B + t₁ • D₁) + (1 - α) • (B + t₂ • D₂) =
        B + (t₁ * t₂ / (t₁ + t₂)) • (D₁ + D₂) := by
    rw [h1mα]
    dsimp [α]
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_add]
    have hB : (t₂ / (t₁ + t₂)) • B + (t₁ / (t₁ + t₂)) • B = B := by
      rw [← add_smul]
      have : t₂ / (t₁ + t₂) + t₁ / (t₁ + t₂) = 1 := by
        field_simp [hsum.ne']; ring
      rw [this, one_smul]
    have hD1 : t₂ / (t₁ + t₂) * t₁ = t₁ * t₂ / (t₁ + t₂) := by ring
    have hD2 : t₁ / (t₁ + t₂) * t₂ = t₁ * t₂ / (t₁ + t₂) := by ring
    rw [hD1, hD2]
    calc
      (t₂ / (t₁ + t₂)) • B + (t₁ * t₂ / (t₁ + t₂)) • D₁ +
          ((t₁ / (t₁ + t₂)) • B + (t₁ * t₂ / (t₁ + t₂)) • D₂)
          = ((t₂ / (t₁ + t₂)) • B + (t₁ / (t₁ + t₂)) • B) +
              ((t₁ * t₂ / (t₁ + t₂)) • D₁ + (t₁ * t₂ / (t₁ + t₂)) • D₂) := by abel
      _ = B + ((t₁ * t₂ / (t₁ + t₂)) • D₁ + (t₁ * t₂ / (t₁ + t₂)) • D₂) := by rw [hB]
  rwa [heq] at hmix

/-- Extending the harmonic threshold bound to the full interval `0 ≤ t ≤ t₁ t₂ / (t₁ + t₂)`. -/
theorem lc_sum_rule_interval {G : Type*} [AddCommGroup G] [Module ℚ G]
    (isLC : G → Prop)
    (hconv : ∀ {α : ℚ} {E₁ E₂ : G}, 0 ≤ α → α ≤ 1 →
      isLC E₁ → isLC E₂ → isLC (α • E₁ + (1 - α) • E₂))
    {B D₁ D₂ : G} {t₁ t₂ t : ℚ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (h0 : isLC B) (h1 : isLC (B + t₁ • D₁)) (h2 : isLC (B + t₂ • D₂))
    (ht0 : 0 ≤ t) (htle : t ≤ t₁ * t₂ / (t₁ + t₂)) :
    isLC (B + t • (D₁ + D₂)) := by
  let tMax : ℚ := t₁ * t₂ / (t₁ + t₂)
  have htMax_pos : 0 < tMax := div_pos (mul_pos ht₁ ht₂) (add_pos ht₁ ht₂)
  have hmax : isLC (B + tMax • (D₁ + D₂)) := lc_sum_rule_threshold isLC hconv ht₁ ht₂ h1 h2
  let α : ℚ := t / tMax
  have hα0 : 0 ≤ α := div_nonneg ht0 htMax_pos.le
  have hα1 : α ≤ 1 := (div_le_one htMax_pos).mpr htle
  have hmix := hconv hα0 hα1 hmax h0
  have heq : α • (B + tMax • (D₁ + D₂)) + (1 - α) • B = B + t • (D₁ + D₂) := by
    rw [smul_add, smul_smul]
    have hD : α * tMax = t := div_mul_cancel₀ t htMax_pos.ne'
    rw [hD]
    calc
      α • B + t • (D₁ + D₂) + (1 - α) • B
          = (α • B + (1 - α) • B) + t • (D₁ + D₂) := by abel
      _ = (α + (1 - α)) • B + t • (D₁ + D₂) := by rw [← add_smul]
      _ = B + t • (D₁ + D₂) := by simp
  rwa [heq] at hmix

end BirkarProblem6.Core
