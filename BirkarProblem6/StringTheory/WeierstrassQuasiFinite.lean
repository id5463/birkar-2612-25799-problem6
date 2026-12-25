import Mathlib
import BirkarProblem6.Core.DivisorRule
import BirkarProblem6.Core.FunctorialDivisorRulePoly
import BirkarProblem6.Core.NumericalData
import BirkarProblem6.StringTheory.Weierstrass7Brane
import BirkarProblem6.StringTheory.WeierstrassDemarkingCore

/-!
# §3.3 Quasi-finiteness / Torelli for the Weierstrass class: dimension counts and combinatorial core

Formalizes the standard dimension-counting, linear-algebraic, categorical, and degree-bookkeeping
components of Birkar `arXiv:2612.25799v1` §3.3 (Torelli-type questions, reconstructibility, and
quasi-finiteness), complementing (and kept namespace- and name-independent of) the `f = 0`
discriminant-fibre analysis in `WeierstrassReconstructibility.lean` (PR #60).

## 1. Dimension counts for `B = ℙ²` (§1 below)

For a field `k`, global sections of `𝒪(d)` on `ℙ²_k` are classically modelled by homogeneous
polynomials of degree `d` in three variables, i.e. the `k`-submodule
`MvPolynomial.homogeneousSubmodule (Fin 3) k d ⊆ MvPolynomial (Fin 3) k`.
We prove the exact `Module.finrank` formula
`Module.finrank k (homogeneousSubmodule (Fin 3) k d) = Nat.choose (d + 2) 2`
using `MvPolynomial.basisRestrictSupport` and stars-and-bars (`Sym.natCard_sym_eq_choose` via an
explicit `Equiv` between degree-`d` monomial exponent vectors and `Sym (Fin 3) d`).
Consequently:
* `Module.finrank` of the degree `12` piece is `C(14, 2) = 91`;
* `Module.finrank` of the degree `18` piece is `C(20, 2) = 190`;
* their product parameter space `V = V₁₂ × V₁₈` has `Module.finrank = 91 + 190 = 281`;
* the degree `36` target piece has `Module.finrank = C(38, 2) = 703`.

**Honest scope of the model and of `281 < 703`:**
We prove the dimension statements for `MvPolynomial.homogeneousSubmodule (Fin 3) k d`; the
identification of this graded piece with sheaf-cohomology `H⁰(ℙ²_k, 𝒪(d))` (and `Sheaf.H` in
general) is *not* reproved here as a sheaf-cohomology theorem (cf. `dcH0` in
`WeierstrassDemarkingDischarge.lean`, which likewise records the binomial model directly).
We prove:
* `281 < 703` at the level of `Module.finrank` (`weierstrass_param_finrank_lt_target`);
* **no linear map** `L : V →ₗ[k] target` can be surjective (`weierstrass_linearMap_not_surjective`);
* `dim V < dim target` does **not** imply injectivity or quasi-finiteness: we exhibit a non-injective
  linear map from `V` to the target (`weierstrass_linearMap_exists_not_injective`).
For a general nonlinear discriminant map, finite-fibre/quasi-finiteness is an additional property
(not a formal consequence of `dim source < dim target`); conversely, injective maps do have
subsingleton, finite, cardinality-`≤ 1` fibres, proved in §2 (`injective_fibres_quasifinite`).

## 2. Abstract quasi-finiteness, `reconstruction_criterion`, and `b = I(A, σ) − s` (§2 below)

* For an injective map, every fibre `{a | f a = b}` is a `Set.Subsingleton`, `Set.Finite`, and has
  `ncard ≤ 1` (`injective_fibres_quasifinite`).
* Componentwise quasi-finiteness for natural transformations `η : F ⟶ S'` (hence for `R.toNatTrans`
  of `Core.FunctorialDivisorRule` and `Core.FunctorialDivisorRulePoly`), and for the `assign` map
  of `Core.FunctorialDivisorRule` (`natTrans_app_fibres_quasifinite`,
  `functorialRule_assign_fibres_quasifinite`, `functorialRulePoly_toNatTrans_fibres_quasifinite`).
  Sufficient injectivity hypotheses are stated explicitly; we do **not** claim that arbitrary
  moduli morphisms are quasi-finite.
* Extension of `Core.reconstruction_criterion` (`BirkarProblem6.Core.reconstruction_criterion`,
  Birkar Proposition 3.8): the polarisation-reflection property is equivalent to *both* every
  fibre of `D_R P` being a subsingleton and every fibre being finite
  (`reconstruction_criterion_quasifinite`), and implies every fibre has `ncard ≤ 1`
  (`reconstruction_criterion_fibres_ncard_le_one`).
* Intersection recovery of the `(1, b)` coefficient: for `I : N →+ N →+ ℤ`, if
  `A = sigCls + b • kB` and `I kB sigCls = 1`, then `I A sigCls = I sigCls sigCls + b` and
  `b = I A sigCls − I sigCls sigCls` (`b_eq_inter_sigma_sub`), instantiated for `DemarkingCore`
  (`demarkingCore_b_eq_inter_sigma_sub`). On the bound `(1, b)`-parameters `b : ℤ` with `2 ≤ b`
  (matching `DemarkingInput.hb` / `DemarkingCore.hb`), fibres of `b ↦ sigCls + b • kB` are
  subsingletons, finite, and have `ncard ≤ 1` (`secPolBound_fibres_quasifinite`). This is a
  numerical-class / parameter injectivity statement, not a proof of isomorphism-level Torelli on
  coarse moduli.

## 3. The `f ≠ 0` case: degree-36 bookkeeping and the honest obstruction (§3 below)

* Ordinary projective homogeneity: if `f` is homogeneous of degree `12` and `g` of degree `18`
  (`MvPolynomial.IsHomogeneous` in `MvPolynomial σ R`), then `Δ = 4 f³ + 27 g²` is homogeneous of
  degree `3 * 12 = 2 * 18 = 36` (`weierstrassDiscriminant_isHomogeneous_36`, with the general
  `3a = 2b` lemma `weierstrassDiscriminant_isHomogeneous_of_eq`). For non-homogeneous chart-local
  forms with `totalDegree f ≤ 12` and `totalDegree g ≤ 18`, `totalDegree Δ ≤ 36`
  (`weierstrassDiscriminant_totalDegree_le_36`).
* Weighted `(4, 6)` bookkeeping: for weights `w : σ → ℕ`, if `f` is `IsWeightedHomogeneous` of
  weight `wf` and `g` of weight `wg` with `3 * wf = 2 * wg` (in particular `wf = 4`, `wg = 6`,
  `3 * 4 = 2 * 6 = 12`, matching `𝔾_m` scaling `(f, g) ↦ (u⁴ f, u⁶ g)` and
  `Δ(u⁴ f, u⁶ g) = u¹² Δ(f, g)`), then `Δ` is `IsWeightedHomogeneous` of weight `3 * wf`
  (`weierstrassDiscriminant_isWeightedHomogeneous_of_eq`).
* What is proved about fibres on `f ≠ 0`:
  - For **fixed** `f` (including `f ≠ 0`) over a domain `R` with `(27 : R) ≠ 0`, equality of
    discriminants in `g` is the dichotomy `g₁ = g₂ ∨ g₁ = -g₂`
    (`weierstrassDiscriminant_fixed_f_eq_iff`), so fixed-`f` fibres in `g` are finite with at most
    two elements (`weierstrassDiscriminant_fixed_f_fibre_properties`); yet when `(2 : R) ≠ 0` and
    `g ≠ 0` they are **not** subsingletons, so `g ↦ Δ(f, g)` is not injective.
  - For the **pair** map `(f, g) ↦ Δ(f, g)` on the `f ≠ 0` locus, injectivity fails already over `ℤ`
    (`weierstrassDiscriminant_fNeZero_not_injective`, explicit collision `(1, 1)` and `(-17, 27)`
    with `Δ = 31`).
* **Honest geometric obstruction (prose, not claimed as a theorem here):** on `B = ℙ²` a single
  discriminant section `Δ = 4f³ + 27g²` imposes one degree-36 equation on the pair `(f, g)`; the
  general fibre of the discriminant/reconstruction map on the `f ≠ 0` locus is expected to be
  positive-dimensional (curves/families of pairs with the same discriminant up to scaling), not a
  finite set. Neither `281 < 703` nor degree-36 bookkeeping implies quasi-finiteness of that map;
  finite Torelli requires extra polarisation / section data as in §2 or `DemarkingCore`.

All declarations are proved without `sorry`, `admit`, custom axioms, or `native_decide`.
-/

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

open CategoryTheory Opposite

universe u v w d uX uB uB' uN uDiv

/-! ## 1. Dimension counts for `B = ℙ²`: `h⁰(𝒪(d)) = C(d + 2, 2)` -/

/-- Binomial model `C(d + 2, 2)` for `h⁰(ℙ², 𝒪(d))` (classical dimension of degree-`d`
homogeneous forms in three variables; combinatorial `Nat.choose` formula). -/
def p2H0Choose (d : ℕ) : ℕ := Nat.choose (d + 2) 2

/-- Explicit equivalence between exponent vectors of monomials of degree `n` on variables `σ`
and multisets of size `n` on `σ` (stars and bars at the type level). -/
noncomputable def monomialDegreeEquivSym (σ : Type*) [DecidableEq σ] (n : ℕ) :
    (↥{d : σ →₀ ℕ | d.degree = n}) ≃ Sym σ n where
  toFun d :=
    ⟨Finsupp.toMultiset d.1, by
      have hcard : Multiset.card (Finsupp.toMultiset d.1) = d.1.degree := by
        rw [Finsupp.degree_apply]
        exact Finsupp.card_toMultiset d.1
      have hd : d.1.degree = n := d.2
      exact hcard.trans hd⟩
  invFun s :=
    ⟨Multiset.toFinsupp s.1, by
      have h1 : (Multiset.toFinsupp s.1).degree = Multiset.card s.1 := by
        rw [Finsupp.degree_apply]
        exact Multiset.toFinsupp_sum_eq s.1
      have h2 : Multiset.card s.1 = n := s.2
      exact h1.trans h2⟩
  left_inv d := by
    apply Subtype.ext
    exact Equiv.apply_symm_apply Multiset.toFinsupp.toEquiv d.1
  right_inv s := by
    apply Sym.ext
    exact Equiv.symm_apply_apply Multiset.toFinsupp.toEquiv s.1

/-- The degree-`n` homogeneous submodule of `MvPolynomial (Fin 3) k` is finitely generated as a
`k`-module for any field `k`. -/
theorem homogeneousSubmodule_moduleFinite_p2 (k : Type*) [Field k] (n : ℕ) :
    Module.Finite k (↥(MvPolynomial.homogeneousSubmodule (Fin 3) k n)) := by
  have hEq : MvPolynomial.restrictSupport k {d : Fin 3 →₀ ℕ | d.degree = n} =
      MvPolynomial.homogeneousSubmodule (Fin 3) k n := by
    rw [MvPolynomial.restrictSupport, MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  haveI hfin : Finite (↥{d : Fin 3 →₀ ℕ | d.degree = n}) :=
    (Finsupp.finite_of_degree_eq n).to_subtype
  have hb : Basis (↥{d : Fin 3 →₀ ℕ | d.degree = n}) k
      (↥(MvPolynomial.homogeneousSubmodule (Fin 3) k n)) := by
    rw [← hEq]
    exact MvPolynomial.basisRestrictSupport k {d : Fin 3 →₀ ℕ | d.degree = n}
  exact Module.Finite.of_basis hb

/-- **Exact `Module.finrank` dimension formula for degree-`d` forms in 3 variables:**
`dim_k homogeneousSubmodule (Fin 3) k d = C(d + 2, 2)` (`= p2H0Choose d`). -/
theorem finrank_homogeneousSubmodule_p2 (k : Type*) [Field k] (n : ℕ) :
    Module.finrank k (↥(MvPolynomial.homogeneousSubmodule (Fin 3) k n)) = p2H0Choose n := by
  classical
  have hEq : MvPolynomial.restrictSupport k {d : Fin 3 →₀ ℕ | d.degree = n} =
      MvPolynomial.homogeneousSubmodule (Fin 3) k n := by
    rw [MvPolynomial.restrictSupport, MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  have hb : Basis (↥{d : Fin 3 →₀ ℕ | d.degree = n}) k
      (↥(MvPolynomial.homogeneousSubmodule (Fin 3) k n)) := by
    rw [← hEq]
    exact MvPolynomial.basisRestrictSupport k {d : Fin 3 →₀ ℕ | d.degree = n}
  have hfin : Module.finrank k (↥(MvPolynomial.homogeneousSubmodule (Fin 3) k n)) =
      Nat.card (↥{d : Fin 3 →₀ ℕ | d.degree = n}) := Module.finrank_eq_nat_card_basis hb
  have hcard1 : Nat.card (↥{d : Fin 3 →₀ ℕ | d.degree = n}) = Nat.card (Sym (Fin 3) n) :=
    Nat.card_congr (monomialDegreeEquivSym (Fin 3) n)
  have hcardfin : Nat.card (Fin 3) = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcard2 : Nat.card (Sym (Fin 3) n) = Nat.choose (3 + n - 1) n := by
    rw [Sym.natCard_sym_eq_choose, hcardfin]
  have hchoose : Nat.choose (3 + n - 1) n = Nat.choose (n + 2) 2 := by
    have h3 : 3 + n - 1 = n + 2 := by omega
    rw [h3, ← Nat.choose_symm (n := n + 2) (k := n) (by omega)]
    rw [show n + 2 - n = 2 by omega]
  rw [hfin, hcard1, hcard2, hchoose] <;> rfl

/-- The three key dimensions on `ℙ²`: `h⁰(𝒪(12)) = 91`, `h⁰(𝒪(18)) = 190`, `h⁰(𝒪(36)) = 703`,
stated as `Module.finrank` equalities of the corresponding homogeneous pieces. -/
theorem weierstrass_p2_h0_values (k : Type*) [Field k] :
    Module.finrank k (↥(MvPolynomial.homogeneousSubmodule (Fin 3) k 12)) = 91 ∧
      Module.finrank k (↥(MvPolynomial.homogeneousSubmodule (Fin 3) k 18)) = 190 ∧
      Module.finrank k (↥(MvPolynomial.homogeneousSubmodule (Fin 3) k 36)) = 703 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [finrank_homogeneousSubmodule_p2] <;>
    norm_num [p2H0Choose, Nat.choose_two_right]

/-- Total parameter space dimension `dim V = 91 + 190 = 281` for pairs `(f, g)` of homogeneous
degrees `(12, 18)` in three variables. -/
theorem weierstrass_param_finrank_281 (k : Type*) [Field k] :
    Module.finrank k
      ((↥(MvPolynomial.homogeneousSubmodule (Fin 3) k 12)) ×
        (↥(MvPolynomial.homogeneousSubmodule (Fin 3) k 18))) = 281 := by
  haveI h1 := homogeneousSubmodule_moduleFinite_p2 k 12
  haveI h2 := homogeneousSubmodule_moduleFinite_p2 k 18
  obtain ⟨h12, h18, -⟩ := weierstrass_p2_h0_values k
  rw [Module.finrank_prod, h12, h18] <;> norm_num

/-- **Dimension comparison `281 < 703` at the `Module.finrank` level**: the parameter space of
degree-`(12, 18)` pairs has strictly smaller `finrank` than the degree-`36` target space.
This inequality alone says nothing about injectivity or finiteness of fibres of a map. -/
theorem weierstrass_param_finrank_lt_target (k : Type*) [Field k] :
    Module.finrank k
        ((↥(MvPolynomial.homogeneousSubmodule (Fin 3) k 12)) ×
          (↥(MvPolynomial.homogeneousSubmodule (Fin 3) k 18))) <
      Module.finrank k (↥(MvPolynomial.homogeneousSubmodule (Fin 3) k 36)) := by
  obtain ⟨-, -, h36⟩ := weierstrass_p2_h0_values k
  rw [weierstrass_param_finrank_281 k, h36] <;> norm_num

/-- **Linear-algebraic consequence of `281 < 703`:** no `k`-linear map from the 281-dimensional
parameter space `V` to the 703-dimensional target can be surjective. (Surjectivity of a *linear*
map onto the target is impossible, though non-surjective algebraic maps and non-injective maps
with small fibres are not ruled out by this inequality.) -/
theorem weierstrass_linearMap_not_surjective (k : Type*) [Field k]
    (L : ((↥(MvPolynomial.homogeneousSubmodule (Fin 3) k 12)) ×
            (↥(MvPolynomial.homogeneousSubmodule (Fin 3) k 18))) →ₗ[k]
      (↥(MvPolynomial.homogeneousSubmodule (Fin 3) k 36))) :
    ¬ Function.Surjective L := by
  haveI h1 := homogeneousSubmodule_moduleFinite_p2 k 12
  haveI h2 := homogeneousSubmodule_moduleFinite_p2 k 18
  haveI h3 := homogeneousSubmodule_moduleFinite_p2 k 36
  intro hsurj
  have hle := LinearMap.finrank_le_finrank_of_surjective (f := L) hsurj
  obtain ⟨-, -, h36⟩ := weierstrass_p2_h0_values k
  rw [weierstrass_param_finrank_281 k, h36] at hle
  norm_num at hle

/-- **What `281 < 703` does NOT imply:** there exists a non-injective `k`-linear map from the
281-dimensional source `V` to the 703-dimensional target (exhibited by the zero linear map,
whose kernel is all of `V`). Hence neither injectivity, nor finite-fibre, nor quasi-finiteness
follows merely from `dim source < dim target`. -/
theorem weierstrass_linearMap_exists_not_injective (k : Type*) [Field k] :
    ∃ L : ((↥(MvPolynomial.homogeneousSubmodule (Fin 3) k 12)) ×
            (↥(MvPolynomial.homogeneousSubmodule (Fin 3) k 18))) →ₗ[k]
        (↥(MvPolynomial.homogeneousSubmodule (Fin 3) k 36)),
      ¬ Function.Injective L := by
  refine ⟨0, ?_⟩
  intro hinj
  have hmem : (MvPolynomial.X (R := k) (0 : Fin 3) ^ 12) ∈
      MvPolynomial.homogeneousSubmodule (Fin 3) k 12 := by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    simpa using (MvPolynomial.isHomogeneous_X k (0 : Fin 3)).pow 12
  have hmap :
      (0 : ((↥(MvPolynomial.homogeneousSubmodule (Fin 3) k 12)) ×
              (↥(MvPolynomial.homogeneousSubmodule (Fin 3) k 18))) →ₗ[k]
          (↥(MvPolynomial.homogeneousSubmodule (Fin 3) k 36)))
          (⟨MvPolynomial.X (R := k) (0 : Fin 3) ^ 12, hmem⟩,
            (0 : ↥(MvPolynomial.homogeneousSubmodule (Fin 3) k 18))) =
        (0 : ((↥(MvPolynomial.homogeneousSubmodule (Fin 3) k 12)) ×
                (↥(MvPolynomial.homogeneousSubmodule (Fin 3) k 18))) →ₗ[k]
            (↥(MvPolynomial.homogeneousSubmodule (Fin 3) k 36))) (0) := by
    simp
  have heq := hinj hmap
  have heq1 := congrArg
    (fun z : ((↥(MvPolynomial.homogeneousSubmodule (Fin 3) k 12)) ×
      (↥(MvPolynomial.homogeneousSubmodule (Fin 3) k 18))) => z.1) heq
  have heqval := congrArg
    (fun z : ↥(MvPolynomial.homogeneousSubmodule (Fin 3) k 12) =>
      (z : MvPolynomial (Fin 3) k)) heq1
  exact pow_ne_zero 12 (MvPolynomial.X_ne_zero (R := k) (0 : Fin 3)) heqval

/-! ## 2. Abstract quasi-finiteness, `reconstruction_criterion`, and `b = I(A, σ) − s` -/

/-- **Basic fibre quasi-finiteness of an injective map:** for an injective function `f : α → β`
and any `b : β`, the fibre `{a : α | f a = b}` is a subsingleton, is finite, and has `ncard ≤ 1`.
In particular nonempty fibres are singletons. -/
theorem injective_fibres_quasifinite {α β : Type*} {f : α → β}
    (hf : Function.Injective f) (b : β) :
    Set.Subsingleton {a : α | f a = b} ∧
      ({a : α | f a = b}).Finite ∧
      ({a : α | f a = b}).ncard ≤ 1 := by
  have hsub : Set.Subsingleton {a : α | f a = b} := by
    intro x hx y hy
    have hx' : f x = b := hx
    have hy' : f y = b := hy
    exact hf (hx'.trans hy'.symm)
  have hfin : ({a : α | f a = b}).Finite := hsub.finite
  refine ⟨hsub, hfin, ?_⟩
  apply (Set.ncard_le_one hfin).mpr
  intro a ha b' hb'
  have ha' : f a = b := ha
  have hb' : f b' = b := hb'
  exact hf (ha'.trans hb'.symm)

/-- **Componentwise quasi-finiteness of a natural transformation:** if a component
`η.app (op S)` of `η : F ⟶ S'` is injective on `S`-points, then every fibre of that component
is a subsingleton, finite, and has `ncard ≤ 1`. Applies in particular to `R.toNatTrans.app`
of any `Core.FunctorialDivisorRule` or `Core.FunctorialDivisorRulePoly`. -/
theorem natTrans_app_fibres_quasifinite
    {Base : Type u} [Category.{v} Base] {F S' : Baseᵒᵖ ⥤ Type w}
    (η : F ⟶ S') {S : Base}
    (hη : Function.Injective (fun x : F.obj (op S) => η.app (op S) x))
    (z : S'.obj (op S)) :
    Set.Subsingleton {x : F.obj (op S) | η.app (op S) x = z} ∧
      ({x : F.obj (op S) | η.app (op S) x = z}).Finite ∧
      ({x : F.obj (op S) | η.app (op S) x = z}).ncard ≤ 1 :=
  injective_fibres_quasifinite (f := fun x : F.obj (op S) => η.app (op S) x) hη z

/-- **Fibre quasi-finiteness of `R.assign` for a strict `FunctorialDivisorRule`:** if the
assigned divisor map `R.assign S` at base `S` is injective on `F.obj (op S)`, then the fibre
`{x | R.assign S x = D}` of pairs receiving the same assigned divisor `D` is a subsingleton,
finite, and has cardinality at most `1`. (Injectivity of `R.assign S` is an explicit sufficient
hypothesis, not asserted for all rules.) -/
theorem functorialRule_assign_fibres_quasifinite
    {Base : Type u} [Category.{v} Base] {F S' : Baseᵒᵖ ⥤ Type v}
    {Div : Base → Type v} (R : BirkarProblem6.Core.FunctorialDivisorRule F S' Div)
    {S : Base} (hR : Function.Injective (R.assign S)) (D : Div S) :
    Set.Subsingleton {x : F.obj (op S) | R.assign S x = D} ∧
      ({x : F.obj (op S) | R.assign S x = D}).Finite ∧
      ({x : F.obj (op S) | R.assign S x = D}).ncard ≤ 1 :=
  injective_fibres_quasifinite (f := R.assign S) hR D

/-- **Componentwise quasi-finiteness of `R.toNatTrans` for `FunctorialDivisorRulePoly`:** for
a universe-polymorphic rule `R`, if the induced natural transformation component at `S` is
injective on `S`-points, then every fibre of that component is a subsingleton, finite, and has
`ncard ≤ 1`. (For a strict `Core.FunctorialDivisorRule`, the same conclusion follows directly
from `natTrans_app_fibres_quasifinite` applied to `R.toNatTrans`.) -/
theorem functorialRulePoly_toNatTrans_fibres_quasifinite
    {Base : Type u} [Category.{v} Base] {F S' : Baseᵒᵖ ⥤ Type w}
    {Div : Base → Type d} (R : BirkarProblem6.Core.FunctorialDivisorRulePoly.{u, v, w, d} F S' Div)
    {S : Base}
    (hR : Function.Injective (fun x : F.obj (op S) => R.toNatTrans.app (op S) x))
    (z : S'.obj (op S)) :
    Set.Subsingleton {x : F.obj (op S) | R.toNatTrans.app (op S) x = z} ∧
      ({x : F.obj (op S) | R.toNatTrans.app (op S) x = z}).Finite ∧
      ({x : F.obj (op S) | R.toNatTrans.app (op S) x = z}).ncard ≤ 1 :=
  natTrans_app_fibres_quasifinite (R.toNatTrans) hR z

/-- **Quasi-finiteness / finite-Torelli extension of `Core.reconstruction_criterion`:**
under the exact equivariance and identity hypotheses of Birkar Proposition 3.8, the
polarisation-reflection property (left-hand side of `reconstruction_criterion`) holds if and
only if, for every fixed underlying pair `P`, every fibre `{A | D_R P A = D}` of the divisor
assignment `D_R P` on polarisations is *both* a subsingleton and finite.

This isolates the purely combinatorial content: injectivity on `Pol P` and subsingleton fibres
are equivalent, and subsingleton fibres are automatically finite; no quasi-projectivity or
properness of the coarse moduli spaces is needed for this set-level equivalence. -/
theorem reconstruction_criterion_quasifinite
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
        pullDiv α (D_R P A) = D_R P' A' → pullPol α A = A') ↔
      ((∀ (P : Pair) (D : Div P), Set.Subsingleton {A : Pol P | D_R P A = D}) ∧
        (∀ (P : Pair) (D : Div P), ({A : Pol P | D_R P A = D}).Finite)) := by
  have hRC := BirkarProblem6.Core.reconstruction_criterion HomPair idPair pullPol pullDiv
    h_idPol D_R h_equiv
  constructor
  · intro hfull
    have hinj : ∀ (P : Pair) (A A' : Pol P), D_R P A = D_R P A' → A = A' := hRC.mp hfull
    constructor
    · intro P D x hx y hy
      have hx' : D_R P x = D := hx
      have hy' : D_R P y = D := hy
      exact hinj P x y (hx'.trans hy'.symm)
    · intro P D
      apply Set.Subsingleton.finite
      intro x hx y hy
      have hx' : D_R P x = D := hx
      have hy' : D_R P y = D := hy
      exact hinj P x y (hx'.trans hy'.symm)
  · rintro ⟨hsub, -⟩
    apply hRC.mpr
    intro P A A' hAA
    have hmem : A ∈ {B : Pol P | D_R P B = D_R P A} := rfl
    have hmem' : A' ∈ {B : Pol P | D_R P B = D_R P A} := hAA.symm
    exact hsub P (D_R P A) hmem hmem'

/-- Under the same `reconstruction_criterion` setup, polarisation reflection (the left-hand
side of the criterion) implies that every fibre `{A : Pol P | D_R P A = D}` is finite and has
cardinality at most `1` (`ncard ≤ 1`). -/
theorem reconstruction_criterion_fibres_ncard_le_one
    {Pair : Type u} {Pol Div : Pair → Type v}
    (HomPair : Pair → Pair → Type v)
    (idPair : ∀ P, HomPair P P)
    (pullPol : ∀ {P' P}, HomPair P' P → Pol P → Pol P')
    (pullDiv : ∀ {P' P}, HomPair P' P → Div P → Div P')
    (h_idPol : ∀ {P} (A : Pol P), pullPol (idPair P) A = A)
    (D_R : ∀ (P : Pair), Pol P → Div P)
    (h_equiv : ∀ {P' P} (α : HomPair P' P) (A : Pol P),
      D_R P' (pullPol α A) = pullDiv α (D_R P A))
    (hfull : ∀ {P' P} (α : HomPair P' P) (A' : Pol P') (A : Pol P),
      pullDiv α (D_R P A) = D_R P' A' → pullPol α A = A')
    (P : Pair) (D : Div P) :
    ({A : Pol P | D_R P A = D}).Finite ∧ ({A : Pol P | D_R P A = D}).ncard ≤ 1 := by
  have hinj : ∀ (P : Pair) (A A' : Pol P), D_R P A = D_R P A' → A = A' :=
    (BirkarProblem6.Core.reconstruction_criterion HomPair idPair pullPol pullDiv
      h_idPol D_R h_equiv).mp hfull
  have hfun : Function.Injective (D_R P) := by
    intro A A' hAA
    exact hinj P A A' hAA
  exact (injective_fibres_quasifinite hfun D).2

/-- **Recovery of the `(1, b)` coefficient by intersecting with the section class:**
in a numerical `AddCommGroup N` with intersection pairing `I : N →+ N →+ ℤ`, if
`A = sigCls + b • kB` and `kB` pairs trivially-canonically with the section (`I kB sigCls = 1`,
as in the Weierstrass numerical lattice where `kB = π^*(-K_B)`), then
`I A sigCls = I sigCls sigCls + b` and `b = I A sigCls - I sigCls sigCls`
(i.e. `b = I(A, σ) − s` with `s = σ² = I sigCls sigCls`). -/
theorem b_eq_inter_sigma_sub {N : Type uN} [AddCommGroup N] (I : N →+ N →+ ℤ)
    (sigCls kB A : N) (b : ℤ) (hA : A = sigCls + b • kB) (hkB : I kB sigCls = 1) :
    (I A sigCls = I sigCls sigCls + b) ∧ (b = I A sigCls - I sigCls sigCls) := by
  have h1 : I (sigCls + b • kB) sigCls = I sigCls sigCls + I (b • kB) sigCls :=
    demarking_inter_add_left I sigCls (b • kB) sigCls
  have h2 : I (b • kB) sigCls = b * I kB sigCls :=
    demarking_inter_zsmul_left I b kB sigCls
  have h3 : I A sigCls = I sigCls sigCls + b := by
    rw [hA, h1, h2, hkB, mul_one]
  exact ⟨h3, by omega⟩

/-- **Quasi-finiteness / injectivity on the bound `(1, b)`-polarisation parameters `b ≥ 2`:**
if `I kB sigCls = 1`, then for any fixed numerical class `D`, the set of bound polarisation
parameters `{b : ℤ // 2 ≤ b}` (the `hb : 2 ≤ b` bound of `DemarkingInput` / `DemarkingCore`)
whose class `sigCls + b • kB` equals `D` is a subsingleton, is finite, and has `ncard ≤ 1`.
This is numerical-class injectivity of `b ↦ sigCls + b • kB`, not a claim about unbound
multi-section polarisations. -/
theorem secPolBound_fibres_quasifinite {N : Type uN} [AddCommGroup N] (I : N →+ N →+ ℤ)
    (sigCls kB : N) (hkB : I kB sigCls = 1) (D : N) :
    Set.Subsingleton {b : {b : ℤ // 2 ≤ b} | sigCls + b.1 • kB = D} ∧
      ({b : {b : ℤ // 2 ≤ b} | sigCls + b.1 • kB = D}).Finite ∧
      ({b : {b : ℤ // 2 ≤ b} | sigCls + b.1 • kB = D}).ncard ≤ 1 := by
  refine injective_fibres_quasifinite
    (f := fun b : {b : ℤ // 2 ≤ b} => sigCls + b.1 • kB) (b := D) ?_
  intro x y hxy
  have hxy' : sigCls + x.1 • kB = sigCls + y.1 • kB := hxy
  have hIx : I (sigCls + x.1 • kB) sigCls = I (sigCls + y.1 • kB) sigCls :=
    congrArg (fun E : N => I E sigCls) hxy'
  have hx1 := (b_eq_inter_sigma_sub I sigCls kB _ x.1 rfl hkB).2
  have hy1 := (b_eq_inter_sigma_sub I sigCls kB _ y.1 rfl hkB).2
  have hxv : x.1 = y.1 := by omega
  exact Subtype.ext hxv

/-- `DemarkingCore` instantiation of the intersection formula `b = I(A, σ) − s`: for any
`DemarkingCore` package and `s = I(sigCls, sigCls)`, under the normalisation
`I(kB, sigCls) = 1` the polarisation coefficient `C.b` is recovered from `C.A` and `sigCls`. -/
theorem demarkingCore_b_eq_inter_sigma_sub
    {X : Type uX} {B : Type uB} {B' : Type uB'} {N : Type uN} [AddCommGroup N]
    {Div : Type uDiv} [AddCommMonoid Div] (C : DemarkingCore X B B' N Div)
    (s : ℤ) (hsig : C.I C.sigCls C.sigCls = s) (hkB : C.I C.kB C.sigCls = 1) :
    C.b = C.I C.A C.sigCls - s := by
  have h := (b_eq_inter_sigma_sub C.I C.sigCls C.kB C.A C.b C.hA hkB).2
  rw [hsig] at h
  exact h

/-! ## 3. The `f ≠ 0` case: degree-36 bookkeeping and fibre obstruction -/

/-- **General Weierstrass discriminant homogeneity:** if `f` is homogeneous of degree `a` and
`g` of degree `b` with `3 * a = 2 * b` (over any commutative ring), then
`weierstrassDiscriminant f g = 4 f³ + 27 g²` is homogeneous of degree `3 * a` (equivalently
`2 * b`). The constant factors `4` and `27` are degree-`0` homogeneous constants. -/
theorem weierstrassDiscriminant_isHomogeneous_of_eq
    {σ : Type*} {R : Type*} [CommRing R] {f g : MvPolynomial σ R} {a b : ℕ}
    (hf : f.IsHomogeneous a) (hg : g.IsHomogeneous b) (hdeg : 3 * a = 2 * b) :
    (weierstrassDiscriminant f g).IsHomogeneous (3 * a) := by
  have h4 : (4 : MvPolynomial σ R) = MvPolynomial.C (4 : R) :=
    (map_ofNat (MvPolynomial.C : R →+* MvPolynomial σ R) 4).symm
  have h27 : (27 : MvPolynomial σ R) = MvPolynomial.C (27 : R) :=
    (map_ofNat (MvPolynomial.C : R →+* MvPolynomial σ R) 27).symm
  unfold weierstrassDiscriminant
  rw [h4, h27]
  have h1 := (hf.pow 3).C_mul (4 : R)
  have h2 := (hg.pow 2).C_mul (27 : R)
  have hd1 : a * 3 = 3 * a := Nat.mul_comm a 3
  have hd2 : b * 2 = 3 * a := by omega
  rw [hd1] at h1
  rw [hd2] at h2
  exact h1.add h2

/-- **Projective degree-`36` discriminant count:** a Weierstrass pair with `deg f = 12` and
`deg g = 18` (homogeneous forms in three variables for `B = ℙ²`) produces a discriminant
`Δ = 4 f³ + 27 g²` that is homogeneous of degree `3 * 12 = 2 * 18 = 36`, hence lands in the
degree-`36` space modelled by `homogeneousSubmodule (Fin 3) k 36` (of dimension `703`). -/
theorem weierstrassDiscriminant_isHomogeneous_36
    {σ : Type*} {R : Type*} [CommRing R] {f g : MvPolynomial σ R}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    (weierstrassDiscriminant f g).IsHomogeneous 36 := by
  simpa using weierstrassDiscriminant_isHomogeneous_of_eq hf hg (by norm_num : (3 : ℕ) * 12 = 2 * 18)

/-- **Affine-chart / `totalDegree` version of the `36` bound:** if `f` has total degree at most
`12` and `g` total degree at most `18` (dehomogenised sections on an affine chart of `ℙ²`), then
`weierstrassDiscriminant f g` has `totalDegree ≤ 36`. (Unlike the homogeneous version this does
not require top-degree non-cancellation, so it is an inequality bound, not an exact degree
assertion when cancellation occurs.) -/
theorem weierstrassDiscriminant_totalDegree_le_36
    {σ : Type*} {R : Type*} [CommRing R] {f g : MvPolynomial σ R}
    (hf : f.totalDegree ≤ 12) (hg : g.totalDegree ≤ 18) :
    (weierstrassDiscriminant f g).totalDegree ≤ 36 := by
  have h4 : (4 : MvPolynomial σ R) = MvPolynomial.C (4 : R) :=
    (map_ofNat (MvPolynomial.C : R →+* MvPolynomial σ R) 4).symm
  have h27 : (27 : MvPolynomial σ R) = MvPolynomial.C (27 : R) :=
    (map_ofNat (MvPolynomial.C : R →+* MvPolynomial σ R) 27).symm
  unfold weierstrassDiscriminant
  rw [h4, h27]
  have hf3 : (f ^ 3).totalDegree ≤ 36 := by
    have h := MvPolynomial.totalDegree_pow f 3
    omega
  have hg2 : (g ^ 2).totalDegree ≤ 36 := by
    have h := MvPolynomial.totalDegree_pow g 2
    omega
  have h1 : (MvPolynomial.C (4 : R) * f ^ 3).totalDegree ≤ 36 := by
    have h := MvPolynomial.totalDegree_mul (MvPolynomial.C (4 : R)) (f ^ 3)
    rw [MvPolynomial.totalDegree_C] at h
    omega
  have h2 : (MvPolynomial.C (27 : R) * g ^ 2).totalDegree ≤ 36 := by
    have h := MvPolynomial.totalDegree_mul (MvPolynomial.C (27 : R)) (g ^ 2)
    rw [MvPolynomial.totalDegree_C] at h
    omega
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)

/-- **Weighted `(4, 6)` homogeneity of the discriminant:** for weights `w : σ → ℕ`, if `f` is
weighted-homogeneous of weight `wf` and `g` of weight `wg` with `3 * wf = 2 * wg` (in particular
`wf = 4`, `wg = 6`, giving weighted degree `3 * 4 = 2 * 6 = 12`, the `u`-degree of
`Δ(u⁴ f, u⁶ g) = u¹² Δ(f, g)`), then `weierstrassDiscriminant f g` is `IsWeightedHomogeneous`
of weight `3 * wf`. -/
theorem weierstrassDiscriminant_isWeightedHomogeneous_of_eq
    {σ : Type*} {R : Type*} [CommRing R] {w : σ → ℕ} {f g : MvPolynomial σ R} {wf wg : ℕ}
    (hf : MvPolynomial.IsWeightedHomogeneous w f wf)
    (hg : MvPolynomial.IsWeightedHomogeneous w g wg) (hdeg : 3 * wf = 2 * wg) :
    MvPolynomial.IsWeightedHomogeneous w (weierstrassDiscriminant f g) (3 * wf) := by
  have h4 : (4 : MvPolynomial σ R) = MvPolynomial.C (4 : R) :=
    (map_ofNat (MvPolynomial.C : R →+* MvPolynomial σ R) 4).symm
  have h27 : (27 : MvPolynomial σ R) = MvPolynomial.C (27 : R) :=
    (map_ofNat (MvPolynomial.C : R →+* MvPolynomial σ R) 27).symm
  unfold weierstrassDiscriminant
  rw [h4, h27]
  have h1 := (hf.pow 3).C_mul (4 : R)
  have h2 := (hg.pow 2).C_mul (27 : R)
  have hs1 : (3 : ℕ) • wf = 3 * wf := by simp
  have hs2 : (2 : ℕ) • wg = 3 * wf := by
    have h2m : (2 : ℕ) • wg = 2 * wg := by simp
    omega
  rw [hs1] at h1
  rw [hs2] at h2
  exact h1.add h2

/-- **Fixed-`f` discriminant fibre dichotomy (valid for all `f`, including `f ≠ 0`):**
over an integral domain `R` with `(27 : R) ≠ 0`, for any fixed `f` and any `g₁, g₂`,
`Δ(f, g₁) = Δ(f, g₂)` iff `g₁ = g₂ ∨ g₁ = -g₂`. Cancelling `4 f³` reduces to `27 g₁² = 27 g₂²`.
Complements the `f = 0` slice result of PR #60 and shows that in the `g`-direction alone fibres
have at most two elements even when `f ≠ 0`. -/
theorem weierstrassDiscriminant_fixed_f_eq_iff
    {R : Type*} [CommRing R] [IsDomain R] (h27 : (27 : R) ≠ 0) (f g₁ g₂ : R) :
    weierstrassDiscriminant f g₁ = weierstrassDiscriminant f g₂ ↔
      g₁ = g₂ ∨ g₁ = -g₂ := by
  unfold weierstrassDiscriminant
  constructor
  · intro h
    have h27mul : (27 : R) * g₁ ^ 2 = 27 * g₂ ^ 2 := add_left_cancel h
    have hsq : g₁ ^ 2 = g₂ ^ 2 := mul_left_cancel₀ h27 h27mul
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  · rintro (rfl | rfl) <;> ring

/-- **Fixed-`f` fibre cardinality and non-injectivity properties:** over an integral domain
`R` with `(27 : R) ≠ 0` and `(2 : R) ≠ 0` (characteristic away from `2` and `3`), for any fixed
`f` (including `f ≠ 0`) and any `g`:
1. the fibre `{x | Δ(f, x) = Δ(f, g)}` is finite;
2. its cardinality is at most `2`;
3. provided `g ≠ 0`, it is **not** a subsingleton (it contains the two distinct points `g` and
   `-g`), so `g ↦ Δ(f, g)` is never injective on `R` when `g ≠ 0` is allowed.
Thus even fixed-`f` fibres in `g` are generically two-point sets, not Torelli singletons. -/
theorem weierstrassDiscriminant_fixed_f_fibre_properties
    {R : Type*} [CommRing R] [IsDomain R] (h27 : (27 : R) ≠ 0) (h2 : (2 : R) ≠ 0)
    (f g : R) :
    ({x : R | weierstrassDiscriminant f x = weierstrassDiscriminant f g}).Finite ∧
      ({x : R | weierstrassDiscriminant f x = weierstrassDiscriminant f g}).ncard ≤ 2 ∧
      (g ≠ 0 → ¬ Set.Subsingleton
        {x : R | weierstrassDiscriminant f x = weierstrassDiscriminant f g}) := by
  have hsub : {x : R | weierstrassDiscriminant f x = weierstrassDiscriminant f g} ⊆
      ({g, -g} : Set R) := by
    intro x hx
    have hx' : weierstrassDiscriminant f x = weierstrassDiscriminant f g := hx
    have hor := (weierstrassDiscriminant_fixed_f_eq_iff h27 f x g).mp hx'
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact hor
  have hfinpair : ({g, -g} : Set R).Finite :=
    Set.Finite.insert g (Set.finite_singleton (-g))
  have hfin : ({x : R | weierstrassDiscriminant f x = weierstrassDiscriminant f g}).Finite :=
    hfinpair.subset hsub
  have hpaircard : ({g, -g} : Set R).ncard ≤ 2 := by
    have h1 := Set.ncard_insert_le g ({-g} : Set R)
    have h2c : ({-g} : Set R).ncard = 1 := Set.ncard_singleton (-g)
    omega
  refine ⟨hfin, (Set.ncard_le_ncard hsub hfinpair).trans hpaircard, ?_⟩
  intro hg hss
  have hg_mem : g ∈ {x : R | weierstrassDiscriminant f x = weierstrassDiscriminant f g} := rfl
  have hng_mem : -g ∈ {x : R | weierstrassDiscriminant f x = weierstrassDiscriminant f g} := by
    exact (weierstrassDiscriminant_fixed_f_eq_iff h27 f (-g) g).mpr (Or.inr rfl)
  have heq : g = -g := hss hg_mem hng_mem
  have h2g : (2 : R) * g = 0 := by linear_combination heq
  exact hg ((mul_eq_zero.mp h2g).resolve_left h2)

/-- **Explicit `f ≠ 0` fibre non-singleton obstruction for the pair discriminant map:**
on the `f ≠ 0` locus of integer pairs `{p : ℤ × ℤ // p.1 ≠ 0}`, the map
`p ↦ weierstrassDiscriminant p.1.1 p.1.2` is not injective: `(1, 1)` and `(-17, 27)` are two
distinct pairs both with `f ≠ 0` and both mapping to `Δ = 4 + 27 = 31 = 4(-17)³ + 27·27²`.
Combined with the degree-36 homogeneity theorem above, this illustrates that `281 < 703`
does not make discriminant fibres finite on `f ≠ 0`; general fibres in pair space are
expected to be positive-dimensional curves/families (prose geometric statement). -/
theorem weierstrassDiscriminant_fNeZero_not_injective :
    ¬ Function.Injective
      (fun p : {p : ℤ × ℤ // p.1 ≠ 0} =>
        weierstrassDiscriminant p.1.1 p.1.2) := by
  intro hinj
  have hval :
      (fun p : {p : ℤ × ℤ // p.1 ≠ 0} => weierstrassDiscriminant p.1.1 p.1.2)
          (⟨(1, 1), by decide⟩ : {p : ℤ × ℤ // p.1 ≠ 0}) =
        (fun p : {p : ℤ × ℤ // p.1 ≠ 0} => weierstrassDiscriminant p.1.1 p.1.2)
          (⟨(-17, 27), by decide⟩ : {p : ℤ × ℤ // p.1 ≠ 0}) := by
    norm_num [weierstrassDiscriminant]
  have hxy := hinj hval
  have hp := congrArg (fun z : {p : ℤ × ℤ // p.1 ≠ 0} => z.1) hxy
  have hp' : (1 : ℤ) = -17 := congrArg (fun q : ℤ × ℤ => q.1) hp
  norm_num at hp'

end BirkarProblem6.StringTheory
