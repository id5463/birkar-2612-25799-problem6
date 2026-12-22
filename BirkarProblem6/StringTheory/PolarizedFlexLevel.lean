import Mathlib
import BirkarProblem6.Core.NumericalData

/-!
# Origin-free 3-division flex locus for a degree-3 polarization

For a smooth projective genus-one curve with polarization line bundle `L` of degree `3`,
the plane cubic embedding given by `|L|` has Hessian (flex) divisor
`D_L = {p : O_E(3p) ≅ L}` — a coset of the 3-torsion subgroup, not the subgroup `E[3]`
attached to an externally chosen origin. It is also the second relative jet / Wronskian
divisor `R_2` (`r_{1,2} = c_{1,2} = 3`, so `D_L = 3A + 3K_X` in `MCl`, and `K_X = 0`).

This module proves the exact group/set-theoretic backbone used by that construction:

1. `levelFlexFiber q b = {p : q • p = b}` is non-empty under surjectivity of multiplication
   by `q`, and the parameter map `b ↦ levelFlexFiber q b` is injective. Consequently
   equality of the **actual point sets** implies equality of the degree-3 polarization
   parameters (`b = b'`), with no torsion-freeness assumption on the parameter group.
2. Every non-empty fiber is a coset of the `q`-torsion subgroup and has the same cardinality
   as that subgroup (cardinality `9` for a smooth geometric curve with `3 ≠ 0`). Different
   parameter values give disjoint fibers.
3. On a smooth cubic curve, tangent intersection multiplicities give flex point multiplicities
   `m_p ∈ {0, 1}` (vanishing sequence `(0,1,n)` with `n ∈ {2,3}` and Wronskian multiplicity
   `n - 2`). The multiplicity inequality `t · m_p < 1` therefore holds for every point
   precisely on the klt interval `0 ≤ t < 1`; it fails at `t = 1` on every point of `D_L`.
4. Target numerical data for this rule (`c' = 1`, `σ'(t) = 9t`, safe finite `Γ' = {1,9}`),
   including `PhiSet` membership and consistency with `targetVolumePoly 1 3 0 (3*X)`.

Scope: this is the exact algebraic/coset and numerical core. Full `S_{Ξ'}` membership
additionally requires the scheme-level jet divisor theorem (`prop-relative-jet-divisors` /
Wronskian corollary for `R_2`), local stability, and `MCl`/relative Mumford infrastructure.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

open Polynomial

universe u v

/-- Level fiber of multiplication by `q` over `b` in an additive commutative group. -/
def levelFlexFiber {E : Type u} [AddCommGroup E] (q : ℕ) (b : E) : Set E :=
  {p | q • p = b}

/-- The `q`-torsion additive subgroup of `E`. -/
def levelFlexTorsion {E : Type u} [AddCommGroup E] (q : ℕ) : AddSubgroup E where
  carrier := {p | q • p = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change q • (a + b) = 0
    have ha' : q • a = 0 := ha
    have hb' : q • b = 0 := hb
    rw [smul_add, ha', hb', add_zero]
  neg_mem' := by
    intro a ha
    change q • (-a) = 0
    have ha' : q • a = 0 := ha
    rw [smul_neg, ha', neg_zero]

/-- Membership in a level fiber is literally the multiplication equation. -/
theorem mem_levelFlexFiber_iff {E : Type u} [AddCommGroup E] (q : ℕ) (b p : E) :
    p ∈ levelFlexFiber q b ↔ q • p = b := Iff.rfl

/-- Membership in the `q`-torsion subgroup is `q • p = 0`. -/
theorem mem_levelFlexTorsion_iff {E : Type u} [AddCommGroup E] (q : ℕ) (p : E) :
    p ∈ levelFlexTorsion q ↔ q • p = 0 := Iff.rfl

/-- Level fibers are non-empty whenever multiplication by `q` is surjective
(for a smooth geometric elliptic group over a field with `3 ≠ 0`, multiplication by `3` is surjective). -/
theorem levelFlexFiber_nonempty {E : Type u} [AddCommGroup E] (q : ℕ)
    (hSurj : Function.Surjective (fun p : E => q • p)) (b : E) :
    Set.Nonempty (levelFlexFiber q b) := by
  obtain ⟨p, hp⟩ := hSurj b
  exact ⟨p, hp⟩

/-- **Actual-set reconstructibility**: equality of level point sets forces equality of parameters,
without requiring `E` to be `q`-torsion-free. -/
theorem levelFlex_parameter_injective {E : Type u} [AddCommGroup E] (q : ℕ)
    (hSurj : Function.Surjective (fun p : E => q • p)) :
    Function.Injective (fun b : E => levelFlexFiber q b) := by
  intro b b' hEq
  obtain ⟨p, hp⟩ := hSurj b
  have hpLeft : p ∈ levelFlexFiber q b := hp
  have hpRight : p ∈ levelFlexFiber q b' := by
    rw [← hEq]
    exact hpLeft
  exact hp.trans hpRight.symm

/-- Equivalence form of reconstructibility on level sets. -/
theorem levelFlex_set_eq_iff {E : Type u} [AddCommGroup E] (q : ℕ)
    (hSurj : Function.Surjective (fun p : E => q • p)) (b b' : E) :
    levelFlexFiber q b = levelFlexFiber q b' ↔ b = b' :=
  ⟨levelFlex_parameter_injective q hSurj, by intro h; rw [h]⟩

/-- Distinct parameter fibers are disjoint, matching different cosets of the torsion subgroup. -/
theorem levelFlex_disjoint_of_ne {E : Type u} [AddCommGroup E] {q : ℕ} {b b' : E}
    (h : b ≠ b') : Disjoint (levelFlexFiber q b) (levelFlexFiber q b') := by
  rw [Set.disjoint_left]
  intro p hp hp'
  have hp1 : q • p = b := hp
  have hp2 : q • p = b' := hp'
  exact h (hp1.symm.trans hp2)

/-- A non-empty level fiber is canonically equivalent to the `q`-torsion subgroup by translating
by a chosen point `p₀` of the fiber. -/
def levelFlexFiberEquivTorsion {E : Type u} [AddCommGroup E] (q : ℕ) (b : E)
    {p₀ : E} (hp0 : p₀ ∈ levelFlexFiber q b) :
    levelFlexFiber q b ≃ levelFlexTorsion q where
  toFun x := ⟨x.1 - p₀, by
    have hx : q • x.1 = b := x.2
    have h0 : q • p₀ = b := hp0
    change q • (x.1 - p₀) = 0
    rw [smul_sub, hx, h0, sub_self]⟩
  invFun t := ⟨p₀ + (t : E), by
    have ht : q • (t : E) = 0 := t.2
    have h0 : q • p₀ = b := hp0
    rw [smul_add, h0, ht, add_zero]⟩
  left_inv x := by
    apply Subtype.ext
    change p₀ + (x.1 - p₀) = x.1
    abel
  right_inv t := by
    apply Subtype.ext
    change (p₀ + (t : E)) - p₀ = (t : E)
    abel

/-- Every non-empty level fiber has cardinality equal to the `q`-torsion subgroup. -/
theorem levelFlex_natCard_eq_torsion {E : Type u} [AddCommGroup E] (q : ℕ) (b : E)
    {p₀ : E} (hp0 : p₀ ∈ levelFlexFiber q b) :
    Nat.card (levelFlexFiber q b) = Nat.card (levelFlexTorsion q) :=
  Nat.card_congr (levelFlexFiberEquivTorsion q b hp0)

/-- With `q`-torsion of cardinality `n`, every non-empty level fiber has `n` elements
(in geometric level 3 over characteristic not `3`, `n = 9`). -/
theorem levelFlex_natCard_of_torsion_card {E : Type u} [AddCommGroup E] (q : ℕ) (b : E)
    {p₀ : E} (hp0 : p₀ ∈ levelFlexFiber q b) {n : ℕ}
    (hCard : Nat.card (levelFlexTorsion q) = n) :
    Nat.card (levelFlexFiber q b) = n := by
  rw [levelFlex_natCard_eq_torsion q b hp0, hCard]

private theorem zmod3_pair_three_nsmul (x : ZMod 3 × ZMod 3) : (3 : ℕ) • x = 0 := by
  revert x
  decide

/-- Concrete non-vacuous cardinality-`9` witness of the coset cardinality formula:
multiplication by `3` on `(ZMod 3)²` has 9-element kernel and its zero fiber has cardinality `9`.
(This is the algebraic group-model witness; smooth-curve point simplicity is proved separately.) -/
theorem levelFlex_concrete_card_nine :
    Nat.card (levelFlexTorsion (E := ZMod 3 × ZMod 3) 3) = 9 ∧
      Nat.card (levelFlexFiber (E := ZMod 3 × ZMod 3) 3 0) = 9 := by
  have hEquiv : levelFlexTorsion (E := ZMod 3 × ZMod 3) 3 ≃ ZMod 3 × ZMod 3 where
    toFun x := x.1
    invFun x := ⟨x, zmod3_pair_three_nsmul x⟩
    left_inv x := by rfl
    right_inv x := by rfl
  have hT : Nat.card (levelFlexTorsion (E := ZMod 3 × ZMod 3) 3) = 9 := by
    rw [Nat.card_congr hEquiv, Nat.card_eq_fintype_card]
    decide
  have h0 : (0 : ZMod 3 × ZMod 3) ∈ levelFlexFiber (E := ZMod 3 × ZMod 3) 3 0 := by
    change (3 : ℕ) • (0 : ZMod 3 × ZMod 3) = 0
    simp
  exact ⟨hT, levelFlex_natCard_of_torsion_card 3 0 h0 hT⟩

/-- Smooth-curve flex multiplicity arithmetic: if every point multiplicity is `0` or `1`
(`m_i ≤ 1`), then for `0 ≤ t < 1` every point boundary coefficient `t · m_i` is strictly `< 1`,
and if some point actually belongs to the divisor (`m_i = 1`), strict inequality fails at `t = 1`. -/
theorem levelFlex_smooth_klt_coeff_interval {ι : Type v} (mult : ι → ℕ)
    (hm : ∀ i, mult i ≤ 1) (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∀ i, t * (mult i : ℚ) < 1 := by
  intro i
  have hmi : (mult i : ℚ) ≤ 1 := by exact_mod_cast hm i
  calc
    t * (mult i : ℚ) ≤ t * 1 := mul_le_mul_of_nonneg_left hmi ht0
    _ = t := mul_one t
    _ < 1 := ht1

/-- Sharpness of the `[0,1)` klt interval on a non-empty flex locus: at `t = 1`, any flex point
has boundary coefficient exactly `1` (lc, not klt). -/
theorem levelFlex_t_one_coeff_eq_one {ι : Type v} (mult : ι → ℕ) {i₀ : ι}
    (hi₀ : mult i₀ = 1) :
    (1 : ℚ) * (mult i₀ : ℚ) = 1 := by
  rw [hi₀]
  norm_num

/-- Target coefficient scale `c' = 1` because `N_R = R_2(L)` is already an integral Cartier divisor. -/
def levelFlexTargetC : ℚ := 1

/-- Safe finite target general-fiber volume set `Γ' = {1, 9}` covering both the zero-dimensional
fiber convention and the global curve degree (`D_R^1 = 9`). -/
def levelFlexTargetGamma : Finset ℚ := {1, 9}

/-- Target volume polynomial `σ'(t) = 9t` on a smooth genus-one fiber (`K_X ≡ 0`, `deg D_R = 9`). -/
def levelFlexTargetSigma : ℚ[X] := Polynomial.C (9 : ℚ) * Polynomial.X

theorem levelFlexTargetC_pos : 0 < levelFlexTargetC := by
  norm_num [levelFlexTargetC]

/-- Source `c = 0` and target `c' = 1` satisfy `c / c' ∈ ℤ_{≥0}`. -/
theorem levelFlex_source_over_target_int :
    ∃ n : ℤ, 0 ≤ n ∧ (0 : ℚ) / levelFlexTargetC = n := by
  refine ⟨0, le_rfl, ?_⟩
  norm_num [levelFlexTargetC]

theorem levelFlexTargetSigma_eval (t : ℚ) : levelFlexTargetSigma.eval t = 9 * t := by
  simp [levelFlexTargetSigma]

theorem levelFlexTargetSigma_natDegree_le : levelFlexTargetSigma.natDegree ≤ 1 := by
  unfold levelFlexTargetSigma
  compute_degree

/-- Every listed element of `Γ' = {1,9}` is strictly positive. -/
theorem levelFlexTargetGamma_pos : ∀ q ∈ levelFlexTargetGamma, (0 : ℚ) < q := by
  intro q hq
  simp only [levelFlexTargetGamma, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> norm_num

/-- `9` (the curve degree of `D_R`) belongs to `Γ'`. -/
theorem levelFlex_nine_mem_gamma : (9 : ℚ) ∈ levelFlexTargetGamma := by
  simp [levelFlexTargetGamma]

/-- On a smooth flex fiber, `D_R` coefficients are `0` or `1`, hence lie in `Φ_{c'} = Φ_1`. -/
theorem levelFlex_coeff_mem_targetPhi {m : ℕ} (hm : m ≤ 1) :
    (m : ℚ) ∈ BirkarProblem6.Core.PhiSet levelFlexTargetC := by
  unfold levelFlexTargetC BirkarProblem6.Core.PhiSet
  refine ⟨m, ?_⟩
  simp

/-- Consistency with the class-scale form `D_R ≡ a A + b(K_X+B)` with `a = 3`, `b = 0`
and source `σ(u) = 3u`: the polynomial transform is `9t`. -/
theorem levelFlex_targetVolumePoly_consistency :
    BirkarProblem6.Core.targetVolumePoly 1 3 0 (3 * Polynomial.X) = levelFlexTargetSigma := by
  simp [BirkarProblem6.Core.targetVolumePoly, levelFlexTargetSigma, Finset.sum_range_succ]
  ring

end BirkarProblem6.StringTheory

end
