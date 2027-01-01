/-
Copyright (c) 2026 The BirkarProblem6 Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BirkarProblem6.StringTheory.WeierstrassSchemeDemarkingModel

/-!
# The chart rings of the Weierstrass family are finitely presented `k[s,t]`-algebras

The Tier-4 dossier `docs/tier4-proofs/02-r1-pushforward-leray.md` (§1.2 (L3), §2.2 #1, §3 Step 3,
gap (O3)) records that the repository had **no** statement at all about the geometric hypotheses of
the Weierstrass family morphism `π = weierstrassPiP2 k 3 hf hg : X_{f,g} ⟶ ℙ²_k`: neither
`IsProper π` (gap (O1)), nor `Flat π` (gap (O2)), nor `LocallyOfFinitePresentation π` (gap (O3)).

This module proves the **ring-level core of (O3)**: for every commutative ring `k`, every homogeneous
pair `(f, g)` of degrees `(12, 18)` and every one of the nine charts `p : Fin 3 × Fin 3`,

* `ringHom_finitePresentation_chart :`
  `RingHom.FinitePresentation ((Ideal.Quotient.mk (weierstrassIdeal k f g p)).comp (baseIncl k))`
  — the chart ring `k[s,t,a,b]/(W_{i,α})` is a finitely presented `k[s,t]`-algebra;
* `ringHom_finitePresentation_baseIncl : RingHom.FinitePresentation (baseIncl k)`
  — the base inclusion `k[s,t] →+* k[s,t,a,b]` itself.

## The argument

1. **No kernel computation is needed.**  `RingHom.FinitePresentation.comp_surjective` says that a
   finite-presentation map followed by a *surjection* is of finite presentation, so with
   `ψ_p = (Ideal.Quotient.mk (weierstrassIdeal p)).comp (baseIncl k)` it suffices to prove
   `RingHom.FinitePresentation (baseIncl k)`: the quotient map is surjective
   (`Ideal.Quotient.mk_surjective`) and its kernel is `weierstrassIdeal p = Ideal.span {W_p}`, which is
   finitely generated (`Submodule.fg_span_singleton`).  In particular no monicity of `W_{i,α}` and no
   elimination theory is required.
2. **`baseIncl k` is a finite polynomial extension.**  Reindexing the four chart variables by
   `Fin 4 ≃ Fin 2 ⊕ Fin 2` (`0, 1 ↦ inr` for the base variables `s, t`; `2, 3 ↦ inl` for the fibre
   variables `a, b`) and applying `MvPolynomial.sumAlgEquiv` exhibits `k[s,t,a,b]` as the
   two-variable polynomial ring `A[X,Y]` over `A = k[s,t]` (`chartVarEquiv`), under which `baseIncl k`
   is the coefficient map `MvPolynomial.C : A →+* A[X,Y]` (`baseIncl_eq_chartVarEquiv`).  That map is
   of finite presentation (`RingHom.finitePresentation_algebraMap` +
   `algebra_finitePresentation_mvPolynomial_two`), and bijective ring maps are of finite presentation
   (`RingHom.FinitePresentation.of_bijective`).

## Scope note (honest)

* **Not done here: the scheme-level assembly** `LocallyOfFinitePresentation (weierstrassPiP2 k 3 hf hg)`.
  The intended route is unchanged and recorded for the next pass: `LocallyOfFinitePresentation` is a
  `HasRingHomProperty _ RingHom.FinitePresentation`, hence Zariski-local at the source
  (`HasRingHomProperty.instIsZariskiLocalAtSource`); cover `X_{f,g}` by the nine charts of
  `weierstrassGlue`, rewrite with the chart equation `weierstrassGlue_ι_pi` to obtain
  `LocallyOfFinitePresentation (Spec.map ψ_p ≫ (p2Glue k).ι p.1)`, and compose `HasRingHomProperty.Spec_iff`
  (fed by `ringHom_finitePresentation_chart`) with the open immersion `(p2Glue k).ι p.1`.  What is
  missing is only Lean plumbing: an `OpenCover` of `X_{f,g}` indexed by `Fin 3 × Fin 3` (so that
  `weierstrassGlue_ι_pi` applies verbatim) whose chart maps still carry the `IsOpenImmersion` instance,
  together with the instance `LocallyOfFinitePresentation ((p2Glue k).ι i)`.
* `Flat (weierstrassPiP2 k 3 hf hg)` (gap (O2)) needs, chart by chart, flatness of
  `k[s,t] → k[s,t,a,b]/(W_{i,α})`: `α = 2` (`b² − a³ − f_i a − g_i`) monic in `b` of degree `2`,
  `α = 1` (`b − a³ − f_i a b² − g_i b³`) monic in `a` of degree `3`, and `α = 0`
  (`a²b − 1 − f_i b² − g_i b³`), where `1 = b·(a² − f_i b − g_i b²)` in the quotient inverts `b` and
  gives `k[s,t,b,b⁻¹][a]/(a² − b⁻¹ − f_i b − g_i b²)`, again monic of degree `2` in `a`.  None of
  these three `AdjoinRoot.powerBasis'` arguments is formalized here.
* `IsProper (weierstrassPiP2 k 3 hf hg)` (gap (O1)) stays blocked on the missing bridge
  `bundleScheme k m ≅ Proj(⊕ Sym)` (relative `Proj` over a general base), recorded in
  `StringTheory/WeierstrassRelativeStructure.lean` and in §4.6 (O1) of the dossier.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.ProjectiveSpace
open MvPolynomial
open BirkarProblem6.StringTheory.WeierstrassScheme
open scoped BigOperators

namespace BirkarProblem6.StringTheory.WeierstrassFamilyBase

/-! ## 1. Reindexing the four chart variables `(s, t, a, b)` -/

/-- `Fin 4 ≃ Fin 2 ⊕ Fin 2` sending the two base indices `0, 1` (`s, t`) to the right summand and
the two fibre indices `2, 3` (`a, b`) to the left summand. -/
def finFourEquivSum : Fin 4 ≃ Fin 2 ⊕ Fin 2 where
  toFun i := (![Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1] : Fin 4 → Fin 2 ⊕ Fin 2) i
  invFun s := Sum.elim (fun a : Fin 2 => (![2, 3] : Fin 2 → Fin 4) a)
    (fun b : Fin 2 => (![0, 1] : Fin 2 → Fin 4) b) s
  left_inv := by
    intro i
    fin_cases i <;> rfl
  right_inv := by
    rintro (a | b)
    · fin_cases a <;> rfl
    · fin_cases b <;> rfl

theorem finFourEquivSum_zero : finFourEquivSum (0 : Fin 4) = Sum.inr (0 : Fin 2) := by decide
theorem finFourEquivSum_one : finFourEquivSum (1 : Fin 4) = Sum.inr (1 : Fin 2) := by decide
theorem finFourEquivSum_two : finFourEquivSum (2 : Fin 4) = Sum.inl (0 : Fin 2) := by decide
theorem finFourEquivSum_three : finFourEquivSum (3 : Fin 4) = Sum.inl (1 : Fin 2) := by decide

/-- `k[s,t,a,b] = MvPolynomial (Fin 4) k` reindexed as the two-variable polynomial ring
`MvPolynomial (Fin 2) (MvPolynomial (Fin 2) k)` over the base ring `k[s,t]`, with
`s ↦ C (X 0)`, `t ↦ C (X 1)`, `a ↦ X 0`, `b ↦ X 1`. -/
def chartVarEquiv (k : Type) [CommRing k] :
    MvPolynomial (Fin 4) k ≃ₐ[k] MvPolynomial (Fin 2) (MvPolynomial (Fin 2) k) :=
  (MvPolynomial.renameEquiv k finFourEquivSum).trans (MvPolynomial.sumAlgEquiv k (Fin 2) (Fin 2))

theorem chartVarEquiv_X_zero (k : Type) [CommRing k] :
    chartVarEquiv k (MvPolynomial.X (0 : Fin 4)) =
      MvPolynomial.C (MvPolynomial.X (0 : Fin 2)) := by
  simp only [chartVarEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, finFourEquivSum_zero, MvPolynomial.sumAlgEquiv_X_inr]

theorem chartVarEquiv_X_one (k : Type) [CommRing k] :
    chartVarEquiv k (MvPolynomial.X (1 : Fin 4)) =
      MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) := by
  simp only [chartVarEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, finFourEquivSum_one, MvPolynomial.sumAlgEquiv_X_inr]

theorem chartVarEquiv_X_two (k : Type) [CommRing k] :
    chartVarEquiv k (MvPolynomial.X (2 : Fin 4)) = MvPolynomial.X (0 : Fin 2) := by
  simp only [chartVarEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, finFourEquivSum_two, MvPolynomial.sumAlgEquiv_X_inl]

theorem chartVarEquiv_X_three (k : Type) [CommRing k] :
    chartVarEquiv k (MvPolynomial.X (3 : Fin 4)) = MvPolynomial.X (1 : Fin 2) := by
  simp only [chartVarEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, finFourEquivSum_three, MvPolynomial.sumAlgEquiv_X_inl]

/-- The inverse reindexing on the two base variables: `C (X 0) ↦ X 0`. -/
theorem chartVarEquiv_symm_C_X_zero (k : Type) [CommRing k] :
    (chartVarEquiv k).symm (MvPolynomial.C (MvPolynomial.X (0 : Fin 2))) =
      MvPolynomial.X (0 : Fin 4) := by
  rw [← chartVarEquiv_X_zero k, AlgEquiv.symm_apply_apply]

/-- The inverse reindexing on the two base variables: `C (X 1) ↦ X 1`. -/
theorem chartVarEquiv_symm_C_X_one (k : Type) [CommRing k] :
    (chartVarEquiv k).symm (MvPolynomial.C (MvPolynomial.X (1 : Fin 2))) =
      MvPolynomial.X (1 : Fin 4) := by
  rw [← chartVarEquiv_X_one k, AlgEquiv.symm_apply_apply]

/-- The inverse reindexing on the two base variables, uniformly. -/
theorem chartVarEquiv_symm_C_X (k : Type) [CommRing k] (r : Fin 2) :
    (chartVarEquiv k).symm (MvPolynomial.C (MvPolynomial.X r)) =
      MvPolynomial.X (r.castAdd 2) := by
  fin_cases r
  · exact chartVarEquiv_symm_C_X_zero k
  · exact chartVarEquiv_symm_C_X_one k

/-- The inverse reindexing as a ring homomorphism `k[s,t][a,b] →+* k[s,t,a,b]`. -/
def chartVarCoordHom (k : Type) [CommRing k] :
    MvPolynomial (Fin 2) (MvPolynomial (Fin 2) k) →+* MvPolynomial (Fin 4) k :=
  (chartVarEquiv k).symm.toRingEquiv.toRingHom

theorem chartVarCoordHom_apply (k : Type) [CommRing k]
    (q : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) k)) :
    chartVarCoordHom k q = (chartVarEquiv k).symm q := rfl

/-- The base inclusion `k[s,t] →+* k[s,t,a,b]` is the coefficient map after the reindexing
`chartVarEquiv`. -/
theorem baseIncl_eq_chartVarEquiv (k : Type) [CommRing k] :
    baseIncl k = (chartVarCoordHom k).comp
      (MvPolynomial.C : MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) (MvPolynomial (Fin 2) k)) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun r => ?_)
  · rw [RingHom.comp_apply, chartVarCoordHom_apply, baseIncl_C]
    have h1 : chartVarEquiv k (MvPolynomial.C c : MvPolynomial (Fin 4) k) =
        MvPolynomial.C (MvPolynomial.C c : MvPolynomial (Fin 2) k) := by
      rw [← MvPolynomial.algebraMap_eq (R := k) (σ := Fin 4),
        ← MvPolynomial.algebraMap_eq (R := k) (σ := Fin 2)]
      exact (chartVarEquiv k).commutes c
    rw [← h1, AlgEquiv.symm_apply_apply]
  · rw [RingHom.comp_apply, chartVarCoordHom_apply, baseIncl_X]
    exact (chartVarEquiv_symm_C_X k r).symm

/-! ## 2. Finitely presented polynomial rings over a base -/

/-- The polynomial ring in finitely many variables `R[X,Y]` is a finitely presented `R`-algebra. -/
theorem algebra_finitePresentation_mvPolynomial_two (R : Type) [CommRing R] :
    Algebra.FinitePresentation R (MvPolynomial (Fin 2) R) where
  out := ⟨2, AlgHom.id R (MvPolynomial (Fin 2) R), fun x => ⟨x, rfl⟩, by
    have h : (AlgHom.id R (MvPolynomial (Fin 2) R)).toRingHom =
        RingHom.id (MvPolynomial (Fin 2) R) := RingHom.ext fun _ => rfl
    have hker : RingHom.ker (RingHom.id (MvPolynomial (Fin 2) R)) = ⊥ := by
      rw [← RingHom.injective_iff_ker_eq_bot]
      exact Function.injective_id
    rw [h, hker]
    exact Submodule.fg_bot⟩

/-- `RingHom.FinitePresentation` for the coefficient map `A →+* A[X,Y]`. -/
theorem ringHom_finitePresentation_C (R : Type) [CommRing R] :
    RingHom.FinitePresentation
      (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R) := by
  rw [← MvPolynomial.algebraMap_eq]
  exact RingHom.finitePresentation_algebraMap.mpr (algebra_finitePresentation_mvPolynomial_two R)

/-- `RingHom.FinitePresentation` for the inverse reindexing `k[s,t][a,b] →+* k[s,t,a,b]`
(a bijective ring map). -/
theorem ringHom_finitePresentation_chartVarCoordHom (k : Type) [CommRing k] :
    RingHom.FinitePresentation (chartVarCoordHom k) := by
  refine RingHom.FinitePresentation.of_bijective ?_
  constructor
  · intro x y hxy
    have h := congrArg (chartVarEquiv k) hxy
    simpa only [chartVarCoordHom_apply, AlgEquiv.apply_symm_apply] using h
  · intro y
    exact ⟨chartVarEquiv k y, by simp only [chartVarCoordHom_apply, AlgEquiv.symm_apply_apply]⟩

/-- `RingHom.FinitePresentation` for the base inclusion `k[s,t] →+* k[s,t,a,b]`. -/
theorem ringHom_finitePresentation_baseIncl (k : Type) [CommRing k] :
    RingHom.FinitePresentation (baseIncl k) := by
  rw [baseIncl_eq_chartVarEquiv k]
  exact RingHom.FinitePresentation.comp
    (ringHom_finitePresentation_chartVarCoordHom k)
    (ringHom_finitePresentation_C (MvPolynomial (Fin 2) k))

/-- `RingHom.FinitePresentation` for the chart map
`k[s,t] →+* k[s,t,a,b]/(W_{i,α})`: a finitely presented map followed by a surjection. -/
theorem ringHom_finitePresentation_chart (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k)
    (p : Fin 3 × Fin 3) :
    RingHom.FinitePresentation
      ((Ideal.Quotient.mk (weierstrassIdeal k f g p)).comp (baseIncl k)) := by
  refine RingHom.FinitePresentation.comp_surjective (ringHom_finitePresentation_baseIncl k)
    Ideal.Quotient.mk_surjective ?_
  have hker : RingHom.ker (Ideal.Quotient.mk (weierstrassIdeal k f g p)) =
      weierstrassIdeal k f g p := by
    ext x
    rw [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  rw [hker, weierstrassIdeal]
  exact Submodule.fg_span_singleton _

end BirkarProblem6.StringTheory.WeierstrassFamilyBase
