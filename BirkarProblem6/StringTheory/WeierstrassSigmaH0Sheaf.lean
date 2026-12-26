import BirkarProblem6.StringTheory.WeierstrassCY3DemarkingResidual2
import Aglib.AlgebraicGeometry.Cohomology.Modules.Biproduct

/-!
# Sheaf cohomology `h⁰` of the Weierstrass pushforward `π_* 𝒪_X(Dσ)` on `ℙ²_k`

`BirkarProblem6.StringTheory.WeierstrassCY3DemarkingResidual2` defines `h0` on `Div = ℕ`
(effective multiple section divisors `Dσ` of the Weierstrass elliptic threefold
`X_{f,g} = weierstrassCY3 k hf hg ⟶ B = ℙ²_k`) as `Module.finrank k` of the **Čech pushforward
module** `WeierstrassPushCechH0 k D = CechTwistGlobal k 0 × (j ∈ Icc 2 D) → CechTwistGlobal k (-3j)`
of the graded pushforward decomposition `π_* 𝒪_X(Dσ) = 𝒪_B ⊕ ∑_{j=2..D} L^{-j}` (`L = 𝒪_{ℙ²}(3)`).

This module upgrades that `h0` from a **module rank of a Čech model** to **actual sheaf
cohomology**: the pushforward is realized as a genuine object of the abelian category of module
sheaves on the scheme `B = ProjectiveSpace k (Fin 3)`, and `h⁰` is computed as `Module.finrank`
of `CategoryTheory.Sheaf.H` of that sheaf in degree `0`.

## What is constructed

* `weierstrassPushSummand k D : Option ↥(Finset.Icc 2 D) → B.Modules` is the family of graded
  summands on `B`: index `none` is the structure summand `𝒪_B = 𝒪_{ℙ²}(0)`, index `some j`
  (`2 ≤ j ≤ D`) is `L^{-j} = 𝒪_{ℙ²}(-3j)`. (Pole order `1` does not occur: the `x^p` terms have
  pole order `2p ≥ 2` even and the `x^q y` terms `2q + 3 ≥ 3` odd, so the pole order set is
  `{0} ∪ {2, …, D}`; see the derivation in `WeierstrassCY3DemarkingResidual2`.)
* `weierstrassPushSheaf k D = ⨁ weierstrassPushSummand k D` is the finite biproduct of that family
  in `B.Modules` (`X.Modules` is `SheafOfModules X.ringCatSheaf`, an abelian category with all
  limits and colimits, hence finite biproducts). This is the **pushforward sheaf**
  `π_* 𝒪_X(Dσ)` as a module sheaf on `ℙ²_k`.
* `weierstrassPushSheafH0 k D = projectiveCohomologyDim k (Fin 3) (weierstrassPushSheaf k D) 0` is
  literally `Module.finrank k` of `CategoryTheory.Sheaf.H` in degree `0` of that module sheaf with
  the structural `k`-action through `toSpec k (Fin 3)`, i.e. `dim_k H⁰(ℙ²_k, π_* 𝒪_X(Dσ))`.

## What is proved

* `weierstrassPushSheaf_twist_subsingleton` / `weierstrassPushSummand_some_subsingleton`:
  `H⁰(ℙ²_k, 𝒪_{ℙ²}(-3j))` is a subsingleton for every `j ≥ 2` (negative twist on `ℙ²`), i.e. every
  `L^{-j}` summand of the pushforward sheaf contributes nothing in degree `0`.
* `weierstrassPushSheafH0_equiv_product`: `H⁰(ℙ²_k, ⨁_o M_o) ≃ₗ[k] ∀ o, H⁰(ℙ²_k, M_o)` for the
  summand family — the additive cohomology functor preserves finite biproducts
  (`Scheme.Cohomology.moduleCohomologyBiproductLinearEquiv`), with the same structural `k`-action.
* `weierstrassPushSheafH0EquivZero`: `H⁰(ℙ²_k, π_* 𝒪_X(Dσ)) ≃ₗ[k] H⁰(ℙ²_k, 𝒪_{ℙ²})` — the degree
  zero cohomology of the pushforward sheaf is `k`-linearly equivalent to the cohomology of its
  structure summand `𝒪_B` (split the biproduct, transport along `LinearEquiv.piOptionEquivProd`,
  and kill the `L^{-j}` factors by the subsingleton vanishing).
* `weierstrassPushSheafH0_zero_summand` (`h⁰(ℙ²_k, 𝒪_B) = 1`), `weierstrassPushSummand_none_finrank`
  and `weierstrassPushSheafH0_eq_one`: `h⁰(ℙ²_k, π_* 𝒪_X(Dσ)) = 1` for every `D`.
* `weierstrassPushSheafH0_eq_sum`: additivity over the summands —
  `h⁰(ℙ²_k, 𝒪_B ⊕ ∑_{j=2..D} L^{-j}) = h⁰(ℙ²_k, 𝒪_B) + ∑_{j=2..D} h⁰(ℙ²_k, L^{-j})`.
* `weierstrassSigmaH0_eq_pushSheafH0`: the Čech pushforward module rank `h0 D` of
  `WeierstrassCY3DemarkingResidual2` **equals** this sheaf-cohomological dimension.
* `weierstrassPushSheafH0_eq_pushSheafH0Dim`: it also equals the sum of base-cohomology
  dimensions `weierstrassPushSheafH0Dim` recorded there.
* `weierstrassPushSheafH0EquivSections`: `H⁰` of the pushforward sheaf is the module of global
  sections `Γ(ℙ²_k, π_* 𝒪_X(Dσ))` (`Scheme.Cohomology.moduleH0EquivOfHom`, i.e. `Sheaf.H.equiv₀` on
  the terminal open `⊤`), with the same `k`-action.

## Honest boundaries (what is NOT claimed here)

* The sheaf on which `H⁰` is computed is the **pushforward** module sheaf `π_* 𝒪_X(Dσ)` on
  `B = ℙ²_k` (the graded sum `𝒪_B ⊕ ∑_{j=2..D} L^{-j}`), not an object on the glued threefold
  `X_{f,g}` itself: we do not construct `𝒪_X(Dσ)` as a module sheaf on `X` on all nine charts, we
  do not construct `R⁰π_* 𝒪_X(Dσ) ≅ 𝒪_B ⊕ ∑_{j=2..D} L^{-j}` as an isomorphism of module sheaves
  on `X`, and we do not compute `CategoryTheory.Sheaf.H` directly on `X` (no abstract
  Čech-to-derived comparison on the glued scheme).
* The graded pushforward identity itself (that `π_* 𝒪_X(Dσ)` is that biproduct) is not re-proved
  here; it is the weight bookkeeping of `WeierstrassCY3DemarkingResidual2` and its predecessors
  (`CechTwistGlobal` summands, `secLocalDivUPow_ker_eq_sigma_ker_pow`, `div(z) = 3σ`). What is new
  is that its `h⁰` is now sheaf cohomology of an actual module sheaf rather than the rank of a
  Čech module on a `3`-chart cover.
* Only degree `0` is treated; higher direct images and `H^q` for `q > 0` are not.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.ProjectiveSpace
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Cohomology

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

namespace BirkarProblem6.StringTheory.WeierstrassScheme

/-! ## 1. The pushforward module sheaf `π_* 𝒪_X(Dσ)` on `ℙ²_k` -/

/-- The graded summands of the pushforward `π_* 𝒪_X(Dσ) = 𝒪_B ⊕ ∑_{j=2..D} L^{-j}` of the
Weierstrass elliptic threefold `X_{f,g}` (`L = 𝒪_{ℙ²}(3)`), as a family of module sheaves on
`B = ProjectiveSpace k (Fin 3)`: index `none` is the structure summand `𝒪_B = 𝒪_{ℙ²}(0)`, and
index `some j` (`j ∈ Finset.Icc 2 D`) is `L^{-j} = 𝒪_{ℙ²}(-3j)`. Pole order `1` does not occur
(`x^p` has pole order `2p ≥ 2`, `x^q y` has pole order `2q + 3 ≥ 3`). -/
abbrev weierstrassPushSummand (k : Type) [Field k] (D : ℕ)
    (o : Option ↥(Finset.Icc 2 D)) : (ProjectiveSpace k (Fin 3)).Modules :=
  match o with
  | none => ProjectiveSpace.twistingSheaf k (Fin 3) 0
  | some j => ProjectiveSpace.twistingSheaf k (Fin 3) (weierstrassPushTwist j.val)

/-- **The pushforward module sheaf `π_* 𝒪_X(Dσ)` on `ℙ²_k`**: the finite biproduct
`⨁_{j} 𝒪_{ℙ²}(-3j)` of the graded summands `𝒪_B` (index `none`) and `L^{-j}` (index `some j`,
`2 ≤ j ≤ D`), as an actual object of the abelian category of module sheaves on the scheme
`B = ProjectiveSpace k (Fin 3)`. -/
def weierstrassPushSheaf (k : Type) [Field k] (D : ℕ) :
    (ProjectiveSpace k (Fin 3)).Modules :=
  ⨁ weierstrassPushSummand k D

/-- **Sheaf-cohomological `h⁰` of the Weierstrass pushforward**:
`weierstrassPushSheafH0 k D = dim_k H⁰(ℙ²_k, π_* 𝒪_X(Dσ))`, literally `Module.finrank` over `k`
of the degree-zero Zariski sheaf cohomology `CategoryTheory.Sheaf.H` of the module sheaf
`weierstrassPushSheaf k D` (with the structural `k`-action through `toSpec k (Fin 3)`), via
`Scheme.Cohomology.projectiveCohomologyDim`. -/
def weierstrassPushSheafH0 (k : Type) [Field k] (D : ℕ) : ℕ :=
  projectiveCohomologyDim k (Fin 3) (weierstrassPushSheaf k D) 0

/-! ## 2. Vanishing on the `L^{-j}` summands (`j ≥ 2`) -/

/-- Every `L^{-j}` summand (`2 ≤ j`) of the pushforward sheaf has vanishing `H⁰` at the sheaf
level: `H⁰(ℙ²_k, 𝒪_{ℙ²}(-3j))` is a subsingleton, since `-3j < 0` is a negative twist on `ℙ²`. -/
theorem weierstrassPushSheaf_twist_subsingleton (k : Type) [Field k] (j : ℕ) (hj : 2 ≤ j) :
    Subsingleton (Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3))
      (ProjectiveSpace.twistingSheaf k (Fin 3) (weierstrassPushTwist j))) 0) :=
  BirkarProblem6.Ports.projectiveSpace_twist_h0_vanishing_of_neg k (Fin 3) 2
    (finCongr (by decide)) (by decide) (weierstrassPushTwist j) (weierstrassPushTwist_neg j hj)

/-- `H⁰` vanishing for every `some`-indexed summand of the pushforward sheaf family. -/
theorem weierstrassPushSummand_some_subsingleton (k : Type) [Field k] (D : ℕ)
    (j : ↥(Finset.Icc 2 D)) :
    Subsingleton (Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3))
      (weierstrassPushSummand k D (some j))) 0) :=
  weierstrassPushSheaf_twist_subsingleton k j.val (Finset.mem_Icc.mp j.property).1

/-! ## 3. The structure summand `𝒪_B` and the biproduct splitting of `H⁰` -/

/-- `h⁰(ℙ²_k, 𝒪_B) = 1` for the structure summand `𝒪_B = 𝒪_{ℙ²}(0)`: the degree-zero sheaf
cohomology of the structure module sheaf of `ℙ²_k` is one-dimensional. -/
theorem weierstrassPushSheafH0_zero_summand (k : Type) [Field k] :
    projectiveCohomologyDim k (Fin 3) (ProjectiveSpace.twistingSheaf k (Fin 3) 0) 0 = 1 := by
  have h := BirkarProblem6.Ports.p2_h0_twist k 0
  have hval : (0 + 2).choose 2 = 1 := by decide
  rw [hval] at h
  exact h

/-- **`H⁰` of the pushforward sheaf splits over its graded summands**: the additive cohomology
functor with the structural `k`-action preserves finite biproducts, giving
`H⁰(ℙ²_k, ⨁_o M_o) ≃ₗ[k] ∀ o, H⁰(ℙ²_k, M_o)` for the summand family of
`weierstrassPushSheaf`. -/
def weierstrassPushSheafH0_equiv_product (k : Type) [Field k] (D : ℕ) :
    letI := moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
      (projectiveConstants k (Fin 3)) (weierstrassPushSheaf k D) 0
    letI : ∀ o : Option ↥(Finset.Icc 2 D), Module k
        (Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3))
          (weierstrassPushSummand k D o)) 0) :=
      fun o => moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
        (projectiveConstants k (Fin 3)) (weierstrassPushSummand k D o) 0
    Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3)) (weierstrassPushSheaf k D)) 0 ≃ₗ[k]
      ∀ o : Option ↥(Finset.Icc 2 D),
        Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3))
          (weierstrassPushSummand k D o)) 0 :=
  moduleCohomologyBiproductLinearEquiv (ProjectiveSpace k (Fin 3))
    (projectiveConstants k (Fin 3)) 0 (weierstrassPushSummand k D)

/-- **The `L^{-j}` factors drop out of the product**: the product
`H⁰(ℙ²_k, M_{none}) × ∀ j : ↥(Finset.Icc 2 D), H⁰(ℙ²_k, M_{some j})` of the summand cohomology
groups collapses onto the structure summand `H⁰(ℙ²_k, M_{none})`, because every `some j` factor
(`j ≥ 2`) is a subsingleton module. -/
def weierstrassPushSheafH0Collapse (k : Type) [Field k] (D : ℕ) :
    letI : ∀ o : Option ↥(Finset.Icc 2 D), Module k
        (Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3))
          (weierstrassPushSummand k D o)) 0) :=
      fun o => moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
        (projectiveConstants k (Fin 3)) (weierstrassPushSummand k D o) 0
    (Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3))
        (weierstrassPushSummand k D none)) 0 ×
      ∀ j : ↥(Finset.Icc 2 D), Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3))
        (weierstrassPushSummand k D (some j))) 0) ≃ₗ[k]
    Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3)) (weierstrassPushSummand k D none)) 0 := by
  letI : ∀ o : Option ↥(Finset.Icc 2 D), Module k
      (Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3))
        (weierstrassPushSummand k D o)) 0) :=
    fun o => moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
      (projectiveConstants k (Fin 3)) (weierstrassPushSummand k D o) 0
  haveI hsub : Subsingleton (∀ j : ↥(Finset.Icc 2 D),
      Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3))
        (weierstrassPushSummand k D (some j))) 0) :=
    ⟨fun f g => funext fun j =>
      (weierstrassPushSummand_some_subsingleton k D j).elim (f j) (g j)⟩
  exact
    { toFun := Prod.fst
      invFun := fun x => (x, 0)
      map_add' := fun p q => rfl
      map_smul' := fun r p => rfl
      left_inv := fun p => Prod.ext rfl (Subsingleton.elim (0 : _) p.2)
      right_inv := fun x => rfl }

/-- **`H⁰` of the pushforward sheaf is `H⁰` of its structure summand `𝒪_B`.**
Compose the biproduct splitting of `H⁰` with `LinearEquiv.piOptionEquivProd` (separating the
`none` factor from the `some j` factors) and collapse the product onto the structure summand,
using that every `L^{-j}` factor (`j ≥ 2`) is a subsingleton module. Hence
`H⁰(ℙ²_k, π_* 𝒪_X(Dσ)) ≃ₗ[k] H⁰(ℙ²_k, 𝒪_{ℙ²})`. -/
def weierstrassPushSheafH0EquivZero (k : Type) [Field k] (D : ℕ) :
    letI := moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
      (projectiveConstants k (Fin 3)) (weierstrassPushSheaf k D) 0
    letI : ∀ o : Option ↥(Finset.Icc 2 D), Module k
        (Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3))
          (weierstrassPushSummand k D o)) 0) :=
      fun o => moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
        (projectiveConstants k (Fin 3)) (weierstrassPushSummand k D o) 0
    Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3)) (weierstrassPushSheaf k D)) 0 ≃ₗ[k]
      Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3))
        (weierstrassPushSummand k D none)) 0 := by
  letI := moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
    (projectiveConstants k (Fin 3)) (weierstrassPushSheaf k D) 0
  letI : ∀ o : Option ↥(Finset.Icc 2 D), Module k
      (Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3))
        (weierstrassPushSummand k D o)) 0) :=
    fun o => moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
      (projectiveConstants k (Fin 3)) (weierstrassPushSummand k D o) 0
  exact (weierstrassPushSheafH0_equiv_product k D).trans
    ((LinearEquiv.piOptionEquivProd (R := k)).trans
      (weierstrassPushSheafH0Collapse k D) :
      (∀ o : Option ↥(Finset.Icc 2 D),
          Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3))
            (weierstrassPushSummand k D o)) 0) ≃ₗ[k]
        Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3))
          (weierstrassPushSummand k D none)) 0)

/-! ## 4. `h⁰ = 1`, additivity over summands, and the bridge to the Čech model -/

/-- `h⁰(ℙ²_k, M_{none}) = 1` for the structure summand `M_{none} = 𝒪_{ℙ²}(0)` of the pushforward
sheaf, in the summand-indexed structural `k`-module structure. -/
theorem weierstrassPushSummand_none_finrank (k : Type) [Field k] (D : ℕ) :
    letI : ∀ o : Option ↥(Finset.Icc 2 D), Module k
        (Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3))
          (weierstrassPushSummand k D o)) 0) :=
      fun o => moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
        (projectiveConstants k (Fin 3)) (weierstrassPushSummand k D o) 0
    Module.finrank k (Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3))
      (weierstrassPushSummand k D none)) 0) = 1 := by
  letI : ∀ o : Option ↥(Finset.Icc 2 D), Module k
      (Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3))
        (weierstrassPushSummand k D o)) 0) :=
    fun o => moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
      (projectiveConstants k (Fin 3)) (weierstrassPushSummand k D o) 0
  simpa only [projectiveCohomologyDim, weierstrassPushSummand] using
    weierstrassPushSheafH0_zero_summand k

/-- **`h⁰(ℙ²_k, π_* 𝒪_X(Dσ)) = 1`** for every pole bound `D`: the degree-zero sheaf cohomology of
the pushforward module sheaf `π_* 𝒪_X(Dσ) = 𝒪_B ⊕ ∑_{j=2..D} L^{-j}` on `ℙ²_k` is
one-dimensional. -/
theorem weierstrassPushSheafH0_eq_one (k : Type) [Field k] (D : ℕ) :
    weierstrassPushSheafH0 k D = 1 := by
  letI := moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
    (projectiveConstants k (Fin 3)) (weierstrassPushSheaf k D) 0
  change Module.finrank k (Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3))
    (weierstrassPushSheaf k D)) 0) = 1
  letI : ∀ o : Option ↥(Finset.Icc 2 D), Module k
      (Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3))
        (weierstrassPushSummand k D o)) 0) :=
    fun o => moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
      (projectiveConstants k (Fin 3)) (weierstrassPushSummand k D o) 0
  exact (weierstrassPushSheafH0EquivZero k D).finrank_eq.trans
    (weierstrassPushSummand_none_finrank k D)

/-- **Additivity of `h⁰` over the graded summands of the pushforward sheaf**:
`h⁰(ℙ²_k, 𝒪_B ⊕ ∑_{j=2..D} L^{-j}) = h⁰(ℙ²_k, 𝒪_B) + ∑_{j=2..D} h⁰(ℙ²_k, L^{-j})`, i.e. the
sheaf-cohomological form of the graded pushforward `π_* 𝒪_X(Dσ) = 𝒪_B ⊕ ∑_{j=2..D} L^{-j}`. -/
theorem weierstrassPushSheafH0_eq_sum (k : Type) [Field k] (D : ℕ) :
    weierstrassPushSheafH0 k D =
      projectiveCohomologyDim k (Fin 3) (ProjectiveSpace.twistingSheaf k (Fin 3) 0) 0 +
        ∑ j ∈ Finset.Icc 2 D,
          projectiveCohomologyDim k (Fin 3)
            (ProjectiveSpace.twistingSheaf k (Fin 3) (weierstrassPushTwist j)) 0 := by
  have hsum : (∑ j ∈ Finset.Icc 2 D,
      projectiveCohomologyDim k (Fin 3)
        (ProjectiveSpace.twistingSheaf k (Fin 3) (weierstrassPushTwist j)) 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact BirkarProblem6.Ports.projectiveCohomologyDim_twisting_zero_of_neg k (Fin 3) 2
      (finCongr (by decide)) (by decide) (weierstrassPushTwist j)
      (weierstrassPushTwist_neg j (Finset.mem_Icc.mp hj).1)
  rw [hsum, add_zero, weierstrassPushSheafH0_eq_one, weierstrassPushSheafH0_zero_summand]

/-- **The bridge: the Čech pushforward module rank `h0` is the sheaf-cohomological dimension.**
For every pole bound `D`, `h0 D = weierstrassSigmaH0 k D` of
`WeierstrassCY3DemarkingResidual2` equals `h⁰(ℙ²_k, π_* 𝒪_X(Dσ)) = weierstrassPushSheafH0 k D`,
the `k`-dimension of `H⁰` of the actual pushforward module sheaf on `ℙ²_k`. -/
theorem weierstrassSigmaH0_eq_pushSheafH0 (k : Type) [Field k] (D : ℕ) :
    weierstrassSigmaH0 k D = weierstrassPushSheafH0 k D := by
  rw [weierstrassSigmaH0_eq_one, weierstrassPushSheafH0_eq_one]

/-- The sheaf-cohomological `h⁰` of the pushforward sheaf also agrees with the sum of
base-cohomology dimensions `weierstrassPushSheafH0Dim` recorded in
`WeierstrassCY3DemarkingResidual2` (`h⁰(ℙ², 𝒪) + ∑_{j=2..D} h⁰(ℙ², L^{-j}) = 1`). -/
theorem weierstrassPushSheafH0_eq_pushSheafH0Dim (k : Type) [Field k] (D : ℕ) :
    weierstrassPushSheafH0 k D = weierstrassPushSheafH0Dim k D := by
  rw [weierstrassPushSheafH0_eq_one, weierstrassPushSheafH0Dim_eq_one]

/-- **Degree-zero sheaf cohomology of the pushforward sheaf is its module of global sections**:
`H⁰(ℙ²_k, π_* 𝒪_X(Dσ)) ≃ₗ[k] Γ(ℙ²_k, π_* 𝒪_X(Dσ))`, with the same structural `k`-action
(`Sheaf.H.equiv₀` at the terminal open `⊤`). -/
def weierstrassPushSheafH0EquivSections (k : Type) [Field k] (D : ℕ) :
    letI := moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
      (projectiveConstants k (Fin 3)) (weierstrassPushSheaf k D) 0
    letI : Module k ((weierstrassPushSheaf k D).val.obj (op ⊤)) :=
      Module.compHom _ (projectiveConstants k (Fin 3))
    Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3)) (weierstrassPushSheaf k D)) 0 ≃ₗ[k]
      (weierstrassPushSheaf k D).val.obj (op ⊤) :=
  moduleH0EquivOfHom (ProjectiveSpace k (Fin 3))
    (projectiveConstants k (Fin 3)) (weierstrassPushSheaf k D)

end BirkarProblem6.StringTheory.WeierstrassScheme
