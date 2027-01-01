/-
Copyright (c) 2026 The BirkarProblem6 Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BirkarProblem6.StringTheory.WeierstrassPushforwardIso

/-!
# `π_* 𝒪_X(0σ + nH) ≅ 𝒪_{ℙ²_k}(n)`: the `d = 0` specialization of the pushforward isomorphism

PR #98 proved the genuine sheaf isomorphism (`StringTheory/WeierstrassPushforwardIso.lean`)

`weierstrassPushforwardIso (d : ℕ) (n : ℤ) :
  ⨁_{o ∈ {0} ∪ [2, d]} 𝒪_{ℙ²_k}(n - 3·poleOrder o) ≅ π_* 𝒪_X(dσ + nH)`

for every `d : ℕ`, `n : ℤ`, every field `k` and every homogeneous pair `(f, g)` of degrees `(12, 18)`.
This module packages the two corollaries that the Tier-4 dossier
(`docs/tier4-proofs/02-r1-pushforward-leray.md`, §3 Step 6.1, §4.1 and gap (O8)) asks for:

* `weierstrassPushforwardZeroIso (n : ℤ)` — the `d = 0` case.  The index type
  `Option ↥(Finset.Icc 2 0)` is the **singleton** `{none}` (because `Finset.Icc 2 0 = ∅`), and
  `pushTwist 0 n none = n`, so the biproduct on the left collapses onto the single base line bundle
  `𝒪_{ℙ²_k}(n)`:
  ```
  π_* 𝒪_X(nH) ≅ 𝒪_{ℙ²_k}(n)          (n ∈ ℤ,  H = π^* 𝒪_{ℙ²_k}(1)).
  ```
* `weierstrassPushforwardSelfIso` — the case `n = 0`, i.e. the structure-sheaf statement
  **`π_* 𝒪_X ≅ 𝒪_{ℙ²_k}`**.

Nothing new is reproved: the only work is the singleton-biproduct collapse, where
`biproduct.ι M none` is shown to be an isomorphism from `biproduct.ι_π_self` and
`biproduct.total` (`∑ j, π j ≫ ι j = 𝟙` collapses to a single term because
`Finset.univ = {none}`).

Scope note (honest gap): only the `R⁰` (`π_*`) row is formalized here.  The matching `R¹` row
(`R¹π_* 𝒪_X(nH) ≅ 𝒪_B(n - 3)`, `R¹π_* 𝒪_X(aσ + bH) = 0` for `a ≥ 1`, `R^qπ_* 𝒪_X = 0` for `q ≥ 2`,
and the Leray two-row comparison) is *not* in the repository; see
`docs/tier4-proofs/02-r1-pushforward-leray.md` §4.6 (O4), (O7).  The docstring of
`StringTheory/WeierstrassSnapperNS.lean` states those claims as *prose* only and has been corrected
in this PR to say so explicitly.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.ProjectiveSpace
open AlgebraicGeometry.Scheme.Modules
open BirkarProblem6.StringTheory.WeierstrassScheme
open BirkarProblem6.StringTheory.WeierstrassLineBundles
open BirkarProblem6.StringTheory.WeierstrassPushforward
open MvPolynomial
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

namespace BirkarProblem6.StringTheory.WeierstrassPushforwardZero

/-! ## 1. The index type `Option ↥(Finset.Icc 2 0)` is a singleton -/

/-- For `d = 0` the index type `Option ↥(Finset.Icc 2 d)` of the pushforward decomposition has the
single element `none`: there is no pole order `j` with `2 ≤ j ≤ 0`. -/
theorem index_Icc_zero_eq_none (o : Option ↥(Finset.Icc 2 0)) : o = none := by
  cases o with
  | none => rfl
  | some j =>
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp j.property
    exact absurd h2 (by omega : ¬ ((j : ℕ) ≤ 0))

/-- The index type `Option ↥(Finset.Icc 2 0)` has `Finset.univ = {none}`. -/
theorem univ_option_Icc_zero_eq_singleton :
    (Finset.univ : Finset (Option ↥(Finset.Icc 2 0))) = {none} := by
  ext o
  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  exact index_Icc_zero_eq_none o

/-- `pushTwist 0 n none = n`: the `d = 0` summand is the untwisted base line bundle `𝒪_B(n)`. -/
theorem pushTwist_zero_none (n : ℤ) : pushTwist 0 n none = n := by
  simp [pushTwist, poleOrder]

/-! ## 2. The singleton biproduct collapses -/

/-- For `d = 0` the `none`-inclusion of the biproduct `⨁_{o ∈ {0} ∪ [2, 0]} 𝒪_B(n - 3·poleOrder o)`
is an isomorphism: its inverse is the `none`-projection, by `biproduct.ι_π_self` and
`biproduct.total` (whose sum has the single term `none`). -/
theorem weierstrassPushIndex_iota_isIso (k : Type) [Field k] (n : ℤ) :
    IsIso (biproduct.ι (fun o : Option ↥(Finset.Icc 2 0) =>
      ProjectiveSpace.twistingSheaf k (Fin 3) (pushTwist 0 n o)) none) := by
  refine ⟨biproduct.π _ none, biproduct.ι_π_self _ none, ?_⟩
  have htotal := biproduct.total (f := fun o : Option ↥(Finset.Icc 2 0) =>
    ProjectiveSpace.twistingSheaf k (Fin 3) (pushTwist 0 n o))
  rw [univ_option_Icc_zero_eq_singleton, Finset.sum_singleton] at htotal
  exact htotal

/-! ## 3. The `d = 0` specializations -/

variable (k : Type) [Field k] {f g : MvPolynomial (Fin 3) k}
  (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)

/-- **`π_* 𝒪_X(nH) ≅ 𝒪_{ℙ²_k}(n)`** — the `d = 0` specialization of `weierstrassPushforwardIso`
(PR #98) in `(ProjectiveSpace k (Fin 3)).Modules`, for every `n : ℤ`, every field `k` and every
homogeneous pair `(f, g)` of degrees `(12, 18)`.

Here `𝒪_X(nH) = 𝒪_X(0σ + nH) = π^* 𝒪_{ℙ²_k}(n)`; the isomorphism is a genuine isomorphism of
sheaves of modules on `B = ℙ²_k`, not a cohomology statement. -/
def weierstrassPushforwardZeroIso (n : ℤ) :
    ProjectiveSpace.twistingSheaf k (Fin 3) n ≅
      (Scheme.Modules.pushforward (weierstrassPiP2 k 3 hf hg)).obj
        (weierstrassDivLineBundle k hf hg (0 : ℤ) n).val := by
  haveI hiso : IsIso (biproduct.ι (fun o : Option ↥(Finset.Icc 2 0) =>
      ProjectiveSpace.twistingSheaf k (Fin 3) (pushTwist 0 n o)) none) :=
    weierstrassPushIndex_iota_isIso k n
  have hM : ProjectiveSpace.twistingSheaf k (Fin 3) (pushTwist 0 n none) =
      ProjectiveSpace.twistingSheaf k (Fin 3) n := by
    rw [pushTwist_zero_none]
  exact (eqToIso hM).symm ≪≫
    asIso (biproduct.ι (fun o : Option ↥(Finset.Icc 2 0) =>
      ProjectiveSpace.twistingSheaf k (Fin 3) (pushTwist 0 n o)) none) ≪≫
    weierstrassPushforwardIso k hf hg 0 n

/-- **`π_* 𝒪_X ≅ 𝒪_{ℙ²_k}`** — the structure-sheaf case `d = 0`, `n = 0` of
`weierstrassPushforwardIso` (PR #98), as a genuine isomorphism of module sheaves on `ℙ²_k`. -/
def weierstrassPushforwardSelfIso :
    ProjectiveSpace.twistingSheaf k (Fin 3) 0 ≅
      (Scheme.Modules.pushforward (weierstrassPiP2 k 3 hf hg)).obj
        (weierstrassDivLineBundle k hf hg (0 : ℤ) 0).val :=
  weierstrassPushforwardZeroIso k hf hg 0

end BirkarProblem6.StringTheory.WeierstrassPushforwardZero
