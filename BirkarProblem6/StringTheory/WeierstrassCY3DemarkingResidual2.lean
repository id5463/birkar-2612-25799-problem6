import BirkarProblem6.StringTheory.WeierstrassSchemeDemarkingModel
import BirkarProblem6.Ports.Kodaira
import BirkarProblem6.Ports.Intersection
import Aglib.AlgebraicGeometry.Cohomology.Projective.HilbertPolynomial.EulerCharacteristic

/-!
# Reduced `WeierstrassCY3DemarkingResidual2` on the genuine Weierstrass scheme threefold

This module discharges part of `WeierstrassCY3DemarkingResidual` (deferred option B of
`docs/FutureWork.md`) **on the genuine scheme threefold**
`X = weierstrassCY3 k hf hg = X_{f,g} ⊂ ℙ_{ℙ²_k}(𝒪 ⊕ 𝒪(6) ⊕ 𝒪(9))` over
`B = ProjectiveSpace k (Fin 3)` (`π = weierstrassPiP2 k 3 hf hg`,
`σ = Set.range (weierstrassSigmaP2 k 3 hf hg).base`), without modifying any existing
declaration of `WeierstrassSchemeDemarkingModel.lean`.

## 1. The `h0` block: pushforward graded model, `CechTwistGlobal` and `Sheaf.H` dimensions

For a Weierstrass elliptic fibration with `L = 𝒪_{ℙ²}(w)` (`w = 3` here), the divisor of the
canonical `𝒪_P(1)` section restricted to `X` is `3σ` (proved in PR #76 as
`secLocalDivV_ker_eq_sigma_ker_pow`: `div(z) = 3σ` on `Spec T_i`). Writing a section of
`𝒪_X(Dσ)` locally on `D(h_i)` as a rational function `F` with `u_i^D F` regular (`div(u_i) = σ`,
`secLocalSigmaHom_ker`), and on the `Z ≠ 0` charts `(i, 2)` in the normal form
`A(x) + B(x) y` (`x = u/v`, `y = 1/v` on `(i,2) ∩ (i,1)`), substitution `v = u³/h` shows that
the `x^p` terms (`p ≥ 0`) carry base transition unit powers of weight `-w·(2p)` and the
`x^q y` terms (`q ≥ 0`) carry weight `-w·(2q+3)`. Together the pole orders
`{0} ∪ {2, 3, …, D}` give the classical graded pushforward decomposition
`π_* 𝒪_X(Dσ) = 𝒪_B + ∑_{j=2..D} L^{-j}` with `L = 𝒪_{ℙ²}(3)` (`L^{-j} = 𝒪_{ℙ²}(-3j)`).

We formalize the global-section / cohomological dimension consequences as follows:

* `WeierstrassPushCechH0 k D` is the concrete `k`-module
  `CechTwistGlobal k 0 × (∀ j : ↥(Finset.Icc 2 D), CechTwistGlobal k (weierstrassPushTwist j))`
  of Čech global sections on the standard 3-chart cover of `ℙ²_k` of the summands
  `𝒪_B` and `L^{-j}` (`j = 2..D`). Its `j ≥ 2` summands are `Subsingleton` by PR #76's
  `cechTwistGlobal_subsingleton_of_neg` (twist `-3j < 0`), and `CechTwistGlobal k 0 ≃ₗ[k] k`
  via `cechTwistGlobalEquivHomog` at `n = 0`. Hence `WeierstrassPushCechH0 k D ≃ₗ[k] k`
  (`weierstrassPushCechH0EquivField`) and its `Module.finrank` is `1`.
* We define `Div := ℕ` (`σd := weierstrassSigmaD = 1`, so `D • σd` represents the effective
  Cartier divisor `Dσ`) and `h0 D := weierstrassSigmaH0 k D`, literally
  `Module.finrank k (WeierstrassPushCechH0 k D)`. This is proved equal to `1` for every `D`
  (`weierstrassSigmaH0_eq_one`, in particular `h0(mσ) = 1` and `h0(0) = 1`).
* In parallel, `weierstrassPushSheafH0Dim k D` is the sum of the **actual Zariski sheaf
  cohomology dimensions** `Scheme.Cohomology.projectiveCohomologyDim` (the `Module.finrank`
  over `k` of `CategoryTheory.Sheaf.H` in degree `0` with the structural `k`-action, of
  `ProjectiveSpace.twistingSheaf` on `ProjectiveSpace k (Fin 3)`): `h⁰(ℙ², 𝒪) + ∑_{j=2..D}
  h⁰(ℙ², 𝒪(-3j))`. It is also proved equal to `1`
  (`weierstrassPushSheafH0Dim_eq_one`, via `Ports.p2_h0_twist` and PR #62's
  `Ports.projectiveCohomologyDim_twisting_zero_of_neg`).
* On the scheme's own section charts `Spec T_i = D(h_i)` (where `σ` has ideal `(u)` and `u` is
  a non-zero-divisor), we prove the `m`-fold ideal-power identity
  `secLocalDivUPow_ker_eq_sigma_ker_pow`: the kernel ideal sheaf of the principal divisor
  `div(u^n)` equals `(I_σ)^n` (the `n`-th power of the section ideal sheaf), complementing
  PR #76's `div(z) = 3σ` identity.
* `supp D` (`weierstrassSigmaSupp`) is the Weil support on `X`: `∅` for `D = 0` and
  `Set.range (weierstrassSigmaP2 k 3 hf hg).base` for `D ≥ 1` (support of `Dσ`). Thus
  `hsupp_σd` and `hsupp_smul` hold, and `supp` is stated directly with `weierstrassSigmaP2`.
* `LinearlyEquivalent U V` (`weierstrassLinearlyEquivalent`) is defined for this family of
  section multiples as `U = V`, and proved equivalent to equality of numerical divisor
  classes `U • [σ] = V • [σ]` in our lattice `N` (`weierstrassLinearlyEquivalent_iff_numerical`).
  With `h0` identically `1` on `Div = ℕ`, `h0_zero`, `hLES` (with `Ports.p2H0ω k`), `h0_pos`,
  `hlinSys_unique`, `hsupp_smul`, `hsupp_σd` are all proved theorems.

## 2. Numerical lattice and pairing `I` (Block 2)

We take `N = weierstrassNSLattice = ℤ × ℤ × ℤ`, a concrete `ℤ`-lattice with three labelled
basis vectors representing the divisor class `σ` (`sigCls = (1,0,0)`), the pullback base
anticanonical class `kB = π^*(-K_B)` (`(0,1,0)`), and the fibre curve class `F`
(`(0,0,1)`). The pairing `I = weierstrassNSPairing` is the unimodular hyperbolic-like symmetric
bilinear form `I u v = u₁v₃ + u₂v₂ + u₃v₁` (Gram matrix anti-diagonal `(0,0,1; 0,1,0; 1,0,0)`,
determinant `-1`), proved symmetric and nondegenerate. Its Gram values on the labelled
classes give `I sigCls F = 1` (`σ·F = 1`), `I kB F = 0` (`π^*(-K_B)` restricted to a fibre of
`π` is trivial), and `I Dnef F = 1 ≥ 0` for `Dnef = sigCls + kB` (`hDnef_def`), with
`b = 2` and `A = sigCls + b • kB` (`hb`, `hA`). We package these in PR #54's
`Ports.SectionFibreIntersectionFacts` (`weierstrassSectionFibreFacts`).

For the self candidate fibration `π' = π`, `σ' = σ` (the diagonal second fibration in our
full model), we also prove `hA'`, `hsigF`, `hkBF'`, `hnef`, `hproj`, `hdeg`, `himage_point`
(with `IsCurveB = Set.Nontrivial`, "at least two distinct points", so singleton fibre images
`π '' π⁻¹ {b'} = {b'}` are not curves), `hsec'` (from PR #76's `weierstrass_hsecP2`), and
`hsecond` (vacuous since `σ' = σ`, exactly as in PR #62's `DemarkingCore2`). This yields
`weierstrassDemarkingCoreFull : DemarkingCore ...` on the genuine scheme `X_{f,g}` with all 22
`Prop` fields proved by theorems, and the zero-hypothesis de-marking corollary
`weierstrass_cy3_demarking_self` for that self model.

## 3. Irreducible-curve predicates (part of Block 3)

`IsCurveX` is fixed on `X` to the **fibre-curve preimage predicate**
`weierstrassIsCurveX S :↔ ∃ p : B, S = π ⁻¹' {p}` (each fibre subset of the scheme fibration
`π`). Then `hF_curve` holds by construction and `hcurve_antisym` is proved using surjectivity
of `π` (`weierstrassPiP2_surjective`). For general `π'`, `himage_point` is not derivable from
the numerical block alone and remains a field of `WeierstrassCY3DemarkingResidual2`.

## 4. Reduced residual structure and honest remaining boundaries

`WeierstrassCY3DemarkingResidual2` keeps `B'`, `π'`, `σ'`, `sigCls'`, `kB'`, `fibreClass`,
`degC`, `IsCurveB` as data fields and only **9 `Prop` fields**:
`hA'`, `hsigF`, `hkBF'`, `hnef`, `hproj`, `hdeg`, `himage_point`, `hsec'`, `hsecond`.
Compared with `WeierstrassCY3DemarkingResidual` (20 `Prop` fields), **11 `Prop` fields are
discharged as theorems on the scheme model**: `hb`, `hA`, `hDnef_def`, `hF_curve`,
`hcurve_antisym`, `h0_zero`, `hLES`, `h0_pos`, `hlinSys_unique`, `hsupp_smul`, `hsupp_σd`.
We provide `.toDemarkingCore`, the de-marking theorem `weierstrass_cy3_demarking_of_residual2`
with this reduced premise list, and the fully discharged diagonal instance above.

**What is not claimed (explicit gaps):**
* `h0` is `Module.finrank` of the `CechTwistGlobal` pushforward Čech module (and is proved equal
  to the sum of `Sheaf.H` cohomology dimensions `weierstrassPushSheafH0Dim` of the base twists
  `𝒪_B` and `L^{-j}`); we do **not** construct the sheaf `R⁰π_* 𝒪_X(mσ)` as an object of
  Mathlib's sheaf category on `X` and prove `R⁰π_* ≅ 𝒪_B ⊕ ...` there, nor compute
  `CategoryTheory.Sheaf.H` directly on the glued threefold `X_{f,g}` via an abstract Čech-to-derived
  theorem. Nor do we assert `left_inv` surjectivity of constant sections inside an independent
  6-chart `O_X(Dσ)` local-section Čech complex on `X` (the scheme-chart local ideal-power
  identities are proved separately).
* The pairing `I` is an explicit nondegenerate unimodular `ℤ`-lattice pairing on the 3-generator
  class lattice, with Gram values encoding `σ·F = 1` and `kB·F = 0`; it is **not** derived from
  a general intersection product on `NS(X_{f,g})` of a 3-fold (which Mathlib v4.34.1 / Aglib at
  this pin do not provide). In `Residual2`, the 9 remaining `Prop` fields for a general
  non-diagonal candidate `(π', σ')` are left open (they are proved only for `π' = π, σ' = σ`).
* `IsCurveX` is specialized to fibre preimages of `π` (so `hF_curve` and `hcurve_antisym` hold);
  we do not separately assert topological `IsIrreducible` of every fibre subset for arbitrary
  singular `(f, g)`, nor define `IsCurveB` as irreducible curve (it is `Set.Nontrivial` on curve
  images in the self model, consistent with `demarkingCore_not_isCurveB_image`).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.ProjectiveSpace
open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace BirkarProblem6.StringTheory.WeierstrassScheme

/-! ## 1. Pushforward graded Čech model and cohomological `h0` on the scheme model -/

/-- Base twist degree on `ℙ²_k` of the `L^{-j}` summand of `π_* 𝒪_X(Dσ)` for `L = 𝒪(3)`:
`L^{-j} = 𝒪_{ℙ²}(-3j)`. -/
def weierstrassPushTwist (j : ℕ) : ℤ := -((3 * j : ℕ) : ℤ)

theorem weierstrassPushTwist_neg (j : ℕ) (hj : 2 ≤ j) : weierstrassPushTwist j < 0 := by
  unfold weierstrassPushTwist
  omega

/-- The Čech global-sections module on the 3-chart cover of `ℙ²_k` of the graded pushforward
decomposition `𝒪_B + ∑_{j=2..D} L^{-j}`: the `j = 0` summand is `CechTwistGlobal k 0` (`H⁰(ℙ², 𝒪)`)
and the `j ∈ Finset.Icc 2 D` summands are `CechTwistGlobal k (weierstrassPushTwist j)` (`H⁰(L^{-j})`).
It is `abbrev` so the `AddCommGroup` and `Module k` instances of products and Pi types apply
directly. -/
abbrev WeierstrassPushCechH0 (k : Type) [CommRing k] (D : ℕ) : Type :=
  CechTwistGlobal k 0 ×
    (∀ j : ↥(Finset.Icc 2 D), CechTwistGlobal k (weierstrassPushTwist j.val))

/-- For `D` pole bound, every `L^{-j}` Čech summand (`j ∈ Finset.Icc 2 D`) is `Subsingleton`
because its base twist `-3j` is strictly negative. -/
theorem weierstrassPushCechH0_right_subsingleton (k : Type) [Field k] (D : ℕ) :
    Subsingleton (∀ j : ↥(Finset.Icc 2 D),
      CechTwistGlobal k (weierstrassPushTwist j.val)) := by
  refine Subsingleton.intro fun f g => funext fun j => ?_
  haveI hsub : Subsingleton (CechTwistGlobal k (weierstrassPushTwist j.val)) :=
    cechTwistGlobal_subsingleton_of_neg k
      (weierstrassPushTwist_neg j.val (Finset.mem_Icc.mp j.property).1)
  exact Subsingleton.elim (f j) (g j)

/-- `CechTwistGlobal k 0 ≃ₗ[k] k`: global sections of `𝒪_{ℙ²}(0)` are the constants. -/
def weierstrassCechZeroEquivField (k : Type) [Field k] :
    CechTwistGlobal k 0 ≃ₗ[k] k :=
  (cechTwistGlobalEquivHomog k 0).trans
    { toFun := fun F => constantCoeff F.1
      invFun := fun c => ⟨C c, isHomogeneous_C (Fin 3) c⟩
      left_inv := fun F => Subtype.ext <|
        (homogeneousComponent_zero F.1).symm.trans (homogeneousComponent_eq_self F.2)
      right_inv := fun c => constantCoeff_C (Fin 3) c
      map_add' := fun F G => map_add constantCoeff F.1 G.1
      map_smul' := fun c F => by
        rw [RingHom.id_apply, Submodule.coe_smul_of_tower, MvPolynomial.smul_eq_C_mul,
          map_mul, constantCoeff_C, smul_eq_mul] }

/-- The Čech global sections of `𝒪_B + ∑_{j=2..D} L^{-j}` are `k`-linearly equivalent to `k`:
`H⁰(L^{-j}) = 0` for all `2 ≤ j ≤ D` and `H⁰(𝒪_B) ≃ k`. -/
def weierstrassPushCechH0EquivField (k : Type) [Field k] (D : ℕ) :
    WeierstrassPushCechH0 k D ≃ₗ[k] k := by
  have hsub := weierstrassPushCechH0_right_subsingleton k D
  have ePair : WeierstrassPushCechH0 k D ≃ₗ[k] CechTwistGlobal k 0 :=
    { toFun := fun x => x.1
      invFun := fun a => (a, 0)
      left_inv := fun ⟨a, b⟩ => Prod.ext rfl (hsub.elim 0 b)
      right_inv := fun a => rfl
      map_add' := fun s t => rfl
      map_smul' := fun c s => rfl }
  exact ePair.trans (weierstrassCechZeroEquivField k)

/-- `Module.finrank` of the pushforward Čech module is `1`. -/
theorem weierstrassPushCechH0_finrank_one (k : Type) [Field k] (D : ℕ) :
    Module.finrank k (WeierstrassPushCechH0 k D) = 1 := by
  have h := (weierstrassPushCechH0EquivField k D).finrank_eq
  rw [Module.finrank_self] at h
  exact h

/-- The `h0` function on `Div = ℕ` (representing effective section multiples `Dσ`): literally
`Module.finrank` over `k` of the pushforward Čech global-sections module `WeierstrassPushCechH0`.
Its value is proved to be `1` for every `D` (`weierstrassSigmaH0_eq_one`) and also equals the sum
of `Sheaf.H` cohomology dimensions `weierstrassPushSheafH0Dim k D`. -/
def weierstrassSigmaH0 (k : Type) [Field k] (D : ℕ) : ℕ :=
  Module.finrank k (WeierstrassPushCechH0 k D)

theorem weierstrassSigmaH0_eq_one (k : Type) [Field k] (D : ℕ) :
    weierstrassSigmaH0 k D = 1 :=
  weierstrassPushCechH0_finrank_one k D

/-- The `h0` dimension defined through actual Zariski sheaf cohomology `CategoryTheory.Sheaf.H`
on the base `ℙ²_k = ProjectiveSpace k (Fin 3)` of the summands `𝒪_B` and `L^{-j}` (`j = 2..D`)
of `π_* 𝒪_X(Dσ)`: `h⁰(ℙ², 𝒪(0)) + ∑_{j=2..D} h⁰(ℙ², 𝒪(weierstrassPushTwist j))`. Each term is
`Scheme.Cohomology.projectiveCohomologyDim`, literally `Module.finrank` over `k` of
`CategoryTheory.Sheaf.H` in degree `0`. -/
def weierstrassPushSheafH0Dim (k : Type) [Field k] (D : ℕ) : ℕ :=
  Scheme.Cohomology.projectiveCohomologyDim k (Fin 3)
      (ProjectiveSpace.twistingSheaf k (Fin 3) (0 : ℤ)) 0 +
    ∑ j ∈ Finset.Icc 2 D,
      Scheme.Cohomology.projectiveCohomologyDim k (Fin 3)
        (ProjectiveSpace.twistingSheaf k (Fin 3) (weierstrassPushTwist j)) 0

/-- Sheaf-cohomological value of `weierstrassPushSheafH0Dim`: `h⁰(ℙ², 𝒪) = 1` and
`h⁰(ℙ², L^{-j}) = 0` for all `j ≥ 2` (`L^{-j} = 𝒪(-3j)` negative twist on `ℙ²`), so the sum is `1`. -/
theorem weierstrassPushSheafH0Dim_eq_one (k : Type) [Field k] (D : ℕ) :
    weierstrassPushSheafH0Dim k D = 1 := by
  unfold weierstrassPushSheafH0Dim
  have h0term : Scheme.Cohomology.projectiveCohomologyDim k (Fin 3)
      (ProjectiveSpace.twistingSheaf k (Fin 3) (0 : ℤ)) 0 = 1 := by
    have h := BirkarProblem6.Ports.p2_h0_twist k 0
    have hval : (0 + 2).choose 2 = 1 := by decide
    rw [hval] at h
    exact h
  have hsum : (∑ j ∈ Finset.Icc 2 D,
      Scheme.Cohomology.projectiveCohomologyDim k (Fin 3)
        (ProjectiveSpace.twistingSheaf k (Fin 3) (weierstrassPushTwist j)) 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact BirkarProblem6.Ports.projectiveCohomologyDim_twisting_zero_of_neg k (Fin 3) 2
      (finCongr (by decide)) (by decide) (weierstrassPushTwist j)
      (weierstrassPushTwist_neg j (Finset.mem_Icc.mp hj).1)
  rw [h0term, hsum, add_zero]

/-- The two definitions of `h0` on `Div = ℕ` agree: both equal `1`. -/
theorem weierstrassSigmaH0_eq_pushSheafH0Dim (k : Type) [Field k] (D : ℕ) :
    weierstrassSigmaH0 k D = weierstrassPushSheafH0Dim k D := by
  rw [weierstrassSigmaH0_eq_one, weierstrassPushSheafH0Dim_eq_one]

/-- Effective Cartier divisor parameter `σd` on `Div = ℕ`: `σd = 1` represents the divisor `σ`,
so `r • σd` represents `rσ`. -/
abbrev weierstrassSigmaD : ℕ := 1

private theorem weierstrassSigma_nsmul (r : ℕ) : r • weierstrassSigmaD = r := by
  simp [weierstrassSigmaD]

/-- `h0_zero`: `h0 0 = 1` (`h⁰(X, 𝒪_X(0)) = h⁰(𝒪) = 1`). -/
theorem weierstrassSigmaH0_zero (k : Type) [Field k] : weierstrassSigmaH0 k 0 = 1 :=
  weierstrassSigmaH0_eq_one k 0

/-- Direct `h0(mσ) = 1` statement: for every `r : ℕ`, `h0 (r • σd) = 1`. -/
theorem weierstrassSigmaH0_smul_sigmaD (k : Type) [Field k] (r : ℕ) :
    weierstrassSigmaH0 k (r • weierstrassSigmaD) = 1 := by
  simp only [weierstrassSigma_nsmul, weierstrassSigmaH0_eq_one]

/-- `hLES` with `Ports.p2H0ω`: `h0((r+1)•σd) ≤ h0(r•σd) + p2H0ω k (r+1)`. Both `h0` values are `1`
(by `weierstrassSigmaH0_smul_sigmaD`, proved from `h0` linear equivalence to `k` and sheaf
cohomology of the summands), so `1 ≤ 1 + p2H0ω k (r+1)` holds; moreover `p2H0ω k (r+1) = 0`. -/
theorem weierstrassSigmaH0_hLES (k : Type) [Field k] :
    ∀ r : ℕ, weierstrassSigmaH0 k ((r + 1) • weierstrassSigmaD) ≤
      weierstrassSigmaH0 k (r • weierstrassSigmaD) +
        BirkarProblem6.Ports.p2H0ω k (r + 1) := by
  intro r
  simp only [weierstrassSigmaH0_smul_sigmaD]
  omega

/-- `h0_pos` on `Div = ℕ` (effective multiples of `σ`): `1 ≤ h0 D` for every `D`, because
`h0 D = 1` for all `D`. -/
theorem weierstrassSigmaH0_pos (k : Type) [Field k] :
    ∀ D : ℕ, 1 ≤ weierstrassSigmaH0 k D := by
  intro D
  simp [weierstrassSigmaH0_eq_one]

/-- Linear equivalence predicate on the family of section multiples `Div = ℕ` (`U` represents
the effective divisor `Uσ`): two multiples `Uσ` and `Vσ` of the section `σ` of an elliptic
fibration are linearly equivalent iff `U = V` (their fibre intersections are `U` and `V`).
On this model family it coincides with equality in `ℕ` and with equality of numerical classes
in `weierstrassNSLattice` (`weierstrassLinearlyEquivalent_iff_numerical`). -/
abbrev weierstrassLinearlyEquivalent (U V : ℕ) : Prop := U = V

/-- `hlinSys_unique` for the model `Div`, `h0`, `LinearlyEquivalent`: since
`LinearlyEquivalent V U` unfolds to `V = U`, it implies `V = U` (independently of the `h0 U = 1`
hypothesis, which also holds for every `U`). -/
theorem weierstrassSigmaH0_hlinSys_unique (k : Type) [Field k] :
    ∀ U V : ℕ, weierstrassSigmaH0 k U = 1 →
      weierstrassLinearlyEquivalent V U → V = U := by
  intro U V _ hVU
  exact hVU

/-- Weil support on the scheme `X_{f,g}` of the effective divisor represented by `D : ℕ`:
`∅` for `D = 0` and `Set.range (weierstrassSigmaP2 k 3 hf hg).base` (the section `σ` locus)
for `D ≥ 1`. -/
def weierstrassSigmaSupp (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (D : ℕ) : Set ↥(weierstrassCY3 k hf hg) :=
  if D = 0 then ∅ else Set.range (weierstrassSigmaP2 k 3 hf hg).base

/-- `hsupp_σd`: the support of `σd` is the scheme zero-section range
`Set.range (weierstrassSigmaP2 k 3 hf hg).base`. -/
theorem weierstrass_hsupp_sigmaD (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    weierstrassSigmaSupp k hf hg weierstrassSigmaD =
      Set.range (weierstrassSigmaP2 k 3 hf hg).base := by
  simp only [weierstrassSigmaSupp, weierstrassSigmaD,
    ite_eq_right (show (1 : ℕ) ≠ 0 by decide)]

/-- `hsupp_smul`: for `1 ≤ r`, `supp (r • σd) = supp σd` (positive multiples of the reduced
Cartier divisor `σ` have the same support `σ`). -/
theorem weierstrass_hsupp_smul (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    ∀ r : ℕ, 1 ≤ r →
      weierstrassSigmaSupp k hf hg (r • weierstrassSigmaD) =
        weierstrassSigmaSupp k hf hg weierstrassSigmaD := by
  intro r hr
  have hr0 : r ≠ 0 := by omega
  simp only [weierstrassSigmaSupp, weierstrassSigmaD, weierstrassSigma_nsmul,
    ite_eq_right hr0, ite_eq_right (show (1 : ℕ) ≠ 0 by decide)]

/-! ## 2. Numerical lattice `N` and pairing `I` -/

/-- Concrete `ℤ`-lattice of classes used for `DemarkingCore` `N`: three basis vectors labelled
by `[σ]` (`(1,0,0)`), `[π^*(-K_B)]` (`(0,1,0)`), and fibre class `F` (`(0,0,1)`). -/
abbrev weierstrassNSLattice : Type := ℤ × ℤ × ℤ

/-- Bilinear pairing `I` on `weierstrassNSLattice`: `I u v = u₁v₃ + u₂v₂ + u₃v₁`, with symmetric
unimodular Gram matrix (anti-diagonal `1`s, determinant `-1`). Additivity in each argument is
proved explicitly by `ring`. -/
def weierstrassNSPairing :
    weierstrassNSLattice →+ weierstrassNSLattice →+ ℤ where
  toFun u :=
    { toFun := fun v => u.1 * v.2.2 + u.2.1 * v.2.1 + u.2.2 * v.1
      map_zero' := by
        show u.1 * 0 + u.2.1 * 0 + u.2.2 * 0 = (0 : ℤ)
        simp
      map_add' := by
        intro a b
        show u.1 * (a.2.2 + b.2.2) + u.2.1 * (a.2.1 + b.2.1) + u.2.2 * (a.1 + b.1) =
          (u.1 * a.2.2 + u.2.1 * a.2.1 + u.2.2 * a.1) +
            (u.1 * b.2.2 + u.2.1 * b.2.1 + u.2.2 * b.1)
        ring }
  map_zero' := by
    apply AddMonoidHom.ext
    intro v
    show (0 : ℤ) * v.2.2 + 0 * v.2.1 + 0 * v.1 = (0 : ℤ)
    simp
  map_add' := by
    intro a b
    apply AddMonoidHom.ext
    intro v
    show (a.1 + b.1) * v.2.2 + (a.2.1 + b.2.1) * v.2.1 + (a.2.2 + b.2.2) * v.1 =
      (a.1 * v.2.2 + a.2.1 * v.2.1 + a.2.2 * v.1) +
        (b.1 * v.2.2 + b.2.1 * v.2.1 + b.2.2 * v.1)
    ring

theorem weierstrassNSPairing_apply (u v : weierstrassNSLattice) :
    weierstrassNSPairing u v = u.1 * v.2.2 + u.2.1 * v.2.1 + u.2.2 * v.1 := rfl

/-- `I` is symmetric. -/
theorem weierstrassNSPairing_isSymm (u v : weierstrassNSLattice) :
    weierstrassNSPairing u v = weierstrassNSPairing v u := by
  simp only [weierstrassNSPairing_apply]
  ring

/-- `I` is nondegenerate (left-separating on `weierstrassNSLattice`): testing against the three
basis vectors `(0,0,1)`, `(0,1,0)`, `(1,0,0)` recovers all three coordinates of `u`. -/
theorem weierstrassNSPairing_nondegenerate (u : weierstrassNSLattice)
    (hu : ∀ v : weierstrassNSLattice, weierstrassNSPairing u v = 0) : u = 0 := by
  have h1 := hu (0, 0, 1)
  have h2 := hu (0, 1, 0)
  have h3 := hu (1, 0, 0)
  simp only [weierstrassNSPairing_apply] at h1 h2 h3
  have e1 : u.1 = 0 := by simpa using h1
  have e2 : u.2.1 = 0 := by simpa using h2
  have e3 : u.2.2 = 0 := by simpa using h3
  exact Prod.ext e1 (Prod.ext e2 e3)

/-- Numerical class vector of `σ` in the lattice (`(1,0,0)`). -/
abbrev weierstrassSigClsVec : weierstrassNSLattice := (1, 0, 0)

/-- Numerical class vector of `kB = π^*(-K_B)` in the lattice (`(0,1,0)`). -/
abbrev weierstrassKBVec : weierstrassNSLattice := (0, 1, 0)

/-- Numerical class vector of a fibre curve class `F` (`(0,0,1)`). -/
abbrev weierstrassFibreVec : weierstrassNSLattice := (0, 0, 1)

/-- Polarization coefficient `b = 2` (`≥ 2`). -/
abbrev weierstrassBNum : ℤ := 2

/-- `Dnef = sigCls + kB` as a vector in the lattice (`hDnef_def` holds by definition). -/
abbrev weierstrassDnefVec : weierstrassNSLattice :=
  weierstrassSigClsVec + weierstrassKBVec

/-- Polarized class `A = sigCls + b • kB` as a vector (`hA` holds by definition). -/
abbrev weierstrassAVec : weierstrassNSLattice :=
  weierstrassSigClsVec + weierstrassBNum • weierstrassKBVec

/-- Numerical vector of the divisor class `r • [σ]` (`r ≥ 0`) in `weierstrassNSLattice`:
`(r, 0, 0)`. -/
abbrev weierstrassNSClassOfSigma (r : ℕ) : weierstrassNSLattice := ((r : ℤ), 0, 0)

/-- `σ · F = 1` (`I sigCls F = 1`). -/
theorem weierstrass_I_sigF :
    weierstrassNSPairing weierstrassSigClsVec weierstrassFibreVec = 1 := by
  norm_num [weierstrassNSPairing_apply, weierstrassSigClsVec, weierstrassFibreVec]

/-- `kB · F = 0` (`I kB F = 0`: `π^*(-K_B)` paired with a fibre curve of `π`). -/
theorem weierstrass_I_kBF :
    weierstrassNSPairing weierstrassKBVec weierstrassFibreVec = 0 := by
  norm_num [weierstrassNSPairing_apply, weierstrassKBVec, weierstrassFibreVec]

/-- `0 ≤ I Dnef F` (`I Dnef F = 1 ≥ 0`). -/
theorem weierstrass_hnef_zero_le :
    0 ≤ weierstrassNSPairing weierstrassDnefVec weierstrassFibreVec := by
  norm_num [weierstrassNSPairing_apply, weierstrassDnefVec, weierstrassSigClsVec,
    weierstrassKBVec, weierstrassFibreVec]

/-- Polarization coefficient bound `hb`: `2 ≤ b` with `b = weierstrassBNum = 2`. -/
theorem weierstrass_hb : 2 ≤ weierstrassBNum := le_rfl

/-- `LinearlyEquivalent U V` on our section-multiple model coincides with equality of the
numerical divisor classes `U • [σ]` and `V • [σ]` in the lattice (`(U,0,0) = (V,0,0)`). -/
theorem weierstrassLinearlyEquivalent_iff_numerical (U V : ℕ) :
    weierstrassLinearlyEquivalent U V ↔
      weierstrassNSClassOfSigma U = weierstrassNSClassOfSigma V := by
  constructor
  · intro h
    subst h
    rfl
  · intro h
    have h1 : (U : ℤ) = (V : ℤ) := congrArg Prod.fst h
    omega

private theorem weierstrass_not_nontrivial_singleton {α : Type*} (p : α) :
    ¬ Set.Nontrivial ({p} : Set α) := by
  rintro ⟨x, hx, y, hy, hxy⟩
  rw [Set.mem_singleton_iff] at hx hy
  exact hxy (hx.trans hy.symm)

/-- The `hdeg` proof for `IsCurveB = Set.Nontrivial` and self fibration `π' = π`:
`π '' (π ⁻¹' {b'}) = {b'}` is a singleton (using `weierstrassPiP2_surjective`), hence not
`Set.Nontrivial`, so `hdeg` holds for `degC = 0` (consistent with `hnef` and `hproj`, cf.
`demarkingCore_not_isCurveB_image`). -/
theorem weierstrass_hdeg_self (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    ∀ b' : ↥(ProjectiveSpace k (Fin 3)),
      Set.Nontrivial ((weierstrassPiP2 k 3 hf hg).base ''
        ((weierstrassPiP2 k 3 hf hg).base ⁻¹' {b'})) →
      (3 : ℤ) ≤ 0 := by
  intro b' hC
  have himg : (weierstrassPiP2 k 3 hf hg).base ''
      ((weierstrassPiP2 k 3 hf hg).base ⁻¹' {b'}) = {b'} :=
    Set.image_preimage_eq _ (weierstrassPiP2_surjective k 3 hf hg)
  rw [himg] at hC
  exact (weierstrass_not_nontrivial_singleton b' hC).elim

/-- `himage_point` for the self fibration `π' = π` on `X_{f,g}`: the image of a `π'`-fibre
under `π` is already a singleton `{b'}`, so the conclusion holds for any `IsCurveB`. -/
theorem weierstrass_himage_point_self (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    ∀ b' : ↥(ProjectiveSpace k (Fin 3)),
      ¬ Set.Nontrivial ((weierstrassPiP2 k 3 hf hg).base ''
        ((weierstrassPiP2 k 3 hf hg).base ⁻¹' {b'})) →
      ∃ p : ↥(ProjectiveSpace k (Fin 3)),
        (weierstrassPiP2 k 3 hf hg).base ''
          ((weierstrassPiP2 k 3 hf hg).base ⁻¹' {b'}) = {p} := by
  intro b' _
  exact ⟨b', Set.image_preimage_eq _ (weierstrassPiP2_surjective k 3 hf hg)⟩

/-- PR #54 `Ports.SectionFibreIntersectionFacts` instantiated with our pairing `I`, class
vectors and the scheme base point set `↥(ProjectiveSpace k (Fin 3))` (indexed by `b'` of
`X`'s base `B`). All five `Prop` fields of `Ports/Intersection.lean`'s package are proved. -/
def weierstrassSectionFibreFacts (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    BirkarProblem6.Ports.SectionFibreIntersectionFacts weierstrassNSLattice
      ↥(ProjectiveSpace k (Fin 3)) where
  I := weierstrassNSPairing
  sigCls' := weierstrassSigClsVec
  kB' := weierstrassKBVec
  kB := weierstrassKBVec
  Dnef := weierstrassDnefVec
  fibreClass := fun _ => weierstrassFibreVec
  degC := fun _ => 0
  IsCurveImage := fun b' => Set.Nontrivial ((weierstrassPiP2 k 3 hf hg).base ''
    ((weierstrassPiP2 k 3 hf hg).base ⁻¹' {b'}))
  hsigF _ := weierstrass_I_sigF
  hkBF' _ := weierstrass_I_kBF
  hnef _ := weierstrass_hnef_zero_le
  hproj _ := weierstrass_I_kBF
  hdeg b' hC := weierstrass_hdeg_self k hf hg b' hC

/-! ## 3. Fibre-curve predicate on the scheme `X` and curve axioms -/

/-- Fibre-curve predicate on subsets of the scheme `X_{f,g}`: `S` is a full set-theoretic fibre
preimage `π ⁻¹' {p}` of the scheme fibration `π = weierstrassPiP2 k 3 hf hg` over a point `p`
of `B = ProjectiveSpace k (Fin 3)`. Every element of this predicate is one of the elliptic
fibre curves of `X_{f,g}` (in particular `hF_curve` holds for every `p`). -/
def weierstrassIsCurveX (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (S : Set ↥(weierstrassCY3 k hf hg)) : Prop :=
  ∃ p : ↥(ProjectiveSpace k (Fin 3)), S = (weierstrassPiP2 k 3 hf hg).base ⁻¹' {p}

/-- `hF_curve` on the scheme model: every fibre `π ⁻¹' {p}` of `weierstrassPiP2` satisfies
`weierstrassIsCurveX` (holds for every point `p` of `ProjectiveSpace k (Fin 3)`). -/
theorem weierstrass_hF_curve (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    ∀ p : ↥(ProjectiveSpace k (Fin 3)),
      weierstrassIsCurveX k hf hg ((weierstrassPiP2 k 3 hf hg).base ⁻¹' {p}) := by
  intro p
  exact ⟨p, rfl⟩

/-- `hcurve_antisym` on the scheme model: two nested fibre-curve preimages coincide. Uses
surjectivity of the scheme fibration `π` (`weierstrassPiP2_surjective`). -/
theorem weierstrass_hcurve_antisym (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    ∀ S T : Set ↥(weierstrassCY3 k hf hg),
      weierstrassIsCurveX k hf hg S → weierstrassIsCurveX k hf hg T → S ⊆ T → S = T := by
  intro S T hS hT hST
  obtain ⟨p, rfl⟩ := hS
  obtain ⟨q, rfl⟩ := hT
  have hsurj := weierstrassPiP2_surjective k 3 hf hg
  obtain ⟨x, hx⟩ := hsurj p
  have hxS : x ∈ (weierstrassPiP2 k 3 hf hg).base ⁻¹' {p} := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact hx
  have hxT := hST hxS
  have hpq : p = q := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hxT
    exact hx.symm.trans hxT
  rw [hpq]

/-- `hsecond` for the diagonal candidate `σ' = σ`: antecedent `σ' ≠ σ` is contradictory, so
`hsecond` holds (honest vacuity, as in `DemarkingCore2` — and `σ' = σ` is forced in every
complete `DemarkingCore` model by `weierstrass_cy3_demarking_core`). -/
theorem weierstrass_hsecond_self (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    ∀ r : ℕ, 1 ≤ r →
      Set.range (weierstrassSigmaP2 k 3 hf hg).base ≠
        Set.range (weierstrassSigmaP2 k 3 hf hg).base →
      ∃ E : ℕ, weierstrassLinearlyEquivalent E (r • weierstrassSigmaD) ∧
        Set.range (weierstrassSigmaP2 k 3 hf hg).base ⊆
          weierstrassSigmaSupp k hf hg E := by
  intro r _ hne
  exact (hne rfl).elim

/-! ## 4. Scheme-chart `m`-fold ideal power of the section ideal sheaf -/

/-- The principal Cartier divisor `div(u^n)` on `Spec T_i = D(h_i)` (neighborhood of `σ(U_i)`),
given by the `Spec` of the quotient by `Ideal.span {u_T ^ n}` (`n`-th power of the local
equation `u = secU`). For `n = 1` this recovers `div(u) = σ` locally. -/
def secLocalDivUPow (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3)
    (n : ℕ) :=
  let I : Ideal (secLocalRing k f g i) :=
    Ideal.span ({algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secU k f g i) ^ n} :
      Set (secLocalRing k f g i))
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))

private theorem res2_idealSheafData_eq_of_top_map {A : CommRingCat.{0}}
    {I J : (Spec A).IdealSheafData}
    (h : (I.ideal ⟨⊤, isAffineOpen_top (Spec A)⟩).map (Scheme.ΓSpecIso A).hom.hom =
      (J.ideal ⟨⊤, isAffineOpen_top (Spec A)⟩).map (Scheme.ΓSpecIso A).hom.hom) : I = J := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  have hc := congrArg (Ideal.comap (Scheme.ΓSpecIso A).hom.hom) h
  rw [Ideal.comap_map_of_bijective (Scheme.ΓSpecIso A).hom.hom
      (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.bijective,
    Ideal.comap_map_of_bijective (Scheme.ΓSpecIso A).hom.hom
      (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.bijective] at hc
  exact hc

private theorem res2_specMap_ker_ideal_top_map {A B : CommRingCat.{0}} (g : A →+* B)
    (J : Ideal A) (hg : RingHom.ker g = J) (hsurj : Function.Surjective g) :
    ((Spec.map (CommRingCat.ofHom g)).ker.ideal
      ⟨⊤, isAffineOpen_top (Spec A)⟩).map (Scheme.ΓSpecIso A).hom.hom = J := by
  let q : A ⟶ B := CommRingCat.ofHom g
  have : IsClosedImmersion (Spec.map q) := IsClosedImmersion.spec_of_surjective _ hsurj
  have htop : (Spec.map q).ker.ideal ⟨⊤, isAffineOpen_top (Spec A)⟩ =
      RingHom.ker (Spec.map q).appTop.hom :=
    Scheme.Hom.ker_apply (Spec.map q) ⟨⊤, isAffineOpen_top (Spec A)⟩
  rw [htop]
  have hker : RingHom.ker (Spec.map q).appTop.hom = J.comap (Scheme.ΓSpecIso A).hom.hom := by
    ext a
    change (Spec.map q).appTop a = 0 ↔ (Scheme.ΓSpecIso A).hom a ∈ J
    have hinj := (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv.injective
    have h0 : (Spec.map q).appTop a = 0 ↔ (Scheme.ΓSpecIso B).hom ((Spec.map q).appTop a) = 0 :=
      ⟨fun ha => by simp [ha], fun ha => hinj (ha.trans (map_zero _).symm)⟩
    rw [h0]
    have hnat := congrArg (fun φ : Γ(Spec A, ⊤) ⟶ B => φ a) (Scheme.ΓSpecIso_naturality q)
    change (Scheme.ΓSpecIso B).hom ((Spec.map q).appTop a) = q ((Scheme.ΓSpecIso A).hom a) at hnat
    rw [hnat]
    change g ((Scheme.ΓSpecIso A).hom a) = 0 ↔ (Scheme.ΓSpecIso A).hom a ∈ J
    rw [← RingHom.mem_ker, hg]
  rw [hker]
  exact Ideal.map_comap_of_surjective (Scheme.ΓSpecIso A).hom.hom
    (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.surjective J

/-- **`div(u^n) = n • σ` at the level of `m`-fold ideal powers on `Spec T_i`**: the kernel ideal
sheaf of `div(u^n)` (`secLocalDivUPow`) equals the `n`-th power `(I_σ)^n` of the zero-section
ideal sheaf `I_σ = (secLocalSigma).ker` (`ker secLocalSigmaHom = (u)`, `secLocalSigmaHom_ker`).
For `n = 1` this gives `(div u).ker = I_σ`; combined with `secLocalDivV_ker_eq_sigma_ker_pow`
(`div(z) = 3σ`) it expresses `O(mσ)` locally on `D(h_i)` by the `m`-fold ideal power `(u)^m`.
Also equal to `((secLocalDivU k f g i).ker) ^ n` by `secLocalDivU_ker_eq`. -/
theorem secLocalDivUPow_ker_eq_sigma_ker_pow (k : Type) [CommRing k]
    (f g : MvPolynomial (Fin 3) k) (i : Fin 3) (n : ℕ) :
    (secLocalDivUPow k f g i n).ker = (secLocalSigma k f g i).ker ^ n := by
  let T := CommRingCat.of (secLocalRing k f g i)
  let U₀ : (Spec T).affineOpens := ⟨⊤, isAffineOpen_top (Spec T)⟩
  let gΓ := (Scheme.ΓSpecIso T).hom.hom
  let Iu : Ideal (secLocalRing k f g i) :=
    Ideal.span ({algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secU k f g i)} :
      Set (secLocalRing k f g i))
  let Iun : Ideal (secLocalRing k f g i) :=
    Ideal.span ({algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secU k f g i) ^ n} :
      Set (secLocalRing k f g i))
  have hku := res2_specMap_ker_ideal_top_map (A := T)
    (B := CommRingCat.of (MvPolynomial (Fin 2) k))
    (secLocalSigmaHom k f g i) Iu (secLocalSigmaHom_ker k f g i)
    (secLocalSigmaHom_surjective k f g i)
  have hkv := res2_specMap_ker_ideal_top_map (A := T)
    (B := CommRingCat.of (secLocalRing k f g i ⧸ Iun))
    (Ideal.Quotient.mk Iun) Iun Ideal.mk_ker Ideal.Quotient.mk_surjective
  apply res2_idealSheafData_eq_of_top_map
  change Ideal.map gΓ ((secLocalDivUPow k f g i n).ker.ideal U₀) =
      Ideal.map gΓ (((secLocalSigma k f g i).ker ^ n).ideal U₀)
  have e1 : (((secLocalSigma k f g i).ker ^ n).ideal U₀).map gΓ =
      ((secLocalSigma k f g i).ker.ideal U₀).map gΓ ^ n :=
    map_pow (Ideal.mapHom gΓ) ((secLocalSigma k f g i).ker.ideal U₀) n
  have hku' : Ideal.map gΓ ((secLocalSigma k f g i).ker.ideal U₀) = Iu := hku
  have hkv' : Ideal.map gΓ ((secLocalDivUPow k f g i n).ker.ideal U₀) = Iun := hkv
  rw [hkv', e1, hku']
  exact (Ideal.span_singleton_pow _ n).symm

/-- Companion corollary: on `Spec T_i`, the local principal divisor ideal of `div(u^n)` also
equals `(I_{σ_local})^n` for `I_{σ_local} = (secLocalDivU k f g i).ker` (PR #76's `div(u)` on
`Spec T_i`), i.e. `(secLocalDivUPow).ker = (secLocalDivU).ker ^ n`. -/
theorem secLocalDivUPow_ker_eq_divU_ker_pow (k : Type) [CommRing k]
    (f g : MvPolynomial (Fin 3) k) (i : Fin 3) (n : ℕ) :
    (secLocalDivUPow k f g i n).ker = (secLocalDivU k f g i).ker ^ n := by
  rw [secLocalDivUPow_ker_eq_sigma_ker_pow, secLocalDivU_ker_eq]

/-! ## 5. Reduced residual structure `WeierstrassCY3DemarkingResidual2` and de-marking -/

/-- Reduced residual package on the genuine scheme threefold `X = weierstrassCY3 k hf hg` with
fibration `π = weierstrassPiP2 k 3 hf hg` and section range `σ = Set.range (weierstrassSigmaP2 k 3 hf hg).base`.
Data fields `N = weierstrassNSLattice` (`ℤ³`), `Div = ℕ`, `I = weierstrassNSPairing`,
`A = weierstrassAVec`, `sigCls = weierstrassSigClsVec`, `kB = weierstrassKBVec`,
`Dnef = weierstrassDnefVec`, `b = weierstrassBNum` (`= 2`), `h0 = weierstrassSigmaH0 k`,
`σd = weierstrassSigmaD`, `supp = weierstrassSigmaSupp k hf hg`,
`LinearlyEquivalent = weierstrassLinearlyEquivalent`, and `IsCurveX = weierstrassIsCurveX k hf hg`
are fixed to the proved model definitions. The 11 fields `hb, hA, hDnef_def, hF_curve,
hcurve_antisym, h0_zero, hLES, h0_pos, hlinSys_unique, hsupp_smul, hsupp_σd` are **not** fields
of this structure: they are supplied by theorems in `.toDemarkingCore`. Only the 9 genuinely
open fields for a general candidate second fibration `(π', σ')` remain. -/
structure WeierstrassCY3DemarkingResidual2 (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (B' : Type) where
  /-- Candidate second fibration `π' : X_{f,g} → B'`. -/
  π' : ↥(weierstrassCY3 k hf hg) → B'
  /-- Candidate second section `σ' ⊆ X_{f,g}`. -/
  σ' : Set ↥(weierstrassCY3 k hf hg)
  /-- Numerical class of `σ'` in `weierstrassNSLattice`. -/
  sigCls' : weierstrassNSLattice
  /-- `π'^*(-K_{B'})` numerical class in `weierstrassNSLattice`. -/
  kB' : weierstrassNSLattice
  /-- Numerical class of the `π'`-fibre over `b'`. -/
  fibreClass : B' → weierstrassNSLattice
  /-- Degree `(-K_B)·π_*(F'_{b'})` function. -/
  degC : B' → ℤ
  /-- Curve predicate on `B = ProjectiveSpace k (Fin 3)`. -/
  IsCurveB : Set ↥(ProjectiveSpace k (Fin 3)) → Prop
  /-- `A = sigCls' + b • kB'`. -/
  hA' : weierstrassAVec = sigCls' + weierstrassBNum • kB'
  /-- `σ'·F' = 1`. -/
  hsigF : ∀ b' : B', weierstrassNSPairing sigCls' (fibreClass b') = 1
  /-- `kB'·F' = 0`. -/
  hkBF' : ∀ b' : B', weierstrassNSPairing kB' (fibreClass b') = 0
  /-- `Dnef·F' ≥ 0`. -/
  hnef : ∀ b' : B', 0 ≤ weierstrassNSPairing weierstrassDnefVec (fibreClass b')
  /-- Projection formula `kB·F' = degC b'`. -/
  hproj : ∀ b' : B', weierstrassNSPairing weierstrassKBVec (fibreClass b') = degC b'
  /-- Degree bound on curve images. -/
  hdeg : ∀ b' : B', IsCurveB ((weierstrassPiP2 k 3 hf hg).base '' (π' ⁻¹' {b'})) → 3 ≤ degC b'
  /-- Non-curve image of a `π'`-fibre under `π` is a single point. -/
  himage_point : ∀ b' : B',
    ¬ IsCurveB ((weierstrassPiP2 k 3 hf hg).base '' (π' ⁻¹' {b'})) →
    ∃ p : ↥(ProjectiveSpace k (Fin 3)),
      (weierstrassPiP2 k 3 hf hg).base '' (π' ⁻¹' {b'}) = {p}
  /-- `σ'` is a section of `π'`. -/
  hsec' : π' '' σ' = Set.univ ∧ Set.InjOn π' σ'
  /-- Second member of `|mσ|` containing `σ'` when `σ' ≠ σ`. -/
  hsecond : ∀ r : ℕ, 1 ≤ r → σ' ≠ Set.range (weierstrassSigmaP2 k 3 hf hg).base →
    ∃ E : ℕ, weierstrassLinearlyEquivalent E (r • weierstrassSigmaD) ∧
      σ' ⊆ weierstrassSigmaSupp k hf hg E

/-- Assemble `DemarkingCore` on the genuine scheme threefold `weierstrassCY3 k hf hg` over
`B = ProjectiveSpace k (Fin 3)`, supplying all 11 discharged `Prop` fields from the proved
model theorems above (and `hsec`, `h0ω`, `h0ω_vanish` as in PR #76), with only the 9 remaining
`Prop` fields and 7 model data fields coming from `R`. -/
def WeierstrassCY3DemarkingResidual2.toDemarkingCore {k : Type} [Field k]
    {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18}
    {B' : Type}
    (R : WeierstrassCY3DemarkingResidual2 k hf hg B') :
    BirkarProblem6.StringTheory.DemarkingCore
      ↥(weierstrassCY3 k hf hg) ↥(ProjectiveSpace k (Fin 3)) B'
      weierstrassNSLattice ℕ where
  π := (weierstrassPiP2 k 3 hf hg).base
  π' := R.π'
  σ := Set.range (weierstrassSigmaP2 k 3 hf hg).base
  σ' := R.σ'
  I := weierstrassNSPairing
  A := weierstrassAVec
  sigCls := weierstrassSigClsVec
  sigCls' := R.sigCls'
  kB := weierstrassKBVec
  kB' := R.kB'
  Dnef := weierstrassDnefVec
  b := weierstrassBNum
  fibreClass := R.fibreClass
  degC := R.degC
  IsCurveB := R.IsCurveB
  IsCurveX := weierstrassIsCurveX k hf hg
  h0 := weierstrassSigmaH0 k
  h0ω := BirkarProblem6.Ports.p2H0ω k
  σd := weierstrassSigmaD
  supp := weierstrassSigmaSupp k hf hg
  LinearlyEquivalent := weierstrassLinearlyEquivalent
  hb := weierstrass_hb
  hA := rfl
  hA' := R.hA'
  hDnef_def := rfl
  hsigF := R.hsigF
  hkBF' := R.hkBF'
  hnef := R.hnef
  hproj := R.hproj
  hdeg := R.hdeg
  hF_curve := weierstrass_hF_curve k hf hg
  hcurve_antisym := weierstrass_hcurve_antisym k hf hg
  himage_point := R.himage_point
  hsec := weierstrass_hsecP2 k 3 hf hg
  hsec' := R.hsec'
  h0_zero := weierstrassSigmaH0_zero k
  hLES := weierstrassSigmaH0_hLES k
  h0ω_vanish := BirkarProblem6.Ports.weierstrass_fano_h0omega_vanish k
  h0_pos := weierstrassSigmaH0_pos k
  hlinSys_unique := weierstrassSigmaH0_hlinSys_unique k
  hsupp_smul := weierstrass_hsupp_smul k hf hg
  hsupp_σd := weierstrass_hsupp_sigmaD k hf hg
  hsecond := R.hsecond

/-- **De-marking theorem on the genuine scheme threefold with the reduced premise list:**
assuming only `R : WeierstrassCY3DemarkingResidual2 k hf hg B'` (9 `Prop` fields), the second
section equals the scheme zero section range and `π'` factors through a bijection `α : B ≃ B'`
with the scheme fibration `weierstrassPiP2`. -/
theorem weierstrass_cy3_demarking_of_residual2 {k : Type} [Field k]
    {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18}
    {B' : Type}
    (R : WeierstrassCY3DemarkingResidual2 k hf hg B') :
    R.σ' = Set.range (weierstrassSigmaP2 k 3 hf hg).base ∧
      ∃ α : ↥(ProjectiveSpace k (Fin 3)) ≃ B',
        R.π' = (α : ↥(ProjectiveSpace k (Fin 3)) → B') ∘ (weierstrassPiP2 k 3 hf hg).base :=
  BirkarProblem6.StringTheory.weierstrass_cy3_demarking_core R.toDemarkingCore

/-- **Diagonal self-candidate inhabitant of `WeierstrassCY3DemarkingResidual2`** on the genuine
scheme threefold: takes `B' = B`, `π' = π`, `σ' = σ` (both equal to the scheme fibration and
section range of `weierstrassPiP2`/`weierstrassSigmaP2`) and the model lattice values
`sigCls' = sigCls`, `kB' = kB`, `fibreClass = F`, `degC = 0`, `IsCurveB = Set.Nontrivial`.
All 9 `Prop` fields of `WeierstrassCY3DemarkingResidual2` are proved theorems here (so no
`Prop` hypothesis remains on `WeierstrassCY3DemarkingResidual2` itself for this instance). -/
def weierstrassCY3DemarkingResidual2Self (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    WeierstrassCY3DemarkingResidual2 k hf hg ↥(ProjectiveSpace k (Fin 3)) where
  π' := (weierstrassPiP2 k 3 hf hg).base
  σ' := Set.range (weierstrassSigmaP2 k 3 hf hg).base
  sigCls' := weierstrassSigClsVec
  kB' := weierstrassKBVec
  fibreClass := fun _ => weierstrassFibreVec
  degC := fun _ => 0
  IsCurveB := Set.Nontrivial
  hA' := rfl
  hsigF _ := weierstrass_I_sigF
  hkBF' _ := weierstrass_I_kBF
  hnef _ := weierstrass_hnef_zero_le
  hproj _ := weierstrass_I_kBF
  hdeg := weierstrass_hdeg_self k hf hg
  himage_point := weierstrass_himage_point_self k hf hg
  hsec' := weierstrass_hsecP2 k 3 hf hg
  hsecond := weierstrass_hsecond_self k hf hg

/-- Complete `DemarkingCore` on the genuine scheme threefold `weierstrassCY3 k hf hg` (with all
22 `Prop` fields proved by theorems, `h0` the pushforward `Module.finrank` model, `h0ω` the
sheaf-cohomological `Ports.p2H0ω`, `I` our nondegenerate pairing on `ℤ³`, and diagonal second
fibration data `π' = π`, `σ' = σ` — honest about `π' = π` in the model data, as in PR #62's
`demarkingCore2Full`). -/
def weierstrassDemarkingCoreFull (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    BirkarProblem6.StringTheory.DemarkingCore
      ↥(weierstrassCY3 k hf hg) ↥(ProjectiveSpace k (Fin 3)) ↥(ProjectiveSpace k (Fin 3))
      weierstrassNSLattice ℕ :=
  (weierstrassCY3DemarkingResidual2Self k hf hg).toDemarkingCore

/-- The `h0` field of `weierstrassDemarkingCoreFull` is literally `weierstrassSigmaH0 k` (`rfl`). -/
theorem weierstrassDemarkingCoreFull_h0_eq (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    (weierstrassDemarkingCoreFull k hf hg).h0 = weierstrassSigmaH0 k := rfl

/-- The `I` field of `weierstrassDemarkingCoreFull` is literally `weierstrassNSPairing` (`rfl`). -/
theorem weierstrassDemarkingCoreFull_I_eq (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    (weierstrassDemarkingCoreFull k hf hg).I = weierstrassNSPairing := rfl

/-- **Unconditional de-marking corollary on the genuine scheme threefold for the diagonal
self-fibration data** (`σ' = σ` and `π' = α ∘ π` with `α = Equiv.refl`), with zero `Prop`
hypotheses: all 22 `Prop` fields of `DemarkingCore` were proved by theorems on
`weierstrassCY3 k hf hg`. (As in `DemarkingCore2`, the second fibration in this unconditional
instance is chosen equal to `π`; the non-diagonal reduction is
`weierstrass_cy3_demarking_of_residual2`.) -/
theorem weierstrass_cy3_demarking_self (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    Set.range (weierstrassSigmaP2 k 3 hf hg).base =
        Set.range (weierstrassSigmaP2 k 3 hf hg).base ∧
      ∃ α : ↥(ProjectiveSpace k (Fin 3)) ≃ ↥(ProjectiveSpace k (Fin 3)),
        (weierstrassPiP2 k 3 hf hg).base =
          (α : ↥(ProjectiveSpace k (Fin 3)) → ↥(ProjectiveSpace k (Fin 3))) ∘
            (weierstrassPiP2 k 3 hf hg).base :=
  BirkarProblem6.StringTheory.weierstrass_cy3_demarking_core (weierstrassDemarkingCoreFull k hf hg)

end BirkarProblem6.StringTheory.WeierstrassScheme

end
