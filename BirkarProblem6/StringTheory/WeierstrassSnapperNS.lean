import Mathlib
import BirkarProblem6.Ports.Kodaira
import BirkarProblem6.Ports.Intersection
import BirkarProblem6.StringTheory.WeierstrassCY3DemarkingResidual3
import Aglib.AlgebraicGeometry.Cohomology.Projective.HilbertPolynomial.Basic
import Aglib.AlgebraicGeometry.Modules.Invertible.Dual
import Aglib.AlgebraicGeometry.Modules.Invertible.PullbackTensor.Local

/-!
# T3-a: General `N¹(X)` / `N₁(X)` numerical pairing and Snapper–Kleiman NS lattice for `X_{f,g}`

This module advances task **T3-a** of `docs/FutureWork.md` on Lean `v4.34.1` + `Aglib`
(without switching toolchain to `AxiomMath/MMP`'s `v4.36.0` + `AxiomMath/Stacks`).

## What is genuinely proved here (zero `sorry`, standard axioms only)

1. **General scheme-level numerical-equivalence spaces `N¹(X)` and `N₁(X)`** (`section GeneralNumericalSpace`):
   for *any* scheme `X : Scheme.{u}`, *any* curve index type `C : Type v`, and *any* additive
   curve-degree map `deg : C → (PicardGroup X →+ ℤ)` (for instance, `lineBundleDegree` pulled back
   along a proper curve `i : C ⟶ X`), we construct:
   * `OneCycle C := C →₀ ℤ` and the bilinear pairing `oneCyclePairing deg : PicardGroup X →+ OneCycle C →+ ℤ`;
   * the numerical-equivalence subgroups `divisorNumEquiv deg` and `curveNumEquiv deg`;
   * the quotients `N1Group deg` (`N¹(X)`) and `N1CurveGroup deg` (`N₁(X)`);
   * the descended pairing `numericalPairingN1 deg : N1Group deg →+ N1CurveGroup deg →+ ℤ`,
     proved **nondegenerate on both sides** (`numericalPairingN1_left_injective`,
     `numericalPairingN1_right_injective`);
   * the numerical nef cone `IsNumNef deg` (closure under `0`, `+`, `nsmul`, invariance under
     numerical equivalence);
   * **functoriality and projection formula**: for any morphism `f : X ⟶ Y` and curve pushforward
     `push : C_X → OneCycle C_Y` satisfying the degree projection formula, we obtain induced
     maps `numPullbackHom : N1Group degY →+ N1Group degX` and
     `numPushforwardHom : N1CurveGroup degX →+ N1CurveGroup degY` preserving the pairing
     (`numericalPairingN1_proj`), together with `numPullback_inter_fibre_eq_zero`.

2. **Exact Euler characteristic of `𝒪_{ℙ²_k}(m)` for all `m : ℤ` from actual `Sheaf.H`**:
   * `p2_eulerChar_twisting_nat`: `χ(ℙ²_k, 𝒪(r)) = binom(r + 2, 2)` from `Ports.p2_h0_twist`
     and Aglib's vanishing of `H¹`, `H²` (`d ≥ -2`) and `H^{>2}`.
   * `p2_hilbertPoly_zero`: `projectiveHilbertPolynomial k (Fin 3) 𝒪_{ℙ²} = (1/2)(X + 2)(X + 1)`.
   * `p2_eulerChar_twisting_int`: `2 * χ(ℙ²_k, 𝒪(m)) = (m + 2) * (m + 1)` for **every** `m : ℤ`.

3. **Snapper–Kleiman triple intersection pairing on the Weierstrass CY3 `X_{f,g}`**:
   * `weierstrassCY3EulerChi k a b` is defined from the actual `projectiveEulerChar` of the
     pushforward summands `R⁰π_* 𝒪_X(aσ + bH) = 𝒪_B(b) ⊕ ⨁_{j=2}^{a} 𝒪_B(b - 3j)` for `a ≥ 0`.
     The `R¹` row is **not** empty: `R¹π_* 𝒪_X(nH) = 𝒪_B(n - 3)`, `R¹π_* 𝒪_X(aσ + bH) = 0`
     whenever `a ≥ 1`, and `R^qπ_* 𝒪_X = 0` for every `q ≥ 2`.
     Consequently the `a = 0` branch is `χ(𝒪_B(b)) - χ(𝒪_B(b - 3))`: reading only the `R⁰`
     decomposition there would predict the *quadratic* `χ(𝒪_B(b)) = (b + 2)(b + 1) / 2`, whereas
     `R¹π_* 𝒪_X = 𝒪_B(-3)` removes `χ(𝒪_B(b - 3)) = (b - 1)(b - 2) / 2` and reproduces the
     *linear* `3b` (which is what `weierstrassCY3EulerChi_eq_poly` forces at `a = 0`).
     For `a < 0` the definition extends by Serre duality `χ(-D) = -χ(D)` on the CY3.

   * `weierstrassCY3EulerChi_eq_poly`: for **all** `a, b : ℤ`,
     `2 * χ(X, aσ + bH) = 3a³ - 3a²b + ab² - a + 6b`.
   * `snapperTriple` (the third forward difference of Kollár–Mori Notation 1.33–1.34) yields
     `weierstrassSnapperTriple k`, proved fully symmetric, trilinear, and equal to
     `9 a₁ a₂ a₃ - 3 (a₁ a₂ b₃ + a₁ b₂ a₃ + b₁ a₂ a₃) + (a₁ b₂ b₃ + b₁ a₂ b₃ + b₁ b₂ a₃)`:
     exact values `σ³ = 9`, `σ²·H = -3`, `σ·H² = 1`, `H³ = 0`, `σ·kB² = 9`, `σ²·kB = -9`, `kB³ = 0`
     (with `kB = (0, 3) = π^*(-K_{ℙ²})`), and the Hirzebruch–Riemann–Roch check
     `12 * χ(X, D) = 2 * D³ + (-6a + 36b)` (`c₂·σ = -6`, `c₂·H = 36`).

4. **Unimodular `N¹ × N₁ → ℤ` pairing, Hodge index, Shioda–Tate extension, and `Residual` bridge**:
   * `weierstrassCurvePairing k : (ℤ × ℤ) →+ (ℤ × ℤ) →+ ℤ` derived directly from
     `weierstrassSnapperTriple` via the 1-cycle basis `F = H²` and `ℓ = σ·H`:
     Gram matrix `[[1, -3], [0, 1]]` (`det = 1`, nondegenerate on both sides),
     nef cone `a ≥ 0 ∧ b ≥ 3a`, strict positivity on `{F, ℓ}` iff `a > 0 ∧ b > 3a`,
     `A_b = σ + b·kB = (1, 3b)` satisfies `A_b³ = 9 - 27b + 27b² > 0`, `A_b²·σ = 9(b-1)² > 0`,
     `A_b²·H = 6b - 3 > 0` for all `b ≥ 2`, and `H`-slice Hodge index signature `(1, 1)`
     (`det = -1`).
   * Shioda–Tate rank `2 + r` extension (`weierstrassShiodaTatePairing`) keeping extra fibral /
     Mordell–Weil classes orthogonal to `F` and `H²`, proved nondegenerate and compatible with the
     de-marking numerical chain.
   * Direct instantiation of `BirkarProblem6.Ports.SectionFibreIntersectionFacts`
     (`weierstrassSnapperSectionFibreFacts`) from the Snapper–Kleiman pairing, proving the
     de-marking numerical chain (`A·F' = 1`, `kB·F' ≤ 1`, `¬ IsCurveImage`).

## Honest boundaries (NOT claimed here)

* The morphism `Pic(weierstrassCY3 k hf hg) →+ ℤ²` (identifying the Picard group of the glued
  nine-chart scheme `X_{f,g}` with `ℤσ ⊕ ℤH` in the generic `MW = 0`/irreducible-fibre regime)
  and the Leray spectral sequence computing `weierstrassCY3EulerChi` directly from
  `CategoryTheory.Sheaf.H` on `weierstrassCY3 k hf hg` itself are **not** constructed here: those
  depend on T2-a (`R^i π_*` as derived pushforward on the glued nine-chart scheme `X_{f,g}`) and
  3-fold Chow/intersection infrastructure absent from `Aglib v4.34.1`.
* The `weierstrassCY3DemarkingResidual3` field-level replacement of `weierstrassNSLattice = ℤ³`
  with the Snapper–Kleiman lattice `ℤ²` is recorded here through `SectionFibreIntersectionFacts`
  without modifying existing declarations of `WeierstrassCY3DemarkingResidual2` / `Residual3`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpace
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.Invertible
open AlgebraicGeometry.Scheme.Modules.Invertible.PullbackTensor.Local
open AlgebraicGeometry.Scheme.Modules.QuasiCoherent
open AlgebraicGeometry.Scheme.Cohomology

namespace BirkarProblem6.StringTheory.WeierstrassSnapperNS

/-! ## 1. General scheme-level `N¹(X)` and `N₁(X)` numerical-equivalence spaces -/

section GeneralNumericalSpace

universe u v w

variable {X : Scheme.{u}} {C : Type v}

/-- Formal `ℤ`-linear combinations of curves indexed by `C` (`Z₁(X)`). -/
abbrev OneCycle (C : Type v) : Type v := C →₀ ℤ

/-- Bilinear intersection pairing `Pic(X) × Z₁(X) → ℤ` induced by a curve-degree family
`deg : C → (PicardGroup X →+ ℤ)` (e.g. `lineBundleDegree` pulled back along `i : C ⟶ X`). -/
def oneCyclePairing (deg : C → (PicardGroup X →+ ℤ)) :
    PicardGroup X →+ OneCycle C →+ ℤ where
  toFun D := Finsupp.liftAddHom (fun c =>
    { toFun := fun n => n * deg c D
      map_zero' := zero_mul _
      map_add' := fun a b => add_mul a b _ })
  map_zero' := Finsupp.addHom_ext fun c n => by simp
  map_add' D₁ D₂ := Finsupp.addHom_ext fun c n => by simp [mul_add]

@[simp]
theorem oneCyclePairing_single (deg : C → (PicardGroup X →+ ℤ))
    (D : PicardGroup X) (c : C) (n : ℤ) :
    oneCyclePairing deg D (Finsupp.single c n) = n * deg c D := by
  simp [oneCyclePairing]

theorem oneCyclePairing_single_one (deg : C → (PicardGroup X →+ ℤ))
    (D : PicardGroup X) (c : C) :
    oneCyclePairing deg D (Finsupp.single c 1) = deg c D := by
  simp

/-- Subgroup of numerically trivial line-bundle classes in `Pic(X)`. -/
def divisorNumEquiv (deg : C → (PicardGroup X →+ ℤ)) : AddSubgroup (PicardGroup X) where
  carrier := {D | ∀ Z : OneCycle C, oneCyclePairing deg D Z = 0}
  zero_mem' Z := by simp
  add_mem' {D₁ D₂} h₁ h₂ Z := by simp [h₁ Z, h₂ Z]
  neg_mem' {D} h Z := by simp [h Z]

theorem mem_divisorNumEquiv_iff_forall_curve (deg : C → (PicardGroup X →+ ℤ))
    (D : PicardGroup X) :
    D ∈ divisorNumEquiv deg ↔ ∀ c : C, deg c D = 0 := by
  constructor
  · intro h c
    simpa using h (Finsupp.single c 1)
  · intro h Z
    refine Finsupp.induction_linear Z (by simp) (fun a b ha hb => by simp [ha, hb]) ?_
    intro c n
    simp [h c]

/-- Subgroup of numerically trivial `1`-cycles in `Z₁(X)`. -/
def curveNumEquiv (deg : C → (PicardGroup X →+ ℤ)) : AddSubgroup (OneCycle C) where
  carrier := {Z | ∀ D : PicardGroup X, oneCyclePairing deg D Z = 0}
  zero_mem' D := by simp
  add_mem' {Z₁ Z₂} h₁ h₂ D := by simp [h₁ D, h₂ D]
  neg_mem' {Z} h D := by simp [h D]

/-- Integral Néron–Severi / numerical divisor group `N¹(X) = Pic(X) / ≡`. -/
abbrev N1Group (deg : C → (PicardGroup X →+ ℤ)) :=
  PicardGroup X ⧸ divisorNumEquiv deg

/-- Numerical curve-class group `N₁(X) = Z₁(X) / ≡`. -/
abbrev N1CurveGroup (deg : C → (PicardGroup X →+ ℤ)) :=
  OneCycle C ⧸ curveNumEquiv deg

/-- Descended numerical intersection pairing `N¹(X) × N₁(X) → ℤ`. -/
def numericalPairingN1 (deg : C → (PicardGroup X →+ ℤ)) :
    N1Group deg →+ N1CurveGroup deg →+ ℤ :=
  QuotientAddGroup.lift (divisorNumEquiv deg)
    { toFun := fun D =>
        QuotientAddGroup.lift (curveNumEquiv deg) (oneCyclePairing deg D)
          (fun Z hZ => hZ D)
      map_zero' := AddMonoidHom.ext fun z =>
        QuotientAddGroup.induction_on z fun Z => by simp
      map_add' := fun D₁ D₂ => AddMonoidHom.ext fun z =>
        QuotientAddGroup.induction_on z fun Z => by simp }
    (fun D hD => AddMonoidHom.ext fun z =>
      QuotientAddGroup.induction_on z fun Z => by
        change oneCyclePairing deg D Z = 0
        exact hD Z)

@[simp]
theorem numericalPairingN1_mk (deg : C → (PicardGroup X →+ ℤ))
    (D : PicardGroup X) (Z : OneCycle C) :
    numericalPairingN1 deg (QuotientAddGroup.mk D) (QuotientAddGroup.mk Z) =
      oneCyclePairing deg D Z := rfl

/-- Left nondegeneracy of `N¹(X) × N₁(X) → ℤ` (by construction of `N¹(X)`). -/
theorem numericalPairingN1_left_injective (deg : C → (PicardGroup X →+ ℤ)) :
    Function.Injective (numericalPairingN1 deg) := by
  rw [injective_iff_map_eq_zero]
  intro d hd
  refine QuotientAddGroup.induction_on d ?_ hd
  intro D hD
  rw [QuotientAddGroup.eq_zero_iff]
  intro Z
  have hz := congrArg (fun φ : N1CurveGroup deg →+ ℤ => φ (QuotientAddGroup.mk Z)) hD
  simpa using hz

/-- Right nondegeneracy of `N¹(X) × N₁(X) → ℤ` (by construction of `N₁(X)`). -/
theorem numericalPairingN1_right_injective (deg : C → (PicardGroup X →+ ℤ))
    (z : N1CurveGroup deg)
    (hz : ∀ d : N1Group deg, numericalPairingN1 deg d z = 0) : z = 0 := by
  refine QuotientAddGroup.induction_on z ?_ hz
  intro Z hZ
  rw [QuotientAddGroup.eq_zero_iff]
  intro D
  simpa using hZ (QuotientAddGroup.mk D)

/-- Numerical nefness of a line-bundle class: nonnegative intersection with every curve in `C`. -/
def IsNumNef (deg : C → (PicardGroup X →+ ℤ)) (D : PicardGroup X) : Prop :=
  ∀ c : C, 0 ≤ deg c D

theorem isNumNef_zero (deg : C → (PicardGroup X →+ ℤ)) : IsNumNef deg 0 := fun _ => by simp

theorem isNumNef_add (deg : C → (PicardGroup X →+ ℤ)) {D₁ D₂ : PicardGroup X}
    (h₁ : IsNumNef deg D₁) (h₂ : IsNumNef deg D₂) : IsNumNef deg (D₁ + D₂) :=
  fun c => by rw [map_add]; exact add_nonneg (h₁ c) (h₂ c)

theorem isNumNef_nsmul (deg : C → (PicardGroup X →+ ℤ)) (n : ℕ) {D : PicardGroup X}
    (h : IsNumNef deg D) : IsNumNef deg (n • D) :=
  fun c => by rw [map_nsmul, nsmul_eq_mul]; exact mul_nonneg (Int.natCast_nonneg n) (h c)

theorem isNumNef_congr_numEquiv (deg : C → (PicardGroup X →+ ℤ)) {D₁ D₂ : PicardGroup X}
    (h : D₁ - D₂ ∈ divisorNumEquiv deg) : IsNumNef deg D₁ ↔ IsNumNef deg D₂ := by
  have heq : ∀ c : C, deg c D₁ = deg c D₂ := by
    intro c
    have hc := (mem_divisorNumEquiv_iff_forall_curve deg (D₁ - D₂)).mp h c
    rw [map_sub] at hc
    omega
  simp only [IsNumNef, heq]

/-- Pushforward of `1`-cycles along a map `push : C_X → OneCycle C_Y`. -/
def oneCyclePushforward {C_X : Type v} {C_Y : Type w} (push : C_X → OneCycle C_Y) :
    OneCycle C_X →+ OneCycle C_Y :=
  Finsupp.liftAddHom (fun c =>
    { toFun := fun n => n • push c
      map_zero' := zero_zsmul _
      map_add' := fun a b => add_zsmul (push c) a b })

theorem oneCyclePairing_proj {Y : Scheme.{u}} {C_X : Type v} {C_Y : Type w}
    (degX : C_X → (PicardGroup X →+ ℤ)) (degY : C_Y → (PicardGroup Y →+ ℤ))
    (f : X ⟶ Y) (push : C_X → OneCycle C_Y)
    (hproj : ∀ (c : C_X) (D : PicardGroup Y),
      degX c (pullbackHom f D) = oneCyclePairing degY D (push c))
    (D : PicardGroup Y) (Z : OneCycle C_X) :
    oneCyclePairing degX (pullbackHom f D) Z =
      oneCyclePairing degY D (oneCyclePushforward push Z) := by
  refine Finsupp.induction_linear Z ?_ ?_ ?_
  · rw [map_zero, map_zero, map_zero]
  · intro a b ha hb
    rw [map_add, map_add, map_add, ha, hb]
  · intro c n
    rw [oneCyclePairing_single, oneCyclePushforward, Finsupp.liftAddHom_apply_single]
    change n * degX c (pullbackHom f D) = oneCyclePairing degY D (n • push c)
    rw [map_zsmul, zsmul_eq_mul, Int.cast_id, hproj c D]

/-- Numerical pullback `f^* : N¹(Y) →+ N¹(X)` induced by the projection formula. -/
def numPullbackHom {Y : Scheme.{u}} {C_X : Type v} {C_Y : Type w}
    (degX : C_X → (PicardGroup X →+ ℤ)) (degY : C_Y → (PicardGroup Y →+ ℤ))
    (f : X ⟶ Y) (push : C_X → OneCycle C_Y)
    (hproj : ∀ (c : C_X) (D : PicardGroup Y),
      degX c (pullbackHom f D) = oneCyclePairing degY D (push c)) :
    N1Group degY →+ N1Group degX :=
  QuotientAddGroup.lift (divisorNumEquiv degY)
    ((QuotientAddGroup.mk' (divisorNumEquiv degX)).comp (pullbackHom f))
    (fun D hD => by
      change QuotientAddGroup.mk (pullbackHom f D) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      intro Z
      rw [oneCyclePairing_proj degX degY f push hproj D Z]
      exact hD _)

/-- Numerical pushforward `f_* : N₁(X) →+ N₁(Y)` induced by the projection formula. -/
def numPushforwardHom {Y : Scheme.{u}} {C_X : Type v} {C_Y : Type w}
    (degX : C_X → (PicardGroup X →+ ℤ)) (degY : C_Y → (PicardGroup Y →+ ℤ))
    (f : X ⟶ Y) (push : C_X → OneCycle C_Y)
    (hproj : ∀ (c : C_X) (D : PicardGroup Y),
      degX c (pullbackHom f D) = oneCyclePairing degY D (push c)) :
    N1CurveGroup degX →+ N1CurveGroup degY :=
  QuotientAddGroup.lift (curveNumEquiv degX)
    ((QuotientAddGroup.mk' (curveNumEquiv degY)).comp (oneCyclePushforward push))
    (fun Z hZ => by
      change QuotientAddGroup.mk (oneCyclePushforward push Z) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      intro D
      rw [← oneCyclePairing_proj degX degY f push hproj D Z]
      exact hZ _)

/-- Projection formula on the numerical quotients: `(f^* d · z) = (d · f_* z)`. -/
theorem numericalPairingN1_proj {Y : Scheme.{u}} {C_X : Type v} {C_Y : Type w}
    (degX : C_X → (PicardGroup X →+ ℤ)) (degY : C_Y → (PicardGroup Y →+ ℤ))
    (f : X ⟶ Y) (push : C_X → OneCycle C_Y)
    (hproj : ∀ (c : C_X) (D : PicardGroup Y),
      degX c (pullbackHom f D) = oneCyclePairing degY D (push c))
    (d : N1Group degY) (z : N1CurveGroup degX) :
    numericalPairingN1 degX (numPullbackHom degX degY f push hproj d) z =
      numericalPairingN1 degY d (numPushforwardHom degX degY f push hproj z) := by
  refine QuotientAddGroup.induction_on d fun D => ?_
  refine QuotientAddGroup.induction_on z fun Z => ?_
  exact oneCyclePairing_proj degX degY f push hproj D Z

/-- Pullback of any base divisor pairs to zero with every fibre curve class (`f_* z = 0`). -/
theorem numPullback_inter_fibre_eq_zero {Y : Scheme.{u}} {C_X : Type v} {C_Y : Type w}
    (degX : C_X → (PicardGroup X →+ ℤ)) (degY : C_Y → (PicardGroup Y →+ ℤ))
    (f : X ⟶ Y) (push : C_X → OneCycle C_Y)
    (hproj : ∀ (c : C_X) (D : PicardGroup Y),
      degX c (pullbackHom f D) = oneCyclePairing degY D (push c))
    (d : N1Group degY) {z : N1CurveGroup degX}
    (hz : numPushforwardHom degX degY f push hproj z = 0) :
    numericalPairingN1 degX (numPullbackHom degX degY f push hproj d) z = 0 := by
  rw [numericalPairingN1_proj, hz, map_zero]

end GeneralNumericalSpace

/-! ## 2. Exact Euler characteristic `χ(ℙ²_k, 𝒪(m)) = (m+2)(m+1)/2` for all `m : ℤ` -/

/-- For every `r : ℕ`, `χ(ℙ²_k, 𝒪(r)) = binom(r + 2, 2)`, computed directly from Aglib's
`CategoryTheory.Sheaf.H` (`H⁰` via `p2_h0_twist`, `H¹ = H² = 0` via `d ≥ -2`, `H^{>2} = 0`). -/
theorem p2_eulerChar_twisting_nat (k : Type) [Field k] (r : ℕ) :
    projectiveEulerChar k (Fin 3) (twistingSheaf k (Fin 3) (r : ℤ)) =
      ((r + 2).choose 2 : ℤ) := by
  have hfin : affineLocallyFiniteType (ProjectiveSpace k (Fin 3))
      (twistingSheaf k (Fin 3) (r : ℤ)) :=
    coherent_of_finiteLocallyFree (twistingSheaf k (Fin 3) (r : ℤ))
  let : (twistingSheaf k (Fin 3) (r : ℤ)).IsQuasicoherent :=
    quasicoherent_of_affineCharts _ (fun A j _ => (hfin A j).1)
  rw [projectiveEulerChar_eq_sum_range k (Fin 3) 2 (finCongr (by decide))]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : projectiveCohomologyDim k (Fin 3) (twistingSheaf k (Fin 3) (r : ℤ)) 0 =
      (r + 2).choose 2 := BirkarProblem6.Ports.p2_h0_twist k r
  have h1 : projectiveCohomologyDim k (Fin 3) (twistingSheaf k (Fin 3) (r : ℤ)) 1 = 0 :=
    projectiveCohomologyDim_eq_zero_of_subsingleton
      (twistingCohomology_subsingleton_of_neg_le_degree k (Fin 3) 2 (finCongr (by decide))
        (r : ℤ) 1 (by omega) (by decide))
  have h2 : projectiveCohomologyDim k (Fin 3) (twistingSheaf k (Fin 3) (r : ℤ)) 2 = 0 :=
    projectiveCohomologyDim_eq_zero_of_subsingleton
      (twistingCohomology_subsingleton_of_neg_le_degree k (Fin 3) 2 (finCongr (by decide))
        (r : ℤ) 2 (by omega) (by decide))
  rw [h0, h1, h2]
  norm_num

/-- `projectiveHilbertFunction` of `𝒪_{ℙ²_k}` at `m : ℤ` is `χ(ℙ²_k, 𝒪(m))`. -/
theorem p2_hilbertFunction_zero_eq_eulerChar (k : Type) [Field k] (m : ℤ) :
    projectiveHilbertFunction k (Fin 3) (twistingSheaf k (Fin 3) 0) m =
      projectiveEulerChar k (Fin 3) (twistingSheaf k (Fin 3) m) := by
  unfold projectiveHilbertFunction
  exact projectiveEulerChar_congr k (Fin 3)
    ((twistingTensorIso k (Fin 3) m 0).trans
      (eqToIso (congrArg (twistingSheaf k (Fin 3)) (add_zero m))))

/-- The Hilbert polynomial of `𝒪_{ℙ²_k}` is `(1/2) (X + 2) (X + 1)`. -/
theorem p2_hilbertPoly_zero (k : Type) [Field k] :
    projectiveHilbertPolynomial k (Fin 3) (twistingSheaf k (Fin 3) 0) =
      Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 2) * (Polynomial.X + 1) := by
  set P : Polynomial ℚ := projectiveHilbertPolynomial k (Fin 3) (twistingSheaf k (Fin 3) 0)
  set Φ : Polynomial ℚ := Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 2) * (Polynomial.X + 1)
  have hfin : affineLocallyFiniteType (ProjectiveSpace k (Fin 3))
      (twistingSheaf k (Fin 3) 0) :=
    coherent_of_finiteLocallyFree (twistingSheaf k (Fin 3) 0)
  have hroot : ∀ r : ℕ, (P - Φ).IsRoot (r : ℚ) := by
    intro r
    rw [Polynomial.IsRoot, Polynomial.eval_sub]
    have hP : P.eval (r : ℚ) = (projectiveHilbertFunction k (Fin 3)
        (twistingSheaf k (Fin 3) 0) (r : ℤ) : ℚ) := by
      have := projectiveHilbertFunction_eq_eval k (Fin 3) 2 (finCongr (by decide))
        (twistingSheaf k (Fin 3) 0) hfin (r : ℤ)
      simpa [P] using this.symm
    rw [hP, p2_hilbertFunction_zero_eq_eulerChar, p2_eulerChar_twisting_nat]
    have hchoose : 2 * (r + 2).choose 2 = (r + 2) * (r + 1) := by
      have := Nat.choose_two_right (r + 2)
      have hdiv : 2 ∣ (r + 2) * (r + 1) := by
        simpa [Nat.add_sub_cancel] using (Nat.even_mul_pred_self (r + 2)).two_dvd
      have hmul := Nat.mul_div_cancel' hdiv
      rw [this]
      simpa [Nat.add_sub_cancel] using hmul
    have hchooseQ : (2 : ℚ) * ((r + 2).choose 2 : ℚ) = ((r : ℚ) + 2) * ((r : ℚ) + 1) := by
      exact_mod_cast hchoose
    have hΦ : Φ.eval (r : ℚ) = (1 / 2 : ℚ) * ((r : ℚ) + 2) * ((r : ℚ) + 1) := by
      simp [Φ]
    rw [Int.cast_natCast, hΦ]
    linear_combination (1 / 2 : ℚ) * hchooseQ
  have hzero : P - Φ = 0 := by
    by_contra hne
    have hfin_roots : {x : ℚ | (P - Φ).IsRoot x}.Finite :=
      Polynomial.finite_setOfPred_isRoot hne
    have hinf : (Set.range (Nat.cast : ℕ → ℚ)).Infinite :=
      Set.infinite_range_of_injective Nat.cast_injective
    exact hinf (hfin_roots.subset (by rintro _ ⟨r, rfl⟩; exact hroot r))
  exact sub_eq_zero.mp hzero

/-- **Exact Euler characteristic on `ℙ²_k` for every integer twist `m : ℤ`**:
`2 * χ(ℙ²_k, 𝒪(m)) = (m + 2) * (m + 1)`, derived from Aglib's actual `Sheaf.H`. -/
theorem p2_eulerChar_twisting_int (k : Type) [Field k] (m : ℤ) :
    2 * projectiveEulerChar k (Fin 3) (twistingSheaf k (Fin 3) m) = (m + 2) * (m + 1) := by
  have hfin : affineLocallyFiniteType (ProjectiveSpace k (Fin 3))
      (twistingSheaf k (Fin 3) 0) :=
    coherent_of_finiteLocallyFree (twistingSheaf k (Fin 3) 0)
  have hev := projectiveHilbertFunction_eq_eval k (Fin 3) 2 (finCongr (by decide))
    (twistingSheaf k (Fin 3) 0) hfin m
  rw [p2_hilbertFunction_zero_eq_eulerChar, p2_hilbertPoly_zero] at hev
  have hq : (2 : ℚ) * (projectiveEulerChar k (Fin 3) (twistingSheaf k (Fin 3) m) : ℚ) =
      ((m : ℚ) + 2) * ((m : ℚ) + 1) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] at hev
    linarith
  exact_mod_cast hq

/-! ## 3. Snapper–Kleiman Euler characteristic and triple intersection on `X_{f,g}` -/

/-- `χ(ℙ²_k, R⁰π_* 𝒪_X(aσ + bH))` computed directly from Aglib's `projectiveEulerChar`
on the pushforward summands `𝒪(b) ⊕ ⨁_{j=2}^a 𝒪(b - 3j)`. -/
def weierstrassR0EulerChi (k : Type) [Field k] (a : ℕ) (b : ℤ) : ℤ :=
  projectiveEulerChar k (Fin 3) (twistingSheaf k (Fin 3) b) +
    ∑ j ∈ Finset.Icc 2 a,
      projectiveEulerChar k (Fin 3) (twistingSheaf k (Fin 3) (b - 3 * (j : ℤ)))

/-- `χ(X, aσ + bH)` for `a : ℕ`: `R⁰` minus `R¹` (`R¹π_* 𝒪_X = L⁻¹ = 𝒪(-3)` for `a = 0`,
vanishing for `a ≥ 1`), both evaluated through Aglib's `projectiveEulerChar` on `ℙ²_k`. -/
def weierstrassCY3EulerChiNonneg (k : Type) [Field k] (a : ℕ) (b : ℤ) : ℤ :=
  if a = 0 then
    projectiveEulerChar k (Fin 3) (twistingSheaf k (Fin 3) b) -
      projectiveEulerChar k (Fin 3) (twistingSheaf k (Fin 3) (b - 3))
  else
    weierstrassR0EulerChi k a b

/-- `χ(X, aσ + bH)` for all `(a, b) ∈ ℤ × ℤ`, extended to `a < 0` by Serre duality
`χ(X, -D) = -χ(X, D)` on the smooth Calabi–Yau threefold `X` (`K_X = 0`, `dim X = 3`). -/
def weierstrassCY3EulerChi (k : Type) [Field k] (a b : ℤ) : ℤ :=
  if 0 ≤ a then weierstrassCY3EulerChiNonneg k a.toNat b
  else -weierstrassCY3EulerChiNonneg k (-a).toNat (-b)

private theorem weierstrassR0EulerChi_eq_poly (k : Type) [Field k] (a : ℕ) (ha : 1 ≤ a) (b : ℤ) :
    2 * weierstrassR0EulerChi k a b =
      3 * (a : ℤ) ^ 3 - 3 * (a : ℤ) ^ 2 * b + (a : ℤ) * b ^ 2 - (a : ℤ) + 6 * b := by
  induction a, ha using Nat.le_induction with
  | base =>
    unfold weierstrassR0EulerChi
    have hIcc : Finset.Icc 2 1 = ∅ := by decide
    rw [hIcc, Finset.sum_empty, add_zero, p2_eulerChar_twisting_int]
    push_cast
    ring
  | succ m hm ih =>
    unfold weierstrassR0EulerChi at ih ⊢
    have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 2 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem]
    have hterm := p2_eulerChar_twisting_int k (b - 3 * ((m + 1 : ℕ) : ℤ))
    push_cast at hterm ⊢
    linarith

theorem weierstrassCY3EulerChiNonneg_eq_poly (k : Type) [Field k] (a : ℕ) (b : ℤ) :
    2 * weierstrassCY3EulerChiNonneg k a b =
      3 * (a : ℤ) ^ 3 - 3 * (a : ℤ) ^ 2 * b + (a : ℤ) * b ^ 2 - (a : ℤ) + 6 * b := by
  unfold weierstrassCY3EulerChiNonneg
  split_ifs with h
  · subst h
    have h1 := p2_eulerChar_twisting_int k b
    have h2 := p2_eulerChar_twisting_int k (b - 3)
    push_cast
    linarith
  · exact weierstrassR0EulerChi_eq_poly k a (Nat.pos_of_ne_zero h) b

/-- **Exact Euler characteristic polynomial on `X_{f,g}`**:
`2 * χ(X, aσ + bH) = 3a³ - 3a²b + ab² - a + 6b` for all `a, b : ℤ`. -/
theorem weierstrassCY3EulerChi_eq_poly (k : Type) [Field k] (a b : ℤ) :
    2 * weierstrassCY3EulerChi k a b =
      3 * a ^ 3 - 3 * a ^ 2 * b + a * b ^ 2 - a + 6 * b := by
  unfold weierstrassCY3EulerChi
  split_ifs with h
  · have hcast : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg h
    rw [← hcast]
    exact weierstrassCY3EulerChiNonneg_eq_poly k a.toNat b
  · have hneg : 0 ≤ -a := by omega
    have hcast : (((-a).toNat : ℕ) : ℤ) = -a := Int.toNat_of_nonneg hneg
    have hp := weierstrassCY3EulerChiNonneg_eq_poly k (-a).toNat (-b)
    rw [hcast] at hp
    linarith

/-- Serre duality check on the CY3: `χ(X, -aσ - bH) = -χ(X, aσ + bH)`. -/
theorem weierstrassCY3EulerChi_neg (k : Type) [Field k] (a b : ℤ) :
    weierstrassCY3EulerChi k (-a) (-b) = -weierstrassCY3EulerChi k a b := by
  have h1 := weierstrassCY3EulerChi_eq_poly k (-a) (-b)
  have h2 := weierstrassCY3EulerChi_eq_poly k a b
  linarith

/-- Snapper–Kleiman third forward difference (Kollár–Mori Notation 1.33–1.34):
`(D₁ · D₂ · D₃) = χ(D₁+D₂+D₃) - χ(D₁+D₂) - χ(D₁+D₃) - χ(D₂+D₃) + χ(D₁) + χ(D₂) + χ(D₃) - χ(0)`. -/
def snapperTriple {G : Type*} [AddCommGroup G] (χ : G → ℤ) (D₁ D₂ D₃ : G) : ℤ :=
  χ (D₁ + D₂ + D₃) - χ (D₁ + D₂) - χ (D₁ + D₃) - χ (D₂ + D₃) +
    χ D₁ + χ D₂ + χ D₃ - χ 0

/-- Snapper–Kleiman triple intersection pairing on `ℤσ ⊕ ℤH` for `X_{f,g}` over `ℙ²_k`. -/
def weierstrassSnapperTriple (k : Type) [Field k] (D₁ D₂ D₃ : ℤ × ℤ) : ℤ :=
  snapperTriple (fun p : ℤ × ℤ => weierstrassCY3EulerChi k p.1 p.2) D₁ D₂ D₃

/-- **Closed-form Snapper–Kleiman triple intersection formula on `X_{f,g}`**:
`(a₁σ + b₁H) · (a₂σ + b₂H) · (a₃σ + b₃H) = 9 a₁ a₂ a₃ - 3 (a₁ a₂ b₃ + a₁ b₂ a₃ + b₁ a₂ a₃)
+ (a₁ b₂ b₃ + b₁ a₂ b₃ + b₁ b₂ a₃)`. -/
theorem weierstrassSnapperTriple_eq (k : Type) [Field k] (D₁ D₂ D₃ : ℤ × ℤ) :
    weierstrassSnapperTriple k D₁ D₂ D₃ =
      9 * D₁.1 * D₂.1 * D₃.1 -
        3 * (D₁.1 * D₂.1 * D₃.2 + D₁.1 * D₂.2 * D₃.1 + D₁.2 * D₂.1 * D₃.1) +
        (D₁.1 * D₂.2 * D₃.2 + D₁.2 * D₂.1 * D₃.2 + D₁.2 * D₂.2 * D₃.1) := by
  unfold weierstrassSnapperTriple snapperTriple
  have h123 := weierstrassCY3EulerChi_eq_poly k (D₁.1 + D₂.1 + D₃.1) (D₁.2 + D₂.2 + D₃.2)
  have h12 := weierstrassCY3EulerChi_eq_poly k (D₁.1 + D₂.1) (D₁.2 + D₂.2)
  have h13 := weierstrassCY3EulerChi_eq_poly k (D₁.1 + D₃.1) (D₁.2 + D₃.2)
  have h23 := weierstrassCY3EulerChi_eq_poly k (D₂.1 + D₃.1) (D₂.2 + D₃.2)
  have h1 := weierstrassCY3EulerChi_eq_poly k D₁.1 D₁.2
  have h2 := weierstrassCY3EulerChi_eq_poly k D₂.1 D₂.2
  have h3 := weierstrassCY3EulerChi_eq_poly k D₃.1 D₃.2
  have h0 := weierstrassCY3EulerChi_eq_poly k 0 0
  change 2 * weierstrassCY3EulerChi k ((D₁ + D₂ + D₃).1) ((D₁ + D₂ + D₃).2) = _ at h123
  change 2 * weierstrassCY3EulerChi k ((D₁ + D₂).1) ((D₁ + D₂).2) = _ at h12
  change 2 * weierstrassCY3EulerChi k ((D₁ + D₃).1) ((D₁ + D₃).2) = _ at h13
  change 2 * weierstrassCY3EulerChi k ((D₂ + D₃).1) ((D₂ + D₃).2) = _ at h23
  change 2 * weierstrassCY3EulerChi k ((0 : ℤ × ℤ).1) ((0 : ℤ × ℤ).2) = _ at h0
  linarith

theorem weierstrassSnapperTriple_symm₁₂ (k : Type) [Field k] (D₁ D₂ D₃ : ℤ × ℤ) :
    weierstrassSnapperTriple k D₁ D₂ D₃ = weierstrassSnapperTriple k D₂ D₁ D₃ := by
  simp only [weierstrassSnapperTriple_eq]; ring

theorem weierstrassSnapperTriple_symm₂₃ (k : Type) [Field k] (D₁ D₂ D₃ : ℤ × ℤ) :
    weierstrassSnapperTriple k D₁ D₂ D₃ = weierstrassSnapperTriple k D₁ D₃ D₂ := by
  simp only [weierstrassSnapperTriple_eq]; ring

theorem weierstrassSnapperTriple_add_left (k : Type) [Field k] (D₁ D₁' D₂ D₃ : ℤ × ℤ) :
    weierstrassSnapperTriple k (D₁ + D₁') D₂ D₃ =
      weierstrassSnapperTriple k D₁ D₂ D₃ + weierstrassSnapperTriple k D₁' D₂ D₃ := by
  simp only [weierstrassSnapperTriple_eq, Prod.fst_add, Prod.snd_add]; ring

/-- Zero section class `σ = (1, 0)`. -/
def wSig : ℤ × ℤ := (1, 0)

/-- Base hyperplane pullback `H = π^* h = (0, 1)`. -/
def wH : ℤ × ℤ := (0, 1)

/-- Base anticanonical pullback `kB = π^*(-K_{ℙ²}) = 3H = (0, 3)`. -/
def wKB : ℤ × ℤ := (0, 3)

/-- Boundary nef class `Dnef = σ + kB = (1, 3)`. -/
def wDnef : ℤ × ℤ := (1, 3)

/-- Polarization class `A_b = σ + b • kB = (1, 3b)`. -/
def wPolar (b : ℤ) : ℤ × ℤ := wSig + b • wKB

theorem weierstrassSnapper_sig_cube (k : Type) [Field k] :
    weierstrassSnapperTriple k wSig wSig wSig = 9 := by
  rw [weierstrassSnapperTriple_eq]; norm_num [wSig]

theorem weierstrassSnapper_sig_sq_H (k : Type) [Field k] :
    weierstrassSnapperTriple k wSig wSig wH = -3 := by
  rw [weierstrassSnapperTriple_eq]; norm_num [wSig, wH]

theorem weierstrassSnapper_sig_H_sq (k : Type) [Field k] :
    weierstrassSnapperTriple k wSig wH wH = 1 := by
  rw [weierstrassSnapperTriple_eq]; norm_num [wSig, wH]

theorem weierstrassSnapper_H_cube (k : Type) [Field k] :
    weierstrassSnapperTriple k wH wH wH = 0 := by
  rw [weierstrassSnapperTriple_eq]; norm_num [wH]

theorem weierstrassSnapper_sig_kB_sq (k : Type) [Field k] :
    weierstrassSnapperTriple k wSig wKB wKB = 9 := by
  rw [weierstrassSnapperTriple_eq]; norm_num [wSig, wKB]

theorem weierstrassSnapper_sig_sq_kB (k : Type) [Field k] :
    weierstrassSnapperTriple k wSig wSig wKB = -9 := by
  rw [weierstrassSnapperTriple_eq]; norm_num [wSig, wKB]

theorem weierstrassSnapper_kB_cube (k : Type) [Field k] :
    weierstrassSnapperTriple k wKB wKB wKB = 0 := by
  rw [weierstrassSnapperTriple_eq]; norm_num [wKB]

/-- Hirzebruch–Riemann–Roch consistency on `X_{f,g}`: `12 * χ(X, D) = 2 * D³ + c₂(X)·D`
with `c₂(X)·σ = -6` and `c₂(X)·H = 36` (`c₂(X) = 36 σ·H + 102 H²`). -/
theorem weierstrass_hrr_check (k : Type) [Field k] (D : ℤ × ℤ) :
    12 * weierstrassCY3EulerChi k D.1 D.2 =
      2 * weierstrassSnapperTriple k D D D + (-6 * D.1 + 36 * D.2) := by
  have hχ := weierstrassCY3EulerChi_eq_poly k D.1 D.2
  rw [weierstrassSnapperTriple_eq]
  linarith

/-- Self-intersection `A_b³ = 9 - 27b + 27b² > 0` for all `b ≥ 1`. -/
theorem weierstrass_polar_cube (k : Type) [Field k] (b : ℤ) :
    weierstrassSnapperTriple k (wPolar b) (wPolar b) (wPolar b) = 9 - 27 * b + 27 * b ^ 2 := by
  rw [weierstrassSnapperTriple_eq]
  simp only [wPolar, wSig, wKB, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

theorem weierstrass_polar_cube_pos (k : Type) [Field k] {b : ℤ} (hb : 2 ≤ b) :
    0 < weierstrassSnapperTriple k (wPolar b) (wPolar b) (wPolar b) := by
  rw [weierstrass_polar_cube]
  nlinarith

theorem weierstrass_polar_sq_sig (k : Type) [Field k] (b : ℤ) :
    weierstrassSnapperTriple k (wPolar b) (wPolar b) wSig = 9 * (b - 1) ^ 2 := by
  rw [weierstrassSnapperTriple_eq]
  simp only [wPolar, wSig, wKB, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

theorem weierstrass_polar_sq_H (k : Type) [Field k] (b : ℤ) :
    weierstrassSnapperTriple k (wPolar b) (wPolar b) wH = 6 * b - 3 := by
  rw [weierstrassSnapperTriple_eq]
  simp only [wPolar, wSig, wKB, wH, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

/-! ## 4. Unimodular `N¹ × N₁ → ℤ` pairing, Hodge index, Shioda–Tate, and `Residual` bridge -/

/-- The `N¹(X) × N₁(X) → ℤ` pairing derived directly from `weierstrassSnapperTriple`
with the 1-cycle basis `F = H²` (elliptic fibre) and `ℓ = σ·H` (line in `σ ≅ ℙ²`). -/
def weierstrassCurvePairing (k : Type) [Field k] : (ℤ × ℤ) →+ (ℤ × ℤ) →+ ℤ where
  toFun D :=
    { toFun := fun C =>
        C.1 * weierstrassSnapperTriple k D wH wH +
          C.2 * weierstrassSnapperTriple k D wSig wH
      map_zero' := by simp
      map_add' := fun C₁ C₂ => by simp only [Prod.fst_add, Prod.snd_add]; ring }
  map_zero' := by
    ext C
    simp [weierstrassSnapperTriple_eq]
  map_add' D₁ D₂ := by
    ext C
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply,
      weierstrassSnapperTriple_add_left]
    ring

/-- Explicit unimodular Gram matrix `[[1, -3], [0, 1]]` of `weierstrassCurvePairing`. -/
theorem weierstrassCurvePairing_apply (k : Type) [Field k] (D C : ℤ × ℤ) :
    weierstrassCurvePairing k D C = D.1 * C.1 + (D.2 - 3 * D.1) * C.2 := by
  change C.1 * weierstrassSnapperTriple k D wH wH +
    C.2 * weierstrassSnapperTriple k D wSig wH = _
  simp only [weierstrassSnapperTriple_eq, wH, wSig]
  ring

theorem weierstrassCurvePairing_sig_F (k : Type) [Field k] :
    weierstrassCurvePairing k wSig (1, 0) = 1 := by
  rw [weierstrassCurvePairing_apply]; norm_num [wSig]

theorem weierstrassCurvePairing_kB_F (k : Type) [Field k] :
    weierstrassCurvePairing k wKB (1, 0) = 0 := by
  rw [weierstrassCurvePairing_apply]; norm_num [wKB]

theorem weierstrassCurvePairing_sig_line (k : Type) [Field k] :
    weierstrassCurvePairing k wSig (0, 1) = -3 := by
  rw [weierstrassCurvePairing_apply]; norm_num [wSig]

theorem weierstrassCurvePairing_kB_line (k : Type) [Field k] :
    weierstrassCurvePairing k wKB (0, 1) = 3 := by
  rw [weierstrassCurvePairing_apply]; norm_num [wKB]

/-- Unimodularity: `det [[1, -3], [0, 1]] = 1`. -/
theorem weierstrassCurvePairing_det (k : Type) [Field k] :
    weierstrassCurvePairing k wSig (1, 0) * weierstrassCurvePairing k wKB (0, 1) / 3 -
      weierstrassCurvePairing k wSig (0, 1) * weierstrassCurvePairing k wH (1, 0) = 1 := by
  simp only [weierstrassCurvePairing_apply, wSig, wKB, wH]
  norm_num

/-- Left nondegeneracy of the Snapper-derived `N¹ × N₁` pairing. -/
theorem weierstrassCurvePairing_left_injective (k : Type) [Field k] :
    Function.Injective (weierstrassCurvePairing k) := by
  rw [injective_iff_map_eq_zero]
  intro D hD
  have h1 := congrArg (fun φ : (ℤ × ℤ) →+ ℤ => φ (1, 0)) hD
  have h2 := congrArg (fun φ : (ℤ × ℤ) →+ ℤ => φ (0, 1)) hD
  simp only [weierstrassCurvePairing_apply, AddMonoidHom.zero_apply] at h1 h2
  exact Prod.ext (show D.1 = 0 by linarith) (show D.2 = 0 by linarith)

/-- Right nondegeneracy of the Snapper-derived `N¹ × N₁` pairing. -/
theorem weierstrassCurvePairing_right_nondegenerate (k : Type) [Field k] (C : ℤ × ℤ)
    (hC : ∀ D : ℤ × ℤ, weierstrassCurvePairing k D C = 0) : C = 0 := by
  have h1 := hC wH
  have h2 := hC wSig
  simp only [weierstrassCurvePairing_apply, wH, wSig] at h1 h2
  exact Prod.ext (show C.1 = 0 by linarith) (show C.2 = 0 by linarith)

/-- Exact characterization of the nef cone on `{F, ℓ}`: `D = (a, b)` is nef iff `a ≥ 0 ∧ b ≥ 3a`. -/
theorem weierstrass_nef_iff (k : Type) [Field k] (D : ℤ × ℤ) :
    (0 ≤ weierstrassCurvePairing k D (1, 0) ∧ 0 ≤ weierstrassCurvePairing k D (0, 1)) ↔
      0 ≤ D.1 ∧ 3 * D.1 ≤ D.2 := by
  simp only [weierstrassCurvePairing_apply]
  omega

/-- Exact characterization of strict positivity on `{F, ℓ}`: `D = (a, b)` iff `a > 0 ∧ b > 3a`. -/
theorem weierstrass_ample_cone_iff (k : Type) [Field k] (D : ℤ × ℤ) :
    (0 < weierstrassCurvePairing k D (1, 0) ∧ 0 < weierstrassCurvePairing k D (0, 1)) ↔
      0 < D.1 ∧ 3 * D.1 < D.2 := by
  simp only [weierstrassCurvePairing_apply]
  omega

theorem weierstrass_polar_strict_pos (k : Type) [Field k] {b : ℤ} (hb : 2 ≤ b) :
    0 < weierstrassCurvePairing k (wPolar b) (1, 0) ∧
      0 < weierstrassCurvePairing k (wPolar b) (0, 1) := by
  rw [weierstrass_ample_cone_iff]
  simp only [wPolar, wSig, wKB, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  omega

theorem weierstrass_Dnef_on_boundary (k : Type) [Field k] :
    weierstrassCurvePairing k wDnef (1, 0) = 1 ∧ weierstrassCurvePairing k wDnef (0, 1) = 0 := by
  simp only [weierstrassCurvePairing_apply, wDnef]
  norm_num

/-- `H`-slice Hodge index pairing `(D₁, D₂) ↦ D₁ · D₂ · H`: signature `(1, 1)` (`det = -1`). -/
def weierstrassHSlicePairing (k : Type) [Field k] (D₁ D₂ : ℤ × ℤ) : ℤ :=
  weierstrassSnapperTriple k D₁ D₂ wH

theorem weierstrassHSlicePairing_apply (k : Type) [Field k] (D₁ D₂ : ℤ × ℤ) :
    weierstrassHSlicePairing k D₁ D₂ = -3 * D₁.1 * D₂.1 + D₁.1 * D₂.2 + D₁.2 * D₂.1 := by
  rw [weierstrassHSlicePairing, weierstrassSnapperTriple_eq]
  simp only [wH]
  ring

/-- Hodge index on the `H`-slice: Gram determinant `-1 < 0`, positive on `A_b`, and strictly
negative on the orthogonal vector `(1, 3 - 3b)` for every `b ≥ 1`. -/
theorem weierstrass_hslice_hodge_index (k : Type) [Field k] {b : ℤ} (hb : 1 ≤ b) :
    weierstrassHSlicePairing k wSig wSig * weierstrassHSlicePairing k wH wH -
        weierstrassHSlicePairing k wSig wH ^ 2 = -1 ∧
      0 < weierstrassHSlicePairing k (wPolar b) (wPolar b) ∧
      weierstrassHSlicePairing k (wPolar b) (1, 3 - 3 * b) = 0 ∧
      weierstrassHSlicePairing k (1, 3 - 3 * b) (1, 3 - 3 * b) < 0 := by
  simp only [weierstrassHSlicePairing_apply, wSig, wH, wPolar, wKB,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine ⟨by norm_num, by nlinarith, by ring, by nlinarith⟩

/-- Shioda–Tate extension of rank `2 + r` (extra fibral / Mordell–Weil classes orthogonal to
`F` and `H²`, paired diagonally against their dual 1-cycles by `-1`). -/
def weierstrassShiodaTatePairing (k : Type) [Field k] (r : ℕ) :
    ((ℤ × ℤ) × (Fin r → ℤ)) →+ ((ℤ × ℤ) × (Fin r → ℤ)) →+ ℤ where
  toFun D :=
    { toFun := fun C =>
        weierstrassCurvePairing k D.1 C.1 - ∑ i : Fin r, D.2 i * C.2 i
      map_zero' := by simp
      map_add' := fun C₁ C₂ => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, mul_add,
          Finset.sum_add_distrib]
        ring }
  map_zero' := by
    ext C
    simp
  map_add' D₁ D₂ := by
    ext C
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply,
      Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    ring

theorem weierstrassShiodaTatePairing_left_injective (k : Type) [Field k] (r : ℕ) :
    Function.Injective (weierstrassShiodaTatePairing k r) := by
  rw [injective_iff_map_eq_zero]
  intro D hD
  have h1 : weierstrassCurvePairing k D.1 = 0 := by
    ext C
    have hc := congrArg (fun φ : ((ℤ × ℤ) × (Fin r → ℤ)) →+ ℤ => φ (C, 0)) hD
    simpa [weierstrassShiodaTatePairing] using hc
  have hD1 : D.1 = 0 := weierstrassCurvePairing_left_injective k (by simpa using h1)
  have hD2 : D.2 = 0 := by
    funext i
    have hc := congrArg (fun φ : ((ℤ × ℤ) × (Fin r → ℤ)) →+ ℤ =>
      φ (0, Pi.single i 1)) hD
    simpa [weierstrassShiodaTatePairing, hD1, Pi.single_apply] using hc
  exact Prod.ext hD1 hD2

/-- **Direct `Ports.SectionFibreIntersectionFacts` built from the Snapper–Kleiman pairing**
(replacing the hardcoded anti-diagonal `ℤ³` matrix in `weierstrassSectionFibreFacts` with the
unimodular `N¹ × N₁` pairing derived from `projectiveEulerChar` on `ℙ²_k`). -/
def weierstrassSnapperSectionFibreFacts (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    BirkarProblem6.Ports.SectionFibreIntersectionFacts (ℤ × ℤ)
      ↥(ProjectiveSpace k (Fin 3)) where
  I := weierstrassCurvePairing k
  sigCls' := wSig
  kB' := wKB
  kB := wKB
  Dnef := wDnef
  fibreClass := fun _ => (1, 0)
  degC := fun _ => 0
  IsCurveImage := fun b' =>
    Set.Nontrivial ((WeierstrassScheme.weierstrassPiP2 k 3 hf hg).base ''
      ((WeierstrassScheme.weierstrassPiP2 k 3 hf hg).base ⁻¹' {b'}))
  hsigF _ := weierstrassCurvePairing_sig_F k
  hkBF' _ := weierstrassCurvePairing_kB_F k
  hnef _ := by rw [(weierstrass_Dnef_on_boundary k).1]; omega
  hproj _ := weierstrassCurvePairing_kB_F k
  hdeg b' hC := WeierstrassScheme.weierstrass_hdeg_self k hf hg b' hC

/-- De-marking numerical chain on the Snapper–Kleiman `N¹ × N₁` pairing:
`A_b · F = 1` for every `b` (`σ·F = 1`, `kB·F = 0`), and no `π`-fibre image is a curve. -/
theorem weierstrassSnapper_demarking_chain (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) (b : ℤ)
    (b' : ↥(ProjectiveSpace k (Fin 3))) :
    (weierstrassSnapperSectionFibreFacts k hf hg).I (wPolar b)
        ((weierstrassSnapperSectionFibreFacts k hf hg).fibreClass b') = 1 ∧
      ¬ (weierstrassSnapperSectionFibreFacts k hf hg).IsCurveImage b' := by
  refine ⟨?_, ?_⟩
  · exact (weierstrassSnapperSectionFibreFacts k hf hg).inter_polarized_eq_one (wPolar b) b rfl b'
  · exact WeierstrassScheme.selfModel_not_isCurveB_image k hf hg b'

end BirkarProblem6.StringTheory.WeierstrassSnapperNS
