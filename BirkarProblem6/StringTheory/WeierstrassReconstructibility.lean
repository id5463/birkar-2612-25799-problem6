import Mathlib
import BirkarProblem6.Core.DivisorRule
import BirkarProblem6.StringTheory.Weierstrass7Brane
import BirkarProblem6.StringTheory.WeierstrassDemarkingCore

/-!
# Reconstructibility interface, the `f = 0` two-to-one slice, and decoupled polarisations

This module addresses manuscript §8.8 (`subsec:open-quasifinite`, Birkar §3.3 lines
1350–1356 and 1389–1430): it instantiates the abstract interface theorem
`BirkarProblem6.Core.reconstruction_criterion` on explicit Weierstrass polarisation
data, analyses the `f = 0` discriminant slice `Δ = 27 g²`, and exhibits a decoupled
polarisation `A` on which reconstructibility provably fails.

## What is modelled, and what is only prose

* **Numerical model.** We work in the 2-dimensional numerical class lattice
  `N = ℤ × ℤ` with coordinates `(a, r)` standing for `a • σ + r • kB`, where
  `σ` is the zero-section class and `kB` is the class `π^*(-K_B)`. The symmetric
  bilinear pairing `weierstrassNumI s` is normalised by `σ² = s`, `σ·kB = 1`,
  `kB² = 0`, so that `numPolClass b = σ + b • kB` has coordinates `(1, b)` and
  `(numPolClass b)·σ - σ² = b`. In these coordinates `numPolClass b` is also the
  numerical class of the section–discriminant divisor `D_{b/12} = σ + (b/12) π^*Δ`
  because `π^*Δ = 12 π^*(-K_B)`; in particular `b = 3` corresponds to `c = 1/4`
  and `D_{1/4}` (`12 * (1/4) = 3`, matching `DemarkingInput` and `D_c` conventions).
  This is a 2D numerical model, not the full Néron–Severi group and not `MCl(X/S)`.
* **Bound `(1, b)`-polarisation (positive case).** Source polarisations are
  parameters `b : ℤ` satisfying `DemarkingInput.hb` (`2 ≤ b`), and the rule's output
  numerical class is `weierstrassBoundPolDR P b = (1, b)`. Morphisms act on `kB` by
  positive integer scalings `α : {k : ℤ // 1 ≤ k}` (modelling base endomorphisms
  pulling back `π^*(-K_B)` along a scaling of the base parameter), so
  `pullPol` and `pullDiv` are defined explicitly (no equivariance postulated:
  `h_idPol` and `h_equiv` are proved by computation) and
  `BirkarProblem6.Core.reconstruction_criterion` is applied in both directions.
  The underlying pair index type `Pair` is taken to be the monomorphic type `Bool`
  (modelling a two-element index set of underlying pairs, avoiding universe
  polymorphism of `PUnit` in `HomPair` positions).
* **The `f = 0` slice.** `weierstrassDiscriminant 0 g = 27 * g ^ 2` over every
  `CommRing`. Over a domain (`[CommRing R] [IsDomain R]`) with `27 ≠ 0`, equality of
  discriminants is equivalent to `g₁ = g₂ ∨ g₁ = -g₂`, and away from `g = 0` and
  away from characteristic `2` each fibre has exactly two elements (`Set.ncard = 2`).
  Thus on `f = 0` the map `g ↦ Δ` is genuinely two-to-one (not injective) in
  characteristic `≠ 2, 3` away from `g = 0`, which is a **finite** (quasi-finite at
  the coefficient level) fibre, not a proof of finite Torelli on coarse moduli.
  Specializations to `Polynomial R` and `MvPolynomial σ R` are included. Two
  explicit ring counterexamples show why `IsDomain` and `27 ≠ 0` are necessary:
  `ZMod 3` (`27 = 0`, characteristic 3) and `ZMod 8` (zero divisors / 2-torsion:
  `(3 - 1)(3 + 1) = 8 = 0`, giving three distinct elements `1, -1, 3` in one fibre).
* **Decoupled polarisation counterexample.** Following manuscript §8.8, a source
  object `(X, A)` with a free external polarisation `A` decoupled from `(π, σ)` makes
  a fibration-based rule compute `D_c(X, A)` independently of `A`, so two different
  classes `A ≠ A'` receive the same output divisor. We model this by
  `weierstrassDecoupledDR P A = (1, 3)` (the fixed fibration's `D_{1/4}` class) on
  free input classes `A : ℤ × ℤ`, with `HomPair = Bool` and identity pullbacks on
  `Pol` and `Div` (`idPair = Bool.false`) so that equivariance `h_equiv` and
  `h_idPol` hold definitionally; only injectivity fails. We also exhibit the
  decoupled class `numDecoupledA = (2, 10)` modelling the fibre-pairing/base-coefficient
  data `(A·F, base coefficient)` of a multi-section combination such as
  `A = σ₀ + σ_P + 10 H_B`: since `σ₀·F = σ_P·F = 1` and `H_B·F = 0`, such an `A`
  meets the fibre in `2` rather than `1`. In our 2D projection this is recorded as
  first coordinate `2` and base coefficient `10`. We prove `numDecoupledA` is never
  `numSigma + b • numKB`, and for **every** actual `DemarkingCore` package any class
  `A` with `C.I A (C.fibreClass b') ≠ 1` differs from `C.A` (and from
  `C.sigCls' + C.b • C.kB'`). We do **not** formalize the geometric linear-system
  inequality `h⁰(σ₀ + σ_P) ≥ 2` (a prose remark only).
-/

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

open BirkarProblem6.Core

universe uX uB uB' uN uD

/-! ## 1. Two-dimensional Weierstrass numerical lattice and intersection pairing -/

/-- Numerical class of the zero section `σ` in `ℤ × ℤ`. -/
def numSigma : ℤ × ℤ := (1, 0)

/-- Numerical class `kB = π^*(-K_B)` in `ℤ × ℤ`. -/
def numKB : ℤ × ℤ := (0, 1)

/-- The bound `(1, b)`-polarisation class `A_b = σ + b • kB` in `ℤ × ℤ`. -/
def numPolClass (b : ℤ) : ℤ × ℤ := numSigma + b • numKB

/-- Bilinear intersection pairing on `N = ℤ × ℤ` with `σ² = s`, `σ·kB = kB·σ = 1`,
and `kB² = 0`: `I (a, r) (a', r') = s * a * a' + a * r' + r * a'`. -/
def weierstrassNumI (s : ℤ) : (ℤ × ℤ) →+ (ℤ × ℤ) →+ ℤ where
  toFun x := {
    toFun := fun y => s * x.1 * y.1 + x.1 * y.2 + x.2 * y.1
    map_zero' := by
      show s * x.1 * (0 : ℤ) + x.1 * (0 : ℤ) + x.2 * (0 : ℤ) = 0
      ring
    map_add' := by
      intro y z
      show s * x.1 * (y.1 + z.1) + x.1 * (y.2 + z.2) + x.2 * (y.1 + z.1) =
        (s * x.1 * y.1 + x.1 * y.2 + x.2 * y.1) +
          (s * x.1 * z.1 + x.1 * z.2 + x.2 * z.1)
      ring }
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    show s * (0 : ℤ) * y.1 + (0 : ℤ) * y.2 + (0 : ℤ) * y.1 = 0
    ring
  map_add' := by
    intro x₁ x₂
    apply AddMonoidHom.ext
    intro y
    show s * (x₁.1 + x₂.1) * y.1 + (x₁.1 + x₂.1) * y.2 + (x₁.2 + x₂.2) * y.1 =
      (s * x₁.1 * y.1 + x₁.1 * y.2 + x₁.2 * y.1) +
        (s * x₂.1 * y.1 + x₂.1 * y.2 + x₂.2 * y.1)
    ring

@[simp] theorem weierstrassNumI_apply (s : ℤ) (x y : ℤ × ℤ) :
    weierstrassNumI s x y = s * x.1 * y.1 + x.1 * y.2 + x.2 * y.1 := rfl

/-- Coordinate form of the bound `(1, b)`-polarisation class. -/
theorem numPolClass_eq (b : ℤ) : numPolClass b = (1, b) := by
  refine Prod.ext ?_ ?_
  · show (1 : ℤ) + b • (0 : ℤ) = 1
    simp [Int.zsmul_eq_mul]
  · show (0 : ℤ) + b • (1 : ℤ) = b
    simp [Int.zsmul_eq_mul]

/-- Intersection with `σ` recovers `b` up to `σ² = s`: `A_b · σ = s + b`
(equivalently `b = A_b · σ - σ²`). -/
theorem numPolClass_inter_sigma (s b : ℤ) :
    weierstrassNumI s (numPolClass b) numSigma = s + b := by
  rw [numPolClass_eq, weierstrassNumI_apply]
  dsimp [numSigma]
  ring

/-! ## 2. Positive instantiation of `reconstruction_criterion` on bound `(1, b)` classes -/

/-- Numerical pullback of divisor classes along positive integer scaling `α`:
section coefficient unchanged, `kB` coefficient multiplied by `α.1`. -/
def weierstrassPullNum (α : {k : ℤ // 1 ≤ k}) (D : ℤ × ℤ) : ℤ × ℤ :=
  (D.1, α.1 * D.2)

/-- Pullback of a `(1, b)`-bound polarisation parameter `b` (`b ≥ 2`) along `α`
(`α.1 ≥ 1`), which preserves `2 ≤ α.1 * b.1`. -/
def weierstrassPullBoundPol (α : {k : ℤ // 1 ≤ k}) (b : {b : ℤ // 2 ≤ b}) :
    {b : ℤ // 2 ≤ b} :=
  ⟨α.1 * b.1, by nlinarith [α.2, b.2]⟩

/-- Numerical output class `D_R P b` of the bound Weierstrass rule: `(1, b)` is the
class `σ + b π^*(-K_B) = [D_{b/12}]` in `ℤ σ ⊕ ℤ π^*(-K_B)`. -/
def weierstrassBoundPolDR (_P : Bool) (b : {b : ℤ // 2 ≤ b}) : ℤ × ℤ := (1, b.1)

/-- Exact instantiation of `BirkarProblem6.Core.reconstruction_criterion` on the
`(1, b)`-bound Weierstrass numerical data with `b ≥ 2` (the `hb` bound of
`DemarkingInput`). The pullback maps, identity morphism, and equivariance are all
concrete and proved, not assumed. -/
theorem weierstrassBound_reconstruction_iff :
    (∀ {P' P : Bool} (α : {k : ℤ // 1 ≤ k}) (A' A : {b : ℤ // 2 ≤ b}),
        weierstrassPullNum α (weierstrassBoundPolDR P A) = weierstrassBoundPolDR P' A' →
          weierstrassPullBoundPol α A = A') ↔
    (∀ (P : Bool) (A A' : {b : ℤ // 2 ≤ b}),
        weierstrassBoundPolDR P A = weierstrassBoundPolDR P A' → A = A') :=
  BirkarProblem6.Core.reconstruction_criterion
    (Pol := fun _ : Bool => {b : ℤ // 2 ≤ b})
    (Div := fun _ : Bool => ℤ × ℤ)
    (HomPair := fun _ _ : Bool => {k : ℤ // 1 ≤ k})
    (fun _ => (⟨(1 : ℤ), le_refl (1 : ℤ)⟩ : {k : ℤ // 1 ≤ k}))
    (fun {_ _} α b => weierstrassPullBoundPol α b)
    (fun {_ _} α D => weierstrassPullNum α D)
    (by
      intro P b
      apply Subtype.ext
      show (1 : ℤ) * b.1 = b.1
      exact one_mul b.1)
    weierstrassBoundPolDR
    (by
      intro P' P α b
      rfl)

/-- Concrete reconstructibility for the bound `(1, b)`-polarised Weierstrass class:
every morphism whose pulled-back output divisor class `D_R` matches recovers the
polarisation parameter (`pullPol α A = A'`). Proved via the `.mpr` direction of our
instantiation of `Core.reconstruction_criterion`. -/
theorem weierstrassBound_reconstructs :
    ∀ {P' P : Bool} (α : {k : ℤ // 1 ≤ k}) (A' A : {b : ℤ // 2 ≤ b}),
      weierstrassPullNum α (weierstrassBoundPolDR P A) = weierstrassBoundPolDR P' A' →
        weierstrassPullBoundPol α A = A' := by
  apply weierstrassBound_reconstruction_iff.mpr
  intro P A A' h
  unfold weierstrassBoundPolDR at h
  exact Subtype.ext (congrArg Prod.snd h)

/-- Intersection-theoretic recovery of the parameter `b` from the output class
`weierstrassBoundPolDR P b`: `b = A_b · σ - σ²` in the numerical model. -/
theorem weierstrassBound_b_eq_inter (s : ℤ) (P : Bool) (b : {b : ℤ // 2 ≤ b}) :
    b.1 = weierstrassNumI s (weierstrassBoundPolDR P b) numSigma - s := by
  have hD : weierstrassBoundPolDR P b = numPolClass b.1 := (numPolClass_eq b.1).symm
  rw [hD, numPolClass_inter_sigma]
  ring

/-! ## 3. The `f = 0` slice: `Δ = 27 g²` is two-to-one over domains with `27 ≠ 0` -/

/-- **`f = 0` two-to-one equivalence.** Over any integral domain `R` with
`27 ≠ 0` (equivalently characteristic `≠ 3` in a domain), the `f = 0` discriminant
`Δ(0, g) = 27 g²` satisfies
`Δ(0, g₁) = Δ(0, g₂) ↔ g₁ = g₂ ∨ g₁ = -g₂`.
In particular the fibre of `g ↦ 27 g²` over any value contains at most two elements
(`g` and `-g`). No `char ≠ 2` assumption is needed for this dichotomy (in
characteristic `2`, `-g = g` and the map is injective on this slice). -/
theorem weierstrassDiscriminant_zero_eq_iff {R : Type*} [CommRing R] [IsDomain R]
    (h27 : (27 : R) ≠ 0) (g₁ g₂ : R) :
    weierstrassDiscriminant (0 : R) g₁ = weierstrassDiscriminant (0 : R) g₂ ↔
      g₁ = g₂ ∨ g₁ = -g₂ := by
  have hΔ : ∀ g : R, weierstrassDiscriminant (0 : R) g = 27 * g ^ 2 := by
    intro g
    unfold weierstrassDiscriminant
    ring
  rw [hΔ g₁, hΔ g₂]
  constructor
  · intro h
    have hsq : g₁ ^ 2 = g₂ ^ 2 := mul_left_cancel₀ h27 h
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  · rintro (rfl | rfl) <;> ring

/-- **Exact two-element fibres away from `g = 0` and characteristic `2`.**
If `(2 : R) ≠ 0` and `g ≠ 0`, then the complete fibre of `g ↦ Δ(0, g)` through `g`
is `{g, -g}` and has cardinality `2` (`g ≠ -g` since `2 g = 0` would follow).
Hence `g ↦ Δ` on `f = 0` is at most two-to-one everywhere and exactly two-to-one on
every non-zero `g` away from characteristic `2` (so `g ↦ Δ` is not injective there). -/
theorem weierstrassDiscriminant_zero_fiber_ncard {R : Type*} [CommRing R] [IsDomain R]
    (h27 : (27 : R) ≠ 0) (h2 : (2 : R) ≠ 0) {g : R} (hg : g ≠ 0) :
    ({x : R | weierstrassDiscriminant (0 : R) x = weierstrassDiscriminant (0 : R) g} :
      Set R).ncard = 2 := by
  have hneg : g ≠ -g := by
    intro h
    have h2g : (2 : R) * g = 0 := by linear_combination h
    exact hg ((mul_eq_zero.mp h2g).resolve_left h2)
  have hset : {x : R | weierstrassDiscriminant (0 : R) x = weierstrassDiscriminant (0 : R) g} =
      ({g, -g} : Set R) := by
    apply Set.ext
    intro x
    change (weierstrassDiscriminant (0 : R) x = weierstrassDiscriminant (0 : R) g ↔
      x ∈ ({g, -g} : Set R))
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact weierstrassDiscriminant_zero_eq_iff h27 x g
  rw [hset]
  exact Set.ncard_pair hneg

/-- `Polynomial` version of the `f = 0` two-to-one dichotomy over any domain `R`
with `27 ≠ 0` (for example `R = ℤ` or `R = ℚ`, giving `ℤ[X]` and `ℚ[X]`). -/
theorem weierstrassDiscriminant_zero_poly_eq_iff {R : Type*} [CommRing R] [IsDomain R]
    (h27 : (27 : R) ≠ 0) (g₁ g₂ : Polynomial R) :
    weierstrassDiscriminant (0 : Polynomial R) g₁ = weierstrassDiscriminant (0 : Polynomial R) g₂ ↔
      g₁ = g₂ ∨ g₁ = -g₂ := by
  have h27p : (27 : Polynomial R) ≠ 0 := by
    have hC : Polynomial.C (27 : R) = (27 : Polynomial R) :=
      map_ofNat (Polynomial.C : R →+* Polynomial R) 27
    rw [← hC]
    exact Polynomial.C_ne_zero.mpr h27
  exact weierstrassDiscriminant_zero_eq_iff h27p g₁ g₂

/-- `MvPolynomial` version of the `f = 0` two-to-one dichotomy over any domain `R`
with `27 ≠ 0` (for example the coefficient polynomial ring `R = ℤ`, in one or many
variables `g(s, t)`). -/
theorem weierstrassDiscriminant_zero_mvPoly_eq_iff {R σ : Type*} [CommRing R] [IsDomain R]
    (h27 : (27 : R) ≠ 0) (g₁ g₂ : MvPolynomial σ R) :
    weierstrassDiscriminant (0 : MvPolynomial σ R) g₁ =
        weierstrassDiscriminant (0 : MvPolynomial σ R) g₂ ↔
      g₁ = g₂ ∨ g₁ = -g₂ := by
  have h27m : (27 : MvPolynomial σ R) ≠ 0 := by
    have hC : MvPolynomial.C (27 : R) = (27 : MvPolynomial σ R) :=
      map_ofNat (MvPolynomial.C : R →+* MvPolynomial σ R) 27
    rw [← hC]
    exact MvPolynomial.C_ne_zero.mpr h27
  exact weierstrassDiscriminant_zero_eq_iff h27m g₁ g₂

/-- Characteristic `3` caveat (`27 = 3³ = 0`): over `ZMod 3` the constant `27` is
zero, so `Δ(0, g) = 0` for every `g` and even `g₁ = 0, g₂ = 1` collide without
being equal or negatives of each other. Hence `h27 : (27 : R) ≠ 0` is necessary. -/
theorem weierstrassDiscriminant_zero_ZMod3_counterexample :
    (27 : ZMod 3) = 0 ∧
    weierstrassDiscriminant (0 : ZMod 3) 0 = weierstrassDiscriminant (0 : ZMod 3) 1 ∧
    ¬ ((0 : ZMod 3) = 1 ∨ (0 : ZMod 3) = -1) := by
  refine ⟨by decide, by decide, by decide⟩

/-- Non-domain / zero-divisor caveat: over `R = ZMod 8` one still has `27 ≠ 0` and
`1 ≠ -1` (so characteristic is not `2`), yet `g = 3` satisfies `g² = 9 ≡ 1 = 1²`
because `(3 - 1)(3 + 1) = 2 * 4 = 8 ≡ 0 (mod 8)` with both factors zero divisors.
Consequently the fibre through `g = 1` contains at least the three pairwise distinct
elements `1, -1 (= 7), 3`, refuting two-to-oneness (`g₁ = g₂ ∨ g₁ = -g₂` fails for
`g₁ = 3, g₂ = 1`). Thus `IsDomain` (or `NoZeroDivisors`) cannot be dropped. -/
theorem weierstrassDiscriminant_zero_ZMod8_counterexample :
    (27 : ZMod 8) ≠ 0 ∧
    weierstrassDiscriminant (0 : ZMod 8) 3 = weierstrassDiscriminant (0 : ZMod 8) 1 ∧
    ¬ ((3 : ZMod 8) = 1 ∨ (3 : ZMod 8) = -1) ∧
    (1 : ZMod 8) ≠ -1 ∧
    weierstrassDiscriminant (0 : ZMod 8) 1 = weierstrassDiscriminant (0 : ZMod 8) (-1) ∧
    (3 : ZMod 8) ≠ -1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## 4. Decoupled polarisation counterexample -/

/-- Model of a decoupled multi-section polarisation such as `A = σ₀ + σ_P + 10 H_B`
in the 2D numerical projection recording `(A·F, base-class coefficient)`:
two section summands give `A·F = 1 + 1 = 2` (base pullback `H_B` has `H_B·F = 0`),
and `10` records the base coefficient. It is **not** claimed to be the full
Néron–Severi class of `σ₀ + σ_P + 10 H_B`. -/
def numDecoupledA : ℤ × ℤ := (2, 10)

/-- Output numerical class of a Weierstrass fibration rule evaluated on a source
pair `(X, A)` whose input polarisation `A` is **decoupled** from the fibration
`(π, σ)` and ignored by the rule: for every input class `A` the rule outputs the
fixed fibration's own class `(1, 3)` (`[D_{1/4}] = σ + 3 π^*(-K_B)`). This models
Birkar's `D_c(X, A) = D_c(X, A')` phenomenon for a free external polarisation `A`. -/
def weierstrassDecoupledDR (_P : Bool) (_A : ℤ × ℤ) : ℤ × ℤ := (1, 3)

/-- The decoupled class `numDecoupledA = (2, 10)` is never of the bound section form
`σ + b • kB` for any integer `b` (relative to `numSigma` and `numKB` on the fibre
vector `F = (0, 1)` with `σ·F = 1`, `kB·F = 0`): intersecting with `F` would give
`2 = 1`. -/
theorem numDecoupledA_not_bound (s : ℤ) :
    ∀ b : ℤ, numDecoupledA ≠ numSigma + b • numKB := by
  have hIF : weierstrassNumI s numDecoupledA (0, 1) ≠ 1 := by
    rw [weierstrassNumI_apply]
    dsimp [numDecoupledA]
    norm_num
  have hsig : weierstrassNumI s numSigma (0, 1) = 1 := by
    rw [weierstrassNumI_apply]
    dsimp [numSigma]
    ring
  have hkB : weierstrassNumI s numKB (0, 1) = 0 := by
    rw [weierstrassNumI_apply]
    dsimp [numKB]
    ring
  intro b hEq
  exact hIF (inter_polarized_eq_one (weierstrassNumI s) numDecoupledA numSigma numKB
    (0, 1) b hEq hsig hkB)

/-- At the abstract `(N, I)` level of `DemarkingCore`, a decoupled polarisation `A`
whose fibre intersection `C.I A (C.fibreClass b')` is not `1` can never equal the
polarised class `C.A` of the package, nor `C.sigCls' + C.b • C.kB'`. This is why a
decoupled `A` lies outside the `(1, b)`-marked hypothesis package rather than
contradicting de-marking inside it. -/
theorem weierstrassDecoupled_ne_demarkingCore_A
    {X : Type uX} {B : Type uB} {B' : Type uB'} {N : Type uN} [AddCommGroup N]
    {Div : Type uD} [AddCommMonoid Div]
    (C : DemarkingCore X B B' N Div) (A : N) (b' : B')
    (hIF : C.I A (C.fibreClass b') ≠ 1) :
    A ≠ C.A ∧ A ≠ C.sigCls' + C.b • C.kB' := by
  have hCore : C.I C.A (C.fibreClass b') = 1 :=
    inter_polarized_eq_one C.I C.A C.sigCls' C.kB' (C.fibreClass b') C.b C.hA'
      (C.hsigF b') (C.hkBF' b')
  have hne : A ≠ C.A := by
    intro hEq
    exact hIF ((congrArg (fun D : N => C.I D (C.fibreClass b')) hEq).trans hCore)
  exact ⟨hne, fun h => hne (h.trans C.hA'.symm)⟩

/-- `reconstruction_criterion` instantiated on the decoupled rule with `HomPair = Bool`
and identity pullbacks on `Pol` and `Div` (`idPair = Bool.false`) on `Pair = Bool`:
both `h_idPol` and equivariance `h_equiv` hold definitionally, so the equivalence
cleanly isolates injectivity on `Pol P` as the sole reason reconstructibility fails. -/
theorem weierstrassDecoupled_reconstruction_iff :
    (∀ {P' P : Bool} (α : Bool) (A' A : ℤ × ℤ),
        weierstrassDecoupledDR P A = weierstrassDecoupledDR P' A' → A = A') ↔
    (∀ (P : Bool) (A A' : ℤ × ℤ),
        weierstrassDecoupledDR P A = weierstrassDecoupledDR P A' → A = A') :=
  BirkarProblem6.Core.reconstruction_criterion
    (Pol := fun _ : Bool => ℤ × ℤ)
    (Div := fun _ : Bool => ℤ × ℤ)
    (HomPair := fun _ _ : Bool => Bool)
    (fun _ => Bool.false)
    (fun {_ _} _ A => A)
    (fun {_ _} _ D => D)
    (by
      intro P A
      rfl)
    weierstrassDecoupledDR
    (by
      intro P' P α A
      rfl)

/-- **Decoupled polarisation counterexample to reconstructibility.** There exist two
distinct polarisation classes `A₁ = numPolClass 3` (the `(1, 3)` class) and
`A₂ = numDecoupledA` (the decoupled `(2, 10)` class) on the same pair with identical
rule output `D_R P A₁ = D_R P A₂`. Consequently the right-hand injectivity side of
`Core.reconstruction_criterion` is false, and via our instantiation of the
criterion (and directly by the identity-action morphism `α = Bool.false`) the
left-hand morphism/polarisation reflection side — reconstructibility — also fails. -/
theorem weierstrassDecoupled_reconstruction_fails :
    (numPolClass 3 ≠ numDecoupledA) ∧
    (weierstrassDecoupledDR Bool.false (numPolClass 3) =
      weierstrassDecoupledDR Bool.false numDecoupledA) ∧
    (¬ (∀ (P : Bool) (A A' : ℤ × ℤ),
          weierstrassDecoupledDR P A = weierstrassDecoupledDR P A' → A = A')) ∧
    (¬ (∀ {P' P : Bool} (α : Bool) (A' A : ℤ × ℤ),
          weierstrassDecoupledDR P A = weierstrassDecoupledDR P' A' → A = A')) := by
  have hne : numPolClass 3 ≠ numDecoupledA := by
    rw [numPolClass_eq]
    decide
  have heq : weierstrassDecoupledDR Bool.false (numPolClass 3) =
      weierstrassDecoupledDR Bool.false numDecoupledA := rfl
  have hRHS : ¬ (∀ (P : Bool) (A A' : ℤ × ℤ),
      weierstrassDecoupledDR P A = weierstrassDecoupledDR P A' → A = A') := by
    intro h
    exact hne (h Bool.false (numPolClass 3) numDecoupledA heq)
  have hLHS : ¬ (∀ {P' P : Bool} (α : Bool) (A' A : ℤ × ℤ),
      weierstrassDecoupledDR P A = weierstrassDecoupledDR P' A' → A = A') := by
    intro hL
    apply hRHS
    intro P A A' h
    exact @hL P P Bool.false A' A h
  exact ⟨hne, heq, hRHS, hLHS⟩

end BirkarProblem6.StringTheory
