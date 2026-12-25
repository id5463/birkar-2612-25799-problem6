import BirkarProblem6.StringTheory.WeierstrassDemarkingCore
import BirkarProblem6.StringTheory.Weierstrass7Brane

/-!
# Generalized De-Marking (§8.9): Smooth del Pezzo Bases, `d ≥ 4`, and Non-`(1, b)` Boundaries

This module implements the §8.9 generalization of `WeierstrassDemarking.lean` and
`WeierstrassDemarkingCore.lean` (both left completely untouched) as an explicit,
parameterized hypothesis-driven framework plus unconditional negative boundary results.

**Scope and honesty note:**
* All geometric inputs for de-marking (`DemarkingGen`) are encoded as ordinary `Prop`
  fields (never global assumptions). Every deduction in Section 1 is proved purely from
  those fields.
* `demarkingGenModel` is a **discrete consistency/satisfiability witness** on
  `(ℤ × ℤ, ℤ, ℤ, ℤ, ℕ)`, **not** a geometric elliptic Calabi–Yau `d`-fold over a
  del Pezzo surface or higher-dimensional Fano base.
* The failure-boundary theorems (`delPezzo_b2_no_contradiction`,
  `non_1b_polarization_counterexample`, `distinct_bb_fibrations_counterexample`,
  `torsion_hsecond_strictly_weaker`) are **unconditional** arithmetic / combinatorial
  countermodels illustrating the exact sharpness of the hypotheses; constructing
  scheme-level geometric instances (`hdeg`, `hnef`, `himage_point`, `h0ω_vanish`, and
  concrete non-`(1, b)` or multi-fibration Calabi–Yau varieties) remains open.

## Contents

1. **Parameterized `DemarkingGen`** for arbitrary base dimension `dimB = d - 1 ≥ 2`,
   arbitrary anti-canonical curve degree lower bound `m₀ ≥ 1`, and polarization
   coefficient `b : ℤ` satisfying `2 ≤ b` and `2 ≤ (b - 1) * m₀` (recovering
   `m₀ = 1 → b ≥ 3`, `m₀ ≥ 2 → b ≥ 2`).
   * **Torsion-safe `hsecond` quantifier:** weakened from
     `∀ m ≥ 1, σ' ≠ σ → ∃ E ∈ |m σ|, σ' ⊆ supp E` to
     `σ' ≠ σ → ∃ m ≥ 1, ∃ E ∈ |m σ|, σ' ⊆ supp E`. Because `h⁰(m σ) = 1` is proved
     for *all* `m : ℕ`, a single torsion-clearing multiple `m = r` suffices.
   * **Internal derivation of `hπ_surj`, `hrigid`, and `hF'_curve`** (matching
     `DemarkingCore`), yielding `weierstrass_gen_demarking`.
   * **Embedding `DemarkingCore.toDemarkingGen`** (`dimB = 2`, `m₀ = 3`, instantiating
     the existential `hsecond` at `m = 2`) and satisfiability witness
     `demarkingGenModel` for every valid `(dimB, m₀, b)`.
2. **All 10 smooth del Pezzo base families and `d ≥ 4` volume polynomials:**
   * `DelPezzoFamily` (`P2`, `P1xP1`, `Bl1`..`Bl8`) with exact `anticanonicalDeg`
     (`9, 8, 8, 7, 6, 5, 4, 3, 2, 1`), `minCurveDeg` (`3, 2, 1, ..., 1`), and
     `minPolB` (`2, 2, 3, ..., 3`).
   * Volume positivity and explicit `ℚ[X]` volume polynomial `sigmaPoly d KBdeg c`
     reusing `weierstrassVolCoeff` and `weierstrassVolCoeff_pos` from
     `Weierstrass7Brane.lean` (including `ℙ² ↦ 171 * t ^ 3`, `ℙ¹ × ℙ¹ ↦ 152 * t ^ 3`,
     all 10 del Pezzo evaluations at `d = 3, c = 1/4`, and `ℙ³ ↦ 4160 * t ^ 4`).
   * Higher-dimensional corollary `weierstrass_higher_dim_demarking` (`d ≥ 4`,
     `dimB = d - 1 ≥ 3`), emphasizing that the elliptic fibre `F'` remains 1-dimensional.
3. **Sharpness and failure-boundary negative theorems (unconditional):**
   * `delPezzo_b2_no_contradiction`: sharpness of `b ≥ 3` when `m₀ = 1`.
   * `non_1b_polarization_counterexample`: model satisfying all non-`hlinSys_unique`
     fields with `h0 (1, 1) = 2` (modeling `A = σ₀ + σ_P + 10 H_B`) and `σ' ≠ σ`.
   * `distinct_bb_fibrations_counterexample`: two distinct fibrations on `ℤ × ℤ`
     with hyperbolic intersection pairing `hypPairing` (`Pic(ℙ¹ × ℙ¹)` pattern),
     `A = sigCls + 2 • kB = sigCls' + 3 • kB'`, `I Dnef f' = 0 ≥ 0`, `σ' ≠ σ`, and
     no factorization `π' = α ∘ π`.
   * `torsion_hsecond_strictly_weaker`: for every `r ≥ 3`, an `r`-torsion linear
     equivalence model on `ℕ × ℕ` where `r • σ' ~ r • σ`, `¬ 2 • σ' ~ 2 • σ`,
     existential `hsecond` holds (at `m = r`), and universal `hsecond` fails for all
     `1 ≤ m < r` (in particular at `m = 2`).
-/

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

open scoped Polynomial

universe uX uB uB' uN uD uC

/-! ## 1. Parameterized arithmetic chain and `DemarkingGen` -/

/-- **Generalized Steps 1–4 numerical inequality chain.** For `b ≥ 2`, `m₀ ≥ 1`, and
`2 ≤ (b - 1) * m₀`, nefness `0 ≤ D_{1/12} · F'` and curve degree bound `(-K_B) · C ≥ m₀`
yield `1 = A · F' = D · F' + (b - 1) (-K_B) · C ≥ (b - 1) (-K_B) · C ≥ (b - 1) * m₀ ≥ 2`. -/
theorem demarking_gen_intersection_chain
    (b m₀ interA interD interL : ℤ)
    (hb : 2 ≤ b) (_hm₀ : 1 ≤ m₀) (hbm₀ : 2 ≤ (b - 1) * m₀)
    (hAF : interA = 1) (hdecomp : interA = interD + (b - 1) * interL)
    (hnef : 0 ≤ interD) (hdeg : m₀ ≤ interL) :
    interA = 1 ∧
    interA = interD + (b - 1) * interL ∧
    interD + (b - 1) * interL ≥ (b - 1) * interL ∧
    (b - 1) * interL ≥ (b - 1) * m₀ ∧
    (b - 1) * m₀ ≥ 2 := by
  have hb1 : (0 : ℤ) ≤ b - 1 := by linarith
  refine ⟨hAF, hdecomp, by linarith, mul_le_mul_of_nonneg_left hdeg hb1, hbm₀⟩

/-- **Generalized contradiction form of Steps 1–4:** under `b ≥ 2`, `m₀ ≥ 1`,
`2 ≤ (b - 1) * m₀`, `A · F' = 1`, decomposition `A · F' = D · F' + (b - 1) (-K_B) · C`,
nefness `D · F' ≥ 0`, and `(-K_B) · C ≥ m₀`, we obtain `False`. -/
theorem demarking_gen_curve_contradiction
    (b m₀ interA interD interL : ℤ)
    (hb : 2 ≤ b) (hm₀ : 1 ≤ m₀) (hbm₀ : 2 ≤ (b - 1) * m₀)
    (hAF : interA = 1) (hdecomp : interA = interD + (b - 1) * interL)
    (hnef : 0 ≤ interD) (hdeg : m₀ ≤ interL) : False := by
  have hc := demarking_gen_intersection_chain b m₀ interA interD interL
    hb hm₀ hbm₀ hAF hdecomp hnef hdeg
  linarith

/-- **Generalized Step 4 core:** if `C` being a curve implies `(-K_B) · C ≥ m₀`, then
under `b ≥ 2`, `m₀ ≥ 1`, `2 ≤ (b - 1) * m₀`, `D · F' ≥ 0`, and
`D · F' + (b - 1) (-K_B) · C = 1`, `C` cannot be a curve. -/
theorem curve_pullback_is_point_gen {α : Type uC} (IsCurve : α → Prop) (C : α)
    (b m₀ interD interL : ℤ)
    (hb : 2 ≤ b) (hm₀ : 1 ≤ m₀) (hbm₀ : 2 ≤ (b - 1) * m₀)
    (hdecomp : interD + (b - 1) * interL = 1)
    (hnef : 0 ≤ interD) (hdeg : IsCurve C → m₀ ≤ interL) :
    ¬ IsCurve C := by
  intro hC
  exact demarking_gen_curve_contradiction b m₀ 1 interD interL
    hb hm₀ hbm₀ rfl hdecomp.symm hnef (hdeg hC)

/-- For `m₀ = 1` (general smooth del Pezzo base with a `(-1)`-curve), the threshold
`2 ≤ b ∧ 2 ≤ (b - 1) * 1` is equivalent to `3 ≤ b`. -/
theorem bm0_bound_iff_of_m0_one (b : ℤ) :
    (2 ≤ b ∧ 2 ≤ (b - 1) * 1) ↔ 3 ≤ b := by
  omega

/-- For `m₀ = 2` (e.g. `ℙ¹ × ℙ¹`), the threshold `2 ≤ b ∧ 2 ≤ (b - 1) * 2` is
equivalent to `2 ≤ b`. -/
theorem bm0_bound_iff_of_m0_two (b : ℤ) :
    (2 ≤ b ∧ 2 ≤ (b - 1) * 2) ↔ 2 ≤ b := by
  omega

/-- For `m₀ = 3` (e.g. `ℙ²`), the threshold `2 ≤ b ∧ 2 ≤ (b - 1) * 3` is equivalent
to `2 ≤ b`. -/
theorem bm0_bound_iff_of_m0_three (b : ℤ) :
    (2 ≤ b ∧ 2 ≤ (b - 1) * 3) ↔ 2 ≤ b := by
  omega

/-- For any `m₀ ≥ 2`, the threshold `2 ≤ b ∧ 2 ≤ (b - 1) * m₀` simplifies to `2 ≤ b`. -/
theorem bm0_bound_iff_of_two_le_m0 {m₀ : ℤ} (hm₀ : 2 ≤ m₀) (b : ℤ) :
    (2 ≤ b ∧ 2 ≤ (b - 1) * m₀) ↔ 2 ≤ b := by
  constructor
  · exact And.left
  · intro hb
    refine ⟨hb, ?_⟩
    calc (2 : ℤ) = 1 * 2 := by norm_num
      _ ≤ (b - 1) * m₀ := mul_le_mul (by linarith) hm₀ (by decide) (by linarith)

/-- **`DemarkingGen`:** generalized hypothesis package for de-marking `(1, b)`-polarised
Weierstrass elliptic Calabi–Yau `d`-folds (`d = dimB + 1 ≥ 3`) over Fano bases with
anti-canonical curve degree lower bound `m₀ ≥ 1` and threshold `2 ≤ (b - 1) * m₀`.

Compared with `DemarkingCore` (kept unchanged):
1. Adds explicit base dimension `dimB ≥ 2` and curve degree bound `m₀ ≥ 1` with
   `2 ≤ (b - 1) * m₀` instead of hard-coding `dimB = 2` and `m₀ = 3`.
2. Weakens `hsecond` from `∀ m ≥ 1, σ' ≠ σ → ...` to the torsion-safe existential
   `σ' ≠ σ → ∃ m ≥ 1, ∃ E, LinearlyEquivalent E (m • σd) ∧ σ' ⊆ supp E`.
3. Drops `hπ_surj`, `hrigid`, and `hF'_curve`, deriving all three internally.

All fields are ordinary data or `Prop` hypotheses (not global assumptions). -/
structure DemarkingGen (X : Type uX) (B : Type uB) (B' : Type uB') (N : Type uN)
    [AddCommGroup N] (Div : Type uD) [AddCommMonoid Div] where
  /-- Dimension of the Fano base `B` (so the elliptic CY has dimension `d = dimB + 1`). -/
  dimB : ℕ
  /-- First fibration `π : X → B`. -/
  π : X → B
  /-- Second fibration `π' : X → B'`. -/
  π' : X → B'
  /-- Zero section of `π` as a subset of `X`. -/
  σ : Set X
  /-- Candidate second section of `π'` as a subset of `X`. -/
  σ' : Set X
  /-- Intersection pairing `D · C` (additive in each argument). -/
  I : N →+ N →+ ℤ
  /-- The `(1, b)`-polarised divisor class `A`. -/
  A : N
  /-- Numerical class of `σ`. -/
  sigCls : N
  /-- Numerical class of `σ'`. -/
  sigCls' : N
  /-- `kB = π^*(-K_B)`. -/
  kB : N
  /-- `kB' = π'^*(-K_{B'})`. -/
  kB' : N
  /-- `D_{1/12} = σ + π^*(-K_B)`. -/
  Dnef : N
  /-- Integer polarization coefficient `b`. -/
  b : ℤ
  /-- Lower bound `m₀` on `(-K_B) · C` for curves `C ⊂ B`. -/
  m₀ : ℤ
  /-- Numerical curve class of the 1-dimensional elliptic fibre `π'⁻¹ {b'}`. -/
  fibreClass : B' → N
  /-- Degree `(-K_B) · π_*(F')` of the image curve/cycle in `B`. -/
  degC : B' → ℤ
  /-- Predicate for a subset of `B` being an irreducible curve. -/
  IsCurveB : Set B → Prop
  /-- Predicate for a subset of `X` being an irreducible curve. -/
  IsCurveX : Set X → Prop
  /-- Dimension `h⁰(X, O_X(D))` for effective divisor `D`. -/
  h0 : Div → ℕ
  /-- Dimension `h⁰(B, ω_B^m)` for `m : ℕ`. -/
  h0ω : ℕ → ℕ
  /-- Effective Cartier divisor corresponding to `σ`. -/
  σd : Div
  /-- Support of an effective divisor. -/
  supp : Div → Set X
  /-- Linear equivalence of effective divisors. -/
  LinearlyEquivalent : Div → Div → Prop
  /-- Base dimension lower bound `dimB ≥ 2` (ambient dimension `d ≥ 3`). -/
  hdimB : 2 ≤ dimB
  /-- Polarization bound `b ≥ 2`. -/
  hb : 2 ≤ b
  /-- Positivity of the anti-canonical curve degree bound `m₀ ≥ 1`. -/
  hm₀ : 1 ≤ m₀
  /-- Sharp numerical threshold `2 ≤ (b - 1) * m₀`. -/
  hbm₀ : 2 ≤ (b - 1) * m₀
  /-- `A = sigCls + b • kB`. -/
  hA : A = sigCls + b • kB
  /-- `A = sigCls' + b • kB'`. -/
  hA' : A = sigCls' + b • kB'
  /-- `Dnef = sigCls + kB`. -/
  hDnef_def : Dnef = sigCls + kB
  /-- `σ' · F' = 1`. -/
  hsigF : ∀ b' : B', I sigCls' (fibreClass b') = 1
  /-- `kB' · F' = 0`. -/
  hkBF' : ∀ b' : B', I kB' (fibreClass b') = 0
  /-- Nefness of `Dnef` on `F'`. -/
  hnef : ∀ b' : B', 0 ≤ I Dnef (fibreClass b')
  /-- Projection formula `I kB f' = degC b'`. -/
  hproj : ∀ b' : B', I kB (fibreClass b') = degC b'
  /-- Parameterized degree bound `(-K_B) · C ≥ m₀` for image curves in `B`. -/
  hdeg : ∀ b' : B', IsCurveB (π '' (π' ⁻¹' {b'})) → m₀ ≤ degC b'
  /-- Every fibre of `π` is an irreducible 1-dimensional curve in `X`. -/
  hF_curve : ∀ p : B, IsCurveX (π ⁻¹' {p})
  /-- Two nested irreducible curves coincide. -/
  hcurve_antisym : ∀ S T : Set X, IsCurveX S → IsCurveX T → S ⊆ T → S = T
  /-- Non-curve image of a 1-dimensional `π'`-fibre is a single point in `B`. -/
  himage_point : ∀ b' : B', ¬ IsCurveB (π '' (π' ⁻¹' {b'})) →
    ∃ p : B, π '' (π' ⁻¹' {b'}) = {p}
  /-- `σ` is a section of `π`. -/
  hsec : π '' σ = Set.univ ∧ Set.InjOn π σ
  /-- `σ'` is a section of `π'`. -/
  hsec' : π' '' σ' = Set.univ ∧ Set.InjOn π' σ'
  /-- `h⁰(X, O_X) = 1`. -/
  h0_zero : h0 0 = 1
  /-- Long exact sequence inequality `h⁰((m + 1)σ) ≤ h⁰(mσ) + h⁰(B, ω_B^{m+1})`. -/
  hLES : ∀ m : ℕ, h0 ((m + 1) • σd) ≤ h0 (m • σd) + h0ω (m + 1)
  /-- Anti-ampleness vanishing on Fano `B`: `h⁰(B, ω_B^{m+1}) = 0` for all `m : ℕ`. -/
  h0ω_vanish : ∀ m : ℕ, h0ω (m + 1) = 0
  /-- Effectivity gives `h⁰ ≥ 1`. -/
  h0_pos : ∀ D : Div, 1 ≤ h0 D
  /-- Uniqueness of effective member when `h⁰ = 1`. -/
  hlinSys_unique : ∀ U V : Div, h0 U = 1 → LinearlyEquivalent V U → V = U
  /-- Support of positive multiples of `σd`. -/
  hsupp_smul : ∀ (m : ℕ), 1 ≤ m → supp (m • σd) = supp σd
  /-- Support of `σd` is `σ`. -/
  hsupp_σd : supp σd = σ
  /-- Torsion-safe second member: if `σ' ≠ σ`, *some* positive multiple `|m σ|`
  (`m ≥ 1`, e.g. a torsion exponent clearing `Pic(X)` torsion) contains an effective
  divisor `E` whose support contains `σ'`. -/
  hsecond : σ' ≠ σ →
    ∃ m : ℕ, 1 ≤ m ∧ ∃ E : Div, LinearlyEquivalent E (m • σd) ∧ σ' ⊆ supp E

section DemarkingGenProofs

variable {X : Type uX} {B : Type uB} {B' : Type uB'} {N : Type uN} [AddCommGroup N]
  {Div : Type uD} [AddCommMonoid Div]

/-- `π` is surjective: derived internally from `hsec.1`. -/
theorem demarkingGen_surj (C : DemarkingGen X B B' N Div) : Function.Surjective C.π := by
  intro b
  have hb : b ∈ C.π '' C.σ := by rw [C.hsec.1]; exact Set.mem_univ b
  obtain ⟨x, _, hx⟩ := hb
  exact ⟨x, hx⟩

/-- `π'` is surjective: derived internally from `hsec'.1`. -/
theorem demarkingGen_surj_second (C : DemarkingGen X B B' N Div) :
    Function.Surjective C.π' := by
  intro b'
  have hb' : b' ∈ C.π' '' C.σ' := by rw [C.hsec'.1]; exact Set.mem_univ b'
  obtain ⟨x, _, hx⟩ := hb'
  exact ⟨x, hx⟩

/-- Step 2 decomposition `A = D_{1/12} + (b - 1) • kB` derived from `hA` and `hDnef_def`. -/
theorem demarkingGen_A_eq_Dnef_add (C : DemarkingGen X B B' N Div) :
    C.A = C.Dnef + (C.b - 1) • C.kB := by
  rw [C.hA, C.hDnef_def, sub_zsmul, one_zsmul]
  abel

/-- From the parameterized numerical chain and `hdeg`, `π(F'_{b'})` is not a curve in `B`. -/
theorem demarkingGen_not_isCurveB_image (C : DemarkingGen X B B' N Div) (b' : B') :
    ¬ C.IsCurveB (C.π '' (C.π' ⁻¹' {b'})) := by
  refine curve_pullback_is_point_gen C.IsCurveB (C.π '' (C.π' ⁻¹' {b'})) C.b C.m₀
    (C.I C.Dnef (C.fibreClass b')) (C.degC b') C.hb C.hm₀ C.hbm₀ ?_
    (C.hnef b') (C.hdeg b')
  rw [← C.hproj b']
  have h1 : C.I C.A (C.fibreClass b') = 1 :=
    inter_polarized_eq_one C.I C.A C.sigCls' C.kB' (C.fibreClass b') C.b
      C.hA' (C.hsigF b') (C.hkBF' b')
  have h2 : C.I C.A (C.fibreClass b') =
      C.I C.Dnef (C.fibreClass b') + (C.b - 1) * C.I C.kB (C.fibreClass b') :=
    inter_decomp_eq C.I C.A C.Dnef C.kB (C.fibreClass b') C.b
      (demarkingGen_A_eq_Dnef_add C)
  linarith

/-- The image of every `π'`-fibre under `π` is a singleton point in `B`. -/
theorem demarkingGen_image_eq_singleton (C : DemarkingGen X B B' N Div) (b' : B') :
    ∃ p : B, C.π '' (C.π' ⁻¹' {b'}) = {p} :=
  C.himage_point b' (demarkingGen_not_isCurveB_image C b')

/-- `π` is constant on `π'`-fibres: `π' x = π' y → π x = π y`. -/
theorem demarkingGen_pi_eq_of_pi'_eq (C : DemarkingGen X B B' N Div) {x y : X}
    (hxy : C.π' x = C.π' y) : C.π x = C.π y := by
  obtain ⟨p, hp⟩ := demarkingGen_image_eq_singleton C (C.π' x)
  have hx : C.π x ∈ C.π '' (C.π' ⁻¹' ({C.π' x} : Set B')) :=
    ⟨x, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr rfl), rfl⟩
  have hy : C.π y ∈ C.π '' (C.π' ⁻¹' ({C.π' x} : Set B')) :=
    ⟨y, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hxy.symm), rfl⟩
  rw [hp] at hx hy
  exact (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm

/-- Reverse factorization: `π` factors through `π'`. -/
theorem demarkingGen_exists_beta (C : DemarkingGen X B B' N Div) :
    ∃ β : B' → B, ∀ x : X, β (C.π' x) = C.π x :=
  exists_comp_of_fibre_compat (demarkingGen_surj_second C)
    (fun _ _ h => demarkingGen_pi_eq_of_pi'_eq C h)

/-- **`hrigid` derived:** any map `α : B → B'` with `α (π x) = π' x` is bijective. -/
theorem demarkingGen_bijective_of_comp (C : DemarkingGen X B B' N Div) (α : B → B')
    (hα : ∀ x : X, α (C.π x) = C.π' x) : Function.Bijective α := by
  obtain ⟨β, hβ⟩ := demarkingGen_exists_beta C
  have hπsurj : Function.Surjective C.π := demarkingGen_surj C
  have hπ'surj : Function.Surjective C.π' := demarkingGen_surj_second C
  have hβα : ∀ b : B, β (α b) = b := by
    intro b
    obtain ⟨x, hx⟩ := hπsurj b
    calc β (α b) = β (α (C.π x)) := by rw [hx]
      _ = β (C.π' x) := by rw [hα x]
      _ = C.π x := hβ x
      _ = b := hx
  have hαβ : ∀ b' : B', α (β b') = b' := by
    intro b'
    obtain ⟨x, hx⟩ := hπ'surj b'
    calc α (β b') = α (β (C.π' x)) := by rw [hx]
      _ = α (C.π x) := by rw [hβ x]
      _ = C.π' x := hα x
      _ = b' := hx
  constructor
  · intro b₁ b₂ hbb
    calc b₁ = β (α b₁) := (hβα b₁).symm
      _ = β (α b₂) := by rw [hbb]
      _ = b₂ := hβα b₂
  · intro b'
    exact ⟨β b', hαβ b'⟩

/-- `h⁰(m σ) = 1` for **all** `m : ℕ` by induction, using `h0_zero`, `hLES`,
`h0ω_vanish`, and `h0_pos`. Because this holds for every `m`, the existential
torsion-safe `hsecond` suffices completely. -/
theorem demarkingGen_h0_smul_eq_one (C : DemarkingGen X B B' N Div) :
    ∀ m : ℕ, C.h0 (m • C.σd) = 1 := by
  intro m
  induction m with
  | zero => simpa using C.h0_zero
  | succ m ih =>
      show C.h0 ((m + 1) • C.σd) = 1
      have h1 := C.hLES m
      have h2 := C.h0ω_vanish m
      have h3 := C.h0_pos ((m + 1) • C.σd)
      omega

/-- From the existential torsion-safe `hsecond` and `h⁰(m σ) = 1` for all `m`,
we deduce `σ' ⊆ σ`. -/
theorem demarkingGen_sigma_prime_subset (C : DemarkingGen X B B' N Div) :
    C.σ' ⊆ C.σ := by
  by_cases hne : C.σ' = C.σ
  · rw [hne]
  · obtain ⟨m, hm, E, hElin, hEsub⟩ := C.hsecond hne
    have hE_eq : E = m • C.σd :=
      C.hlinSys_unique (m • C.σd) E (demarkingGen_h0_smul_eq_one C m) hElin
    rw [hE_eq, C.hsupp_smul m hm, C.hsupp_σd] at hEsub
    exact hEsub

/-- **`hF'_curve` derived:** every fibre of `π'` is an irreducible curve in `X`. -/
theorem demarkingGen_isCurveX_preimage (C : DemarkingGen X B B' N Div) (b' : B') :
    C.IsCurveX (C.π' ⁻¹' {b'}) := by
  obtain ⟨β, hβ⟩ := demarkingGen_exists_beta C
  have hβinj : Function.Injective β := by
    intro b'₁ b'₂ hbb
    have hb1 : b'₁ ∈ C.π' '' C.σ' := by rw [C.hsec'.1]; exact Set.mem_univ b'₁
    have hb2 : b'₂ ∈ C.π' '' C.σ' := by rw [C.hsec'.1]; exact Set.mem_univ b'₂
    obtain ⟨x₁, hx₁σ', hx₁π⟩ := hb1
    obtain ⟨x₂, hx₂σ', hx₂π⟩ := hb2
    have hx₁σ : x₁ ∈ C.σ := demarkingGen_sigma_prime_subset C hx₁σ'
    have hx₂σ : x₂ ∈ C.σ := demarkingGen_sigma_prime_subset C hx₂σ'
    have hπx : C.π x₁ = C.π x₂ := by
      calc C.π x₁ = β (C.π' x₁) := (hβ x₁).symm
        _ = β b'₁ := by rw [hx₁π]
        _ = β b'₂ := by rw [hbb]
        _ = β (C.π' x₂) := by rw [hx₂π]
        _ = C.π x₂ := hβ x₂
    have hxx : x₁ = x₂ := C.hsec.2 hx₁σ hx₂σ hπx
    calc b'₁ = C.π' x₁ := hx₁π.symm
      _ = C.π' x₂ := by rw [hxx]
      _ = b'₂ := hx₂π
  have hpre : C.π' ⁻¹' ({b'} : Set B') = C.π ⁻¹' ({β b'} : Set B) := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      have hx' : C.π' x = b' := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hx)
      apply Set.mem_preimage.mpr
      apply Set.mem_singleton_iff.mpr
      calc C.π x = β (C.π' x) := (hβ x).symm
        _ = β b' := by rw [hx']
    · intro hx
      have hx' : C.π x = β b' := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hx)
      apply Set.mem_preimage.mpr
      apply Set.mem_singleton_iff.mpr
      apply hβinj
      rw [hβ x, hx']
  rw [hpre]
  exact C.hF_curve (β b')

/-- Every `π'`-fibre coincides with a `π`-fibre, via the derived `hF'_curve` and
curve antisymmetry. -/
theorem demarkingGen_exists_preimage_eq (C : DemarkingGen X B B' N Div) (b' : B') :
    ∃ p : B, C.π' ⁻¹' {b'} = C.π ⁻¹' {p} := by
  obtain ⟨p, hp⟩ := demarkingGen_image_eq_singleton C b'
  refine ⟨p, ?_⟩
  apply C.hcurve_antisym _ _ (demarkingGen_isCurveX_preimage C b') (C.hF_curve p)
  intro x hx
  have hxim : C.π x ∈ C.π '' (C.π' ⁻¹' {b'}) := ⟨x, hx, rfl⟩
  rw [hp] at hxim
  have hxp : C.π x = p := Set.mem_singleton_iff.mp hxim
  exact Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hxp)

/-- **Generalized de-marking theorem (`dimB ≥ 2`, `m₀ ≥ 1`, `2 ≤ b`, `2 ≤ (b - 1) * m₀`):**
derives `hπ_surj`, `hrigid`, and `hF'_curve` internally and uses the torsion-safe
existential `hsecond` to prove `σ' = σ` and `π' = α ∘ π` for an equivalence `α : B ≃ B'`.

Honesty note: hypothesis-driven theorem over the `Prop` package `DemarkingGen`; not a
formalized scheme-level construction of elliptic Calabi–Yau `d`-folds. -/
theorem weierstrass_gen_demarking (C : DemarkingGen X B B' N Div) :
    C.σ' = C.σ ∧ ∃ α : B ≃ B', C.π' = (α : B → B') ∘ C.π := by
  have hfib : ∀ b' : B', ∃ p : B, C.π' ⁻¹' {b'} = C.π ⁻¹' {p} :=
    fun b' => demarkingGen_exists_preimage_eq C b'
  have hcompat : ∀ x y : X, C.π x = C.π y → C.π' x = C.π' y :=
    fibre_compat_of_preimage_eq hfib
  obtain ⟨α, hα⟩ := exists_comp_of_fibre_compat (demarkingGen_surj C) hcompat
  have hbij : Function.Bijective α := demarkingGen_bijective_of_comp C α hα
  have hsec'π : C.π '' C.σ' = Set.univ ∧ Set.InjOn C.π C.σ' :=
    isSection_comp_of_injective hα hbij.1 C.hsec'
  have hsub : C.σ' ⊆ C.σ := demarkingGen_sigma_prime_subset C
  refine ⟨eq_of_le_of_isSection C.hsec hsec'π hsub, ⟨Equiv.ofBijective α hbij, ?_⟩⟩
  funext x
  exact (hα x).symm

/-- **Embedding `DemarkingCore → DemarkingGen`** (`dimB = 2`, `m₀ = 3`, `b ≥ 2`),
instantiating the existential torsion-safe `hsecond` at `m = 2`. -/
def DemarkingCore.toDemarkingGen (C : DemarkingCore X B B' N Div) :
    DemarkingGen X B B' N Div where
  dimB := 2
  π := C.π
  π' := C.π'
  σ := C.σ
  σ' := C.σ'
  I := C.I
  A := C.A
  sigCls := C.sigCls
  sigCls' := C.sigCls'
  kB := C.kB
  kB' := C.kB'
  Dnef := C.Dnef
  b := C.b
  m₀ := 3
  fibreClass := C.fibreClass
  degC := C.degC
  IsCurveB := C.IsCurveB
  IsCurveX := C.IsCurveX
  h0 := C.h0
  h0ω := C.h0ω
  σd := C.σd
  supp := C.supp
  LinearlyEquivalent := C.LinearlyEquivalent
  hdimB := by decide
  hb := C.hb
  hm₀ := by decide
  hbm₀ := by have := C.hb; omega
  hA := C.hA
  hA' := C.hA'
  hDnef_def := C.hDnef_def
  hsigF := C.hsigF
  hkBF' := C.hkBF'
  hnef := C.hnef
  hproj := C.hproj
  hdeg := C.hdeg
  hF_curve := C.hF_curve
  hcurve_antisym := C.hcurve_antisym
  himage_point := C.himage_point
  hsec := C.hsec
  hsec' := C.hsec'
  h0_zero := C.h0_zero
  hLES := C.hLES
  h0ω_vanish := C.h0ω_vanish
  h0_pos := C.h0_pos
  hlinSys_unique := C.hlinSys_unique
  hsupp_smul := C.hsupp_smul
  hsupp_σd := C.hsupp_σd
  hsecond := fun hne => ⟨2, by decide, C.hsecond 2 (by decide) hne⟩

/-- Recovery of `weierstrass_cy3_demarking_core` from `weierstrass_gen_demarking` via
`DemarkingCore.toDemarkingGen`. -/
theorem weierstrass_cy3_demarking_via_gen (C : DemarkingCore X B B' N Div) :
    C.σ' = C.σ ∧ ∃ α : B ≃ B', C.π' = (α : B → B') ∘ C.π :=
  weierstrass_gen_demarking C.toDemarkingGen

end DemarkingGenProofs

/-! ### Satisfiability witness for `DemarkingGen` (discrete, not geometric) -/

/-- Generalized `hdeg` helper for `π = π' = Prod.fst` and `IsCurveB = isCurveBTwoPoints`,
valid for any degree bound `m₀ : ℤ`. -/
theorem hdeg_fst_singleton_gen (m₀ : ℤ) (degC : ℤ → ℤ) :
    ∀ b' : ℤ, isCurveBTwoPoints
      ((Prod.fst : ℤ × ℤ → ℤ) '' ((Prod.fst : ℤ × ℤ → ℤ) ⁻¹' ({b'} : Set ℤ))) →
      m₀ ≤ degC b' := by
  intro b' hC
  rw [image_preimage_fst b'] at hC
  exact (not_isCurveBTwoPoints_singleton b' hC).elim

/-- Concrete satisfiability witness for `DemarkingGen (ℤ × ℤ) ℤ ℤ ℤ ℕ` for **every**
valid triple `(dimB, m₀, b)` with `2 ≤ dimB`, `2 ≤ b`, `1 ≤ m₀`, `2 ≤ (b - 1) * m₀`.

**Honesty note:** this is a discrete consistency witness for the hypothesis package,
**not** an elliptic Calabi–Yau `d`-fold over a Fano base. -/
def demarkingGenModel (dimB : ℕ) (m₀ b : ℤ)
    (hdimB : 2 ≤ dimB) (hb : 2 ≤ b) (hm₀ : 1 ≤ m₀) (hbm₀ : 2 ≤ (b - 1) * m₀) :
    DemarkingGen (ℤ × ℤ) ℤ ℤ ℤ ℕ where
  dimB := dimB
  π := Prod.fst
  π' := Prod.fst
  σ := {p : ℤ × ℤ | p.2 = 0}
  σ' := {p : ℤ × ℤ | p.2 = 0}
  I := mulPairing
  A := 1
  sigCls := 1 + b
  sigCls' := 1
  kB := -1
  kB' := 0
  Dnef := b
  b := b
  m₀ := m₀
  fibreClass := fun _ : ℤ => (1 : ℤ)
  degC := fun _ : ℤ => (-1 : ℤ)
  IsCurveB := isCurveBTwoPoints
  IsCurveX := isCurveXFstFibres
  h0 := fun _ : ℕ => (1 : ℕ)
  h0ω := fun _ : ℕ => (0 : ℕ)
  σd := (1 : ℕ)
  supp := fun _ : ℕ => {p : ℤ × ℤ | p.2 = 0}
  LinearlyEquivalent := fun U V : ℕ => U = V
  hdimB := hdimB
  hb := hb
  hm₀ := hm₀
  hbm₀ := hbm₀
  hA := by rw [Int.zsmul_eq_mul]; ring
  hA' := by rw [Int.zsmul_eq_mul]; ring
  hDnef_def := by ring
  hsigF := by intro _; simp
  hkBF' := by intro _; simp
  hnef := by intro _; simp; linarith
  hproj := by intro _; simp
  hdeg := hdeg_fst_singleton_gen m₀ _
  hF_curve := fun p => ⟨p, rfl⟩
  hcurve_antisym := hcurve_antisym_fstFibres
  himage_point := fun b' _ => himage_point_fst b'
  hsec := isSection_prod_fst 0
  hsec' := isSection_prod_fst 0
  h0_zero := rfl
  hLES := by intro _; change (1 : ℕ) ≤ 1 + 0; omega
  h0ω_vanish := by intro _; rfl
  h0_pos := by intro _; exact Nat.le_refl 1
  hlinSys_unique := by intro _ _ _ hVU; exact hVU
  hsupp_smul := by intro _ _; rfl
  hsupp_σd := rfl
  hsecond := fun hne => (hne rfl).elim

/-- `DemarkingGen (ℤ × ℤ) ℤ ℤ ℤ ℕ` is inhabited for every valid `(dimB, m₀, b)`. -/
theorem demarkingGenModel_nonempty (dimB : ℕ) (m₀ b : ℤ)
    (hdimB : 2 ≤ dimB) (hb : 2 ≤ b) (hm₀ : 1 ≤ m₀) (hbm₀ : 2 ≤ (b - 1) * m₀) :
    Nonempty (DemarkingGen (ℤ × ℤ) ℤ ℤ ℤ ℕ) :=
  ⟨demarkingGenModel dimB m₀ b hdimB hb hm₀ hbm₀⟩

/-- `weierstrass_gen_demarking` instantiates on every `demarkingGenModel`. -/
theorem demarkingGenModel_demarking (dimB : ℕ) (m₀ b : ℤ)
    (hdimB : 2 ≤ dimB) (hb : 2 ≤ b) (hm₀ : 1 ≤ m₀) (hbm₀ : 2 ≤ (b - 1) * m₀) :
    let M := demarkingGenModel dimB m₀ b hdimB hb hm₀ hbm₀
    M.σ' = M.σ ∧ ∃ α : ℤ ≃ ℤ, M.π' = (α : ℤ → ℤ) ∘ M.π :=
  weierstrass_gen_demarking (demarkingGenModel dimB m₀ b hdimB hb hm₀ hbm₀)

/-! ## 2. All 10 smooth del Pezzo base families, volume polynomials, and `d ≥ 4` -/

/-- Enumeration of the 10 smooth complex del Pezzo surface families:
`ℙ²`, `ℙ¹ × ℙ¹`, and `Bl_k ℙ²` for `k = 1, …, 8` (in general position). -/
inductive DelPezzoFamily where
  | P2
  | P1xP1
  | Bl1
  | Bl2
  | Bl3
  | Bl4
  | Bl5
  | Bl6
  | Bl7
  | Bl8
  deriving DecidableEq, Repr

/-- Anti-canonical self-intersection degree `(-K_B)² = K_B²` for each of the 10 smooth
del Pezzo surface families (`9, 8, 8, 7, 6, 5, 4, 3, 2, 1`). -/
def DelPezzoFamily.anticanonicalDeg : DelPezzoFamily → ℤ
  | .P2 => 9
  | .P1xP1 => 8
  | .Bl1 => 8
  | .Bl2 => 7
  | .Bl3 => 6
  | .Bl4 => 5
  | .Bl5 => 4
  | .Bl6 => 3
  | .Bl7 => 2
  | .Bl8 => 1

/-- Best uniform integer lower bound `m₀` on `(-K_B) · C` for irreducible curves `C ⊂ B`:
`3` on `ℙ²`, `2` on `ℙ¹ × ℙ¹`, and `1` on `Bl₁ ℙ²` through `Bl₈ ℙ²` (attained by
`(-1)`-curves). -/
def DelPezzoFamily.minCurveDeg : DelPezzoFamily → ℤ
  | .P2 => 3
  | .P1xP1 => 2
  | .Bl1 => 1
  | .Bl2 => 1
  | .Bl3 => 1
  | .Bl4 => 1
  | .Bl5 => 1
  | .Bl6 => 1
  | .Bl7 => 1
  | .Bl8 => 1

/-- Minimum polarization coefficient `b` required by the Step 1–4 de-marking chain:
`2` for `ℙ²` and `ℙ¹ × ℙ¹`, and `3` for `Bl₁ ℙ²` through `Bl₈ ℙ²`. -/
def DelPezzoFamily.minPolB : DelPezzoFamily → ℤ
  | .P2 => 2
  | .P1xP1 => 2
  | .Bl1 => 3
  | .Bl2 => 3
  | .Bl3 => 3
  | .Bl4 => 3
  | .Bl5 => 3
  | .Bl6 => 3
  | .Bl7 => 3
  | .Bl8 => 3

/-- Complete list of the 10 smooth del Pezzo families. -/
def DelPezzoFamily.allFamilies : List DelPezzoFamily :=
  [.P2, .P1xP1, .Bl1, .Bl2, .Bl3, .Bl4, .Bl5, .Bl6, .Bl7, .Bl8]

/-- There are exactly 10 smooth del Pezzo families in `DelPezzoFamily.allFamilies`. -/
theorem DelPezzoFamily.allFamilies_length : DelPezzoFamily.allFamilies.length = 10 := rfl

/-- The 10 entries of `DelPezzoFamily.allFamilies` are pairwise distinct. -/
theorem DelPezzoFamily.allFamilies_nodup : DelPezzoFamily.allFamilies.Nodup := by decide

/-- Every `DelPezzoFamily` constructor appears in `DelPezzoFamily.allFamilies`. -/
theorem DelPezzoFamily.mem_allFamilies (F : DelPezzoFamily) :
    F ∈ DelPezzoFamily.allFamilies := by
  cases F <;> simp [DelPezzoFamily.allFamilies]

/-- Every smooth del Pezzo surface satisfies `1 ≤ K_B² ≤ 9`. -/
theorem DelPezzoFamily.anticanonicalDeg_bounds (F : DelPezzoFamily) :
    1 ≤ F.anticanonicalDeg ∧ F.anticanonicalDeg ≤ 9 := by
  cases F <;> decide

/-- Every smooth del Pezzo surface satisfies `1 ≤ m₀`. -/
theorem DelPezzoFamily.minCurveDeg_pos (F : DelPezzoFamily) :
    1 ≤ F.minCurveDeg := by
  cases F <;> decide

/-- Exact characterization of `minPolB` for all 10 smooth del Pezzo families:
`F.minPolB ≤ b ↔ (2 ≤ b ∧ 2 ≤ (b - 1) * F.minCurveDeg)`. -/
theorem DelPezzoFamily.minPolB_iff (F : DelPezzoFamily) (b : ℤ) :
    F.minPolB ≤ b ↔ (2 ≤ b ∧ 2 ≤ (b - 1) * F.minCurveDeg) := by
  cases F <;> dsimp [DelPezzoFamily.minPolB, DelPezzoFamily.minCurveDeg] <;> omega

/-- General positivity of the Weierstrass elliptic CY `d`-fold volume coefficient
`weierstrassVolCoeff d c * KBdeg` for `d ≥ 2`, `KBdeg > 0`, and `c > 1/12`.
Reuses `weierstrassVolCoeff` and `weierstrassVolCoeff_pos` from `Weierstrass7Brane.lean`. -/
theorem weierstrass_gen_volume_pos {d : ℕ} (hd : 2 ≤ d) {KBdeg : ℤ} (hK : 0 < KBdeg)
    {c : ℚ} (hc : 1 / 12 < c) :
    0 < weierstrassVolCoeff d c * (KBdeg : ℚ) := by
  have hvol : 0 < weierstrassVolCoeff d c := weierstrassVolCoeff_pos (by omega) hc
  have hKq : (0 : ℚ) < (KBdeg : ℚ) := Int.cast_pos.mpr hK
  exact mul_pos hvol hKq

/-- Expanded form of `weierstrass_gen_volume_pos`:
`((12 * c) ^ d - (12 * c - 1) ^ d) * KBdeg > 0` for `d ≥ 2`, `KBdeg > 0`, `c > 1/12`. -/
theorem weierstrass_gen_volume_expanded_pos {d : ℕ} (hd : 2 ≤ d) {KBdeg : ℤ} (hK : 0 < KBdeg)
    {c : ℚ} (hc : 1 / 12 < c) :
    0 < ((12 * c) ^ d - (12 * c - 1) ^ d) * (KBdeg : ℚ) :=
  weierstrass_gen_volume_pos hd hK hc

/-- Explicit volume polynomial `σ'(t) = ((12c)^d - (12c - 1)^d) · KBdeg · t^d ∈ ℚ[X]`
for a minimal Weierstrass elliptic CY `d`-fold over a base with `(-K_B)^{d-1} = KBdeg`.
Reuses `weierstrassVolCoeff` from `Weierstrass7Brane.lean`. -/
noncomputable def sigmaPoly (d : ℕ) (KBdeg : ℤ) (c : ℚ) : ℚ[X] :=
  Polynomial.monomial d (weierstrassVolCoeff d c * (KBdeg : ℚ))

/-- `sigmaPoly d KBdeg c` has degree at most `d`. -/
theorem sigmaPoly_natDegree_le (d : ℕ) (KBdeg : ℤ) (c : ℚ) :
    (sigmaPoly d KBdeg c).natDegree ≤ d :=
  Polynomial.natDegree_monomial_le _

/-- In the ampleness range `d ≥ 2`, `KBdeg > 0`, `c > 1/12`, `sigmaPoly d KBdeg c` has
exact degree `d`. -/
theorem sigmaPoly_natDegree_eq {d : ℕ} (hd : 2 ≤ d) {KBdeg : ℤ} (hK : 0 < KBdeg)
    {c : ℚ} (hc : 1 / 12 < c) :
    (sigmaPoly d KBdeg c).natDegree = d :=
  Polynomial.natDegree_monomial_eq d (ne_of_gt (weierstrass_gen_volume_pos hd hK hc))

/-- Evaluation identity for `sigmaPoly`:
`(sigmaPoly d KBdeg c).eval t = ((12 * c) ^ d - (12 * c - 1) ^ d) * KBdeg * t ^ d`. -/
theorem sigmaPoly_eval (d : ℕ) (KBdeg : ℤ) (c t : ℚ) :
    (sigmaPoly d KBdeg c).eval t =
      ((12 * c) ^ d - (12 * c - 1) ^ d) * (KBdeg : ℚ) * t ^ d := by
  rw [sigmaPoly, Polynomial.eval_monomial, weierstrassVolCoeff]

/-- CY3 over `ℙ²` (`d = 3, K_B² = 9, c = 1/4`): `σ'(t) = 171 * t ^ 3`. -/
theorem sigmaPoly_P2_quarter_eval (t : ℚ) :
    (sigmaPoly 3 9 (1 / 4)).eval t = 171 * t ^ 3 := by
  rw [sigmaPoly_eval]
  have h : ((12 * (1 / 4 : ℚ)) ^ 3 - (12 * (1 / 4 : ℚ) - 1) ^ 3) * ((9 : ℤ) : ℚ) = 171 := by
    norm_num
  rw [h]

/-- CY3 over `ℙ¹ × ℙ¹` (`d = 3, K_B² = 8, c = 1/4`): `σ'(t) = 152 * t ^ 3`. -/
theorem sigmaPoly_P1xP1_quarter_eval (t : ℚ) :
    (sigmaPoly 3 8 (1 / 4)).eval t = 152 * t ^ 3 := by
  rw [sigmaPoly_eval]
  have h : ((12 * (1 / 4 : ℚ)) ^ 3 - (12 * (1 / 4 : ℚ) - 1) ^ 3) * ((8 : ℤ) : ℚ) = 152 := by
    norm_num
  rw [h]

/-- CY3 over any smooth del Pezzo base `F` (`d = 3, c = 1/4`):
`σ'(t) = 19 * K_B² * t ^ 3`. -/
theorem sigmaPoly_delPezzo_quarter_eval (F : DelPezzoFamily) (t : ℚ) :
    (sigmaPoly 3 F.anticanonicalDeg (1 / 4)).eval t =
      19 * (F.anticanonicalDeg : ℚ) * t ^ 3 := by
  rw [sigmaPoly_eval]
  have h : (12 * (1 / 4 : ℚ)) ^ 3 - (12 * (1 / 4 : ℚ) - 1) ^ 3 = 19 := by norm_num
  rw [h]

/-- Explicit `d = 3, c = 1/4` volume polynomials for all 10 smooth del Pezzo families. -/
theorem sigmaPoly_delPezzo_all_quarter_eval (t : ℚ) :
    (sigmaPoly 3 DelPezzoFamily.P2.anticanonicalDeg (1 / 4)).eval t = 171 * t ^ 3 ∧
    (sigmaPoly 3 DelPezzoFamily.P1xP1.anticanonicalDeg (1 / 4)).eval t = 152 * t ^ 3 ∧
    (sigmaPoly 3 DelPezzoFamily.Bl1.anticanonicalDeg (1 / 4)).eval t = 152 * t ^ 3 ∧
    (sigmaPoly 3 DelPezzoFamily.Bl2.anticanonicalDeg (1 / 4)).eval t = 133 * t ^ 3 ∧
    (sigmaPoly 3 DelPezzoFamily.Bl3.anticanonicalDeg (1 / 4)).eval t = 114 * t ^ 3 ∧
    (sigmaPoly 3 DelPezzoFamily.Bl4.anticanonicalDeg (1 / 4)).eval t = 95 * t ^ 3 ∧
    (sigmaPoly 3 DelPezzoFamily.Bl5.anticanonicalDeg (1 / 4)).eval t = 76 * t ^ 3 ∧
    (sigmaPoly 3 DelPezzoFamily.Bl6.anticanonicalDeg (1 / 4)).eval t = 57 * t ^ 3 ∧
    (sigmaPoly 3 DelPezzoFamily.Bl7.anticanonicalDeg (1 / 4)).eval t = 38 * t ^ 3 ∧
    (sigmaPoly 3 DelPezzoFamily.Bl8.anticanonicalDeg (1 / 4)).eval t = 19 * t ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [sigmaPoly_delPezzo_quarter_eval]; congr 1;
      norm_num [DelPezzoFamily.anticanonicalDeg])

/-- Every smooth del Pezzo base has strictly positive CY3 volume coefficient at `c = 1/4`. -/
theorem sigmaPoly_delPezzo_quarter_pos (F : DelPezzoFamily) :
    0 < weierstrassVolCoeff 3 (1 / 4) * (F.anticanonicalDeg : ℚ) := by
  have hK : 0 < F.anticanonicalDeg := by linarith [(F.anticanonicalDeg_bounds).1]
  exact weierstrass_gen_volume_pos (by decide : 2 ≤ 3) hK (by norm_num : (1 : ℚ) / 12 < 1 / 4)

/-- CY4 over `ℙ³` (`d = 4, (-K_B)³ = 64, c = 1/4`): `σ'(t) = 4160 * t ^ 4`. -/
theorem sigmaPoly_P3_quarter_eval (t : ℚ) :
    (sigmaPoly 4 64 (1 / 4)).eval t = 4160 * t ^ 4 := by
  rw [sigmaPoly_eval]
  have h : ((12 * (1 / 4 : ℚ)) ^ 4 - (12 * (1 / 4 : ℚ) - 1) ^ 4) * ((64 : ℤ) : ℚ) = 4160 := by
    norm_num
  rw [h]

/-- Distinct `K_B²` values yield distinct volume polynomials (`171 t³ ≠ 152 t³`),
so fixing a single `σ'(t)` polynomial requires fixing `K_B²`. -/
theorem sigmaPoly_P2_ne_P1xP1 :
    sigmaPoly 3 9 (1 / 4) ≠ sigmaPoly 3 8 (1 / 4) := by
  intro h
  have h1 := congrArg (fun p : ℚ[X] => p.eval 1) h
  rw [sigmaPoly_P2_quarter_eval, sigmaPoly_P1xP1_quarter_eval] at h1
  norm_num at h1

/-- **`d ≥ 4` higher-dimensional de-marking corollary (`dimB = d - 1 ≥ 3`):**
because the elliptic fibre `F'` of `π'` remains 1-dimensional in every ambient dimension
`d ≥ 4`, the exact same 1D fibre intersection chain, singleton-image deduction, base
factorization, and `h⁰(m σ) = 1` argument yield `σ' = σ` and `π' = α ∘ π` for an
equivalence `α : B ≃ B'`.

Honesty note: hypothesis-driven skeleton over `DemarkingGen`; instantiating `IsCurveB`,
`himage_point`, `hdeg`, `hnef`, and `h0ω_vanish` on actual Fano `(d - 1)`-folds remains
open. -/
theorem weierstrass_higher_dim_demarking
    {X : Type uX} {B : Type uB} {B' : Type uB'} {N : Type uN} [AddCommGroup N]
    {Div : Type uD} [AddCommMonoid Div]
    (C : DemarkingGen X B B' N Div)
    (d : ℕ) (hd : 4 ≤ d) (hdim : C.dimB = d - 1) :
    3 ≤ C.dimB ∧
    C.dimB + 1 = d ∧
    (∀ b' : B',
      C.I C.A (C.fibreClass b') = 1 ∧
      C.I C.A (C.fibreClass b') =
        C.I C.Dnef (C.fibreClass b') + (C.b - 1) * C.degC b' ∧
      ¬ C.IsCurveB (C.π '' (C.π' ⁻¹' {b'}))) ∧
    C.σ' = C.σ ∧
    ∃ α : B ≃ B', C.π' = (α : B → B') ∘ C.π := by
  refine ⟨by omega, by omega, ?_, weierstrass_gen_demarking C⟩
  intro b'
  have h1 : C.I C.A (C.fibreClass b') = 1 :=
    inter_polarized_eq_one C.I C.A C.sigCls' C.kB' (C.fibreClass b') C.b
      C.hA' (C.hsigF b') (C.hkBF' b')
  have h2 : C.I C.A (C.fibreClass b') =
      C.I C.Dnef (C.fibreClass b') + (C.b - 1) * C.degC b' := by
    rw [← C.hproj b']
    exact inter_decomp_eq C.I C.A C.Dnef C.kB (C.fibreClass b') C.b
      (demarkingGen_A_eq_Dnef_add C)
  exact ⟨h1, h2, demarkingGen_not_isCurveB_image C b'⟩

/-! ## 3. Sharpness and failure-boundary negative theorems (unconditional) -/

/-- **Sharpness of `b ≥ 3` for `m₀ = 1` (e.g. `Bl₁ ℙ²` through `Bl₈ ℙ²`):**
at `m₀ = 1` and `b = 2`, the intersection triple `(interA, interD, interL) = (1, 0, 1)`
satisfies `interA = 1`, `interA = interD + (b - 1) * interL`, `0 ≤ interD`, and
`m₀ ≤ interL`, while `2 ≤ (b - 1) * m₀` fails. -/
theorem delPezzo_b2_no_contradiction :
    ∃ interA interD interL : ℤ,
      (interA, interD, interL) = (1, 0, 1) ∧
      interA = 1 ∧
      interA = interD + ((2 : ℤ) - 1) * interL ∧
      0 ≤ interD ∧
      (1 : ℤ) ≤ interL ∧
      ¬ (2 ≤ ((2 : ℤ) - 1) * 1) :=
  ⟨1, 0, 1, by decide⟩

private def genSigma0 : Set (ℤ × ℤ) := {p : ℤ × ℤ | p.2 = 0}

private def genSigma1 : Set (ℤ × ℤ) := {p : ℤ × ℤ | p.2 = 1}

private def genSigmaAlt : Set (ℤ × ℤ) := {p : ℤ × ℤ | p.1 = 0}

private def secSupp (σ σ' : Set (ℤ × ℤ)) (d : ℕ × ℕ) : Set (ℤ × ℤ) :=
  (if d.1 = 0 then ∅ else σ) ∪ (if d.2 = 0 then ∅ else σ')

private theorem genSigma1_ne_genSigma0 : genSigma1 ≠ genSigma0 := by
  intro heq
  have hm : ((0 : ℤ), (1 : ℤ)) ∈ genSigma1 := rfl
  rw [heq] at hm
  have h10 : (1 : ℤ) = 0 := hm
  omega

private theorem genSigmaAlt_ne_genSigma0 : genSigmaAlt ≠ genSigma0 := by
  intro heq
  have hm : ((0 : ℤ), (1 : ℤ)) ∈ genSigmaAlt := rfl
  rw [heq] at hm
  have h10 : (1 : ℤ) = 0 := hm
  omega

private theorem genSigma1_subset_secSupp_snd_ne {E : ℕ × ℕ}
    (hsub : genSigma1 ⊆ secSupp genSigma0 genSigma1 E) : E.2 ≠ 0 := by
  have hm : ((0 : ℤ), (1 : ℤ)) ∈ secSupp genSigma0 genSigma1 E := hsub rfl
  intro hE2
  by_cases hE1 : E.1 = 0 <;> simp [secSupp, hE1, hE2, genSigma0] at hm

/-- **Failure boundary for non-`(1, b)` polarizations (modeling `A = σ₀ + σ_P + 10 H_B`):**
on `Div = ℕ × ℕ` (multiplicities of `σ₀` and `σ_P`) with `σd = (1, 0)`, `U = (1, 1)`,
`h0 (a, b) = if 1 ≤ a ∧ 1 ≤ b then 2 else 1`, and `non1bLinEq (a₁, b₁) (a₂, b₂) := a₁ + b₁ = a₂ + b₂`:
every non-`hlinSys_unique` field of `DemarkingGen` holds simultaneously with `h0 U = 2`,
`∃ V ≠ U, non1bLinEq V U`, `¬ hlinSys_unique`, and `σ' ≠ σ`.

**Honesty note:** combinatorial countermodel showing why `hlinSys_unique` is essential
when the polarization involves a moving divisor `U` with `h0 U = 2`. In `DemarkingGen`,
`h0_zero + hLES + h0ω_vanish + h0_pos` already force `h0 (m • σd) = 1`, so `hlinSys_unique`
necessarily fails at `m • σd` as well when `hsecond` holds and `σ' ≠ σ`; here `non1bLinEq`
does not preserve `h0` between `(2, 0)` and `(1, 1)`. -/
theorem non_1b_polarization_counterexample :
    let π : ℤ × ℤ → ℤ := Prod.fst
    let σ : Set (ℤ × ℤ) := {p : ℤ × ℤ | p.2 = 0}
    let σ' : Set (ℤ × ℤ) := {p : ℤ × ℤ | p.2 = 1}
    let h0 : ℕ × ℕ → ℕ := fun d => if 1 ≤ d.1 ∧ 1 ≤ d.2 then 2 else 1
    let h0ω : ℕ → ℕ := fun _ => 0
    let σd : ℕ × ℕ := (1, 0)
    let U : ℕ × ℕ := (1, 1)
    let supp : ℕ × ℕ → Set (ℤ × ℤ) := fun d =>
      (if d.1 = 0 then ∅ else σ) ∪ (if d.2 = 0 then ∅ else σ')
    let linEq : ℕ × ℕ → ℕ × ℕ → Prop := fun E₁ E₂ => E₁.1 + E₁.2 = E₂.1 + E₂.2
    (2 ≤ (2 : ℕ)) ∧
    (2 ≤ (2 : ℤ)) ∧
    (1 ≤ (3 : ℤ)) ∧
    (2 ≤ ((2 : ℤ) - 1) * 3) ∧
    ((1 : ℤ) = 3 + (2 : ℤ) • (-1 : ℤ)) ∧
    ((1 : ℤ) = 1 + (2 : ℤ) • (0 : ℤ)) ∧
    ((2 : ℤ) = 3 + (-1 : ℤ)) ∧
    (∀ b' : ℤ, mulPairing 1 1 = 1) ∧
    (∀ b' : ℤ, mulPairing 0 1 = 0) ∧
    (∀ b' : ℤ, 0 ≤ mulPairing 2 1) ∧
    (∀ b' : ℤ, mulPairing (-1) 1 = (-1 : ℤ)) ∧
    (∀ b' : ℤ, isCurveBTwoPoints (π '' (π ⁻¹' {b'})) → (3 : ℤ) ≤ -1) ∧
    (∀ p : ℤ, isCurveXFstFibres (π ⁻¹' {p})) ∧
    (∀ S T : Set (ℤ × ℤ), isCurveXFstFibres S → isCurveXFstFibres T → S ⊆ T → S = T) ∧
    (∀ b' : ℤ, ¬ isCurveBTwoPoints (π '' (π ⁻¹' {b'})) → ∃ p : ℤ, π '' (π ⁻¹' {b'}) = {p}) ∧
    (π '' σ = Set.univ ∧ Set.InjOn π σ) ∧
    (π '' σ' = Set.univ ∧ Set.InjOn π σ') ∧
    h0 0 = 1 ∧
    (∀ m : ℕ, h0 ((m + 1) • σd) ≤ h0 (m • σd) + h0ω (m + 1)) ∧
    (∀ m : ℕ, h0ω (m + 1) = 0) ∧
    (∀ D : ℕ × ℕ, 1 ≤ h0 D) ∧
    (∀ m : ℕ, 1 ≤ m → supp (m • σd) = supp σd) ∧
    supp σd = σ ∧
    (σ' ≠ σ → ∃ m : ℕ, 1 ≤ m ∧ ∃ E : ℕ × ℕ, linEq E (m • σd) ∧ σ' ⊆ supp E) ∧
    h0 U = 2 ∧
    (∃ V : ℕ × ℕ, V ≠ U ∧ linEq V U) ∧
    ¬ (∀ U₀ V₀ : ℕ × ℕ, h0 U₀ = 1 → linEq V₀ U₀ → V₀ = U₀) ∧
    σ' ≠ σ := by
  dsimp only
  have hLES : ∀ m : ℕ,
      (if 1 ≤ ((m + 1) • ((1 : ℕ), (0 : ℕ))).1 ∧ 1 ≤ ((m + 1) • ((1 : ℕ), (0 : ℕ))).2
        then 2 else 1) ≤
      (if 1 ≤ (m • ((1 : ℕ), (0 : ℕ))).1 ∧ 1 ≤ (m • ((1 : ℕ), (0 : ℕ))).2
        then 2 else 1) + 0 := by
    intro m
    have h1 : (m • ((1 : ℕ), (0 : ℕ))).2 = 0 := by
      show m • (0 : ℕ) = 0; rw [nsmul_eq_mul, mul_zero]
    have h2 : ((m + 1) • ((1 : ℕ), (0 : ℕ))).2 = 0 := by
      show (m + 1) • (0 : ℕ) = 0; rw [nsmul_eq_mul, mul_zero]
    simp [h1, h2]
  have h0_pos : ∀ D : ℕ × ℕ, 1 ≤ (if 1 ≤ D.1 ∧ 1 ≤ D.2 then 2 else 1) := by
    intro D; split_ifs <;> omega
  have hsupp_smul : ∀ m : ℕ, 1 ≤ m →
      secSupp genSigma0 genSigma1 (m • ((1 : ℕ), (0 : ℕ))) =
        secSupp genSigma0 genSigma1 ((1 : ℕ), (0 : ℕ)) := by
    intro m hm
    have hm0 : m ≠ 0 := by omega
    have h1 : (m • ((1 : ℕ), (0 : ℕ))).1 = m := by
      show m • (1 : ℕ) = m; rw [nsmul_eq_mul, mul_one]
    have h2 : (m • ((1 : ℕ), (0 : ℕ))).2 = 0 := by
      show m • (0 : ℕ) = 0; rw [nsmul_eq_mul, mul_zero]
    simp [secSupp, h1, h2, hm0]
  have hsecond : genSigma1 ≠ genSigma0 → ∃ m : ℕ, 1 ≤ m ∧ ∃ E : ℕ × ℕ,
      E.1 + E.2 = (m • ((1 : ℕ), (0 : ℕ))).1 + (m • ((1 : ℕ), (0 : ℕ))).2 ∧
      genSigma1 ⊆ secSupp genSigma0 genSigma1 E := by
    intro _
    refine ⟨2, by decide, ((1 : ℕ), (1 : ℕ)), ?_, ?_⟩
    · change (1 : ℕ) + 1 = 2 • (1 : ℕ) + 2 • (0 : ℕ)
      rw [nsmul_eq_mul, nsmul_eq_mul]
      norm_num
    · intro x hx
      dsimp only [secSupp]
      right
      simp [hx]
  have hnot_uniq : ¬ (∀ U₀ V₀ : ℕ × ℕ,
      (if 1 ≤ U₀.1 ∧ 1 ≤ U₀.2 then 2 else 1) = 1 →
      V₀.1 + V₀.2 = U₀.1 + U₀.2 → V₀ = U₀) := by
    intro huniq
    have heq := huniq ((2 : ℕ), (0 : ℕ)) ((1 : ℕ), (1 : ℕ)) (by decide) (by decide)
    have h12 : (1 : ℕ) = 2 := congrArg Prod.fst heq
    omega
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by intro _; simp, by intro _; simp, by intro _; simp, by intro _; simp,
    hdeg_fst_singleton_gen 3 (fun _ => (-1 : ℤ)), fun p => ⟨p, rfl⟩, hcurve_antisym_fstFibres,
    fun b' _ => himage_point_fst b', isSection_prod_fst 0, isSection_prod_fst 1,
    by decide, hLES, by intro _; rfl, h0_pos, hsupp_smul, by simp,
    hsecond, by decide, ⟨((2 : ℕ), (0 : ℕ)), by decide, by decide⟩,
    hnot_uniq, genSigma1_ne_genSigma0⟩

/-- Hyperbolic intersection pairing on `ℤ × ℤ`: `I (a₁, a₂) (c₁, c₂) = a₁ * c₂ + a₂ * c₁`,
modeling the `Pic(ℙ¹ × ℙ¹)` intersection matrix `[[0, 1], [1, 0]]`. -/
def hypPairing : (ℤ × ℤ) →+ (ℤ × ℤ) →+ ℤ where
  toFun x := {
    toFun := fun y => x.1 * y.2 + x.2 * y.1
    map_zero' := by
      show x.1 * (0 : ℤ) + x.2 * (0 : ℤ) = 0
      ring
    map_add' := by
      intro y z
      show x.1 * (y.2 + z.2) + x.2 * (y.1 + z.1) =
        (x.1 * y.2 + x.2 * y.1) + (x.1 * z.2 + x.2 * z.1)
      ring }
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    show (0 : ℤ) * y.2 + (0 : ℤ) * y.1 = 0
    ring
  map_add' := by
    intro x₁ x₂
    apply AddMonoidHom.ext
    intro y
    show (x₁.1 + x₂.1) * y.2 + (x₁.2 + x₂.2) * y.1 =
      (x₁.1 * y.2 + x₁.2 * y.1) + (x₂.1 * y.2 + x₂.2 * y.1)
    ring

@[simp] theorem hypPairing_apply (x y : ℤ × ℤ) :
    hypPairing x y = x.1 * y.2 + x.2 * y.1 := rfl

/-- **Distinct `(b, b')` polarizations on the same `X`:**
two distinct fibrations `π = Prod.fst` and `π' = Prod.snd` on `ℤ × ℤ` with hyperbolic
intersection pairing `hypPairing` carry the exact same class `A = (1, 1)` as
`A = sigCls + 2 • kB = (1, -1) + 2 • (0, 1)` and
`A = sigCls' + 3 • kB' = (-2, 1) + 3 • (1, 0)` with `b = 2 ≠ 3 = b'`,
`Dnef = sigCls + kB = (1, 0)` nef on `f' = (1, 0)` (`I Dnef f' = 0 ≥ 0`),
`I sigCls f = I sigCls' f' = 1`, `I kB f = I kB' f' = 0`, `σ' ≠ σ`, and no
factorization `π' = α ∘ π`. -/
theorem distinct_bb_fibrations_counterexample :
    let π : ℤ × ℤ → ℤ := Prod.fst
    let π' : ℤ × ℤ → ℤ := Prod.snd
    let σ : Set (ℤ × ℤ) := {p : ℤ × ℤ | p.2 = 0}
    let σ' : Set (ℤ × ℤ) := {p : ℤ × ℤ | p.1 = 0}
    let A : ℤ × ℤ := (1, 1)
    let sigCls : ℤ × ℤ := (1, -1)
    let kB : ℤ × ℤ := (0, 1)
    let Dnef : ℤ × ℤ := (1, 0)
    let f : ℤ × ℤ := (0, 1)
    let sigCls' : ℤ × ℤ := (-2, 1)
    let kB' : ℤ × ℤ := (1, 0)
    let f' : ℤ × ℤ := (1, 0)
    let b : ℤ := 2
    let b' : ℤ := 3
    2 ≤ b ∧ 2 ≤ b' ∧ b ≠ b' ∧
    A = sigCls + b • kB ∧
    A = sigCls' + b' • kB' ∧
    Dnef = sigCls + kB ∧
    hypPairing sigCls f = 1 ∧
    hypPairing kB f = 0 ∧
    hypPairing sigCls' f' = 1 ∧
    hypPairing kB' f' = 0 ∧
    hypPairing A f' = 1 ∧
    0 ≤ hypPairing Dnef f' ∧
    hypPairing kB f' = 1 ∧
    (π '' σ = Set.univ ∧ Set.InjOn π σ) ∧
    (π' '' σ' = Set.univ ∧ Set.InjOn π' σ') ∧
    σ' ≠ σ ∧
    ¬ (∃ α : ℤ → ℤ, π' = α ∘ π) := by
  dsimp only
  have hA : ((1 : ℤ), (1 : ℤ)) = (1, -1) + (2 : ℤ) • ((0 : ℤ), (1 : ℤ)) := by
    apply Prod.ext
    · change (1 : ℤ) = 1 + (2 : ℤ) • (0 : ℤ); rw [Int.zsmul_eq_mul]; norm_num
    · change (1 : ℤ) = -1 + (2 : ℤ) • (1 : ℤ); rw [Int.zsmul_eq_mul]; norm_num
  have hA' : ((1 : ℤ), (1 : ℤ)) = (-2, 1) + (3 : ℤ) • ((1 : ℤ), (0 : ℤ)) := by
    apply Prod.ext
    · change (1 : ℤ) = -2 + (3 : ℤ) • (1 : ℤ); rw [Int.zsmul_eq_mul]; norm_num
    · change (1 : ℤ) = 1 + (3 : ℤ) • (0 : ℤ); rw [Int.zsmul_eq_mul]; norm_num
  have hnofac : ¬ (∃ α : ℤ → ℤ, (Prod.snd : ℤ × ℤ → ℤ) = α ∘ (Prod.fst : ℤ × ℤ → ℤ)) := by
    rintro ⟨α, hα⟩
    have h0 := congrFun hα ((0 : ℤ), (0 : ℤ))
    have h1 := congrFun hα ((0 : ℤ), (1 : ℤ))
    dsimp [Function.comp] at h0 h1
    omega
  refine ⟨by decide, by decide, by decide, hA, hA', rfl,
    by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    isSection_prod_fst 0, isSection_prod_snd 0,
    genSigmaAlt_ne_genSigma0, hnofac⟩

/-- Model linear equivalence on `Div = ℕ × ℕ` (representing `a • σ + b • σ'`) with an
`r`-torsion difference class `τ = σ' - σ`: `(a₁, b₁) ~ (a₂, b₂)` iff total degree
matches (`a₁ + b₁ = a₂ + b₂`) and `b₁ ≡ b₂ (mod r)`. -/
def torsionLinEq (r : ℕ) (E₁ E₂ : ℕ × ℕ) : Prop :=
  E₁.1 + E₁.2 = E₂.1 + E₂.2 ∧ E₁.2 % r = E₂.2 % r

theorem torsionLinEq_refl (r : ℕ) (E : ℕ × ℕ) : torsionLinEq r E E :=
  ⟨rfl, rfl⟩

theorem torsionLinEq_symm {r : ℕ} {E₁ E₂ : ℕ × ℕ} (h : torsionLinEq r E₁ E₂) :
    torsionLinEq r E₂ E₁ :=
  ⟨h.1.symm, h.2.symm⟩

theorem torsionLinEq_trans {r : ℕ} {E₁ E₂ E₃ : ℕ × ℕ}
    (h1 : torsionLinEq r E₁ E₂) (h2 : torsionLinEq r E₂ E₃) :
    torsionLinEq r E₁ E₃ :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem torsionLinEq_add {r : ℕ} {E₁ E₂ F₁ F₂ : ℕ × ℕ}
    (h1 : torsionLinEq r E₁ E₂) (h2 : torsionLinEq r F₁ F₂) :
    torsionLinEq r (E₁ + F₁) (E₂ + F₂) := by
  refine ⟨?_, ?_⟩
  · change (E₁.1 + F₁.1) + (E₁.2 + F₁.2) = (E₂.1 + F₂.1) + (E₂.2 + F₂.2)
    have ha := h1.1
    have hb := h2.1
    omega
  · change (E₁.2 + F₁.2) % r = (E₂.2 + F₂.2) % r
    rw [Nat.add_mod, h1.2, h2.2, ← Nat.add_mod]

/-- Connection to `r`-multiples in `ℤ`: `torsionLinEq r E₁ E₂` implies `r ∣ (E₁.2 - E₂.2)`. -/
theorem torsionLinEq_dvd_sub {r : ℕ} {E₁ E₂ : ℕ × ℕ} (h : torsionLinEq r E₁ E₂) :
    (r : ℤ) ∣ ((E₁.2 : ℤ) - (E₂.2 : ℤ)) := by
  refine ⟨((E₁.2 / r : ℕ) : ℤ) - ((E₂.2 / r : ℕ) : ℤ), ?_⟩
  have h1 : (r : ℤ) * ((E₁.2 / r : ℕ) : ℤ) + ((E₁.2 % r : ℕ) : ℤ) = (E₁.2 : ℤ) := by
    exact_mod_cast Nat.div_add_mod E₁.2 r
  have h2 : (r : ℤ) * ((E₂.2 / r : ℕ) : ℤ) + ((E₂.2 % r : ℕ) : ℤ) = (E₂.2 : ℤ) := by
    exact_mod_cast Nat.div_add_mod E₂.2 r
  have hmod : ((E₁.2 % r : ℕ) : ℤ) = ((E₂.2 % r : ℕ) : ℤ) := by exact_mod_cast h.2
  rw [mul_sub]
  linarith

/-- Below the torsion order `r`, `|m σ|` has no other effective member in this model. -/
theorem torsionLinEq_unique_below_r {r m : ℕ} (hmr : m < r) {E : ℕ × ℕ}
    (h : torsionLinEq r E (m • ((1 : ℕ), (0 : ℕ)))) :
    E = m • ((1 : ℕ), (0 : ℕ)) := by
  have h1 : (m • ((1 : ℕ), (0 : ℕ))).1 = m := by
    show m • (1 : ℕ) = m; rw [nsmul_eq_mul, mul_one]
  have h2 : (m • ((1 : ℕ), (0 : ℕ))).2 = 0 := by
    show m • (0 : ℕ) = 0; rw [nsmul_eq_mul, mul_zero]
  have hsum := h.1
  have hmod := h.2
  rw [h1, h2] at hsum hmod
  have hE2_lt : E.2 < r := by omega
  rw [Nat.mod_eq_of_lt hE2_lt, Nat.zero_mod] at hmod
  apply Prod.ext
  · rw [h1]; omega
  · rw [h2]; exact hmod

/-- For every `1 ≤ m < r`, no effective `E` in `|m σ|` contains `σ'`. -/
theorem torsion_hsecond_fails_below_r {r m : ℕ} (_hm1 : 1 ≤ m) (hmr : m < r) :
    ¬ ∃ E : ℕ × ℕ,
      torsionLinEq r E (m • ((1 : ℕ), (0 : ℕ))) ∧
      genSigma1 ⊆ secSupp genSigma0 genSigma1 E := by
  rintro ⟨E, hlin, hsub⟩
  have hE2_ne : E.2 ≠ 0 := genSigma1_subset_secSupp_snd_ne hsub
  have hE_eq : E = m • ((1 : ℕ), (0 : ℕ)) := torsionLinEq_unique_below_r hmr hlin
  have hE2_zero : E.2 = 0 := by
    rw [hE_eq]
    show m • (0 : ℕ) = 0
    rw [nsmul_eq_mul, mul_zero]
  exact hE2_ne hE2_zero

/-- **Existential `hsecond` is strictly weaker than universal `hsecond` (`r`-torsion):**
for every torsion order `r ≥ 3`, in the `r`-torsion linear-equivalence model
`torsionLinEq r` on `Div = ℕ × ℕ` with `σ' ≠ σ`:
1. `r • σ' ~ r • σ` (and `(r : ℤ) ∣ r`), while `¬ (2 • σ' ~ 2 • σ)`.
2. The existential `hsecond` of `DemarkingGen` **holds** (witnessed at `m = r`, `E = (0, r)`).
3. The universal `hsecond` of `DemarkingInput`/`DemarkingCore` **fails** at `m = 2`
   (indeed for all `1 ≤ m < r` by `torsion_hsecond_fails_below_r`). -/
theorem torsion_hsecond_strictly_weaker (r : ℕ) (hr : 3 ≤ r) :
    let σ : Set (ℤ × ℤ) := {p : ℤ × ℤ | p.2 = 0}
    let σ' : Set (ℤ × ℤ) := {p : ℤ × ℤ | p.2 = 1}
    let σd : ℕ × ℕ := (1, 0)
    let supp : ℕ × ℕ → Set (ℤ × ℤ) := fun d =>
      (if d.1 = 0 then ∅ else σ) ∪ (if d.2 = 0 then ∅ else σ')
    σ' ≠ σ ∧
    torsionLinEq r (0, r) (r, 0) ∧
    (r : ℤ) ∣ (((0 : ℕ) : ℤ) - ((r : ℕ) : ℤ)) ∧
    ¬ torsionLinEq r (0, 2) (2, 0) ∧
    (σ' ≠ σ → ∃ m : ℕ, 1 ≤ m ∧ ∃ E : ℕ × ℕ,
      torsionLinEq r E (m • σd) ∧ σ' ⊆ supp E) ∧
    ¬ (∀ m : ℕ, 1 ≤ m → σ' ≠ σ → ∃ E : ℕ × ℕ,
      torsionLinEq r E (m • σd) ∧ σ' ⊆ supp E) := by
  dsimp only
  have hr_eq : torsionLinEq r (0, r) (r, 0) :=
    ⟨by omega, by simp [Nat.mod_self]⟩
  have hnot2 : ¬ torsionLinEq r (0, 2) (2, 0) := by
    rintro ⟨_, hmod⟩
    rw [Nat.mod_eq_of_lt (by omega : 2 < r), Nat.zero_mod] at hmod
    omega
  have hrmul : r • ((1 : ℕ), (0 : ℕ)) = (r, 0) :=
    Prod.ext (by show r • (1 : ℕ) = r; rw [nsmul_eq_mul, mul_one])
      (by show r • (0 : ℕ) = 0; rw [nsmul_eq_mul, mul_zero])
  have hexist : genSigma1 ≠ genSigma0 → ∃ m : ℕ, 1 ≤ m ∧ ∃ E : ℕ × ℕ,
      torsionLinEq r E (m • ((1 : ℕ), (0 : ℕ))) ∧
      genSigma1 ⊆ secSupp genSigma0 genSigma1 E := by
    intro _
    refine ⟨r, by omega, (0, r), ?_, ?_⟩
    · rw [hrmul]; exact hr_eq
    · have hr0 : r ≠ 0 := by omega
      intro x hx
      dsimp only [secSupp]
      right
      simp [hr0, hx]
  have hnot_univ : ¬ (∀ m : ℕ, 1 ≤ m → genSigma1 ≠ genSigma0 → ∃ E : ℕ × ℕ,
      torsionLinEq r E (m • ((1 : ℕ), (0 : ℕ))) ∧
      genSigma1 ⊆ secSupp genSigma0 genSigma1 E) := by
    intro hall
    exact torsion_hsecond_fails_below_r (by decide : 1 ≤ 2) (by omega : 2 < r)
      (hall 2 (by decide) genSigma1_ne_genSigma0)
  exact ⟨genSigma1_ne_genSigma0, hr_eq, torsionLinEq_dvd_sub (torsionLinEq_symm hr_eq),
    hnot2, hexist, hnot_univ⟩

/-- Concrete `r = 3` specialization of `torsion_hsecond_strictly_weaker`:
`3 • σ' ~ 3 • σ`, `¬ 2 • σ' ~ 2 • σ`, existential `hsecond` holds, universal fails. -/
theorem torsion_hsecond_r3 :
    let σ : Set (ℤ × ℤ) := {p : ℤ × ℤ | p.2 = 0}
    let σ' : Set (ℤ × ℤ) := {p : ℤ × ℤ | p.2 = 1}
    let σd : ℕ × ℕ := (1, 0)
    let supp : ℕ × ℕ → Set (ℤ × ℤ) := fun d =>
      (if d.1 = 0 then ∅ else σ) ∪ (if d.2 = 0 then ∅ else σ')
    σ' ≠ σ ∧
    torsionLinEq 3 (0, 3) (3, 0) ∧
    (3 : ℤ) ∣ (((0 : ℕ) : ℤ) - ((3 : ℕ) : ℤ)) ∧
    ¬ torsionLinEq 3 (0, 2) (2, 0) ∧
    (σ' ≠ σ → ∃ m : ℕ, 1 ≤ m ∧ ∃ E : ℕ × ℕ,
      torsionLinEq 3 E (m • σd) ∧ σ' ⊆ supp E) ∧
    ¬ (∀ m : ℕ, 1 ≤ m → σ' ≠ σ → ∃ E : ℕ × ℕ,
      torsionLinEq 3 E (m • σd) ∧ σ' ⊆ supp E) :=
  torsion_hsecond_strictly_weaker 3 (by decide)

end BirkarProblem6.StringTheory
