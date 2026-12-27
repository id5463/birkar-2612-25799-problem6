import Mathlib
import BirkarProblem6.StringTheory.ScalarDiscConverseDelPezzo
import BirkarProblem6.Ports.Kodaira

/-!
# `Bl_1 ℙ² = 𝔽₁`: four-chart cover data, exponent-level transition cocycle, blowdown and
exceptional divisor, and the `Sheaf.H` dock for the linear-system model of `Bl_r ℙ²`

This module is the `Bl_r ℙ²` (`r = 1, …, 8`) **scheme / linear-system layer** of
`docs/FutureWork.md` (Tier 1 backlog item T1-c), following the `P1xP1Scheme` template
(PR #86).  Since `Bl_r ℙ²` for `r ≥ 2` is not a toric surface, the four-chart toric cover
realised here is the **`r = 1` case** `Bl_1 ℙ² = 𝔽₁ = ℙ_{ℙ¹}(𝒪 ⊕ 𝒪(1))`, the Hirzebruch
surface, which is the one blowup chart of the linear-system model `BlSection` /
`blSectionSubmodule` of `ScalarDiscConverseDelPezzo.lean` with an explicit toric geometry.

## 1. The four affine charts

`𝔽₁ = Bl_{[0:0:1]} ℙ² ⊂ ℙ² × ℙ¹_{[α:β]} = {x₁ α = x₀ β}` is covered by the four affine charts
`Charts = Fin 4` indexed by a base chart and a fibre chart of the `ℙ¹`-bundle `𝔽₁ → ℙ¹_{[x₀:x₁]}`:

| chart | base `ℙ¹` chart | coordinates `(X 0, X 1)` of the chart ring `k[X 0, X 1]` |
| --- | --- | --- |
| `0` | `D₊(x₀)` | `(t, z) = (x₁/x₀, x₂/x₀)` (`π^{-1}(D₊(x₀)) ≅ 𝔸²`, misses the exceptional curve) |
| `1` | `D₊(x₀)` | `(t, w) = (x₁/x₀, x₀/x₂)` (blowup chart `α ≠ 0`, exceptional curve `X 1 = 0`) |
| `2` | `D₊(x₁)` | `(s, z') = (x₀/x₁, x₂/x₁)` (`π^{-1}(D₊(x₁)) ≅ 𝔸²`, misses the exceptional curve) |
| `3` | `D₊(x₁)` | `(s, w') = (x₀/x₁, x₁/x₂)` (blowup chart `β ≠ 0`, exceptional curve `X 1 = 0`) |

The chart index bookkeeping is `blBase` (base chart `0` or `1`) and `blFib` (fibre chart `0` or
`1`).  In each chart, `X 0` is the base coordinate (`t` on `D₊(x₀)`, `s = 1/t` on `D₊(x₁)`) and
`X 1` is the fibre coordinate (`z`, `w = 1/z`, `z' = z/t`, `w' = 1/z'`).

## 2. Overlap generators `blElem`

Two charts intersect in the principal open `D(blElem k i j) ⊂ Spec (R i)`, where
`blElem k i j = blBaseFac k i j * blFibFac k i j` inverts exactly the coordinates in which the two
charts differ (`blBaseFac` inverts `X 0` when the base charts differ, `blFibFac` inverts `X 1` when
the fibre charts differ).  This is the *same* overlap pattern as the four-chart cover of `ℙ¹ × ℙ¹`
in `P1xP1Scheme.p1x1Elem`; what differs is the transition (below): `𝔽₁` is `ℙ¹ × ℙ¹` with a
`𝒪(1)`-twist of the fibre coordinate.

## 3. Transition data at the level of the character exponents (`blChg`)

Every chart coordinate is a Laurent monomial in the two rational functions `T = x₁/x₀` and
`Z = x₂/x₀` on `𝔽₁` (`blExpT`, `blExpZ`); the four frames are unimodular (`blInvMat` is the table
of inverse frame matrices).  `blChg i j r s` is the exponent of the `s`-th coordinate of chart `i`
in the `r`-th coordinate of chart `j`, i.e. the `2 × 2` integer matrix of the chart transition
`j → i`.  What is proved here about these matrices:

* `blChg_self`: `blChg i i` is the identity matrix;
* `blChg_comp`: **the cocycle identity**
  `blChg i l r s = blChg j l r 0 * blChg i j 0 s + blChg j l r 1 * blChg i j 1 s`
  (multiplicativity of the frame change along `i ← j ← l`);
* `blChg_inv`: the inverse law `blChg i j` and `blChg j i` are inverse matrices;
* `blChg_neg_only`: **the unit/regularity condition** — a negative exponent in `blChg i j r s` can
  only occur on a variable which divides the overlap generator `blElem k i j`, i.e. only on a
  variable that is inverted in `Localization.Away (blElem k i j)`.  This is exactly the condition
  needed for the ring-level transition `R j →+* Localization.Away (blElem k i j)` to exist.

## 4. The blowdown `π : Bl_1 ℙ² → ℙ²` and the exceptional divisor

`blBlowdown k i : k[x₀, x₁, x₂] →+* k[X 0, X 1]` is the blowup morphism on chart `i` (the
dehomogenisation at the coordinate which is a unit on that chart, in the linear-system model of
`ScalarDiscConverseDelPezzo.lean`, i.e. as a `k`-algebra map of coordinate rings), with values
`blBlowdownCoord`.  The centre of the blowup is the ideal `blCentre k = (x₀, x₁)` of `[0:0:1]`; its
pullback to the charts is computed:

* `blCentrePullback_zero`, `blCentrePullback_two`: on the two charts `0, 2` that miss the exceptional
  curve the pullback of the centre is the **unit ideal**;
* `blCentrePullback_one`, `blCentrePullback_three`: on the two charts `1, 3` meeting the exceptional
  curve the pullback of the centre is the **exceptional ideal `(X 1)`**.

**The exceptional-divisor bridge**: `blBlowdown_dvd_exceptional` — every plane form in the `m`-th
power of the centre ideal pulls back to a form divisible by `(X 1) ^ m` on both charts `1` and `3`.
This is the chart-level content of `H⁰(Bl, π^*𝒪(3m) ⊗ 𝒪(-mE)) ↪ H⁰(ℙ², 𝒪(3m))`, the map of the
linear-system model `blSectionSubmodule`.

## 5. Dock to `CategoryTheory.Sheaf.H`

For `r = 0, …, 8` the anticanonical bundle `L = -K_{Bl_r ℙ²} = π^*𝒪(3) - ∑ E_i` satisfies
`π^*(L^m) = 𝒪(3m)`.  `blTwistH0 k m` is `h⁰(ℙ²_k, 𝒪(3m))` computed as the `Module.finrank` over
`k` of the **actual** degree-zero Zariski sheaf cohomology `CategoryTheory.Sheaf.H` of the twisting
sheaf `𝒪(3m)` on `ℙ²_k = ProjectiveSpace k (Fin 3)` (`projectiveCohomologyDim`), and

* `blTwistH0_eq`: `h⁰(ℙ²_k, 𝒪(3m)) = (3m + 2).choose 2` (Aglib's polynomial computation);
* `blH0EquivHomogeneous`: the `k`-linear equivalence `H⁰(ℙ²_k, 𝒪(3m)) ≃ₗ[k] k[x₀,x₁,x₂]_{3m}`
  (Aglib's `twistingH0PolynomialLinearEquiv`);
* `blSectionsToH0`, `blSectionsToH0_injective`: **the linear system injects into genuine sheaf
  cohomology** — `blSectionSubmodule pts m ↪ₗ H⁰(ℙ²_k, 𝒪(3m))` for every `r` and every `m`, obtained
  by composing the injective pullback `blPullbackLinearMap` (`blPullbackLinearMap_injective`) with
  `blH0EquivHomogeneous`;
* `blSectionSubmodule_zero_eq`, `blSectionSubmodule_zero_finrank`,
  `blSection_finrank_zero_eq_blTwistH0`: for **every** `r` (`0 ≤ r ≤ 8`) the `m = 0` linear
  system is the full degree-`0` homogeneous piece, so
  `h⁰(Bl_r ℙ², L^0) = h⁰(ℙ²_k, 𝒪) = 1 = (2).choose 2` — an exact equality between the linear-system
  model and a genuine `Sheaf.H` dimension (`blTwistH0 k 0`);
* `blSectionSubmodule_empty_eq`, `blSectionSubmodule_empty_finrank`,
  `blSectionSubmodule_empty_finrank_eq_blTwistH0`: for `r = 0` (`Bl_0 ℙ² = ℙ²`, no centre) the
  linear system is the full degree-`3m` homogeneous piece for **every** `m`, giving the exact
  equality `h⁰(L^m) = (3m + 2).choose 2 = blTwistH0 k m` in genuine sheaf cohomology.

## Honest scope notes (what is NOT claimed here)

* **No glued scheme for `Bl_1 ℙ²`.**  The chart rings, the overlap generators `blElem`, the
  coordinate-meaning exponent tables `blExpT/blExpZ`, and the transition matrices `blChg` with all
  their laws (`blChg_self`, `blChg_comp`, `blChg_inv`, `blChg_neg_only`) are formalised, but the
  **ring-level** transition maps `Localization.Away (blElem j i) →+* Localization.Away (blElem i j)`
  and the ring-level triple-overlap cocycle needed for `AffineGlueSpec` / `Scheme.GlueData`
  (`p1x1GlueSpec`, `p1x1Glue`, `p1x1Base` of `P1x1Scheme.lean`) are **not** constructed, so no
  `Scheme` object `blBase k` is assembled and no instantiation of
  `AffineGlueSpec.mem_opensRange_ι_iff` at `Bl_1 ℙ²` is claimed.  What is proved is the
  exponent-level shadow of the cocycle and of the unit condition; lifting it to the localisation
  rings is the remaining step recorded in `docs/FutureWork.md`.
* **No line bundles `L^m` as sheaves on `Bl_r ℙ²`.**  The transition *units* of `𝒪(a, b)` were
  formalised for `ℙ¹ × ℙ¹` in `P1xP1Scheme.p1x1OabUnit`; here only the chart cocycle data and the
  divisibility statement `blBlowdown_dvd_exceptional` about the exceptional equation are given.
* **`h⁰(Bl_r ℙ², L^m)` for `r ≥ 1` and `m ≥ 1` is not computed.**  The exact equalities proved here
  are the two boundary families (`m = 0`, any `r`; and `r = 0`, any `m`); for `r ≥ 1, m ≥ 1` only
  the injection `blSectionsToH0` into `H⁰(ℙ²_k, 𝒪(3m))` is proved.  In particular the classical
  count `h⁰(Bl_1 ℙ², L) = 9 = (5).choose 2 - 1` (plane cubics through the centre) is **not** proved
  here: it needs the rank of the evaluation functional on `homogeneousSubmodule (Fin 3) k 3` and
  the identification of `BlSection pts 1` with its kernel, which needs the affine-vanishing
  (`shiftAtPoint`) versus projective-vanishing (`dehomogenize`) comparison that is also left open
  (see `docs/FutureWork.md`).
* The equality of `blSectionSubmodule pts m` (`BlSection`, affine `VanishesAtPoint` conditions) with
  the geometric `H⁰(Bl_r ℙ², L^m)` is *not* claimed: `BlSection` is the linear-system **model** of
  `ScalarDiscConverseDelPezzo.lean`, and `blBlowdown_dvd_exceptional` is stated for the *algebraic*
  vanishing condition `F ∈ (x₀, x₁)^m` at the centre, not for `BlSection`.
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
open AlgebraicGeometry.Scheme.Cohomology
open MvPolynomial

namespace BirkarProblem6.StringTheory.BlrScheme

/-! ## 1. The four affine charts of `Bl_1 ℙ² = 𝔽₁` -/

/-- Base-chart index of each of the four affine charts of `Bl_1 ℙ² = 𝔽₁`: charts `0, 1` lie over
the base `ℙ¹`-chart `D₊(x₀)` and charts `2, 3` over `D₊(x₁)` (the base being `ℙ¹_{[x₀:x₁]}` of the
`ℙ¹`-bundle structure `𝔽₁ → ℙ¹`). -/
def blBase (i : Fin 4) : Fin 2 := if i.val < 2 then 0 else 1

/-- Fibre-chart index of each of the four affine charts of `Bl_1 ℙ² = 𝔽₁`: `0` for the fibre
`ℙ¹`-chart with coordinate `z` (`z'` over `D₊(x₁)`) and `1` for the complementary fibre chart with
coordinate `w = 1/z` (`w' = 1/z'` over `D₊(x₁)`). -/
def blFib (i : Fin 4) : Fin 2 := if i.val % 2 = 0 then 0 else 1

/-- Base-chart part of the overlap generator: inverts `X 0` (the base coordinate) exactly when the
two charts lie over different base charts of `ℙ¹_{[x₀:x₁]}`. -/
def blBaseFac (k : Type) [CommRing k] (i j : Fin 4) : MvPolynomial (Fin 2) k :=
  if blBase i = blBase j then 1 else MvPolynomial.X 0

/-- Fibre-chart part of the overlap generator: inverts `X 1` (the fibre coordinate) exactly when the
two charts use different fibre charts of the `ℙ¹`-fibre. -/
def blFibFac (k : Type) [CommRing k] (i j : Fin 4) : MvPolynomial (Fin 2) k :=
  if blFib i = blFib j then 1 else MvPolynomial.X 1

/-- **Overlap generator of the four-chart cover of `Bl_1 ℙ² = 𝔽₁`**: the charts `i` and `j` meet in
the principal open `D(blElem k i j) ⊂ Spec (R i)`, where `blElem k i j` inverts exactly the
coordinates in which the two charts differ.  This is the same four-chart overlap pattern as
`P1xP1Scheme.p1x1Elem`. -/
def blElem (k : Type) [CommRing k] (i j : Fin 4) : MvPolynomial (Fin 2) k :=
  blBaseFac k i j * blFibFac k i j

theorem blBaseFac_self (k : Type) [CommRing k] (i : Fin 4) : blBaseFac k i i = 1 := by
  simp [blBaseFac]

theorem blFibFac_self (k : Type) [CommRing k] (i : Fin 4) : blFibFac k i i = 1 := by
  simp [blFibFac]

/-- Each chart meets itself in its own whole chart ring: `blElem k i i = 1`. -/
theorem blElem_self (k : Type) [CommRing k] (i : Fin 4) : blElem k i i = 1 := by
  simp [blElem, blBaseFac_self, blFibFac_self]

theorem blBaseFac_comm (k : Type) [CommRing k] (i j : Fin 4) :
    blBaseFac k i j = blBaseFac k j i := by
  by_cases h : blBase i = blBase j
  · rw [blBaseFac, blBaseFac, if_pos h, if_pos h.symm]
  · have h' : ¬ blBase j = blBase i := fun hh => h hh.symm
    rw [blBaseFac, blBaseFac, if_neg h, if_neg h']

theorem blFibFac_comm (k : Type) [CommRing k] (i j : Fin 4) :
    blFibFac k i j = blFibFac k j i := by
  by_cases h : blFib i = blFib j
  · rw [blFibFac, blFibFac, if_pos h, if_pos h.symm]
  · have h' : ¬ blFib j = blFib i := fun hh => h hh.symm
    rw [blFibFac, blFibFac, if_neg h, if_neg h']

/-- The overlap generators are symmetric: `blElem k i j = blElem k j i`, so `D(blElem k i j)` may be
read as the overlap `U i ∩ U j`. -/
theorem blElem_comm (k : Type) [CommRing k] (i j : Fin 4) : blElem k i j = blElem k j i := by
  rw [blElem, blElem, blBaseFac_comm k i j, blFibFac_comm k i j]

/-- The charts `0` and `1` differ only in the fibre coordinate. -/
theorem blElem_zero_one (k : Type) [CommRing k] : blElem k 0 1 = MvPolynomial.X 1 := by
  have hbase : blBase (0 : Fin 4) = blBase 1 := by decide
  have hfib : ¬ blFib (0 : Fin 4) = blFib 1 := by decide
  simp [blElem, blBaseFac, blFibFac, hbase, hfib]

/-- The charts `0` and `2` differ only in the base coordinate. -/
theorem blElem_zero_two (k : Type) [CommRing k] : blElem k 0 2 = MvPolynomial.X 0 := by
  have hbase : ¬ blBase (0 : Fin 4) = blBase 2 := by decide
  have hfib : blFib (0 : Fin 4) = blFib 2 := by decide
  simp [blElem, blBaseFac, blFibFac, hbase, hfib]

/-- The charts `0` and `3` differ in both coordinates. -/
theorem blElem_zero_three (k : Type) [CommRing k] :
    blElem k 0 3 = MvPolynomial.X 0 * MvPolynomial.X 1 := by
  have hbase : ¬ blBase (0 : Fin 4) = blBase 3 := by decide
  have hfib : ¬ blFib (0 : Fin 4) = blFib 3 := by decide
  simp [blElem, blBaseFac, blFibFac, hbase, hfib]

/-- The charts `1` and `2` differ in both coordinates. -/
theorem blElem_one_two (k : Type) [CommRing k] :
    blElem k 1 2 = MvPolynomial.X 0 * MvPolynomial.X 1 := by
  have hbase : ¬ blBase (1 : Fin 4) = blBase 2 := by decide
  have hfib : ¬ blFib (1 : Fin 4) = blFib 2 := by decide
  simp [blElem, blBaseFac, blFibFac, hbase, hfib]

/-- The charts `1` and `3` differ only in the base coordinate. -/
theorem blElem_one_three (k : Type) [CommRing k] : blElem k 1 3 = MvPolynomial.X 0 := by
  have hbase : ¬ blBase (1 : Fin 4) = blBase 3 := by decide
  have hfib : blFib (1 : Fin 4) = blFib 3 := by decide
  simp [blElem, blBaseFac, blFibFac, hbase, hfib]

/-- The charts `2` and `3` differ only in the fibre coordinate. -/
theorem blElem_two_three (k : Type) [CommRing k] : blElem k 2 3 = MvPolynomial.X 1 := by
  have hbase : blBase (2 : Fin 4) = blBase 3 := by decide
  have hfib : ¬ blFib (2 : Fin 4) = blFib 3 := by decide
  simp [blElem, blBaseFac, blFibFac, hbase, hfib]

/-! ## 2. Transition data of the chart frames at the level of character exponents -/

/-- Exponent of the base rational function `T = x₁/x₀` in the `r`-th chart coordinate of chart `i`.
Chart `0` has `(X 0, X 1) = (T, Z)`, chart `1` has `(T, Z⁻¹)`, chart `2` has `(T⁻¹, Z T⁻¹)` and
chart `3` has `(T⁻¹, T Z⁻¹)`, where `Z = x₂/x₀`. -/
def blExpT (i : Fin 4) (r : Fin 2) : ℤ :=
  match i, r with
  | 0, 0 => 1 | 0, 1 => 0
  | 1, 0 => 1 | 1, 1 => 0
  | 2, 0 => -1 | 2, 1 => -1
  | 3, 0 => -1 | 3, 1 => 1

/-- Exponent of the fibre rational function `Z = x₂/x₀` in the `r`-th chart coordinate of chart
`i`. -/
def blExpZ (i : Fin 4) (r : Fin 2) : ℤ :=
  match i, r with
  | 0, 0 => 0 | 0, 1 => 1
  | 1, 0 => 0 | 1, 1 => -1
  | 2, 0 => 0 | 2, 1 => 1
  | 3, 0 => 0 | 3, 1 => -1

/-- The inverse frame matrices `blInvMat i t s` (each chart frame is unimodular, so the inverse has
integer entries). -/
def blInvMat (i : Fin 4) (t s : Fin 2) : ℤ :=
  match i, t, s with
  | 0, 0, 0 => 1 | 0, 0, 1 => 0 | 0, 1, 0 => 0 | 0, 1, 1 => 1
  | 1, 0, 0 => 1 | 1, 0, 1 => 0 | 1, 1, 0 => 0 | 1, 1, 1 => -1
  | 2, 0, 0 => -1 | 2, 0, 1 => 0 | 2, 1, 0 => -1 | 2, 1, 1 => 1
  | 3, 0, 0 => -1 | 3, 0, 1 => 0 | 3, 1, 0 => -1 | 3, 1, 1 => -1

/-- **Chart transition matrix at the level of character exponents**: `blChg i j r s` is the
exponent of the `s`-th coordinate of chart `i` in the `r`-th coordinate of chart `j`, i.e. the
change-of-frame matrix of the chart transition `j → i`.  (The chart-`i` ring variable `X s` is the
monomial `T ^ (blExpT i s) * Z ^ (blExpZ i s)`, and the chart-`j` variable `X r` is
`T ^ (blExpT j r) * Z ^ (blExpZ j r)`; expressing the latter in the former frame gives this
matrix.) -/
def blChg (i j : Fin 4) (r s : Fin 2) : ℤ :=
  blInvMat i 0 s * blExpT j r + blInvMat i 1 s * blExpZ j r

/-- **Identity law**: the transition matrix of a chart to itself is the identity matrix. -/
theorem blChg_self (i : Fin 4) (r s : Fin 2) :
    blChg i i r s = if r = s then 1 else 0 := by
  fin_cases i <;> fin_cases r <;> fin_cases s <;> decide

/-- **Cocycle identity of the chart transitions of `Bl_1 ℙ²`** at the level of character exponents:
the frame change along `i ← j ← l` composes multiplicatively,
`blChg i l = blChg j l * blChg i j`. -/
theorem blChg_comp (i j l : Fin 4) (r s : Fin 2) :
    blChg i l r s =
      blChg j l r 0 * blChg i j 0 s + blChg j l r 1 * blChg i j 1 s := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases r <;> fin_cases s <;> decide

/-- **Inverse law of the chart transitions of `Bl_1 ℙ²`** at the level of character exponents: the
transition matrices `blChg i j` and `blChg j i` are mutually inverse. -/
theorem blChg_inv (i j : Fin 4) (r s : Fin 2) :
    blChg i j r 0 * blChg j i 0 s + blChg i j r 1 * blChg j i 1 s = if r = s then 1 else 0 := by
  rw [← blChg_comp (i := j) (j := i) (l := j)]
  exact blChg_self j r s

/-- **Unit (regularity) condition of the chart transitions**: a negative exponent in `blChg i j r s`
occurs only for a variable which divides the overlap generator `blElem k i j`, i.e. only for a
variable that is inverted in `Localization.Away (blElem k i j)`.  This is precisely the condition
under which the ring-level transition `k[X 0, X 1] →+* Localization.Away (blElem k i j)` sending
`X r` to the monomial `∏ s, (X s) ^ (blChg i j r s)` exists. -/
theorem blChg_neg_only (i j : Fin 4) (r s : Fin 2) (h : blChg i j r s < 0) :
    (s = 0 ∧ blBase i ≠ blBase j) ∨ (s = 1 ∧ blFib i ≠ blFib j) := by
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
    first | decide | exact absurd h (by decide)

/-! ## 3. The blowdown `π : Bl_1 ℙ² → ℙ²` on the four charts -/

/-- The blowdown `π : Bl_1 ℙ² → ℙ²` on the four charts, evaluated on the homogeneous coordinates
`x r`: the dehomogenisation at the coordinate which is nowhere vanishing on the chart, in the
blowup chart coordinates.  Concretely: on chart `0` (`x₀ ≠ 0`), `(x₀, x₁, x₂) ↦ (1, t, z)`; on
chart `1` (`x₂ ≠ 0`, blowup chart `α ≠ 0`), `(x₀, x₁, x₂) ↦ (w, t w, 1)`; on chart `2` (`x₁ ≠ 0`),
`(x₀, x₁, x₂) ↦ (s, 1, z')`; on chart `3` (`x₂ ≠ 0`, blowup chart `β ≠ 0`),
`(x₀, x₁, x₂) ↦ (s w', w', 1)`. -/
def blBlowdownCoord (k : Type) [CommRing k] (i : Fin 4) (r : Fin 3) : MvPolynomial (Fin 2) k :=
  match i, r with
  | 0, 0 => 1
  | 0, 1 => MvPolynomial.X 0
  | 0, 2 => MvPolynomial.X 1
  | 1, 0 => MvPolynomial.X 1
  | 1, 1 => MvPolynomial.X 0 * MvPolynomial.X 1
  | 1, 2 => 1
  | 2, 0 => MvPolynomial.X 0
  | 2, 1 => 1
  | 2, 2 => MvPolynomial.X 1
  | 3, 0 => MvPolynomial.X 0 * MvPolynomial.X 1
  | 3, 1 => MvPolynomial.X 1
  | 3, 2 => 1

/-- **The blowup morphism `π : Bl_1 ℙ² → ℙ²` in the linear-system model**: on each affine chart it
is the `k`-algebra homomorphism `k[x₀, x₁, x₂] →+* k[X 0, X 1]` from the homogeneous coordinate ring
of `ℙ²` to the chart ring of `Bl_1 ℙ²`. -/
def blBlowdown (k : Type) [CommRing k] (i : Fin 4) :
    MvPolynomial (Fin 3) k →+* MvPolynomial (Fin 2) k :=
  MvPolynomial.eval₂Hom MvPolynomial.C (blBlowdownCoord k i)

@[simp]
theorem blBlowdown_C (k : Type) [CommRing k] (i : Fin 4) (c : k) :
    blBlowdown k i (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [blBlowdown]

@[simp]
theorem blBlowdown_X (k : Type) [CommRing k] (i : Fin 4) (r : Fin 3) :
    blBlowdown k i (MvPolynomial.X r) = blBlowdownCoord k i r := by
  simp [blBlowdown]

/-! ## 4. The centre ideal and the exceptional divisor -/

/-- The centre of the blowup `Bl_1 ℙ² → ℙ²`: the ideal `(x₀, x₁)` of the point `[0 : 0 : 1]` in the
homogeneous coordinate ring `k[x₀, x₁, x₂]`. -/
def blCentre (k : Type) [CommRing k] : Ideal (MvPolynomial (Fin 3) k) :=
  Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}

/-- The pullback of the centre ideal `(x₀, x₁)` to the affine chart `i` of `Bl_1 ℙ²`. -/
def blCentrePullback (k : Type) [CommRing k] (i : Fin 4) : Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span {blBlowdown k i (MvPolynomial.X 0), blBlowdown k i (MvPolynomial.X 1)}

/-- On chart `0` (which misses the exceptional curve) the centre `[0:0:1]` does not meet the chart:
the pullback of the centre ideal is the unit ideal. -/
theorem blCentrePullback_zero (k : Type) [CommRing k] : blCentrePullback k 0 = ⊤ := by
  rw [Ideal.eq_top_iff_one, blCentrePullback]
  have h : blBlowdown k 0 (MvPolynomial.X 0) = 1 := by
    simp [blBlowdown, blBlowdownCoord]
  rw [← h]
  exact Ideal.subset_span (by simp)

/-- On chart `2` (which misses the exceptional curve) the pullback of the centre ideal is the unit
ideal. -/
theorem blCentrePullback_two (k : Type) [CommRing k] : blCentrePullback k 2 = ⊤ := by
  rw [Ideal.eq_top_iff_one, blCentrePullback]
  have h : blBlowdown k 2 (MvPolynomial.X 1) = 1 := by
    simp [blBlowdown, blBlowdownCoord]
  rw [← h]
  exact Ideal.subset_span (by simp)

/-- On chart `1` (the blowup chart `α ≠ 0`) the pullback of the centre ideal is the ideal of the
exceptional curve: `π^*(x₀, x₁) = (X 1)`. -/
theorem blCentrePullback_one (k : Type) [CommRing k] :
    blCentrePullback k 1 = Ideal.span {MvPolynomial.X 1} := by
  have h0 : blBlowdown k 1 (MvPolynomial.X 0) = MvPolynomial.X 1 := by
    simp [blBlowdown, blBlowdownCoord]
  have h1 : blBlowdown k 1 (MvPolynomial.X 1) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    simp [blBlowdown, blBlowdownCoord]
  rw [blCentrePullback, h0, h1]
  exact Ideal.span_pair_eq_span_left_iff_dvd.mpr ⟨MvPolynomial.X 0, by ring⟩

/-- On chart `3` (the blowup chart `β ≠ 0`) the pullback of the centre ideal is the ideal of the
exceptional curve: `π^*(x₀, x₁) = (X 1)`. -/
theorem blCentrePullback_three (k : Type) [CommRing k] :
    blCentrePullback k 3 = Ideal.span {MvPolynomial.X 1} := by
  have h0 : blBlowdown k 3 (MvPolynomial.X 0) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    simp [blBlowdown, blBlowdownCoord]
  have h1 : blBlowdown k 3 (MvPolynomial.X 1) = MvPolynomial.X 1 := by
    simp [blBlowdown, blBlowdownCoord]
  rw [blCentrePullback, h0, h1, Ideal.span_pair_comm]
  exact Ideal.span_pair_eq_span_left_iff_dvd.mpr ⟨MvPolynomial.X 0, by ring⟩

/-- Pushing the centre ideal forward along the chart blowdown map computes the chart pullback. -/
theorem blCentre_map (k : Type) [CommRing k] (i : Fin 4) :
    Ideal.map (blBlowdown k i) (blCentre k) = blCentrePullback k i := by
  rw [blCentre, blCentrePullback, Ideal.map_span, Set.image_pair]

/-- Powers of the centre ideal push forward to powers of the chart pullback. -/
theorem blCentre_map_pow (k : Type) [CommRing k] (i : Fin 4) (m : ℕ) :
    Ideal.map (blBlowdown k i) (blCentre k ^ m) = blCentrePullback k i ^ m := by
  rw [Ideal.map_pow, blCentre_map]

/-- Powers of the principal ideal `(X 1)` are the principal ideals `(X 1 ^ m)`. -/
theorem blSpanSingletonPow (k : Type) [CommRing k] (m : ℕ) :
    Ideal.span ({MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) k)) ^ m
      = Ideal.span {MvPolynomial.X 1 ^ m} := by
  induction m with
  | zero =>
    show (1 : Ideal (MvPolynomial (Fin 2) k)) = Ideal.span {(1 : MvPolynomial (Fin 2) k)}
    rw [Ideal.one_eq_top, Ideal.span_singleton_one]
  | succ n ih =>
    rw [pow_succ, ih, Ideal.span_singleton_mul_span_singleton]
    simp only [pow_succ]

/-- **Exceptional-divisor bridge**: every plane form in the `m`-th power of the centre ideal
`(x₀, x₁)` of `[0:0:1]` pulls back on a chart meeting the exceptional curve (`1` or `3`) to a form
divisible by the `m`-th power of the exceptional equation `X 1`.  This is the chart-level
divisibility form of "pullback of forms vanishing to order `m` at the centre vanishes to order `m`
along the exceptional divisor". -/
theorem blBlowdown_dvd_exceptional (k : Type) [CommRing k] (i : Fin 4) (hi : i = 1 ∨ i = 3)
    (m : ℕ) {F : MvPolynomial (Fin 3) k} (hF : F ∈ blCentre k ^ m) :
    (MvPolynomial.X 1) ^ m ∣ blBlowdown k i F := by
  rw [← Ideal.mem_span_singleton]
  have hmem : blBlowdown k i F ∈ blCentrePullback k i ^ m := by
    have h := Ideal.mem_map_of_mem (blBlowdown k i) hF
    rwa [blCentre_map_pow] at h
  rcases hi with rfl | rfl
  · rw [blCentrePullback_one] at hmem
    rw [← blSpanSingletonPow]
    exact hmem
  · rw [blCentrePullback_three] at hmem
    rw [← blSpanSingletonPow]
    exact hmem

/-! ## 5. Dock to `CategoryTheory.Sheaf.H`: `h⁰(ℙ²_k, 𝒪(3m))` and the linear system of `Bl_r ℙ²` -/

/-- **`h⁰` of the pulled-back line bundle `L^m`**: on `Bl_r ℙ²` the anticanonical bundle
`L = -K = π^*𝒪(3) - ∑ E_i` satisfies `π^*(L^m) = 𝒪(3m)`, and `blTwistH0 k m = h⁰(ℙ²_k, 𝒪(3m))`
is the `Module.finrank` over `k` of the **actual** degree-zero Zariski sheaf cohomology
`CategoryTheory.Sheaf.H` of the twisting sheaf `𝒪(3m)` on `ℙ²_k = ProjectiveSpace k (Fin 3)`
(`projectiveCohomologyDim`). -/
def blTwistH0 (k : Type) [Field k] (m : ℕ) : ℕ :=
  projectiveCohomologyDim k (Fin 3) (twistingSheaf k (Fin 3) ((3 * m : ℕ) : ℤ)) 0

/-- **The `h⁰` computation**: `h⁰(ℙ²_k, 𝒪(3m)) = (3m + 2).choose 2` in genuine sheaf cohomology
(Aglib's twist cohomology computation, via the polynomial description of `H⁰(𝒪(t))`). -/
theorem blTwistH0_eq (k : Type) [Field k] (m : ℕ) : blTwistH0 k m = (3 * m + 2).choose 2 :=
  BirkarProblem6.Ports.p2_h0_twist k (3 * m)

/-- **The polynomial model of the `Sheaf.H` dock**: the `k`-linear equivalence
`H⁰(ℙ²_k, 𝒪(3m)) ≃ₗ[k] k[x₀, x₁, x₂]_{3m}` between the actual degree-zero sheaf cohomology of the
twisting sheaf `𝒪(3m)` on `ℙ²_k` and the homogeneous polynomials of degree `3m` (Aglib's
`twistingH0PolynomialLinearEquiv`). -/
def blH0EquivHomogeneous (k : Type) [Field k] (m : ℕ) :
    letI := moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
      (projectiveConstants k (Fin 3))
      (twistingSheaf k (Fin 3) ((3 * m : ℕ) : ℤ)) 0
    Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3))
        (twistingSheaf k (Fin 3) ((3 * m : ℕ) : ℤ))) 0 ≃ₗ[k]
      MvPolynomial.homogeneousSubmodule (Fin 3) k (3 * m) :=
  twistingH0PolynomialLinearEquiv k (Fin 3) (0 : Fin 3) (3 * m)

/-- **The linear system injects into genuine sheaf cohomology**: for every number `r` of centres
(`0 ≤ r ≤ 8`) and every twist `m`, the linear-system model `blSectionSubmodule pts m` of `H⁰(Bl_r ℙ², L^m)`
(degree-`3m` plane forms vanishing to order `>= m` at the `r` centres `pts`) maps `k`-linearly into
the actual degree-zero sheaf cohomology `H⁰(ℙ²_k, 𝒪(3m))` of the twisting sheaf, by the pullback
`blPullbackLinearMap` followed by `blH0EquivHomogeneous`. -/
def blSectionsToH0 (k : Type) [Field k] {r : ℕ} (pts : Fin r → Fin 3 → k) (m : ℕ) :
    letI := moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
      (projectiveConstants k (Fin 3))
      (twistingSheaf k (Fin 3) ((3 * m : ℕ) : ℤ)) 0
    blSectionSubmodule pts m →ₗ[k]
      Sheaf.H (moduleAddSheaf (ProjectiveSpace k (Fin 3))
        (twistingSheaf k (Fin 3) ((3 * m : ℕ) : ℤ))) 0 := by
  letI := moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
    (projectiveConstants k (Fin 3))
    (twistingSheaf k (Fin 3) ((3 * m : ℕ) : ℤ)) 0
  exact ((twistingH0PolynomialLinearEquiv k (Fin 3) (0 : Fin 3) (3 * m)).symm.toLinearMap).comp
    (blPullbackLinearMap pts m)

/-- The map `blSectionsToH0` of the linear system into `H⁰(ℙ²_k, 𝒪(3m))` is injective. -/
theorem blSectionsToH0_injective (k : Type) [Field k] {r : ℕ} (pts : Fin r → Fin 3 → k) (m : ℕ) :
    letI := moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
      (projectiveConstants k (Fin 3))
      (twistingSheaf k (Fin 3) ((3 * m : ℕ) : ℤ)) 0
    Function.Injective (blSectionsToH0 k pts m) := by
  letI := moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3))
    (projectiveConstants k (Fin 3))
    (twistingSheaf k (Fin 3) ((3 * m : ℕ) : ℤ)) 0
  intro x y hxy
  exact blPullbackLinearMap_injective pts m
    ((twistingH0PolynomialLinearEquiv k (Fin 3) (0 : Fin 3) (3 * m)).symm.injective hxy)

/-! ## 6. Exact `Sheaf.H` dimension computations in the two boundary families -/

/-- **The `m = 0` linear system is the full degree-`0` homogeneous piece**, for every number `r` of
centres: `L^0 = 𝒪` has the constants as its sections, and the vanishing conditions at order `0` are
vacuous. -/
theorem blSectionSubmodule_zero_eq (k : Type) [Field k] {r : ℕ} (pts : Fin r → Fin 3 → k) :
    blSectionSubmodule pts 0 = MvPolynomial.homogeneousSubmodule (Fin 3) k (3 * 0) := by
  ext F
  rw [mem_blSectionSubmodule, MvPolynomial.mem_homogeneousSubmodule]
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, fun i d hd => absurd hd (Nat.not_lt_zero d.degree)⟩

/-- **`h⁰(Bl_r ℙ², L^0) = 1` for every `r`** in the linear-system model: the `m = 0` linear system
is one-dimensional. -/
theorem blSectionSubmodule_zero_finrank (k : Type) [Field k] {r : ℕ} (pts : Fin r → Fin 3 → k) :
    Module.finrank k (blSectionSubmodule pts 0) = 1 := by
  rw [blSectionSubmodule_zero_eq, MvPolynomial.finrank_homogeneousSubmodule_eq]
  simp only [Fintype.card_fin, Nat.mul_zero, Nat.add_zero]
  decide

/-- **Exact dock for `m = 0`, every `r`**: the `k`-dimension of the `m = 0` linear system equals
`h⁰(ℙ²_k, 𝒪) = blTwistH0 k 0` in genuine sheaf cohomology. -/
theorem blSection_finrank_zero_eq_blTwistH0 (k : Type) [Field k] {r : ℕ}
    (pts : Fin r → Fin 3 → k) :
    Module.finrank k (blSectionSubmodule pts 0) = blTwistH0 k 0 := by
  rw [blSectionSubmodule_zero_finrank, blTwistH0_eq]
  decide

/-- **The `r = 0` linear system is the full degree-`3m` homogeneous piece** (`Bl_0 ℙ² = ℙ²`, no
centre): the vanishing conditions are vacuous. -/
theorem blSectionSubmodule_empty_eq (k : Type) [Field k] (m : ℕ) :
    blSectionSubmodule (k := k) (pts := (fun i : Fin 0 => i.elim0)) m
      = MvPolynomial.homogeneousSubmodule (Fin 3) k (3 * m) := by
  ext F
  rw [mem_blSectionSubmodule, MvPolynomial.mem_homogeneousSubmodule]
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, fun i => i.elim0⟩

/-- **`h⁰(ℙ²_k, 𝒪(3m)) = (3m + 2).choose 2` for every `m`** in the linear-system model: for `r = 0`
the linear system is the whole degree-`3m` homogeneous piece, whose dimension in genuine sheaf
cohomology is `(3 + 3m - 1).choose (3m) = (3m + 2).choose 2`
(`MvPolynomial.finrank_homogeneousSubmodule_eq`). -/
theorem blSectionSubmodule_empty_finrank (k : Type) [Field k] (m : ℕ) :
    Module.finrank k (blSectionSubmodule (k := k) (pts := (fun i : Fin 0 => i.elim0)) m)
      = (3 * m + 2).choose 2 := by
  rw [blSectionSubmodule_empty_eq, MvPolynomial.finrank_homogeneousSubmodule_eq]
  have hcard : Fintype.card (Fin 3) = 3 := by simp
  rw [hcard]
  have hidx : 3 + 3 * m - 1 = 3 * m + 2 := by omega
  rw [hidx]
  exact Nat.choose_symm_add

/-- **Exact dock for `r = 0`, every `m`**: the `k`-dimension of the `r = 0` linear system equals
`h⁰(ℙ²_k, 𝒪(3m)) = blTwistH0 k m` in genuine sheaf cohomology. -/
theorem blSectionSubmodule_empty_finrank_eq_blTwistH0 (k : Type) [Field k] (m : ℕ) :
    Module.finrank k (blSectionSubmodule (k := k) (pts := (fun i : Fin 0 => i.elim0)) m)
      = blTwistH0 k m := by
  rw [blSectionSubmodule_empty_finrank]
  exact (blTwistH0_eq k m).symm

end BirkarProblem6.StringTheory.BlrScheme
