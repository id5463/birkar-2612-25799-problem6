import Mathlib
import BirkarProblem6.StringTheory.WeierstrassSnapperNS

/-!
# Wall's Calabi–Yau intersection contract, natively re-stated, and its satisfaction by `X_{f,g}`

This module is a **cross-check of our numerical Calabi–Yau threefold data against a third-party
formalized contract**. Nothing in it depends on the paper30 claims; it is a paper-relevant
consistency audit.

## Upstream source (cited, not imported)

`google-deepmind/formal-papers`, `PaperLib/AlgebraicGeometry/CalabiYau/Quintic/HodgeWall.lean`
(repository commit `829bf655c57354b315b04986a4be2a6d4e7388a4`, file blob
`fcf8c85899140eef1218843c922cc597c6b8f5f4`, `PaperLib` `v4.37.0`, Lean `v4.37.0`, Apache-2.0)
defines, in `namespace AlgebraicGeometry`, an abstract predicate

* `IsWallCalabiYauIntersection (C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (c2 : L →ₗ[ℤ] ℤ) : Prop`
  `:= (∀ x y z, C x y z = C y x z ∧ C x y z = C x z y) ∧ (∀ x y, 2 ∣ (C x x y - C x y y)) ∧
     (∀ x, 12 ∣ (2 * C x x x + c2 x))`,
* `calabiYauCubicForm C x = C x x x`,
* `calabiYauRiemannRochEuler C c2 x = (2 * (C x x x : ℚ) + (c2 x : ℚ)) / 12`,

on an abstract additive commutative group `L`, together with six-fold polarization, `2 ∣ c2 x`,
oddness, unique integer liftability, and quintic/unit witnesses.

**This is a native re-statement, not a port.** `PaperLib` cannot be imported here: its toolchain pin
is Lean `v4.37.0` while this repository is pinned to Lean `v4.34.1` + Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612` + `Aglib` `4f65be4e`, and `HodgeWall.lean` imports
`TauCeti.Geometry.Hodge.Dimension` (not vendored). Every declaration below is therefore re-typed
from the upstream statement text and re-proved from Mathlib alone; the upstream *statements* are
matched clause for clause (in particular the two literals `2` and `12` and the exact cast to `ℚ`),
and nothing from upstream is copied as a proof.

## What is proved here

1. **The abstract contract** (`section AbstractContract`): `IsWallCalabiYauIntersection`,
   `calabiYauCubicForm`, `calabiYauRiemannRochEuler`, their unfolding equations, the two
   projection corollaries of the divisibility clause (`twelve_dvd_two_mul_add_c2`, `two_dvd_c2`),
   oddness, vanishing at `0`, and Wall–Riemann–Roch integrality
   (`existsUnique_int_eq_calabiYauRiemannRochEuler`: the rational Euler characteristic is a
   unique integer).
2. **Our PR #94 data satisfies it** (part 2 below). On the numerical lattice
   `ℤσ ⊕ ℤH` of the Weierstrass Calabi–Yau threefold `X_{f,g}` we exhibit the `ℤ`-trilinear form
   `weierstrassTripleForm` and the second-Chern form `weierstrassSecondChern (aσ + bH) = -6a + 36b`
   with
   * `weierstrassTripleForm_eq_snapperTriple`: `weierstrassTripleForm D₁ D₂ D₃` agrees with the
     Snapper–Kleiman triple intersection `weierstrassSnapperTriple k D₁ D₂ D₃` of
     `WeierstrassSnapperNS` for every field `k`, hence
     satisfies `σ³ = 9`, `σ²·H = -3`, `σ·H² = 1`, `H³ = 0` (`weierstrassSnapper_sig_cube`,
     `weierstrassSnapper_sig_sq_H`, `weierstrassSnapper_sig_H_sq`, `weierstrassSnapper_H_cube`);
   * `weierstrassCubicForm_apply`: `calabiYauCubicForm weierstrassTripleForm (aσ + bH)
     = 9a³ - 9a²b + 3ab²`, and `weierstrass_polarization`: `6 · C x y z` is recovered from that
     cubic form by the third finite difference (the six-fold polarization identity);
   * `weierstrass_parity`: the Wu–Wall parity `2 ∣ (C x x y - C x y y)` holds for **all**
     `x y : ℤσ ⊕ ℤH` (not only on the basis; the basis value is `-3 - 1 = -4`);
   * `weierstrass_twelve_dvd`: the HRR divisibility `12 ∣ (2 * C x x x + c₂ x)` holds for all `x`,
     with the *explicit* integer witness `weierstrassCY3EulerChi k a b`;
   * `weierstrassRiemannRochEuler_eq`: **exact** rationality identity, with no numerical fudge:
     `calabiYauRiemannRochEuler weierstrassTripleForm weierstrassSecondChern (aσ + bH)
       = (weierstrassCY3EulerChi k a b : ℚ)`,
     i.e. `(2 · (aσ+bH)³ + c₂·(aσ+bH)) / 12 = (3a³ - 3a²b + ab² - a + 6b) / 2 = χ(X, aσ + bH)`.
     Equivalently `12 · χ = 2 · D³ + c₂·D`, which is exactly `weierstrass_hrr_check`;
     the factor in the upstream normalisation is `1/12` of the *same* numerator, and there is no
     extra factor `1/2` between the two Euler characteristics;
   * `isWallCalabiYauIntersection_weierstrass`: **the headline**,
     `IsWallCalabiYauIntersection weierstrassTripleForm weierstrassSecondChern`.

## Honest boundaries (NOT claimed here)

* **Not a port, and not an import.** No `PaperLib`/`TauCeti` code, no upstream proof term.
  Only the *statements* of the three upstream definitions are re-typed; the upstream witnesses
  `quinticTripleForm` / `quinticSecondChern` / `unitTripleForm` and the upstream negative
  witness `not_isWallCalabiYauIntersection_unit` are not re-proved here (they concern the quintic
  and `ℤ`, not `X_{f,g}`). The six-fold polarization identity is re-proved for
  `weierstrassTripleForm` only (`weierstrass_polarization`), not for an abstract symmetric form.
* **Lattice data, not geometry.** `weierstrassTripleForm` is the Snapper–Kleiman intersection
  pairing on the abstract numerical lattice `ℤσ ⊕ ℤH` already constructed in
  `WeierstrassSnapperNS`; the morphism `Pic(X_{f,g}) →+ ℤσ ⊕ ℤH` is **not** constructed, so
  nothing here is a statement about intersection numbers on the glued threefold `X_{f,g}` itself.
* **No Hodge diamond.** The upstream `calabiYauThreefoldHodgeDiamond`, `quinticHodgeDiamond`,
  `mirrorQuinticHodgeDiamond`, Betti numbers, `χ_𝒪 = 0`, `e = 2(h11 - h21)`, and mirror exchange
  are **not** re-stated: our `X_{f,g}` has no formalized Hodge numbers here, and no `h^{p,q}` of
  `X_{f,g}` is claimed. `h11`, `h21` do not appear in this file.
* Wall's predicate is a *necessary* arithmetic condition on `(C, c₂)`; it is not used here to
  derive any new geometric theorem about `X_{f,g}`.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.StringTheory.WallCY3Intersection

open BirkarProblem6.StringTheory.WeierstrassSnapperNS

/-! ## 1. Wall's Calabi–Yau intersection contract (native re-statement) -/

section AbstractContract

variable {L : Type*} [AddCommGroup L]

/-- **Wall's Calabi–Yau intersection predicate** on a `ℤ`-trilinear form
`C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ` and a second-Chern linear form `c2 : L →ₗ[ℤ] ℤ`: total symmetry
of `C`, the Wu–Wall parity `2 ∣ (C x x y - C x y y)`, and the Hirzebruch–Riemann–Roch integrality
`12 ∣ (2 * C x x x + c2 x)`.

Native re-statement of `AlgebraicGeometry.IsWallCalabiYauIntersection` in
`PaperLib/AlgebraicGeometry/CalabiYau/Quintic/HodgeWall.lean`
(google-deepmind/formal-papers, commit `829bf655c57354b315b04986a4be2a6d4e7388a4`, Apache-2.0);
clause-for-clause identical, but proved from scratch here (not imported, not a port). -/
def IsWallCalabiYauIntersection (C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (c2 : L →ₗ[ℤ] ℤ) : Prop :=
  (∀ x y z : L, C x y z = C y x z ∧ C x y z = C x z y) ∧
    (∀ x y : L, (2 : ℤ) ∣ (C x x y - C x y y)) ∧
    (∀ x : L, (12 : ℤ) ∣ (2 * C x x x + c2 x))

/-- Unfolding characterization of `IsWallCalabiYauIntersection C c2`. -/
theorem isWallCalabiYauIntersection_iff
    (C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (c2 : L →ₗ[ℤ] ℤ) :
    IsWallCalabiYauIntersection C c2 ↔
      (∀ x y z : L, C x y z = C y x z ∧ C x y z = C x z y) ∧
        (∀ x y : L, (2 : ℤ) ∣ (C x x y - C x y y)) ∧
        (∀ x : L, (12 : ℤ) ∣ (2 * C x x x + c2 x)) := Iff.rfl

/-- Projection extracting the Hirzebruch–Riemann–Roch integrality condition
`12 ∣ (2 * C x x x + c2 x)` from `IsWallCalabiYauIntersection C c2`. -/
theorem IsWallCalabiYauIntersection.twelve_dvd_two_mul_add_c2
    {C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ} {c2 : L →ₗ[ℤ] ℤ}
    (h : IsWallCalabiYauIntersection C c2) (x : L) : (12 : ℤ) ∣ (2 * C x x x + c2 x) := h.2.2 x

/-- Under `IsWallCalabiYauIntersection C c2`, `c2 x` is even for every `x : L`. -/
theorem IsWallCalabiYauIntersection.two_dvd_c2
    {C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ} {c2 : L →ₗ[ℤ] ℤ}
    (h : IsWallCalabiYauIntersection C c2) (x : L) : (2 : ℤ) ∣ c2 x := by
  obtain ⟨m, hm⟩ := h.twelve_dvd_two_mul_add_c2 x
  exact ⟨6 * m - C x x x, by linarith⟩

/-- The homogeneous cubic self-intersection form `Q(x) := C x x x` associated to `C`. -/
def calabiYauCubicForm (C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (x : L) : ℤ := C x x x

/-- Evaluation `calabiYauCubicForm C x = C x x x`. -/
theorem calabiYauCubicForm_apply (C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (x : L) :
    calabiYauCubicForm C x = C x x x := rfl

/-- The rational Hirzebruch–Riemann–Roch Euler characteristic
`χ_{CY}(C, c2; x) := (2 * C x x x + c2 x) / 12 ∈ ℚ` of a divisor class `x : L`. -/
def calabiYauRiemannRochEuler (C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (c2 : L →ₗ[ℤ] ℤ) (x : L) : ℚ :=
  (2 * (C x x x : ℚ) + (c2 x : ℚ)) / 12

/-- Definitional unfolding of `calabiYauRiemannRochEuler C c2 x`. -/
theorem calabiYauRiemannRochEuler_def
    (C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (c2 : L →ₗ[ℤ] ℤ) (x : L) :
    calabiYauRiemannRochEuler C c2 x = (2 * (C x x x : ℚ) + (c2 x : ℚ)) / 12 := rfl

/-- Vanishing `χ_{CY}(C, c2; 0) = 0` at the trivial divisor class `0`. -/
theorem calabiYauRiemannRochEuler_zero
    (C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (c2 : L →ₗ[ℤ] ℤ) :
    calabiYauRiemannRochEuler C c2 0 = 0 := by
  rw [calabiYauRiemannRochEuler_def]
  simp

/-- Oddness `χ_{CY}(C, c2; -x) = -χ_{CY}(C, c2; x)` of `calabiYauRiemannRochEuler`. -/
theorem calabiYauRiemannRochEuler_neg
    (C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (c2 : L →ₗ[ℤ] ℤ) (x : L) :
    calabiYauRiemannRochEuler C c2 (-x) = -calabiYauRiemannRochEuler C c2 x := by
  have hC : C (-x) (-x) (-x) = -(C x x x) := by
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
  have hc : c2 (-x) = -(c2 x) := by simp only [map_neg]
  rw [calabiYauRiemannRochEuler_def, calabiYauRiemannRochEuler_def, hC, hc]
  simp only [Int.cast_neg] <;> ring

/-- **Wall–Riemann–Roch integrality**: under `IsWallCalabiYauIntersection C c2`, for every `x : L`
there exists a unique integer `m : ℤ` with `(m : ℚ) = calabiYauRiemannRochEuler C c2 x`. -/
theorem IsWallCalabiYauIntersection.existsUnique_int_eq_calabiYauRiemannRochEuler
    {C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ} {c2 : L →ₗ[ℤ] ℤ}
    (h : IsWallCalabiYauIntersection C c2) (x : L) :
    ∃! m : ℤ, (m : ℚ) = calabiYauRiemannRochEuler C c2 x := by
  obtain ⟨m, hm⟩ := h.twelve_dvd_two_mul_add_c2 x
  have hm_eq : (m : ℚ) = calabiYauRiemannRochEuler C c2 x := by
    rw [calabiYauRiemannRochEuler_def]
    have hq : (2 * (C x x x : ℚ) + (c2 x : ℚ)) = 12 * (m : ℚ) := by
      have hcast := congrArg (fun n : ℤ => (n : ℚ)) hm
      push_cast at hcast
      exact hcast
    rw [hq, mul_comm (12 : ℚ)]
    exact (mul_div_cancel_right₀ (m : ℚ) (by norm_num : (12 : ℚ) ≠ 0)).symm
  exact ⟨m, hm_eq, fun m' hm' => Int.cast_injective (hm'.trans hm_eq.symm)⟩

end AbstractContract

/-! ## 2. The numerical lattice `ℤσ ⊕ ℤH` of `X_{f,g}` as a Wall intersection datum -/

/-- The `σ`-coefficient functional `aσ + bH ↦ a` on the numerical lattice `ℤσ ⊕ ℤH`. -/
def sigCoeff : (ℤ × ℤ) →ₗ[ℤ] ℤ := LinearMap.fst ℤ ℤ ℤ

/-- Evaluation `sigCoeff D = D.1`. -/
@[simp] theorem sigCoeff_apply (D : ℤ × ℤ) : sigCoeff D = D.1 := rfl

/-- The `H`-coefficient functional `aσ + bH ↦ b` on the numerical lattice `ℤσ ⊕ ℤH`. -/
def hCoeff : (ℤ × ℤ) →ₗ[ℤ] ℤ := LinearMap.snd ℤ ℤ ℤ

/-- Evaluation `hCoeff D = D.2`. -/
@[simp] theorem hCoeff_apply (D : ℤ × ℤ) : hCoeff D = D.2 := rfl

/-- The `ℤ`-trilinear monomial form `(x, y, z) ↦ u x * v y * w z` on an arbitrary additive
commutative group `L`. -/
def trilin {L : Type*} [AddCommGroup L] (u v w : L →ₗ[ℤ] ℤ) :
    L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y => (u x * v y) • w)
    (fun x₁ x₂ y => by
      ext z <;> simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, smul_eq_mul] <;> ring)
    (fun c x y => by
      ext z <;>
        simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul] <;>
          ring)
    (fun x y₁ y₂ => by
      ext z <;> simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, smul_eq_mul] <;> ring)
    (fun c x y => by
      ext z <;>
        simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul] <;>
          ring)

/-- Evaluation `trilin u v w x y z = u x * v y * w z`. -/
theorem trilin_apply {L : Type*} [AddCommGroup L] (u v w : L →ₗ[ℤ] ℤ) (x y z : L) :
    trilin u v w x y z = u x * v y * w z := rfl

/-- **The Snapper–Kleiman triple intersection form of `X_{f,g}`** on the numerical lattice
`ℤσ ⊕ ℤH`, packaged as a `ℤ`-trilinear form: by `weierstrassTripleForm_eq_snapperTriple` it is
the form with `σ³ = 9`, `σ²·H = -3`, `σ·H² = 1`, `H³ = 0`. -/
def weierstrassTripleForm : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  (9 : ℤ) • trilin sigCoeff sigCoeff sigCoeff
    - (3 : ℤ) • (trilin sigCoeff sigCoeff hCoeff + trilin sigCoeff hCoeff sigCoeff +
        trilin hCoeff sigCoeff sigCoeff)
    + (trilin sigCoeff hCoeff hCoeff + trilin hCoeff sigCoeff hCoeff +
        trilin hCoeff hCoeff sigCoeff)

/-- **Closed form of `weierstrassTripleForm`**:
`(a₁σ + b₁H) · (a₂σ + b₂H) · (a₃σ + b₃H)
 = 9 a₁a₂a₃ - 3 (a₁a₂b₃ + a₁b₂a₃ + b₁a₂a₃) + (a₁b₂b₃ + b₁a₂b₃ + b₁b₂a₃)`. -/
theorem weierstrassTripleForm_apply (D₁ D₂ D₃ : ℤ × ℤ) :
    weierstrassTripleForm D₁ D₂ D₃ =
      9 * D₁.1 * D₂.1 * D₃.1 -
        3 * (D₁.1 * D₂.1 * D₃.2 + D₁.1 * D₂.2 * D₃.1 + D₁.2 * D₂.1 * D₃.1) +
        (D₁.1 * D₂.2 * D₃.2 + D₁.2 * D₂.1 * D₃.2 + D₁.2 * D₂.2 * D₃.1) := by
  simp only [weierstrassTripleForm, trilin_apply, sigCoeff_apply, hCoeff_apply,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] <;> ring

/-- **The second-Chern form of `X_{f,g}`**: `c₂(aσ + bH) = -6a + 36b`, i.e. `c₂·σ = -6` and
`c₂·H = 36` (equivalently `c₂(X) = 36 σ·H + 102 H²`). -/
def weierstrassSecondChern : (ℤ × ℤ) →ₗ[ℤ] ℤ := (-6 : ℤ) • sigCoeff + (36 : ℤ) • hCoeff

/-- Evaluation `weierstrassSecondChern D = -6 * D.1 + 36 * D.2`. -/
theorem weierstrassSecondChern_apply (D : ℤ × ℤ) :
    weierstrassSecondChern D = -6 * D.1 + 36 * D.2 := by
  simp only [weierstrassSecondChern, LinearMap.add_apply, LinearMap.smul_apply, sigCoeff_apply,
    hCoeff_apply, smul_eq_mul] <;> ring

/-- **Bridge to our PR #94 Snapper–Kleiman data**: for every field `k` the form
`weierstrassTripleForm` agrees with `weierstrassSnapperTriple k` on all triples of classes. -/
theorem weierstrassTripleForm_eq_snapperTriple (k : Type) [Field k] (D₁ D₂ D₃ : ℤ × ℤ) :
    weierstrassTripleForm D₁ D₂ D₃ = weierstrassSnapperTriple k D₁ D₂ D₃ := by
  simp only [weierstrassSnapperTriple_eq, weierstrassTripleForm_apply] <;> ring

/-- The cubic self-intersection form of `X_{f,g}`:
`calabiYauCubicForm weierstrassTripleForm (aσ + bH) = 9a³ - 9a²b + 3ab²`. -/
theorem weierstrassCubicForm_apply (D : ℤ × ℤ) :
    calabiYauCubicForm weierstrassTripleForm D =
      9 * D.1 ^ 3 - 9 * D.1 ^ 2 * D.2 + 3 * D.1 * D.2 ^ 2 := by
  rw [calabiYauCubicForm_apply, weierstrassTripleForm_apply] <;> ring

/-- **Six-fold polarization** of the cubic self-intersection form on our data: for a totally
symmetric `ℤ`-trilinear form, `6 * C x y z` is the third forward difference of
`Q = calabiYauCubicForm C` (the same identity as
`six_mul_eq_calabiYauCubicForm_polarization` upstream; here it is proved outright on
`weierstrassTripleForm`, whose total symmetry is `isWallCalabiYauIntersection_weierstrass`). -/
theorem weierstrass_polarization (D₁ D₂ D₃ : ℤ × ℤ) :
    6 * weierstrassTripleForm D₁ D₂ D₃ =
      calabiYauCubicForm weierstrassTripleForm (D₁ + D₂ + D₃) -
        calabiYauCubicForm weierstrassTripleForm (D₁ + D₂) -
        calabiYauCubicForm weierstrassTripleForm (D₁ + D₃) -
        calabiYauCubicForm weierstrassTripleForm (D₂ + D₃) +
        calabiYauCubicForm weierstrassTripleForm D₁ +
        calabiYauCubicForm weierstrassTripleForm D₂ +
        calabiYauCubicForm weierstrassTripleForm D₃ := by
  simp only [calabiYauCubicForm_apply, weierstrassTripleForm_apply, Prod.fst_add, Prod.snd_add]
    <;> ring

/-! ### The Wu–Wall parity `2 ∣ (C x x y - C x y y)` on our data -/

/-- `2 ∣ (n² - n)` for every integer `n`. -/
private theorem two_dvd_sq_sub_self (n : ℤ) : (2 : ℤ) ∣ (n ^ 2 - n) := by
  have h : n ^ 2 - n = n * (n - 1) := by ring
  rw [h]
  exact (Int.even_mul_pred_self n).two_dvd

/-- `2 ∣ c * (n² - n)` for all integers `c`, `n`. -/
private theorem two_dvd_mul_sq_sub_self (c n : ℤ) : (2 : ℤ) ∣ c * (n ^ 2 - n) :=
  dvd_mul_of_dvd_right (two_dvd_sq_sub_self n) c

/-- The parity polynomial `C x x y - C x y y` for `x = a₁σ + b₁H`, `y = a₂σ + b₂H`, decomposed as
`2 * W + Σ (even coefficient) * (n² - n)`, i.e. as an even part plus terms that are even because
`n² - n` is. -/
private def parityPoly (a₁ b₁ a₂ b₂ : ℤ) : ℤ :=
  2 * (-3 * a₁ * a₂ * b₁ + 3 * a₁ * a₂ * b₂ + a₁ * b₁ * b₂ - 2 * a₁ * b₂ - a₂ * b₁ * b₂ +
      2 * a₂ * b₁) +
    ((9 * a₂) * (a₁ ^ 2 - a₁) +
      ((-3 * b₂) * (a₁ ^ 2 - a₁) +
        ((-9 * a₁) * (a₂ ^ 2 - a₂) +
          ((-a₁) * (b₂ ^ 2 - b₂) +
            ((3 * b₁) * (a₂ ^ 2 - a₂) + a₂ * (b₁ ^ 2 - b₁))))))

/-- `parityPoly a₁ b₁ a₂ b₂` is even for all integers `a₁ b₁ a₂ b₂`. -/
private theorem two_dvd_parityPoly (a₁ b₁ a₂ b₂ : ℤ) : (2 : ℤ) ∣ parityPoly a₁ b₁ a₂ b₂ := by
  unfold parityPoly
  refine dvd_add (dvd_mul_right 2 _) (dvd_add ?_ (dvd_add ?_ (dvd_add ?_ (dvd_add ?_ (dvd_add ?_ ?_)))))
  · exact two_dvd_mul_sq_sub_self (9 * a₂) a₁
  · exact two_dvd_mul_sq_sub_self (-3 * b₂) a₁
  · exact two_dvd_mul_sq_sub_self (-9 * a₁) a₂
  · exact two_dvd_mul_sq_sub_self (-a₁) b₂
  · exact two_dvd_mul_sq_sub_self (3 * b₁) a₂
  · exact two_dvd_mul_sq_sub_self a₂ b₁

/-- **Wu–Wall parity on `X_{f,g}`**: `2 ∣ (C x x y - C x y y)` for **all** `x y : ℤσ ⊕ ℤH`.
(On the basis `x = σ`, `y = H` the difference is `-3 - 1 = -4`.) -/
theorem weierstrass_parity (D₁ D₂ : ℤ × ℤ) :
    (2 : ℤ) ∣ (weierstrassTripleForm D₁ D₁ D₂ - weierstrassTripleForm D₁ D₂ D₂) := by
  have h := two_dvd_parityPoly D₁.1 D₁.2 D₂.1 D₂.2
  have heq : parityPoly D₁.1 D₁.2 D₂.1 D₂.2 =
      (weierstrassTripleForm D₁ D₁ D₂ - weierstrassTripleForm D₁ D₂ D₂) := by
    simp only [weierstrassTripleForm_apply]
    unfold parityPoly
    ring
  rwa [heq] at h

/-! ### The HRR divisibility `12 ∣ (2 * C x x x + c₂ x)` and the exact rationality identity -/

/-- **HRR divisibility on `X_{f,g}`**: `12 ∣ (2 · C x x x + c₂ x)` for all `x : ℤσ ⊕ ℤH`, with the
explicit integer witness `weierstrassCY3EulerChi k a b` (`12 · χ = 2 · D³ + c₂ · D`, which is
`weierstrass_hrr_check`). -/
theorem weierstrass_twelve_dvd (k : Type) [Field k] (D : ℤ × ℤ) :
    (12 : ℤ) ∣ (2 * weierstrassTripleForm D D D + weierstrassSecondChern D) := by
  rw [weierstrassTripleForm_eq_snapperTriple k D D D, weierstrassSecondChern_apply]
  exact ⟨weierstrassCY3EulerChi k D.1 D.2, (weierstrass_hrr_check k D).symm⟩

/-- **Exact rationality identity (no numerical fudge)**:
`calabiYauRiemannRochEuler weierstrassTripleForm weierstrassSecondChern (aσ + bH)
   = (weierstrassCY3EulerChi k a b : ℚ)`.

Note what this says exactly: `weierstrassCY3EulerChi k a b` satisfies
`2 * χ = 3a³ - 3a²b + ab² - a + 6b`, so the identity is
`(2 · (9a³ - 9a²b + 3ab²) + (-6a + 36b)) / 12 = (3a³ - 3a²b + ab² - a + 6b) / 2`,
which is an equality of the two *same* numbers — there is **no** factor `1/2` between Wall's
`calabiYauRiemannRochEuler` and our `weierstrassCY3EulerChi`; the extra `1/12` of Wall's
normalization is absorbed by the factor `6` in `2 · D³ + c₂ · D = 12 · χ`. -/
theorem weierstrassRiemannRochEuler_eq (k : Type) [Field k] (D : ℤ × ℤ) :
    calabiYauRiemannRochEuler weierstrassTripleForm weierstrassSecondChern D =
      (weierstrassCY3EulerChi k D.1 D.2 : ℚ) := by
  have hrr := weierstrass_hrr_check k D
  rw [← weierstrassTripleForm_eq_snapperTriple k D D D] at hrr
  have h2 : (2 * (weierstrassTripleForm D D D : ℚ) + (weierstrassSecondChern D : ℚ)) =
      (weierstrassCY3EulerChi k D.1 D.2 : ℚ) * 12 := by
    rw [weierstrassSecondChern_apply]
    have hcast := congrArg (fun n : ℤ => (n : ℚ)) hrr
    push_cast at hcast ⊢
    linarith
  rw [calabiYauRiemannRochEuler_def, h2]
  exact mul_div_cancel_right₀ (weierstrassCY3EulerChi k D.1 D.2 : ℚ) (by norm_num : (12 : ℚ) ≠ 0)

/-- **Headline: the third-party formalized Calabi–Yau intersection contract that our PR #94 data
satisfies.** The Snapper–Kleiman triple intersection form `weierstrassTripleForm` on
`ℤσ ⊕ ℤH` (`σ³ = 9`, `σ²H = -3`, `σH² = 1`, `H³ = 0`) together with
`weierstrassSecondChern` (`c₂·σ = -6`, `c₂·H = 36`) satisfies Wall's
`IsWallCalabiYauIntersection`: total symmetry, Wu–Wall parity, and Hirzebruch–Riemann–Roch
integrality. -/
theorem isWallCalabiYauIntersection_weierstrass (k : Type) [Field k] :
    IsWallCalabiYauIntersection weierstrassTripleForm weierstrassSecondChern := by
  rw [isWallCalabiYauIntersection_iff]
  refine ⟨?_, fun x y => weierstrass_parity x y, fun x => weierstrass_twelve_dvd k x⟩
  intro x y z
  simp only [weierstrassTripleForm_apply]
  constructor <;> ring

end BirkarProblem6.StringTheory.WallCY3Intersection
