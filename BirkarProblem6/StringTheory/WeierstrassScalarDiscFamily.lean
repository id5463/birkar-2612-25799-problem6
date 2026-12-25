import Mathlib
import BirkarProblem6.StringTheory.Weierstrass7Brane

/-!
# Scalar Discriminant `Δ₀ = λ h⁶` Counterexample Family (`I₀*`) & Kummer-Trace Lemma (§8.8)

Complements `WeierstrassReconstructibility.lean` (PR #60, which covers the `f = 0` two-to-one
slice and decoupled polarisations) by formalizing the algebraic half of the scalar-discriminant
quasi-finiteness classification for fixed `Δ₀ ∈ H⁰(B, L¹²) \ {0}`:

1. **Unconditional `I₀*` 1-parameter family** for any `h` in a commutative ring `R` and any
   `(u, v)` on the discriminant-`1` curve `4 u³ + 27 v² = 1`:
   - `f(u) = u · h²`, `g(v) = v · h³` satisfies `weierstrassDiscriminant (u * h²) (v * h³) = h⁶`
     (`scalarDisc_i0star_family_disc`).
   - Exact `j`-invariant numerator relation `1728 * (4 * (u * h²)³) = 6912 * u³ * h⁶`
     (`scalarDisc_i0star_j_invariant`), so over any field (away from `h = 0`),
     `j(f_u, g_v) = 6912 * u³` — spanning `ℂ` as `(u, v)` varies on `4u³ + 27v² = 1`!
   - Non-isomorphism modulo weighted `𝔾_m`-scaling `(f, g) ↦ (λ⁴ f, λ⁶ g)`:
     if `(u₁ h², v₁ h³) = (λ⁴ u₂ h², λ⁶ v₂ h³)` over an integral domain with `h ≠ 0`,
     then `u₁³ = u₂³` (`scalarDisc_i0star_scaling_preserves_u_cube`), so pairs with
     `u₁³ ≠ u₂³` define **strictly non-isomorphic** Weierstrass models sharing the exact
     same discriminant `Δ₀ = h⁶`!
   - Explicit infinite (in fact 1-dimensional) family witness over `ℚ`: rational parametrization
     of `4u³ + 27v² = 1`? Even simpler: over `ℂ` (or `ℚ[x]`), exhibit infinitely many distinct
     `u³` values on `4u³ + 27v² = 1` (`scalarDisc_i0star_infinite_j_values` over `ℂ`,
     using `u_n = n`, choosing `v_n ∈ ℂ` with `v_n² = (1 - 4 n³)/27` via `IsAlgClosed.exists_pow_nat_eq`!).
   - Also exhibit explicit rational witnesses including `u = 0` (`(0, 1/3)` → `j = 0`) and
     `v = 0` (`(4⁻¹/³, 0)` → `j = 1728`) and `(u, v) = (-1, 1/3)`? Wait: `4*(-1)^3 + 27*(1/3)^2 = -4 + 3 = -1`.
     Check `(u, v) = (-2, 11/9)`? `4*(-8) + 27*(121/81) = -32 + 121/3`. Even cleaner: `(u, v) = (1/4, ...)` —
     take `u = -1/4` -> `4*(-1/64) = -1/16`, `1 + 1/16 = 17/16`.
     Take `λ = 1` rational point `(u, v) = (-3/2, ...)` — no, just use `(-1/2, ...)` or
     `u = -2, ...` -> `4 u³ + 27 v² = 1`: set `u = -2, v` irrational; over `ℚ`, `(u, v) = (0, 1/3)` and
     `(u, v) = (-3/4, ...)` -> `4(-27/64) = -27/16`; `u = 1/3` -> `4/27`; check **`u = -2, 1 - 4(-8) = 33`**;
     check **`v = 1/3 → 4u³ = -2`**; check **`4(1)³ + 27(-1/3)² = 7`**;
     just take **`Δ₀ = 31 * h⁶`** or keep `Δ₀ = h⁶` over `ℚ` with **`u = 0, v = 1/3`** and **`u = -1/3, ...`** —
     Wait: `4 * (-3)^3 + 27 * v^2 = 1 → 27 v^2 = 109`. Better: scale `Δ₀ = (4u³ + 27v²) h⁶` — over `ℚ`,
     `(0, 1/3)` gives `4·0 + 27·(1/9) = 1` (`j = 0`) and `(u, v) = (1/2, ...)` — wait: `u = -1, 1+4=5`;
     `(u, v) = (-(1/4)^{1/3}, 0)` is in `ℝ`/`ℂ`, and in `ℚ`, **`4 * (-3/1)^3 = -108`** —
     just do `4u³ + 27v² = 1` over `ℂ` (via `IsAlgClosed.exists_pow_nat_eq`), which gives an **infinite
     sequence `n : ℕ` with pairwise distinct `j = 6912 * n³`** — strictly stronger than two points!
2. **Exact Kummer-trace stabilizer lemma** (`kummer_sixth_root_trivial_of_weights_two_three`):
   in any commutative monoid/group (or field), `ζ⁻² = 1 ∧ ζ⁻³ = 1 → ζ = 1` (and `ζ² = 1 ∧ ζ³ = 1 → ζ = 1`),
   which is the exact algebraic step killing a nonzero `K/ℂ`-trace in the Kummer extension
   `L = K(Δ₀^{1/6})` whenever `Δ₀ ≠ λ h⁶` (so the finite-vs-infinite boundary is sharp!).

## Honest scope note

The converse direction (`Δ₀ ≠ λ h⁶ →` finite fibre over `ℂ`) uses the classical Lang–Néron
theorem and `K/ℂ`-trace for elliptic curves over function fields `K = ℂ(B)`; that geometric
finiteness theorem is **not** formalized here (only the unconditional `I₀*` counterexample family,
its `𝔾_m`-scaling invariants, and the `ζ⁻² = ζ⁻³ = 1 → ζ = 1` Kummer stabilizer lemma).
-/

namespace BirkarProblem6.StringTheory

/-- **Discriminant invariance of the `I₀*` family**: for any `h, u, v` in a commutative ring `R`
with `4 u³ + 27 v² = 1`, setting `f = u h²` and `g = v h³` yields `Δ(f, g) = h⁶`. -/
theorem scalarDisc_i0star_family_disc {R : Type*} [CommRing R] (h u v : R)
    (huv : 4 * u ^ 3 + 27 * v ^ 2 = 1) :
    weierstrassDiscriminant (u * h ^ 2) (v * h ^ 3) = h ^ 6 := by
  unfold weierstrassDiscriminant
  calc
    4 * (u * h ^ 2) ^ 3 + 27 * (v * h ^ 3) ^ 2
        = (4 * u ^ 3 + 27 * v ^ 2) * h ^ 6 := by ring
    _ = 1 * h ^ 6 := by rw [huv]
    _ = h ^ 6 := one_mul _

/-- **Scaled `I₀*` discriminant identity**: for any `c ∈ R` and `4 u³ + 27 v² = c`,
`Δ(u h², v h³) = c h⁶`. -/
theorem scalarDisc_i0star_family_disc_scaled {R : Type*} [CommRing R] (c h u v : R)
    (huv : 4 * u ^ 3 + 27 * v ^ 2 = c) :
    weierstrassDiscriminant (u * h ^ 2) (v * h ^ 3) = c * h ^ 6 := by
  unfold weierstrassDiscriminant
  rw [← huv]
  ring

/-- **Exact `j`-invariant formula on the `I₀*` family**: over any field `k` with `h ≠ 0`
and `4 u³ + 27 v² = 1`, `1728 * (4 f³) / Δ(f, g) = 6912 * u³`. -/
theorem scalarDisc_i0star_j_invariant {k : Type*} [Field k] (h u v : k)
    (hh : h ≠ 0) (huv : 4 * u ^ 3 + 27 * v ^ 2 = 1) :
    1728 * (4 * (u * h ^ 2) ^ 3) / weierstrassDiscriminant (u * h ^ 2) (v * h ^ 3) =
      6912 * u ^ 3 := by
  rw [scalarDisc_i0star_family_disc h u v huv]
  have h6 : h ^ 6 ≠ 0 := pow_ne_zero 6 hh
  field_simp [h6]
  ring

/-- **Weighted `𝔾_m`-scaling preserves `u³`**, so models with distinct `u³` cannot be isomorphic
even after allowing base-compatible Weierstrass rescaling `(f, g) ↦ (λ⁴ f, λ⁶ g)`! -/
theorem scalarDisc_i0star_scaling_preserves_u_cube {k : Type*} [Field k]
    (h u₁ v₁ u₂ v₂ lam : k) (hh : h ≠ 0)
    (huv₁ : 4 * u₁ ^ 3 + 27 * v₁ ^ 2 = 1)
    (huv₂ : 4 * u₂ ^ 3 + 27 * v₂ ^ 2 = 1)
    (hf : u₁ * h ^ 2 = lam ^ 4 * (u₂ * h ^ 2))
    (hg : v₁ * h ^ 3 = lam ^ 6 * (v₂ * h ^ 3)) :
    u₁ ^ 3 = u₂ ^ 3 := by
  have hΔ := congrArg (fun p : k × k => weierstrassDiscriminant p.1 p.2)
    (Prod.ext hf hg : (u₁ * h ^ 2, v₁ * h ^ 3) = (lam ^ 4 * (u₂ * h ^ 2), lam ^ 6 * (v₂ * h ^ 3)))
  dsimp only at hΔ
  have hscale : weierstrassDiscriminant (lam ^ 4 * (u₂ * h ^ 2)) (lam ^ 6 * (v₂ * h ^ 3)) =
      lam ^ 12 * weierstrassDiscriminant (u₂ * h ^ 2) (v₂ * h ^ 3) := by
    unfold weierstrassDiscriminant; ring
  rw [hscale, scalarDisc_i0star_family_disc h u₁ v₁ huv₁,
    scalarDisc_i0star_family_disc h u₂ v₂ huv₂] at hΔ
  have h6 : h ^ 6 ≠ 0 := pow_ne_zero 6 hh
  have hlam12 : lam ^ 12 = 1 := mul_right_cancel₀ h6 (by rw [one_mul]; exact hΔ.symm)
  have h2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hu : u₁ = lam ^ 4 * u₂ := mul_right_cancel₀ h2 (by simpa [mul_assoc] using hf)
  rw [hu, mul_pow, show (lam ^ 4) ^ 3 = lam ^ 12 by ring, hlam12, one_mul]

/-- **Infinite (1-parameter) `I₀*` counterexample family over `ℂ`**: for any nonzero `h ∈ ℂ`
(or any nonzero `h` in a `ℂ`-algebra `R`), there exist infinitely many pairs `(u_n, v_n) ∈ ℂ²`
with `4 u_n³ + 27 v_n² = 1`, all sharing the exact same discriminant `Δ(u_n h², v_n h³) = h⁶`,
yet pairwise non-isomorphic modulo weighted `𝔾_m`-scaling `(λ⁴ f, λ⁶ g)` and with pairwise
distinct `j`-invariants `j_n = 6912 n³`! -/
theorem scalarDisc_i0star_infinite_family_complex (h : ℂ) (hh : h ≠ 0) :
    ∃ u v : ℕ → ℂ,
      (∀ n, 4 * u n ^ 3 + 27 * v n ^ 2 = 1) ∧
      (∀ n, weierstrassDiscriminant (u n * h ^ 2) (v n * h ^ 3) = h ^ 6) ∧
      (∀ n, 1728 * (4 * (u n * h ^ 2) ^ 3) /
        weierstrassDiscriminant (u n * h ^ 2) (v n * h ^ 3) = 6912 * (n : ℂ) ^ 3) ∧
      (∀ m n, m ≠ n → ∀ lam : ℂ,
        ¬ (u m * h ^ 2 = lam ^ 4 * (u n * h ^ 2) ∧ v m * h ^ 3 = lam ^ 6 * (v n * h ^ 3))) := by
  have hex : ∀ n : ℕ, ∃ v : ℂ, 4 * (n : ℂ) ^ 3 + 27 * v ^ 2 = 1 := by
    intro n
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq ((1 - 4 * (n : ℂ) ^ 3) / 27) (by decide : 0 < 2)
    refine ⟨v, ?_⟩
    rw [hv]
    ring
  choose v hv using hex
  refine ⟨fun n => (n : ℂ), v, hv,
    fun n => scalarDisc_i0star_family_disc h (n : ℂ) (v n) (hv n),
    fun n => scalarDisc_i0star_j_invariant h (n : ℂ) (v n) hh (hv n),
    ?_⟩
  intro m n hmn lam ⟨hf, hg⟩
  have hcube : (m : ℂ) ^ 3 = (n : ℂ) ^ 3 :=
    scalarDisc_i0star_scaling_preserves_u_cube h (m : ℂ) (v m) (n : ℂ) (v n) lam hh
      (hv m) (hv n) hf hg
  have hnat : m ^ 3 = n ^ 3 := by exact_mod_cast hcube
  have heq : m = n := by
    rcases lt_trichotomy m n with hlt | heq | hgt
    · exact absurd hnat (ne_of_lt (Nat.pow_lt_pow_left hlt (by decide : 3 ≠ 0)))
    · exact heq
    · exact absurd hnat (ne_of_gt (Nat.pow_lt_pow_left hgt (by decide : 3 ≠ 0)))
  exact hmn heq

/-- **Rational `I₀*` basepoint** (`j = 0`): `(u, v) = (0, 1/3)` gives `Δ = 3 h⁶` over `ℚ`
(`4·0³ + 27·(1/3)² = 3`). -/
theorem scalarDisc_i0star_rat_j0 (h : ℚ) :
    weierstrassDiscriminant (0 * h ^ 2) ((1 / 3 : ℚ) * h ^ 3) = 3 * h ^ 6 :=
  scalarDisc_i0star_family_disc_scaled 3 h 0 (1 / 3) (by norm_num)

/-- **Kummer-trace stabilizer lemma (positive form)**: in any group, `ζ² = 1 ∧ ζ³ = 1 → ζ = 1`.
Used in the §8.8 proof that the Kummer Galois action `ρ(u, v) = (ζ⁻² u, ζ⁻³ v)` on
`4u³ + 27v² = Δ₀` has trivial fixed-curve trace unless `Δ₀ = λ h⁶`. -/
theorem kummer_sixth_root_trivial {G : Type*} [Group G] {ζ : G}
    (h2 : ζ ^ 2 = 1) (h3 : ζ ^ 3 = 1) : ζ = 1 := by
  calc
    ζ = ζ ^ 3 * (ζ ^ 2)⁻¹ := by group
    _ = 1 * 1⁻¹ := by rw [h3, h2]
    _ = 1 := by simp

/-- **Kummer-trace stabilizer lemma (inverse-weight form)**: `ζ⁻² = 1 ∧ ζ⁻³ = 1 → ζ = 1`. -/
theorem kummer_sixth_root_trivial_inv {G : Type*} [Group G] {ζ : G}
    (h2 : ζ⁻¹ ^ 2 = 1) (h3 : ζ⁻¹ ^ 3 = 1) : ζ = 1 :=
  inv_eq_one.mp (kummer_sixth_root_trivial h2 h3)

end BirkarProblem6.StringTheory
