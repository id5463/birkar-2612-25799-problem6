import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.Ideal.Span
import BirkarProblem6.Rules.CokernelAndMinors
import BirkarProblem6.Rules.PrincipalPartsAndForms

/-!
# The `m`-jet rank defect on a `(1, b)`-polarised genus-one fibre (a non-tautological form of `N8`)

`StringTheory/WeierstrassModuliAndHigherDim.lean` records

    birkar_jet_obstruction_all_dim : m < m + 1 := Nat.lt_succ_self m

which is **tautological**: it never mentions the jet evaluation map, its source `H⁰`,
its target `P^m`, a linear map, or a Fitting ideal.  This module replaces that
placeholder by the actual rank-counting statement behind
`docs/NOVELTY.md` N8 (`thm:jet-coker-zero`):

* on a genus-one fibre `F` of a `(1, b)`-polarised Weierstrass elliptic CY3,
  `h⁰(F, mA|_F) = m` and the `m`-jet principal-parts bundle has rank
  `r_{1, m} = m + 1` (Birkar `arXiv:2612.25799v1` §5.1, and `Rules/PrincipalPartsAndForms.lean`
  for `r d m = C(d + m, d)`);
* **any** `k`-linear jet evaluation map `V →ₗ[k] W` with `finrank V = m`,
  `finrank W = m + 1` is **not surjective** (`jet_obstruction_fibre`), by
  rank-nullity (`LinearMap.finrank_le_finrank_of_surjective`);
* consequently its cokernel has positive rank and its `0`-th Fitting ideal
  `Fitt₀(coker Φ) = maxMinorIdeal Φ` is the **zero ideal**
  (`jetMatrix_fitt0_eq_bot`), so the jet mechanism produces the **zero divisor**
  rather than an effective divisor — the exact content of N8.

## Honest scope

* `h⁰(F, mA|_F) = m` (Riemann–Roch on an elliptic curve) and `rk P^m = r_{1, m}` are
  **inputs** here (`jet_obstruction_fibre` takes them as hypotheses on finite dimensions);
  the contribution of this module is the inference
  `dim source = m, dim target = m + 1 ⇒ ¬ surjective ⇒ Fitt₀ = 0`.
* The matrix level statement `Fitt₀ = ⊥` is unconditional and needs no
  Riemann–Roch: for an `(m+1) × m` matrix no `(m+1) × (m+1)` minor exists, which is
  the same dimension count one level down.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.StringTheory.JetRankDefect

open BirkarProblem6.Rules

/-! ## 1. The rank count `r_{1, m} = m + 1` -/

/-- The `m`-jet principal-parts rank on a **curve** (`d = 1`) is `m + 1`
(`r_{1, m} = C(1 + m, 1) = m + 1`). -/
theorem r_one_left (m : ℕ) : r 1 m = m + 1 := by
  unfold r
  rw [Nat.choose_one_right, Nat.add_comm]

/-- Hence on a curve the jet rank strictly exceeds the section dimension `m`
for every `m ≥ 1`. -/
theorem r_one_left_gt (m : ℕ) : m < r 1 m := by
  rw [r_one_left]; omega

/-! ## 2. Not enough columns: a `Fin m → Fin n` map with `n < m` is never injective -/

/-- If `n < m`, no map `Fin m → Fin n` is injective (pigeonhole). -/
theorem not_injective_fin_of_lt {m n : ℕ} (h : n < m) (f : Fin m → Fin n) :
    ¬ Function.Injective f := by
  intro hf
  have hle := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hle
  omega

/-- A submatrix indexed by a non-injective `f : Fin m → Fin n` has zero determinant,
because two of its columns coincide. -/
theorem det_submatrix_eq_zero_of_not_injective {R : Type*} [CommRing R] {m n : ℕ}
    (Φ : Matrix (Fin m) (Fin n) R) {f : Fin m → Fin n} (hf : ¬ Function.Injective f) :
    (Φ.submatrix id f).det = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hf
  refine Matrix.det_zero_of_column_eq hne (fun c => ?_)
  simp [Matrix.submatrix_apply, hij]

/-! ## 3. The `0`-th Fitting ideal of an `(m+1) × m` matrix is the zero ideal -/

/-- **`Fitt₀(coker Φ) = (0)` for an `(m+1) × m` presentation matrix** (`m < m+1`,
non-tautologically: every `(m+1) × (m+1)` minor vanishes by pigeonhole). -/
theorem maxMinorIdeal_eq_bot_of_card_lt {R : Type*} [CommRing R] {m n : ℕ} (h : n < m)
    (Φ : Matrix (Fin m) (Fin n) R) : maxMinorIdeal Φ = ⊥ := by
  rw [maxMinorIdeal, Ideal.span_eq_bot]
  rintro x ⟨f, rfl⟩
  exact det_submatrix_eq_zero_of_not_injective Φ (not_injective_fin_of_lt h f)

/-- The jet presentation matrix on a curve: target rank `r_{1,m} = m + 1` rows,
source rank `m` columns, so its `Fitt₀` is the zero ideal. -/
theorem jetMatrix_fitt0_eq_bot (R : Type*) [CommRing R] (m : ℕ)
    (Φ : Matrix (Fin (r 1 m)) (Fin m) R) : maxMinorIdeal Φ = ⊥ :=
  maxMinorIdeal_eq_bot_of_card_lt (by rw [r_one_left]; omega) Φ

/-! ## 4. Linear-algebra form: no surjective jet evaluation map -/

/-- A `k`-linear map into a strictly larger finite-dimensional space is never surjective
(rank-nullity: `finrank target ≤ finrank source` for a surjection). -/
theorem not_surjective_of_finrank_lt {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Module.Finite k V]
    (φ : V →ₗ[k] W) (h : Module.finrank k V < Module.finrank k W) :
    ¬ Function.Surjective φ := by
  intro hsurj
  have hle := LinearMap.finrank_le_finrank_of_surjective (f := φ) hsurj
  omega

/-- **The jet obstruction, in dimension-counting form**: if the space of sections of
`mA|_F` on a genus-one fibre has dimension `m` and the `m`-jet target has rank
`r_{1,m} = m + 1`, then **no** `m`-jet evaluation map `H⁰ → P^m` is surjective.
This is the non-tautological content of `docs/NOVELTY.md` N8 / `thm:jet-coker-zero`:
the cokernel has positive rank, so `Fitt₀(coker Φ) = (0)`. -/
theorem jet_obstruction_fibre {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Module.Finite k V] {m : ℕ}
    (h0 : Module.finrank k V = m) (hJet : Module.finrank k W = r 1 m)
    (φ : V →ₗ[k] W) : ¬ Function.Surjective φ := by
  refine not_surjective_of_finrank_lt φ ?_
  rw [h0, hJet, r_one_left]
  omega

/-! ## 5. Non-vacuity: the defect disappears once the polarisation has degree `a ≥ 2` -/

/-- For `A = aσ + b·kB` with `a ≥ 2`, `m * a ≥ m + 1` for all `m ≥ 2`: the dimension
count then **allows** surjectivity, so the obstruction is specific to `a = 1`
(restating `WeierstrassModuliAndHigherDim.non_one_b_jet_rank_comparison`). -/
theorem non_one_b_jet_rank_comparison_ge {a m : ℕ} (ha : 2 ≤ a) (hm : 2 ≤ m) :
    m + 1 ≤ m * a := by
  nlinarith

/-- For `a = 1` and every `m ≥ 1` the gap is exactly one: `m + 1 = m * 1 + 1`,
i.e. `m < r_{1, m}`. -/
theorem one_b_jet_rank_gap (m : ℕ) : r 1 m = m * 1 + 1 := by
  rw [r_one_left]; ring

end BirkarProblem6.StringTheory.JetRankDefect
