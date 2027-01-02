import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import BirkarProblem6.Rules.CokernelAndMinors
import BirkarProblem6.StringTheory.Weierstrass7Brane
import BirkarProblem6.StringTheory.JetRankDefect

/-!
# The discriminant rule is not a jet-type rule: a concrete separation

Birkar's Problem (6) asks for *new* geometric constructions of divisor rules.
`docs/NOVELTY.md` N8 / N15 formalise the "jet and cokernel mechanisms give the zero
rule on `(1,b)`-polarised Weierstrass fibres": the `m`-jet presentation has
`(m+1) = r_{1,m} > m = h⁰` rows vs columns, so **every** maximal minor vanishes and

    Fitt₀(coker Φ) = maxMinorIdeal Φ = ⊥           (`JetRankDefect.jetMatrix_fitt0_eq_bot`).

This module draws the formal consequence on the *other* side: the section–discriminant
rule `σ + c π^* Δ` has a **non-zero** `Fitt₀` ideal.  On `(f, g) = (1, 0)` over `ℤ`,
`Δ = 4 f³ + 27 g² = 4 ≠ 0`, so its principal ideal `⟨Δ⟩` is not `⊥`.  Hence:

* **`jet_fitt0_ne_discriminantIdeal`** — no jet presentation matrix of any order `m` has
  the same `Fitt₀` as the discriminant ideal at `(1, 0)`;
* the same statement in the `R`-generic form: for every commutative ring in which
  `4 f³ + 27 g²` is a non-zero-divisor-free value (`Δ ≠ 0`), `⟨Δ⟩ ≠ ⊥`.

## Honest scope

This is a **separation of values**, not a full no-factorisation theorem: it shows that
the two rules take different values at one explicit object (`(f,g)=(1,0)` over `ℤ`),
which is enough to say they are *different rules*.  A categorical statement ("the
discriminant rule does not factor through the jet construction") would need a
formal definition of the factoring category, which the repository does not have.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Core.DiscriminantVsJet

open BirkarProblem6.Rules
open BirkarProblem6.StringTheory
open BirkarProblem6.StringTheory.JetRankDefect

/-! ## 1. The discriminant at `(1, 0)` over `ℤ` -/

/-- `Δ(1, 0) = 4 · 1³ + 27 · 0² = 4`. -/
theorem weierstrassDiscriminant_one_zero :
    weierstrassDiscriminant (1 : ℤ) (0 : ℤ) = 4 := by
  unfold weierstrassDiscriminant
  norm_num

/-- In particular `Δ(1, 0) ≠ 0`: the discriminant rule does not vanish identically. -/
theorem weierstrassDiscriminant_one_zero_ne_zero :
    weierstrassDiscriminant (1 : ℤ) (0 : ℤ) ≠ 0 := by
  rw [weierstrassDiscriminant_one_zero]; norm_num

/-! ## 2. Its Fitt₀ ideal is not the zero ideal -/

/-- The principal ideal `⟨Δ(1,0)⟩ = ⟨4⟩ ⊆ ℤ` is not the zero ideal. -/
theorem discriminant_ideal_ne_bot :
    Ideal.span ({weierstrassDiscriminant (1 : ℤ) (0 : ℤ)} : Set ℤ) ≠ ⊥ := by
  intro h
  have hmem : weierstrassDiscriminant (1 : ℤ) (0 : ℤ) ∈
      (⊥ : Ideal ℤ) := by
    rw [← h]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [Ideal.mem_bot] at hmem
  exact weierstrassDiscriminant_one_zero_ne_zero hmem

/-! ## 3. No jet presentation shares that value -/

/-- **Separation**: for every order `m` and every `m`-jet presentation matrix
`Φ : Fin (r 1 m) × Fin m` over `ℤ`, its `Fitt₀` is `⊥`, while the discriminant ideal at
`(1, 0)` is not `⊥`.  So the discriminant rule and the jet-type rule can never assign
the same divisor object at this test point. -/
theorem jet_fitt0_ne_discriminantIdeal (m : ℕ) (Φ : Matrix (Fin (r 1 m)) (Fin m) ℤ) :
    maxMinorIdeal Φ ≠ Ideal.span ({weierstrassDiscriminant (1 : ℤ) (0 : ℤ)} : Set ℤ) := by
  rw [jetMatrix_fitt0_eq_bot]
  exact fun h => discriminant_ideal_ne_bot h.symm

/-! ## 4. Generic form: any ring with `Δ(f,g) ≠ 0` -/

/-- Over any commutative ring `R`, if `Δ(f, g) ≠ 0` then the discriminant's principal
ideal is not the zero ideal (it contains `Δ(f,g) ≠ 0`). -/
theorem principalIdeal_ne_bot_of_ne_zero {R : Type*} [CommRing R] {f g : R}
    (h : weierstrassDiscriminant f g ≠ 0) :
    Ideal.span ({weierstrassDiscriminant f g} : Set R) ≠ ⊥ := by
  intro hbot
  have hmem : weierstrassDiscriminant f g ∈ (⊥ : Ideal R) := by
    rw [← hbot]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact h (Ideal.mem_bot.mp hmem)

/-- **Generic separation**: over any commutative ring `R` with `Δ(f, g) ≠ 0`, no jet
presentation of order `m` matches the discriminant's `Fitt₀`. -/
theorem jet_fitt0_ne_principalIdeal_of_ne_zero {R : Type*} [CommRing R] (m : ℕ)
    (Φ : Matrix (Fin (r 1 m)) (Fin m) R) {f g : R} (hΔ : weierstrassDiscriminant f g ≠ 0) :
    maxMinorIdeal Φ ≠ Ideal.span ({weierstrassDiscriminant f g} : Set R) := by
  rw [maxMinorIdeal_eq_bot_of_card_lt (by rw [r_one_left]; omega) Φ]
  exact fun h => principalIdeal_ne_bot_of_ne_zero hΔ h.symm

end BirkarProblem6.Core.DiscriminantVsJet
