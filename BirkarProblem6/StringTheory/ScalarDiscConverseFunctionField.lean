import Mathlib
import BirkarProblem6.StringTheory.ScalarDiscConverse

/-!
# The general `C(B)` Lang–Néron boundary of the scalar-discriminant converse (§9)

`ScalarDiscConverse.lean` and `ScalarDiscConverseDelPezzo.lean` settle the
scalar-discriminant converse `Δ₀ ≠ λ h⁶ → finite fibre` on the polynomial and
linear-system models (`𝔸ᵐ`, `ℙᵐ`, `ℙ¹ × ℙ¹`, `Blᵣ ℙ²`) over `ℂ`, avoiding the
Lang–Néron black box.  The remaining boundary recorded in `docs/FutureWork.md`
(deferred option A, item 3) is the **general `C(B)` Lang–Néron** statement: the base
is the function field `C(B)` of an arbitrary base `B`, not a polynomial ring and not
a linear system of a toric / del Pezzo surface.

## Vendor decision (recorded here, deliberately not implemented)

The pinned upstream stack `openai/math` @ `25d68c07` (Apache-2.0) ships
`lean/OAI/AlgebraicGeometry/FunctionFieldBSD/` with **1595** `.lean` files
(68 directories, 7.5 MB): function-field Birch–Swinnerton-Dyer, Néron models,
Néron–Tate height pairings, `PicardSchemes`, `IntersectionTheory`, `LFunctions`,
`SelmerComplexes`, `TateShafarevich`.  Its Lang–Néron-type headline is
`MWPackage.finite` in `…/Heights/MWSpec.lean`,

* `(B : Base) (A : AGp (Sp B.K)) (a : A.AbVar) : Module.Finite ℤ A.ratPt`,

i.e. finite generation of the Mordell–Weil group over the function field of the base
curve; it is assembled in `WeilRestriction/MordellWeil.lean` from
`NeronModels/Existence.lean`, `Heights/{Northcott,NeronTateHeight,Pairing,Reg}.lean`
and the `WeilRestriction` descent files.

Two independent reasons make vendoring the wrong move here, so **no upstream file is
copied into this repository** and `lakefile.toml` / `lake-manifest.json` are untouched:

1. **The dependency closure is far above the 40-file threshold.**  The transitive
   `import` closure of `OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.MordellWeil`
   alone contains **92** modules inside `FunctionFieldBSD` (already 2.3× the whole
   budget) **plus 75** further `OAI` modules under
   `OAI.NumberTheory.Transcendence.{Deep, Geo, MixedTate, PeriodRelations}` that are
   not even materialized in the pinned sparse checkout, so 167 is only a lower bound.
2. **Structural mismatch: the pinned `Base` is never a function field `C(B)` over `ℂ`.**
   `GlobalFunctionFields/Base.lean` declares `structure Base` with
   `k : Type`, `[field : Field k]`, `[finite : Finite k]`, `p : ℕ`, `[char : CharP k p]`:
   the constant field is **finite** and the characteristic is a **positive prime**.
   Every upstream statement therefore lives in positive characteristic with a finite
   constant field (a global function field over `𝔽_q`), and none of it applies to the
   characteristic-zero, constant-field-`ℂ` situation of §9.  The mirror
   `UpstreamGlobalBaseMirror` below machine-checks this obstruction.

## What this module does provide

1. `DiscDerivation k F` — the base-field datum the §9 converse actually consumes: a
   `k`-derivation on the base field `F` whose kernel is exactly `k`.  For `F = C(B)`
   this is the only analytic input missing; `CBBaseDerivationInput k F` names it as an
   explicit `Prop`.
2. `ScalarDiscBoundaryAt` with `scalarDiscBoundaryAt_of_discDerivation`, and the
   rigidity corollaries `mvDeriv_eq_zero_of_not_sixth_power` and
   `mvDeriv_eq_zero_iff_descends`: for **every** base field `F` carrying such a
   `k`-derivation — in particular for any function field `C(B)` that carries one — a
   fixed nonzero discriminant `Δ₀ ∈ k[x₁,…,x_σ]` which is not a sixth power up to a
   nonzero scalar forces every Weierstrass pair over the base with discriminant `Δ₀`
   to be `D`-constant, hence to descend to `k`.  These are unconditional and only
   reuse `ScalarDiscConverse.scalarDisc_derivation_converse`.
3. `derivative_eq_zero_iff_exists_C` and `baseDerivationInput_polynomial`: on the
   affine base `A = k[t]` in characteristic `0`, `d/dt` has kernel exactly `k`.  The
   lift from the affine coordinate ring `A` to the function field `Frac A = k(t) =
   C(ℙ¹)` is *not* supported by Mathlib — there is no derivation-extension theorem
   along a localization — and that missing lift is the concrete gap behind
   `CBBaseDerivationInput`.

## Honest boundary

Nothing here proves the general `C(B)` Lang–Néron theorem, and nothing here vendors
the upstream function-field BSD stack.  `CBBaseDerivationInput k F` stays a
hypothesis, not a theorem, for `F = C(B)`.
-/

namespace BirkarProblem6.StringTheory

noncomputable section

/-! ## 1. The base-field datum: a `k`-derivation with kernel exactly `k` -/

/-- A base field `F` over `k` equipped with a `k`-derivation `D : Derivation k F F` whose
kernel is exactly the image of `k`.  In the `C(B)` situation `k = ℂ` and `F = ℂ(B)`. -/
structure DiscDerivation (k F : Type*) [Field k] [Field F] [Algebra k F] where
  /-- The derivation on the base field. -/
  D : Derivation k F F
  /-- The kernel of `D` is exactly the constant field `k`. -/
  ker_eq : ∀ x : F, D x = 0 → ∃ c : k, algebraMap k F c = x

/-- The scalar-discriminant boundary at the base field `F`: every non-constant Weierstrass
pair over the base with a fixed nonzero `k`-discriminant `Δ₀` forces `Δ₀ = C lam * h ^ 6`.
This is the exact conclusion of `scalarDisc_derivation_converse`, packaged so that a
concrete `C(B)` base field becomes a parameter rather than a scatter of hypotheses. -/
def ScalarDiscBoundaryAt (k F : Type*) [Field k] [CharZero k] [Field F] [Algebra k F]
    (dd : DiscDerivation k F) (σ : Type*) (Δ₀ : MvPolynomial σ k) : Prop :=
  Δ₀ ≠ 0 → ∀ f g : MvPolynomial σ F,
    weierstrassDiscriminant f g = MvPolynomial.map (algebraMap k F) Δ₀ →
    (mvDeriv dd.D f ≠ 0 ∨ mvDeriv dd.D g ≠ 0) →
    ∃ (lam : k) (h : MvPolynomial σ k), lam ≠ 0 ∧ Δ₀ = MvPolynomial.C lam * h ^ 6

/-- **The §9 boundary holds at every base field carrying a `k`-derivation with kernel `k`**;
in particular at any function field `C(B)` for which such a derivation is available. -/
theorem scalarDiscBoundaryAt_of_discDerivation {k F : Type*}
    [Field k] [CharZero k] [Field F] [Algebra k F]
    (dd : DiscDerivation k F) (σ : Type*) (Δ₀ : MvPolynomial σ k) :
    ScalarDiscBoundaryAt k F dd σ Δ₀ := by
  intro hΔ₀ f g heq hnonconst
  exact scalarDisc_derivation_converse dd.D dd.ker_eq Δ₀ hΔ₀ f g heq hnonconst

/-- **Rigidity at a fixed non-sixth-power discriminant.**  Over any base field `F` with a
`k`-derivation `D` of kernel `k` (characteristic `0`), a nonzero discriminant `Δ₀ ∈ k[x…]`
which admits no sixth-power decomposition `Δ₀ = C λ * h ^ 6` with `λ ≠ 0` forces every
Weierstrass pair over the base with discriminant `Δ₀` to be constant along `D` — i.e. the
model does not vary in the `C(B)`-direction. -/
theorem mvDeriv_eq_zero_of_not_sixth_power {k F σ : Type*}
    [Field k] [CharZero k] [Field F] [Algebra k F]
    (dd : DiscDerivation k F) (Δ₀ : MvPolynomial σ k) (hΔ₀ : Δ₀ ≠ 0)
    (hno : ∀ (lam : k) (h : MvPolynomial σ k), lam ≠ 0 → Δ₀ ≠ MvPolynomial.C lam * h ^ 6)
    (f g : MvPolynomial σ F)
    (heq : weierstrassDiscriminant f g = MvPolynomial.map (algebraMap k F) Δ₀) :
    mvDeriv dd.D f = 0 ∧ mvDeriv dd.D g = 0 := by
  by_contra hcon
  rw [not_and_or] at hcon
  obtain ⟨lam, h, hlam, hΔ⟩ :=
    scalarDisc_derivation_converse dd.D dd.ker_eq Δ₀ hΔ₀ f g heq hcon
  exact hno lam h hlam hΔ

/-- **`D`-constant polynomials over a base field with `ker D = k` are exactly the base changes
from `k`**: the rigidity above really does push the Weierstrass model down to the
constant field. -/
theorem mvDeriv_eq_zero_iff_descends {k F σ : Type*}
    [Field k] [Field F] [Algebra k F]
    (dd : DiscDerivation k F) (p : MvPolynomial σ F) :
    mvDeriv dd.D p = 0 ↔ ∃ q : MvPolynomial σ k, MvPolynomial.map (algebraMap k F) q = p := by
  constructor
  · intro hp
    exact exists_map_of_mvDeriv_eq_zero dd.D dd.ker_eq hp
  · rintro ⟨q, rfl⟩
    exact mvDeriv_map_algebraMap dd.D q

/-! ## 2. The affine base `k[t]`: `d/dt` does have kernel exactly `k` -/

/-- Over a field of characteristic `0`, `d/dt` on the affine base `k[t]` has kernel exactly
`k`. -/
theorem derivative_eq_zero_iff_exists_C {k : Type*} [Field k] [CharZero k]
    (p : Polynomial k) :
    Polynomial.derivative p = 0 ↔ ∃ c : k, p = Polynomial.C c := by
  constructor
  · intro hp
    refine ⟨p.coeff 0, ?_⟩
    apply Polynomial.ext
    intro n
    cases n with
    | zero => simp
    | succ m =>
      have h := congrArg (fun q : Polynomial k => q.coeff m) hp
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h
      have hm : ((m : k) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      rw [Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero m)]
      exact (mul_eq_zero.mp h).resolve_right hm
  · rintro ⟨c, rfl⟩
    exact Polynomial.derivative_C (a := c)

/-- The base-derivation input at a `k`-algebra `A`: `A` is thought of as (the affine piece
of) the coordinate ring of the base `B`, and the input asks for a `k`-derivation on `A`
with kernel exactly `img k`. -/
def BaseDerivationInput (k A : Type*) [Field k] [CommRing A] [Algebra k A] : Prop :=
  ∃ D : Derivation k A A, ∀ x : A, D x = 0 → ∃ c : k, algebraMap k A c = x

/-- The affine line over a characteristic-`0` field satisfies the base-derivation input:
`d/dt` on `k[t]` has kernel exactly `k`. -/
theorem baseDerivationInput_polynomial {k : Type*} [Field k] [CharZero k] :
    BaseDerivationInput k (Polynomial k) := by
  refine ⟨Polynomial.derivative', fun x hx => ?_⟩
  have hx' : Polynomial.derivative x = 0 := by simpa using hx
  obtain ⟨c, hc⟩ := (derivative_eq_zero_iff_exists_C x).mp hx'
  exact ⟨c, by rw [hc]; simp⟩

/-! ## 3. The general `C(B)` input, named -/

/-- The general `C(B)` Lang–Néron input for §9: the function field `C(B)` of the base carries
a `k`-derivation whose kernel is exactly `k`.  For a smooth projective curve `B` over `ℂ`
(`trdeg_ℂ C(B) = 1`) this holds classically, but it is not formalized here: the pinned
upstream `openai/math` function-field stack forces a finite constant field (§4), and Mathlib
offers no derivation extension along a localization, so the lift from the affine coordinate
ring (`BaseDerivationInput`, §2) to `Frac` is missing. -/
def CBBaseDerivationInput (k F : Type*) [Field k] [Field F] [Algebra k F] : Prop :=
  Nonempty (DiscDerivation k F)

/-- The `C(B)` boundary is exactly what `CBBaseDerivationInput` supplies. -/
theorem scalarDiscBoundaryAt_of_cBBaseDerivationInput {k F : Type*}
    [Field k] [CharZero k] [Field F] [Algebra k F]
    (h : CBBaseDerivationInput k F) (σ : Type*) (Δ₀ : MvPolynomial σ k) :
    ∃ dd : DiscDerivation k F, ScalarDiscBoundaryAt k F dd σ Δ₀ := by
  obtain ⟨dd⟩ := h
  exact ⟨dd, scalarDiscBoundaryAt_of_discDerivation dd σ Δ₀⟩

/-! ## 4. Why the pinned upstream function-field stack does not apply -/

/-- Mirror of the constant-field part of the pinned upstream record
`OAI.AlgebraicGeometry.FunctionFieldBSD.Base` (`openai/math` @ `25d68c07`,
`GlobalFunctionFields/Base.lean`): the constant field `k` is **finite** and carries
`CharP k p`.  Only the constant-field data relevant to the vendor decision is mirrored;
the scheme-theoretic base curve, its projectivity, smoothness and geometric connectedness
are omitted. -/
structure UpstreamGlobalBaseMirror where
  k : Type
  [field : Field k]
  [finite : Finite k]
  p : ℕ
  [char : CharP k p]

attribute [instance] UpstreamGlobalBaseMirror.field UpstreamGlobalBaseMirror.finite
  UpstreamGlobalBaseMirror.char

/-- The characteristic of a pinned-upstream base is a prime. -/
theorem upstreamGlobalBaseMirror_charP_prime (B : UpstreamGlobalBaseMirror) : B.p.Prime :=
  CharP.char_is_prime B.k B.p

/-- The characteristic of a pinned-upstream base is positive. -/
theorem upstreamGlobalBaseMirror_p_pos (B : UpstreamGlobalBaseMirror) : 0 < B.p :=
  (upstreamGlobalBaseMirror_charP_prime B).pos

/-- **A pinned-upstream base is never of characteristic `0`**: its constant field is finite,
whereas a characteristic-zero field is infinite. -/
theorem upstreamGlobalBaseMirror_not_charZero (B : UpstreamGlobalBaseMirror) :
    ¬ CharZero B.k := by
  intro h
  haveI : CharZero B.k := h
  haveI : Infinite B.k := CharZero.infinite B.k
  exact (inferInstance : Infinite B.k).not_finite (inferInstance : Finite B.k)

/-- **No characteristic-zero field maps injectively into the constant field** of a
pinned-upstream base. -/
theorem upstreamGlobalBaseMirror_no_injective_ringHom {L : Type*} [Field L] [CharZero L]
    (B : UpstreamGlobalBaseMirror) (f : L →+* B.k) : ¬ Function.Injective f := by
  intro hf
  exact upstreamGlobalBaseMirror_not_charZero B (charZero_of_injective_ringHom (f := f) hf)

/-- In particular `ℂ` can never be the constant field of a pinned-upstream base, so the
upstream function-field BSD / Lang–Néron statements are structurally out of reach for the
characteristic-zero `C(B)` boundary of §9. -/
theorem upstreamGlobalBaseMirror_no_injective_complexHom (B : UpstreamGlobalBaseMirror)
    (f : ℂ →+* B.k) : ¬ Function.Injective f :=
  upstreamGlobalBaseMirror_no_injective_ringHom B f

end

end BirkarProblem6.StringTheory
