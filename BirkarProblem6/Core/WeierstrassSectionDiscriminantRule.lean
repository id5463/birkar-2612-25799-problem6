import Mathlib
import BirkarProblem6.Core.DivisorRule
import BirkarProblem6.Problem6Instance

/-!
# The section–discriminant rule `D_c = σ + c π^* Δ` as a `FunctorialDivisorRule`

**Affine formal-class model.**  On the affine base category
`BaseCat := (CommRingCat.{0})ᵒᵖ` a Weierstrass family is a pair `(f, g)` of base
ring elements (`weierstrassDataFunctor`), and its discriminant is
`Δ(f, g) = 4 f³ + 27 g²` (`weierstrassDiscriminant`).

In a pure affine ring model the zero section `σ` has no ring element attached to
it (it is the point at infinity of the Weierstrass cubic), so here a *divisor
object* is a pair

    (n, d)  :  ℤ × Γ(S)  ≅  n · σ + div (d)

i.e. a formal multiple of the section class plus a principal part on the base.
The rule below assigns to `(f, g)` the pair `(k, p · Δ(f, g))`, which is the
unrescaled form `k σ + p π^* div(Δ)` of

    D_c = σ + c π^* Δ ,     c = p / k ,

so that `D_c = (1 / k) · (k σ + p π^* Δ) = c' · N` with `c' = 1 / k` and
`N = k σ + p π^* Δ`, exactly the shape required by Birkar §3.1
(`D_R = c' N_R ≥ 0`, `c' ∈ ℚ_{>0}`, `c/c' = p ∈ ℤ_{≥0}`).

The three axioms of `Core.FunctorialDivisorRule` are: `assign_smm` (target
membership), `toSMM_map` (isomorphism / base-change invariance of the
discriminant value), `assign_baseChange` (strict base-change compatibility along
any `g : T ⟶ S`, via `map_weierstrassDiscriminant`).

The scheme-level `σ` will replace the formal symbol `σ` in a later module by
Aglib's `WeierstrassCurve.Projective.infinitySection` on the relative
`CartierZeroDivisorObj` of `Rules.CartierDivisorRuleInstance`.
-/

namespace BirkarProblem6.Core

open CategoryTheory
open BirkarProblem6.Problem6Instance
open BirkarProblem6.Rules
open BirkarProblem6.StringTheory

/-! ## The divisor object, the assignment and its pullback -/

/-- Divisor object of the affine formal-class model: `(n, d)` reads as
`n · σ + div (d)`, where `σ` is the class of the zero section and `div (d)` is
the principal part cut out by `d` on the base ring. -/
abbrev SecDiv (S : BaseCat) : Type := ℤ × ringAt S

/-- The assignment on Weierstrass data `(f, g)`: `(k, p · Δ(f, g))`, with `p`
coerced into the base ring. -/
noncomputable def secAssign (k p : ℤ) {S : BaseCat}
    (x : weierstrassDataFunctor.obj (Opposite.op S)) : SecDiv S :=
  (k, (p : ringAt S) * weierstrassDiscriminant x.1 x.2)

/-- Pullback of `(n, div d)` along `g : T ⟶ S`: the section multiplicity `n` is
unchanged (a zero section pulls back to a zero section), while the principal
part is mapped by the ring homomorphism of `g`. -/
def secDivPullback {S T : BaseCat} (g : T ⟶ S) (D : SecDiv S) : SecDiv T :=
  (D.1, g.unop.hom D.2)

theorem secDivPullback_def {S T : BaseCat} (g : T ⟶ S) (D : SecDiv S) :
    secDivPullback g D = (D.1, g.unop.hom D.2) := rfl

/-! ## The rule -/

/-- The section–discriminant rule `(f, g) ↦ (k, p · Δ(f, g))`, i.e.
`k σ + p π^* div(Δ) = (1 / c') D_c` with `D_c = σ + (p/k) π^* Δ`. -/
noncomputable def weierstrassSectionDiscriminantRule (k p : ℤ) :
    FunctorialDivisorRule (Base := BaseCat) weierstrassDataFunctor
      discriminantTarget SecDiv where
  divPullback := fun {S T} (g : T ⟶ S) (D : SecDiv S) => secDivPullback g D
  smmObj := fun {S} (x : weierstrassDataFunctor.obj (Opposite.op S)) (D : SecDiv S) =>
    D = secAssign k p x
  toSMM := fun {S} _ (D : SecDiv S) _ => D.2
  toSMM_map := by
    intro S T g x D _h _h'
    change ringMapOf g.op D.2 = g.unop.hom D.2
    rfl
  assign := fun S x => secAssign k p x
  assign_smm := fun _S _x => rfl
  assign_baseChange := by
    intro S T g x
    refine Prod.ext rfl ?_
    change (p : ringAt T) * weierstrassDiscriminant (g.unop.hom x.1) (g.unop.hom x.2) =
      g.unop.hom ((p : ringAt S) * weierstrassDiscriminant x.1 x.2)
    rw [map_mul, map_weierstrassDiscriminant]
    simp

/-! ## Exposed form of the assignment -/

/-- The assignment of `weierstrassSectionDiscriminantRule k p` on `(f, g)` is
literally `(k, p · Δ(f, g))`. -/
theorem weierstrassSectionDiscriminantRule_assign (k p : ℤ) (S : BaseCat)
    (x : weierstrassDataFunctor.obj (Opposite.op S)) :
    (weierstrassSectionDiscriminantRule k p).assign S x = secAssign k p x := rfl

/-- The induced natural transformation `F ⟶ S'` of the section–discriminant rule
sends `(f, g)` to `p · Δ(f, g)` (with `p` in the base ring). -/
theorem weierstrassSectionDiscriminantRule_toSMM (k p : ℤ) (S : BaseCat)
    (x : weierstrassDataFunctor.obj (Opposite.op S)) :
    (FunctorialDivisorRule.toNatTrans (weierstrassSectionDiscriminantRule k p)).app
        (Opposite.op S) x = (p : ringAt S) * weierstrassDiscriminant x.1 x.2 := by
  rfl

/-! ## The `p Δ ∈ Fitt₀ (coker sylvesterCubic)` membership -/

/-- `p · Δ` belongs to the maximal-minor (Fitt₀) ideal of the Sylvester
presentation of `(f, g)`. -/
theorem p_mul_weierstrassDiscriminant_mem_maxMinorIdeal {R : Type} [CommRing R]
    (p : ℤ) (f g : R) :
    (p : R) * weierstrassDiscriminant f g ∈ (maxMinorIdeal (sylvesterCubic f g) : Set R) := by
  have hΔ : weierstrassDiscriminant f g ∈ (maxMinorIdeal (sylvesterCubic f g) : Set R) :=
    weierstrassDiscriminant_mem_maxMinorIdeal f g
  exact Ideal.mul_mem_left _ (p : R) hΔ

/-! ## The ampleness threshold in the `(k, p)` parameters -/

/-- `c = p / k > 1 / 12` (the exact ampleness threshold of `D_c`, equivalently
`36 c - 3 > 0`) is the arithmetic condition `k < 12 p` on the integral
parameters of the rule. -/
theorem sectionRule_ample_iff (k p : ℕ) (hk : 0 < k) :
    (1 : ℚ) / 12 < (p : ℚ) / (k : ℚ) ↔ k < 12 * p := by
  have hkq : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  have h1 : (1 : ℚ) / 12 < (p : ℚ) / (k : ℚ) ↔ (1 : ℚ) / 12 * (k : ℚ) < (p : ℚ) :=
    lt_div_iff₀ hkq
  have h2 : (1 : ℚ) / 12 * (k : ℚ) < (p : ℚ) ↔ (k : ℚ) < 12 * (p : ℚ) := by
    constructor <;> intro h <;> linarith
  have h3 : (k : ℚ) < 12 * (p : ℚ) ↔ k < 12 * p := by
    rw [show (12 : ℚ) * (p : ℚ) = ((12 * p : ℕ) : ℚ) by push_cast; ring]
    exact Nat.cast_lt
  exact h1.trans (h2.trans h3)

end BirkarProblem6.Core
