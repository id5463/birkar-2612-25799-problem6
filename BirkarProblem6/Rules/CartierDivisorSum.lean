import Mathlib
import BirkarProblem6.Rules.CartierDivisorRuleInstance

/-!
# Sums of principal (monic) relative effective Cartier divisors

Two relative effective Cartier divisors that are cut out by monic polynomials in one affine
coordinate over the base can be **added**: the sum `Z(f) + Z(g)` is `Z(f * g)`.  This module
provides that addition in the `CartierZeroDivisorObj` framework
(`monicPolyCartierDivisorObj_mul`), together with the ring-theoretic fact behind it: a product
of two non-zero-divisors is a non-zero-divisor (`isSMulRegular_mul`).
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Rules

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom

universe u

/-- A product of two non-zero-divisors in a commutative ring is a non-zero-divisor. -/
theorem isSMulRegular_mul {A : Type u} [CommRing A] {a b : A}
    (ha : IsSMulRegular A a) (hb : IsSMulRegular A b) :
    IsSMulRegular A (a * b) := by
  intro x y hxy
  simp only at hxy
  rw [mul_smul, mul_smul] at hxy
  exact hb (ha hxy)

/-- **Sum of two monic principal relative effective Cartier divisors.** The divisor
`Z(f) + Z(g)` is cut out by the product `f * g`, which is again monic and again a
non-zero-divisor. -/
noncomputable def monicPolyCartierDivisorObj_mul {R : CommRingCat.{u}}
    (f g : Polynomial R) (hf : f.Monic) (hg : g.Monic)
    (hregf : IsSMulRegular (Polynomial R) f) (hregg : IsSMulRegular (Polynomial R) g) :
    CartierZeroDivisorObj (Spec R) :=
  monicPolyCartierDivisorObj (f * g) (hf.mul hg) (isSMulRegular_mul hregf hregg)

/-- The sum of the divisors of `f` and `g` is the divisor of `f * g`, by definition. -/
theorem monicPolyCartierDivisorObj_mul_eq {R : CommRingCat.{u}}
    (f g : Polynomial R) (hf : f.Monic) (hg : g.Monic)
    (hregf : IsSMulRegular (Polynomial R) f) (hregg : IsSMulRegular (Polynomial R) g) :
    monicPolyCartierDivisorObj_mul f g hf hg hregf hregg =
      monicPolyCartierDivisorObj (f * g) (hf.mul hg) (isSMulRegular_mul hregf hregg) :=
  rfl

/-- The zero polynomial multiple: the trivial monic divisor `Z(1)` is the unit divisor. -/
noncomputable def monicPolyCartierDivisorObj_one (R : CommRingCat.{u}) :
    CartierZeroDivisorObj (Spec R) :=
  monicPolyCartierDivisorObj (R := R) 1 Polynomial.monic_one (by
    intro x y hxy
    simpa using hxy)

/-- Powers of a non-zero-divisor are non-zero-divisors. -/
theorem isSMulRegular_pow {A : Type u} [CommRing A] {a : A}
    (ha : IsSMulRegular A a) : ∀ k : ℕ, IsSMulRegular A (a ^ k)
  | 0 => by
      intro x y hxy
      simpa using hxy
  | k + 1 => by
      have h : IsSMulRegular A (a * a ^ k) := isSMulRegular_mul ha (isSMulRegular_pow ha k)
      rwa [← pow_succ'] at h

/-- **Multiples.** The k-fold multiple of a monic principal relative effective Cartier divisor
is cut out by the k-th power of its polynomial. -/
noncomputable def monicPolyCartierDivisorObj_pow {R : CommRingCat.{u}} (f : Polynomial R)
    (hf : f.Monic) (hreg : IsSMulRegular (Polynomial R) f) (k : ℕ) :
    CartierZeroDivisorObj (Spec R) :=
  monicPolyCartierDivisorObj (f ^ k) (hf.pow k) (isSMulRegular_pow hreg k)

end BirkarProblem6.Rules