import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.Order.KrullDimension

/-!
# Order of vanishing at a codimension-one point of a scheme (v4.34.1 port)

Vendored port of the definition and the basic API of
`Mathlib/AlgebraicGeometry/OrderOfVanishing/Basic.lean` (mathlib v4.36.0) down to
this repository's Lean v4.34.1:

* `AlgebraicGeometry.Scheme.ordHom`: the order of vanishing as a monoid-with-zero
  homomorphism `X.functionField →*₀ ℤᵐ⁰`, built from `Ring.ordFrac` at a point
  `z` of `coheight z = 1`;
* `AlgebraicGeometry.Scheme.ord`: the order of vanishing `X.functionField → ℤ`,
  with junk value `0` when `f = 0` or `coheight z ≠ 1`.

The v4.36 definition uses `WithZero.unzeroD`, which does not exist in v4.34.1;
here we use the existing junk-valued `WithZero.log : Mᵐ⁰ → M` instead.  The two
definitions agree (`toAdd_unzero_eq_log`), so the API lemmas below match the
v4.36 ones.

Source: mathlib4 v4.36.0 `Mathlib/AlgebraicGeometry/OrderOfVanishing/Basic.lean`
(Authors: Raphael Douglas Giles, Apache 2.0).
-/

open WithZero AlgebraicGeometry Order TopologicalSpace CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

section Ord

variable {X : Scheme.{u}}
variable [IsIntegral X] [IsLocallyNoetherian X]

/-- Order of vanishing on a locally Noetherian integral scheme as a monoid with zero
hom to `ℤᵐ⁰`. -/
noncomputable def ordHom (z : X) (hz : coheight z = 1) : X.functionField →*₀ ℤᵐ⁰ :=
  haveI : Ring.KrullDimLE 1 (X.presheaf.stalk z) := krullDimLE_of_coheight_le hz.le
  Ring.ordFrac (X.presheaf.stalk z)

lemma ordHom_of_isUnit {U : X.Opens} [Nonempty U] {f : Γ(X, U)} (hf : IsUnit f)
    {x : X} (hx : coheight x = 1) (hx' : x ∈ U) :
    ordHom x hx (X.germToFunctionField U f) = 1 := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  rw [← X.algebraMap_germ_eq_germToFunctionField hx' f]
  exact Ring.ordFrac_of_isUnit (hf.map (X.presheaf.germ U x hx').hom)

/-- The order of vanishing of an element of the function field of a locally Noetherian
integral scheme at a point.  Junk value `0` if `f = 0` or `coheight z ≠ 1`. -/
noncomputable def ord (f : X.functionField) (z : X) : ℤ :=
  if hz : coheight z = 1 then WithZero.log (ordHom z hz f) else 0

lemma ord_eq_log_ordHom_of_coheight_eq_one {z : X} (hz : coheight z = 1)
    (f : X.functionField) : ord f z = WithZero.log (ordHom z hz f) := dite_eq_left hz

@[simp]
lemma ord_eq_zero_of_coheight_neq_one {z : X} (hz : coheight z ≠ 1) (f : X.functionField) :
    ord f z = 0 := dite_eq_right hz

/-- For `f ≠ 0` the value is the `Multiplicative.toAdd` of the underlying coefficient. -/
lemma ord_eq_unzero_ordHom {x : X} (hx : coheight x = 1) {f : X.functionField} (hf : f ≠ 0) :
    ord f x = (WithZero.unzero ((map_ne_zero (ordHom x hx)).mpr hf)).toAdd := by
  rw [ord_eq_log_ordHom_of_coheight_eq_one hx]
  exact (WithZero.toAdd_unzero_eq_log ((map_ne_zero (ordHom x hx)).mpr hf)).symm

/-- `ord` is additive for a nonzero product. -/
@[simp]
lemma ord_mul {x : X} {f g : X.functionField} (hf : f ≠ 0) (hg : g ≠ 0) :
    ord (f * g) x = ord f x + ord g x := by
  by_cases hx : coheight x = 1
  · rw [ord_eq_log_ordHom_of_coheight_eq_one hx, map_mul,
      WithZero.log_mul ((map_ne_zero (ordHom x hx)).mpr hf)
        ((map_ne_zero (ordHom x hx)).mpr hg),
      ← ord_eq_log_ordHom_of_coheight_eq_one hx f,
      ← ord_eq_log_ordHom_of_coheight_eq_one hx g]
  · simp [hx]

/-- `ord` vanishes on units (regular functions that are units on an open). -/
@[simp]
lemma ord_of_isUnit {U : X.Opens} [Nonempty U] {f : Γ(X, U)} (hf : IsUnit f) {x : X}
    (hx' : x ∈ U) : ord (X.germToFunctionField U f) x = 0 := by
  by_cases hx : coheight x = 1
  · rw [ord_eq_log_ordHom_of_coheight_eq_one hx, ordHom_of_isUnit hf hx hx']
    simp
  · simp [hx]

end Ord

end AlgebraicGeometry.Scheme
