import Mathlib
import BirkarProblem6.StringTheory.ScalarDiscConverseDelPezzo
import BirkarProblem6.StringTheory.WeierstrassSchemeDemarkingModel

/-!
# Scheme-level `ℙ¹ × ℙ¹`: four affine charts and the bundles `𝒪(a, b)`

This module realises `ℙ¹ × ℙ¹` **as a scheme**, glued from four copies of `𝔸²_k`, and defines the
chart transition units of the line bundles `𝒪(a, b)` on its overlaps.  It closes the
`ℙ¹ × ℙ¹` part of the "scheme-level" boundary recorded in `docs/FutureWork.md`.

## Charts

A chart index `p : Fin 2 → Fin 2` records, for each of the two `ℙ¹` factors, which of the two
standard charts (`D₊(x₀)` or `D₊(x₁)`) is used, so there are four charts `U_p ≅ Spec k[X 0, X 1]`.
In chart `p`, `X 0` is the affine coordinate of the first factor and `X 1` that of the second.

For two charts `p`, `q` the overlap `U_p ∩ U_q` is the principal open `D(e p q) ⊂ U_p`, where
`e p q = p1x1Fac k p q 0 * p1x1Fac k p q 1` and `p1x1Fac k p q r = if p r = q r then 1 else X r`:
the overlap inverts exactly the coordinates in which the two charts differ.  The chart-`q`
coordinate `r` pulls back to the chart-`p` coordinate `r`, or to its inverse (`p1x1Coord`,
`p1x1Phi`).

## Main results

1. **The scheme `ℙ¹ × ℙ¹` (`p1x1GlueSpec`, `p1x1GlueSpec_hcocycle`, `p1x1Glue`,
   `p1x1Base`)**: the four-chart family satisfies the triple-overlap cocycle identity, hence
   assembles into a Mathlib `Scheme.GlueData` and a genuine scheme `p1x1Base k`.
2. **The ratio and inverse laws of the chart transitions (`p1x1Phi_elem`, `p1x1Phi_invSelf`)**:
   `φ_{pq}(e_{qs}) = (e_{pq})⁻¹ · e_{ps}` and `φ_{pq}((e_{qp})⁻¹) = e_{pq}`.
3. **The bundles `𝒪(a, b)` (`p1x1OabUnit`, `p1x1OabUnit_coe`)**: the chart transition unit of
   `𝒪(a, b)` on the overlap `U_p ∩ U_q`, i.e. the change of chart trivialisation from chart `q`
   to chart `p`.

## Honest scope notes

* Only `ℙ¹ × ℙ¹` is realised as a scheme here.  `Bl_r ℙ²` (whose linear-system model is
  `BlSection` in `ScalarDiscConverseDelPezzo.lean`) is **not** realised as a scheme, and no
  identification with sheaf cohomology `CategoryTheory.Sheaf.H` is claimed: the `𝒪(a, b)`
  transitions here are Čech-style transition units on the four-chart cover, not a
  sheaf-category isomorphism.
* The bundles are described by their transition units; global sections are *not* constructed as
  a sheaf `H⁰` in this module.
* The chart-membership criterion for the glued scheme is available generically as
  `AffineGlueSpec.mem_opensRange_ι_iff`; it is not instantiated at `p1x1Base` here, because
  synthesising `IsOpenImmersion` for the chart immersions of the *concrete* glued scheme
  `p1x1Glue k` requires unfolding the concrete gluing datum and exceeds the elaborator
  recursion depth.
* The `𝒪(a, b)` transition units are defined for the pairs `(p, q)` per overlap; the Čech
  cocycle identity for the transition *units* themselves is not stated (the cocycle proved here
  is the ring-level one needed to glue the charts).
* The alignment of compatible `𝒪(a, b)` chart families with the bihomogeneous linear-system
  model `IsBihomogeneous` is **not** proved here (see `docs/FutureWork.md`).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MvPolynomial

namespace BirkarProblem6.StringTheory.P1xP1

open BirkarProblem6.StringTheory.WeierstrassScheme

/-! ## 1. The four-chart affine cover of `ℙ¹ × ℙ¹` -/

/-- The other chart of one `ℙ¹` factor: `0 ↦ 1`, `1 ↦ 0`. -/
def p1x1Other : Fin 2 → Fin 2 := fun r => if r = 0 then 1 else 0

/-- The overlap generator of the affine charts `p` and `q` of `ℙ¹ × ℙ¹` in factor `r`: the
chart-`p` coordinate `X r` when the charts differ in factor `r`, and `1` otherwise. -/
def p1x1Fac (k : Type) [CommRing k] (p q : Fin 2 → Fin 2) (r : Fin 2) : MvPolynomial (Fin 2) k :=
  if p r = q r then 1 else X r

/-- The overlap generator `e p q` of the charts `p` and `q` in the coordinate ring of chart `p`:
`U_p ∩ U_q = D(e p q) ⊂ U_p`. -/
def p1x1Elem (k : Type) [CommRing k] (p q : Fin 2 → Fin 2) : MvPolynomial (Fin 2) k :=
  p1x1Fac k p q 0 * p1x1Fac k p q 1

/-- `p1x1Elem` splits over the two factors, in either order. -/
private theorem p1x1Fac_mul_other (k : Type) [CommRing k] (p q : Fin 2 → Fin 2) (r : Fin 2) :
    p1x1Fac k p q r * p1x1Fac k p q (p1x1Other r) = p1x1Elem k p q := by
  fin_cases r
  · simp [p1x1Elem, p1x1Other]
  · simp [p1x1Elem, p1x1Other, mul_comm]

/-- `invSelf (e p q)` is a left inverse to the image of `e p q`. -/
private theorem p1x1InvSelf_mul (k : Type) [CommRing k] (p q : Fin 2 → Fin 2) :
    IsLocalization.Away.invSelf (S := Localization.Away (p1x1Elem k p q)) (p1x1Elem k p q) *
        algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
          (p1x1Elem k p q) = 1 := by
  rw [mul_comm]
  exact IsLocalization.Away.mul_invSelf (p1x1Elem k p q)

/-- The inverse of the chart-`p` coordinate `X r` on the overlap `D(e p q)`, valid when the two
charts differ in factor `r`: `invSelf (e p q)` times the other coordinate. -/
private noncomputable def p1x1InvX (k : Type) [CommRing k] (p q : Fin 2 → Fin 2) (r : Fin 2) :
    Localization.Away (p1x1Elem k p q) :=
  IsLocalization.Away.invSelf (S := Localization.Away (p1x1Elem k p q)) (p1x1Elem k p q) *
    algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
      (p1x1Fac k p q (p1x1Other r))

/-- `p1x1InvX` really is the inverse of the chart coordinate `X r` when the charts differ in
factor `r`. -/
private theorem p1x1InvX_mul (k : Type) [CommRing k] (p q : Fin 2 → Fin 2) (r : Fin 2)
    (h : p r ≠ q r) :
    p1x1InvX k p q r * algebraMap (MvPolynomial (Fin 2) k)
        (Localization.Away (p1x1Elem k p q)) (X r) = 1 := by
  have hfac : p1x1Fac k p q r = X r := by simp [p1x1Fac, h]
  rw [show (X r : MvPolynomial (Fin 2) k) = p1x1Fac k p q r from hfac.symm]
  rw [p1x1InvX, mul_assoc, ← map_mul]
  have h2 : p1x1Fac k p q (p1x1Other r) * p1x1Fac k p q r = p1x1Elem k p q := by
    rw [mul_comm]
    exact p1x1Fac_mul_other k p q r
  rw [h2, p1x1InvSelf_mul k p q]

/-- The image of the chart-`q` coordinate `X r` on the overlap `D(e p q)`, expressed in chart `p`:
the coordinate itself when the two charts agree in factor `r`, and its inverse otherwise. -/
private noncomputable def p1x1Coord (k : Type) [CommRing k] (p q : Fin 2 → Fin 2) (r : Fin 2) :
    Localization.Away (p1x1Elem k p q) :=
  if p r = q r then
    algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q)) (X r)
  else p1x1InvX k p q r

/-- The substitution ring homomorphism `k[X 0, X 1] →+* k[U_p ∩ U_q]` pulling the chart-`q`
coordinates back to the overlap `D(e p q) ⊂ U_p`. -/
private noncomputable def p1x1Sub (k : Type) [CommRing k] (p q : Fin 2 → Fin 2) :
    MvPolynomial (Fin 2) k →+* Localization.Away (p1x1Elem k p q) :=
  MvPolynomial.eval₂Hom
    ((algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))).comp
      MvPolynomial.C)
    (p1x1Coord k p q)

/-- The overlap generator of two charts, pulled back to a third chart's overlap, satisfies the
ratio law `e(q, s) · e(p, q) = e(p, s)`. -/
private theorem p1x1Sub_elem_mul (k : Type) [CommRing k] (p q s : Fin 2 → Fin 2) :
    p1x1Sub k p q (p1x1Elem k q s) *
        algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
          (p1x1Elem k p q) =
      algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
        (p1x1Elem k p s) := by
  have hkey : ∀ a b c : Fin 2, a ≠ b → a ≠ c → b = c := by
    intro a b c hab hac
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  have hfac : ∀ r : Fin 2,
      p1x1Sub k p q (p1x1Fac k q s r) *
          algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
            (p1x1Fac k p q r) =
        algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
          (p1x1Fac k p s r) := by
    intro r
    by_cases h1 : q r = s r
    · rw [show p1x1Fac k q s r = (1 : MvPolynomial (Fin 2) k) from by simp [p1x1Fac, h1],
        map_one, one_mul,
        show p1x1Fac k p q r = p1x1Fac k p s r from by simp [p1x1Fac, h1]]
    · rw [show p1x1Fac k q s r = X r from by simp [p1x1Fac, h1],
        show p1x1Sub k p q (X r) = p1x1Coord k p q r from by simp [p1x1Sub]]
      by_cases h2 : p r = q r
      · rw [show p1x1Coord k p q r =
              algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q)) (X r) from by
            simp [p1x1Coord, h2],
          show p1x1Fac k p q r = (1 : MvPolynomial (Fin 2) k) from by simp [p1x1Fac, h2],
          map_one, mul_one,
          show p1x1Fac k p s r = X r from by
            rw [p1x1Fac, if_neg (show ¬ p r = s r from by rw [h2]; exact h1)]]
      · rw [show p1x1Coord k p q r = p1x1InvX k p q r from by simp [p1x1Coord, h2],
          show p1x1Fac k p q r = X r from by simp [p1x1Fac, h2],
          p1x1InvX_mul k p q r h2,
          show p1x1Fac k p s r = (1 : MvPolynomial (Fin 2) k) from by
            rw [p1x1Fac, if_pos (hkey (q r) (p r) (s r) (Ne.symm h2) h1)],
          map_one]
  show p1x1Sub k p q (p1x1Fac k q s 0 * p1x1Fac k q s 1) *
      algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
        (p1x1Fac k p q 0 * p1x1Fac k p q 1) =
    algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
      (p1x1Fac k p s 0 * p1x1Fac k p s 1)
  rw [map_mul, map_mul, map_mul, ← hfac 0, ← hfac 1]
  ac_rfl

/-- The transition homomorphism `k[U_q ∩ U_p] →+* k[U_p ∩ U_q]` of the four-chart cover of
`ℙ¹ × ℙ¹`: it inverts the coordinate of every factor in which the two charts differ. -/
private theorem p1x1Sub_elem_isUnit (k : Type) [CommRing k] (p q : Fin 2 → Fin 2) :
    IsUnit (p1x1Sub k p q (p1x1Elem k q p)) := by
  refine isUnit_iff_exists_inv.mpr
    ⟨algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q)) (p1x1Elem k p q),
      ?_⟩
  have h1 : p1x1Elem k p p = (1 : MvPolynomial (Fin 2) k) := by simp [p1x1Elem, p1x1Fac]
  rw [p1x1Sub_elem_mul k p q p, h1]
  exact map_one (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q)))

/-- The transition ring homomorphism `k[U_q ∩ U_p] →+* k[U_p ∩ U_q]` of the four-chart cover of
`ℙ¹ × ℙ¹`: it inverts the coordinate of every factor in which the two charts differ. -/
noncomputable def p1x1Phi (k : Type) [CommRing k] (p q : Fin 2 → Fin 2) :
    Localization.Away (p1x1Elem k q p) →+* Localization.Away (p1x1Elem k p q) :=
  Localization.awayLift (p1x1Sub k p q) (p1x1Elem k q p) (p1x1Sub_elem_isUnit k p q)

/-- `p1x1Phi` computed on a chart-`q` polynomial. -/
private theorem p1x1Phi_alg (k : Type) [CommRing k] (p q : Fin 2 → Fin 2)
    (z : MvPolynomial (Fin 2) k) :
    p1x1Phi k p q (algebraMap (MvPolynomial (Fin 2) k)
        (Localization.Away (p1x1Elem k q p)) z) =
      p1x1Sub k p q z :=
  IsLocalization.Away.lift_eq (p1x1Elem k q p) (p1x1Sub_elem_isUnit k p q) z

/-- `p1x1Phi` on the chart coordinate `X r`. -/
private theorem p1x1Phi_algebraMap_X (k : Type) [CommRing k] (p q : Fin 2 → Fin 2) (r : Fin 2) :
    p1x1Phi k p q (algebraMap (MvPolynomial (Fin 2) k)
        (Localization.Away (p1x1Elem k q p)) (X r)) =
      p1x1Coord k p q r := by
  rw [p1x1Phi_alg]
  simp [p1x1Sub]

/-- `p1x1Phi` is the identity on scalar constants. -/
private theorem p1x1Phi_algebraMap_C (k : Type) [CommRing k] (p q : Fin 2 → Fin 2) (c : k) :
    p1x1Phi k p q (algebraMap (MvPolynomial (Fin 2) k)
        (Localization.Away (p1x1Elem k q p)) (C c)) =
      algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q)) (C c) := by
  rw [p1x1Phi_alg]
  simp [p1x1Sub]

/-- **Ratio law of the chart transitions of `ℙ¹ × ℙ¹`**: the transition from chart `q` to chart `p`
sends the overlap generator `e q s` to `(e p q)⁻¹ · e p s`. -/
theorem p1x1Phi_elem (k : Type) [CommRing k] (p q s : Fin 2 → Fin 2) :
    p1x1Phi k p q (algebraMap (MvPolynomial (Fin 2) k)
        (Localization.Away (p1x1Elem k q p)) (p1x1Elem k q s)) =
      IsLocalization.Away.invSelf (S := Localization.Away (p1x1Elem k p q)) (p1x1Elem k p q) *
        algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
          (p1x1Elem k p s) := by
  rw [p1x1Phi_alg]
  calc p1x1Sub k p q (p1x1Elem k q s)
      = p1x1Sub k p q (p1x1Elem k q s) * 1 := (mul_one _).symm
    _ = p1x1Sub k p q (p1x1Elem k q s) *
          (IsLocalization.Away.invSelf (S := Localization.Away (p1x1Elem k p q))
              (p1x1Elem k p q) *
            algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
              (p1x1Elem k p q)) := by rw [p1x1InvSelf_mul k p q]
    _ = IsLocalization.Away.invSelf (S := Localization.Away (p1x1Elem k p q))
          (p1x1Elem k p q) *
          (p1x1Sub k p q (p1x1Elem k q s) *
            algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
              (p1x1Elem k p q)) := by ring
    _ = IsLocalization.Away.invSelf (S := Localization.Away (p1x1Elem k p q))
          (p1x1Elem k p q) *
          algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
            (p1x1Elem k p s) := by rw [p1x1Sub_elem_mul k p q s]

/-- **Inverse law**: the transition `p1x1Phi` sends `(e q p)⁻¹` to `e p q`. -/
theorem p1x1Phi_invSelf (k : Type) [CommRing k] (p q : Fin 2 → Fin 2) :
    p1x1Phi k p q (IsLocalization.Away.invSelf
        (S := Localization.Away (p1x1Elem k q p)) (p1x1Elem k q p)) =
      algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
        (p1x1Elem k p q) := by
  have h2 : p1x1Phi k p q (IsLocalization.Away.invSelf
        (S := Localization.Away (p1x1Elem k q p)) (p1x1Elem k q p)) *
      p1x1Sub k p q (p1x1Elem k q p) = 1 := by
    have hmul := congrArg (p1x1Phi k p q) (p1x1InvSelf_mul k q p)
    rw [map_mul, map_one] at hmul
    rwa [p1x1Phi_alg k p q (p1x1Elem k q p)] at hmul
  have h3 : p1x1Sub k p q (p1x1Elem k q p) *
      algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
        (p1x1Elem k p q) = 1 := by
    have h1 : p1x1Elem k p p = (1 : MvPolynomial (Fin 2) k) := by simp [p1x1Elem, p1x1Fac]
    rw [p1x1Sub_elem_mul k p q p, h1]
    exact map_one (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q)))
  calc p1x1Phi k p q (IsLocalization.Away.invSelf
        (S := Localization.Away (p1x1Elem k q p)) (p1x1Elem k q p))
      = p1x1Phi k p q (IsLocalization.Away.invSelf
          (S := Localization.Away (p1x1Elem k q p)) (p1x1Elem k q p)) * 1 := (mul_one _).symm
    _ = p1x1Phi k p q (IsLocalization.Away.invSelf
          (S := Localization.Away (p1x1Elem k q p)) (p1x1Elem k q p)) *
          (p1x1Sub k p q (p1x1Elem k q p) *
            algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
              (p1x1Elem k p q)) := by rw [h3]
    _ = (p1x1Phi k p q (IsLocalization.Away.invSelf
            (S := Localization.Away (p1x1Elem k q p)) (p1x1Elem k q p)) *
          p1x1Sub k p q (p1x1Elem k q p)) *
          algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
            (p1x1Elem k p q) := by ring
    _ = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
          (p1x1Elem k p q) := by rw [h2, one_mul]

/-! ## 2. The gluing data of `ℙ¹ × ℙ¹` -/

/-- The standard four-chart affine gluing specification of `ℙ¹ × ℙ¹`. -/
abbrev p1x1GlueSpec (k : Type) [CommRing k] : AffineGlueSpec where
  J := Fin 2 → Fin 2
  R _ := MvPolynomial (Fin 2) k
  e p q := p1x1Elem k p q
  e_self p := by
    change IsUnit (p1x1Elem k p p)
    simp [p1x1Elem, p1x1Fac]
  φ p q := p1x1Phi k p q
  φ_self p := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers (p1x1Elem k p p))
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [p1x1Phi_algebraMap_C]
    · intro r
      simp [p1x1Phi_algebraMap_X, p1x1Coord]
  φ_inv p q := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers (p1x1Elem k p q))
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [p1x1Phi_algebraMap_C]
    · intro r
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [p1x1Phi_algebraMap_X k q p r]
      have hfac : ∀ x : Fin 2,
          p1x1Sub k p q (p1x1Fac k q p x) =
            if q x = p x then (1 : Localization.Away (p1x1Elem k p q))
            else p1x1Coord k p q x := by
        intro x
        by_cases hh : q x = p x
        · rw [show p1x1Fac k q p x = (1 : MvPolynomial (Fin 2) k) from by simp [p1x1Fac, hh],
            if_pos hh, map_one]
        · rw [show p1x1Fac k q p x = X x from by simp [p1x1Fac, hh], if_neg hh]
          simp [p1x1Sub]
      by_cases h0 : p r = q r
      · rw [show p1x1Coord k q p r =
              algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k q p)) (X r) from by
            simp [p1x1Coord, h0],
          p1x1Phi_algebraMap_X k p q r,
          show p1x1Coord k p q r =
              algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q)) (X r) from by
            simp [p1x1Coord, h0]]
      · rw [show p1x1Coord k q p r = p1x1InvX k q p r from by
            simp [p1x1Coord, Ne.symm h0],
          p1x1InvX, map_mul, p1x1Phi_invSelf k p q,
          p1x1Phi_alg k p q (p1x1Fac k q p (p1x1Other r)),
          hfac (p1x1Other r)]
        by_cases h1 : q (p1x1Other r) = p (p1x1Other r)
        · rw [if_pos h1, mul_one]
          have he : p1x1Elem k p q = (X r : MvPolynomial (Fin 2) k) := by
            rw [← p1x1Fac_mul_other k p q r]
            rw [show p1x1Fac k p q (p1x1Other r) = (1 : MvPolynomial (Fin 2) k) from by
                  simp [p1x1Fac, h1],
              show p1x1Fac k p q r = X r from by simp [p1x1Fac, h0],
              mul_one]
          rw [he]
        · rw [if_neg h1]
          have hoo : p1x1Other (p1x1Other r) = r := by fin_cases r <;> decide
          rw [show p1x1Coord k p q (p1x1Other r) = p1x1InvX k p q (p1x1Other r) from by
                simp [p1x1Coord, Ne.symm h1],
            p1x1InvX, hoo,
            show p1x1Fac k p q r = X r from by simp [p1x1Fac, h0]]
          calc algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
                  (p1x1Elem k p q) *
                (IsLocalization.Away.invSelf (S := Localization.Away (p1x1Elem k p q))
                    (p1x1Elem k p q) *
                  algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
                    (X r))
              = (IsLocalization.Away.invSelf (S := Localization.Away (p1x1Elem k p q))
                    (p1x1Elem k p q) *
                  algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
                    (p1x1Elem k p q)) *
                algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
                  (X r) := by ring
            _ = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
                  (X r) := by rw [p1x1InvSelf_mul k p q, one_mul]
  hunit_e p q s := by
    change IsUnit (IsLocalization.Away.awayToAwayRight
      (S := Localization.Away (p1x1Elem k p q))
      (P := Localization.Away (p1x1Elem k p q * p1x1Elem k p s))
      (p1x1Elem k p q) (p1x1Elem k p s)
      (p1x1Phi k p q (algebraMap (MvPolynomial (Fin 2) k)
        (Localization.Away (p1x1Elem k q p)) (p1x1Elem k q s))))
    rw [p1x1Phi_elem k p q s, map_mul]
    refine IsUnit.mul ?_ ?_
    · refine isUnit_iff_exists_inv.mpr
        ⟨(IsLocalization.Away.awayToAwayRight
            (S := Localization.Away (p1x1Elem k p q))
            (P := Localization.Away (p1x1Elem k p q * p1x1Elem k p s))
            (p1x1Elem k p q) (p1x1Elem k p s))
            (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
              (p1x1Elem k p q)), ?_⟩
      rw [← map_mul, p1x1InvSelf_mul k p q, map_one]
    · rw [IsLocalization.Away.awayToAwayRight_eq]
      exact IsLocalization.Away.isUnit_of_dvd (p1x1Elem k p q * p1x1Elem k p s)
        (dvd_mul_left _ _)

/-- **Triple-overlap cocycle law on `ℙ¹ × ℙ¹`**: the three chart transitions compose to the
identity on every triple overlap. -/
theorem p1x1GlueSpec_hcocycle (k : Type) [CommRing k]
    (i j s : (p1x1GlueSpec k).J) (z : (p1x1GlueSpec k).R i) :
    (p1x1GlueSpec k).tripleTrans i j s
      ((p1x1GlueSpec k).tripleTrans j s i
        ((p1x1GlueSpec k).tripleTrans s i j
          (algebraMap ((p1x1GlueSpec k).R i)
            (Localization.Away ((p1x1GlueSpec k).e i j * (p1x1GlueSpec k).e i s)) z))) =
    algebraMap ((p1x1GlueSpec k).R i)
      (Localization.Away ((p1x1GlueSpec k).e i j * (p1x1GlueSpec k).e i s)) z := by
  let t : ∀ a b c : (p1x1GlueSpec k).J,
      Localization.Away ((p1x1GlueSpec k).e b c * (p1x1GlueSpec k).e b a) →+*
        Localization.Away ((p1x1GlueSpec k).e a b * (p1x1GlueSpec k).e a c) :=
    fun a b c => (p1x1GlueSpec k).tripleTrans a b c
  let rR : ∀ a b c : (p1x1GlueSpec k).J,
      Localization.Away ((p1x1GlueSpec k).e a b) →+*
        Localization.Away ((p1x1GlueSpec k).e a b * (p1x1GlueSpec k).e a c) :=
    fun a b c => IsLocalization.Away.awayToAwayRight
      (S := Localization.Away ((p1x1GlueSpec k).e a b))
      (P := Localization.Away ((p1x1GlueSpec k).e a b * (p1x1GlueSpec k).e a c))
      ((p1x1GlueSpec k).e a b) ((p1x1GlueSpec k).e a c)
  let rL : ∀ a b c : (p1x1GlueSpec k).J,
      Localization.Away ((p1x1GlueSpec k).e a c) →+*
        Localization.Away ((p1x1GlueSpec k).e a b * (p1x1GlueSpec k).e a c) :=
    fun a b c => IsLocalization.Away.awayToAwayLeft
      (S := Localization.Away ((p1x1GlueSpec k).e a c))
      (P := Localization.Away ((p1x1GlueSpec k).e a b * (p1x1GlueSpec k).e a c))
      ((p1x1GlueSpec k).e a c) ((p1x1GlueSpec k).e a b)
  let alg : ∀ a b c : (p1x1GlueSpec k).J,
      (p1x1GlueSpec k).R a →+*
        Localization.Away ((p1x1GlueSpec k).e a b * (p1x1GlueSpec k).e a c) :=
    fun a b c => algebraMap ((p1x1GlueSpec k).R a)
      (Localization.Away ((p1x1GlueSpec k).e a b * (p1x1GlueSpec k).e a c))
  let u : ∀ a b : (p1x1GlueSpec k).J, Localization.Away ((p1x1GlueSpec k).e a b) :=
    fun a b => IsLocalization.Away.invSelf
      (S := Localization.Away ((p1x1GlueSpec k).e a b)) ((p1x1GlueSpec k).e a b)
  have hbu_r : ∀ a b c : (p1x1GlueSpec k).J,
      rR a b c (u a b) * alg a b c ((p1x1GlueSpec k).e a b) = 1 := by
    intro a b c
    have h0 := congrArg (rR a b c) (p1x1InvSelf_mul k a b)
    simp only [map_mul, map_one, rR, alg, u,
      IsLocalization.Away.awayToAwayRight_eq] at h0 ⊢
    exact h0
  have hbu_l : ∀ a b c : (p1x1GlueSpec k).J,
      rL a b c (u a c) * alg a b c ((p1x1GlueSpec k).e a c) = 1 := by
    intro a b c
    have h0 := congrArg (rL a b c) (p1x1InvSelf_mul k a c)
    simp only [map_mul, map_one, rL, alg, u,
      IsLocalization.Away.awayToAwayLeft_eq] at h0 ⊢
    exact h0
  have ht_u : ∀ a b c : (p1x1GlueSpec k).J,
      t a b c (rR b c a (u b c)) =
        alg a b c ((p1x1GlueSpec k).e a b) * rL a b c (u a c) := by
    intro a b c
    have hbc : t a b c (alg b c a ((p1x1GlueSpec k).e b c)) =
        rR a b c (u a b) * alg a b c ((p1x1GlueSpec k).e a c) := by
      dsimp only [t, alg]
      rw [(p1x1GlueSpec k).tripleTrans_algebraMap a b c ((p1x1GlueSpec k).e b c),
        p1x1Phi_elem k a b c, map_mul]
      dsimp only [rR, u]
      rw [IsLocalization.Away.awayToAwayRight_eq]
    have hmul1 : t a b c (rR b c a (u b c)) *
        (rR a b c (u a b) * alg a b c ((p1x1GlueSpec k).e a c)) = 1 := by
      rw [← hbc, ← map_mul, hbu_r b c a, map_one]
    have hinv : (alg a b c ((p1x1GlueSpec k).e a b) * rL a b c (u a c)) *
        (rR a b c (u a b) * alg a b c ((p1x1GlueSpec k).e a c)) = 1 := by
      calc (alg a b c ((p1x1GlueSpec k).e a b) * rL a b c (u a c)) *
            (rR a b c (u a b) * alg a b c ((p1x1GlueSpec k).e a c))
          = (rR a b c (u a b) * alg a b c ((p1x1GlueSpec k).e a b)) *
              (rL a b c (u a c) * alg a b c ((p1x1GlueSpec k).e a c)) := by ring
        _ = 1 := by rw [hbu_r a b c, hbu_l a b c, mul_one]
    calc t a b c (rR b c a (u b c))
        = t a b c (rR b c a (u b c)) *
            ((rR a b c (u a b) * alg a b c ((p1x1GlueSpec k).e a c)) *
              (alg a b c ((p1x1GlueSpec k).e a b) * rL a b c (u a c))) := by
              rw [mul_comm (rR a b c (u a b) * _), hinv, mul_one]
      _ = (t a b c (rR b c a (u b c)) *
            (rR a b c (u a b) * alg a b c ((p1x1GlueSpec k).e a c))) *
            (alg a b c ((p1x1GlueSpec k).e a b) * rL a b c (u a c)) := by ring
      _ = alg a b c ((p1x1GlueSpec k).e a b) * rL a b c (u a c) := by
            rw [hmul1, one_mul]
  have htr_e : ∀ a b c d : (p1x1GlueSpec k).J,
      t a b c (alg b c a ((p1x1GlueSpec k).e b d)) =
        rR a b c (u a b) * alg a b c ((p1x1GlueSpec k).e a d) := by
    intro a b c d
    dsimp only [t, alg]
    rw [(p1x1GlueSpec k).tripleTrans_algebraMap a b c ((p1x1GlueSpec k).e b d),
      p1x1Phi_elem k a b d, map_mul]
    dsimp only [rR, u]
    rw [IsLocalization.Away.awayToAwayRight_eq]
  have hgen : ∀ a : (p1x1GlueSpec k).J,
      t i j s (t j s i (t s i j (alg i j s ((p1x1GlueSpec k).e i a)))) =
        alg i j s ((p1x1GlueSpec k).e i a) := by
    intro a
    rw [htr_e s i j a, map_mul, map_mul, ht_u j s i, htr_e j s i a]
    simp only [map_mul]
    rw [show t i j s (rL j s i (u j i)) = rR i j s ((p1x1GlueSpec k).φ i j (u j i)) from
          RingHom.congr_fun ((p1x1GlueSpec k).tripleTrans_comp_left i j s) (u j i),
      p1x1Phi_invSelf k i j]
    dsimp only [rR]
    rw [IsLocalization.Away.awayToAwayRight_eq, ht_u i j s, htr_e i j s s, htr_e i j s a]
    calc ((rR i j s (u i j) * alg i j s ((p1x1GlueSpec k).e i s)) *
            alg i j s ((p1x1GlueSpec k).e i j)) *
          ((alg i j s ((p1x1GlueSpec k).e i j) * rL i j s (u i s)) *
            (rR i j s (u i j) * alg i j s ((p1x1GlueSpec k).e i a)))
        = (rR i j s (u i j) * alg i j s ((p1x1GlueSpec k).e i j)) *
            (rR i j s (u i j) * alg i j s ((p1x1GlueSpec k).e i j)) *
            (rL i j s (u i s) * alg i j s ((p1x1GlueSpec k).e i s)) *
            alg i j s ((p1x1GlueSpec k).e i a) := by ring
      _ = alg i j s ((p1x1GlueSpec k).e i a) := by
            rw [hbu_r i j s, hbu_l i j s]; ring
  have hhom :
      ((t i j s).comp ((t j s i).comp (t s i j))).comp (alg i j s) = alg i j s := by
    have hne : ∀ r : Fin 2, r ≠ p1x1Other r := by
      intro r
      fin_cases r <;> decide
    have hElemFlip : ∀ r : Fin 2,
        p1x1Elem k i (Function.update i r (p1x1Other (i r))) = X r := by
      intro r
      have hr : p1x1Fac k i (Function.update i r (p1x1Other (i r))) r = X r := by
        rw [p1x1Fac, Function.update_self, if_neg (hne (i r))]
      have ho : p1x1Fac k i (Function.update i r (p1x1Other (i r))) (p1x1Other r) = 1 := by
        rw [p1x1Fac, Function.update_of_ne (Ne.symm (hne r)), if_pos rfl]
      rw [← p1x1Fac_mul_other k i (Function.update i r (p1x1Other (i r))) r, hr, ho, mul_one]
    apply MvPolynomial.ringHom_ext
    · intro c
      have hC : ∀ a b c' : (p1x1GlueSpec k).J,
          t a b c' (alg b c' a (C c : MvPolynomial (Fin 2) k)) =
            alg a b c' (C c : MvPolynomial (Fin 2) k) := by
        intro a b c'
        dsimp only [t, alg]
        rw [(p1x1GlueSpec k).tripleTrans_algebraMap a b c' (C c),
          p1x1Phi_algebraMap_C k a b c]
        dsimp only [rR]
        rw [IsLocalization.Away.awayToAwayRight_eq]
      simp only [RingHom.comp_apply, hC]
    · intro r
      rw [← hElemFlip r]
      simpa only [RingHom.comp_apply] using hgen (Function.update i r (p1x1Other (i r)))
  exact RingHom.congr_fun hhom z

/-- The glued `Scheme.GlueData` of `ℙ¹ × ℙ¹` from the four affine charts `Spec k[X 0, X 1]`. -/
abbrev p1x1Glue (k : Type) [CommRing k] : Scheme.GlueData.{0} :=
  (p1x1GlueSpec k).toGlueData (p1x1GlueSpec_hcocycle k)

/-- **The scheme `ℙ¹ × ℙ¹` over `k`**, glued from the four affine charts of `p1x1Glue`. -/
abbrev p1x1Base (k : Type) [CommRing k] : Scheme.{0} := (p1x1Glue k).glued

/-! ## 3. The line bundles `𝒪(a, b)`: chart transition units -/

/-- The image of a factor of the overlap generator is a unit on the overlap. -/
private theorem p1x1Fac_isUnit (k : Type) [CommRing k] (p q : Fin 2 → Fin 2) (r : Fin 2) :
    IsUnit (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
      (p1x1Fac k p q r)) := by
  have h : p1x1Fac k p q r ∣ p1x1Elem k p q := by
    rw [← p1x1Fac_mul_other k p q r]
    exact dvd_mul_right _ _
  exact IsLocalization.Away.isUnit_of_dvd (p1x1Elem k p q) h

/-- **Chart transition unit of `𝒪(a, b)`** on the overlap `U_p ∩ U_q` of `ℙ¹ × ℙ¹`: the change of
chart trivialisation from chart `q` to chart `p`,
`(x_{p 0}/x_{q 0})·… ^ a · (y_{p 1}/y_{q 1})·… ^ b ∈ k[U_p ∩ U_q]ˣ`. -/
noncomputable def p1x1OabUnit (k : Type) [CommRing k] (p q : Fin 2 → Fin 2) (a b : ℕ) :
    (Localization.Away (p1x1Elem k p q))ˣ :=
  (IsUnit.unit (p1x1Fac_isUnit k p q 0)) ^ a * (IsUnit.unit (p1x1Fac_isUnit k p q 1)) ^ b

/-- The value of the `𝒪(a, b)` transition unit in the overlap ring. -/
theorem p1x1OabUnit_coe (k : Type) [CommRing k] (p q : Fin 2 → Fin 2) (a b : ℕ) :
    (p1x1OabUnit k p q a b : Localization.Away (p1x1Elem k p q)) =
      (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
          (p1x1Fac k p q 0)) ^ a *
        (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (p1x1Elem k p q))
          (p1x1Fac k p q 1)) ^ b := by
  simp [p1x1OabUnit]

end BirkarProblem6.StringTheory.P1xP1
