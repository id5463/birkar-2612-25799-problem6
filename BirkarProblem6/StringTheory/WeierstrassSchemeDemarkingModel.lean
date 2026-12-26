import Mathlib
import BirkarProblem6.Ports.Kodaira
import Aglib.RingTheory.MvPolynomial.Homogeneous
import Aglib.AlgebraicGeometry.ProjectiveSpace.CoordinateRing
import Aglib.AlgebraicGeometry.ProjectiveSpace.Transition
import Aglib.AlgebraicGeometry.ProjectiveSpace.HomogeneousSections
import Aglib.AlgebraicGeometry.ProjectiveSpace.PrincipalOpen

/-!
# Scheme-level relative Weierstrass elliptic Calabi–Yau threefold over `ℙ²_k`

This module upgrades the de-marking model from the point set `dcBase k × k` of `ℙ²_k × 𝔸¹_k`
(in `WeierstrassDemarkingDischarge2.lean`) to a **genuine scheme-level relative Weierstrass
fibration** `π : X_{f,g} ⟶ B` inside a **genuine projective bundle scheme**
`P = ℙ_{ℙ²_k}(𝒪 ⊕ 𝒪(2m) ⊕ 𝒪(3m))` over the base `B = ℙ²_k` (specializing to `m = 3`, i.e.,
`P = ℙ_{ℙ²_k}(𝒪 ⊕ 𝒪(6) ⊕ 𝒪(9))`, `deg f = 12`, `deg g = 18`, for the Calabi–Yau threefold case).

## Main constructions and theorems

1. **Reusable affine gluing (`AffineGlueSpec`, `AffineGlueSpec.toGlueData`,
   `AffineGlueSpec.mem_opensRange_ι_iff`, `AffineGlueSpec.quotient`,
   `AffineGlueSpec.quotientIncl`, `AffineGlueSpec.quotientIncl_isClosedImmersion`)**:
   Glues an arbitrary family of affine schemes `Spec (R i)` along principal opens
   `D(e i j) = Spec (Localization.Away (e i j))` with explicit transition ring homomorphisms
   `φ i j : Localization.Away (e j i) →+* Localization.Away (e i j)`, identifying triple
   pullbacks with `Spec (Localization.Away (e i j * e i k))`, and constructs genuine closed
   immersions from families of transition-compatible ideals `I p ◁ R p`.

2. **Standard 3-chart cover of `ℙ²_k` (`p2Glue`, `p2Base`, `p2BaseToSpec`,
   `p2GlueToProjectiveSpace`, `p2BaseIsoProjectiveSpace`)**:
   Three polynomial charts `Spec k[s, t]` representing `U₀ = D₊(x₀)`, `U₁ = D₊(x₁)`, `U₂ = D₊(x₂)`
   with explicit overlaps `U_{ij} = D(x_j / x_i)`, transition unit `u_{ij} = x_i / x_j`,
   triple-overlap cocycle identity, and an explicit scheme isomorphism
   `p2BaseIsoProjectiveSpace k : p2Base k ≅ ProjectiveSpace k (Fin 3)` with Aglib's native `Proj`.

3. **Global projective bundle scheme `P = ℙ_{ℙ²_k}(𝒪 ⊕ 𝒪(2m) ⊕ 𝒪(3m))`
   (`bundleGlue`, `bundleScheme`, `cy3Ambient`, `bundleProj`, `bundleProjToP2`)**:
   Glued from 9 affine charts `Spec k[s, t, a, b]` indexed by `(i, α) : Fin 3 × Fin 3` (`i` base
   chart, `α` fiber chart `[X : Y : Z]`) under weighted scaling
   `(X_j, Y_j, Z_j) = (u_{ij}^{2m} X_i, u_{ij}^{3m} Y_i, Z_i)`. Includes the actual scheme
   projection `bundleProj k m : bundleScheme k m ⟶ p2Base k` and
   `bundleProjToP2 k m : bundleScheme k m ⟶ ProjectiveSpace k (Fin 3)`.

4. **Global weighted `𝒪_P(1)` pushforward decomposition (closing open item 4 of
   `WeierstrassRelativeStructure.lean` over `B = ℙ²_k`)**:
   - `CechTwistGlobal k d`: Čech global sections of `𝒪_{ℙ²}(d)` on the 3-chart cover, identified
     with `MvPolynomial.homogeneousSubmodule (Fin 3) k d.toNat` for `0 ≤ d`
     (`cechTwistGlobalEquivHomog`), proved `Subsingleton` for `d < 0`
     (`cechTwistGlobal_subsingleton_of_neg`), and connected to Aglib's actual Zariski sheaf
     cohomology `H⁰(ℙ²_k, 𝒪(d))` (`cechTwistGlobalEquivH0`).
   - `bundleO1TwistGlobalEquiv`: for every `d : ℤ`, global degree-1 linear forms on `P` twisted
     by `p_P^* 𝒪(d)` are `k`-linearly equivalent to
     `H⁰(ℙ², 𝒪(d)) × H⁰(ℙ², 𝒪(d - 2m)) × H⁰(ℙ², 𝒪(d - 3m))`.
   - At `d = 0` (`bundleO1GlobalEquiv`, `bundleO1GlobalEquivField`):
     `H⁰(P, 𝒪_P(1)) ≃ₗ[k] H⁰(ℙ², 𝒪) × H⁰(ℙ², 𝒪(-2m)) × H⁰(ℙ², 𝒪(-3m)) ≃ₗ[k] k` (for `0 < m`),
     matching `π_* 𝒪_P(1) ≅ 𝒪 ⊕ L⁻² ⊕ L⁻³` with `L = 𝒪(m)` (`z ∈ 𝒪`, `x ∈ 𝒪(1) ⊗ L²`,
     `y ∈ 𝒪(1) ⊗ L³`).

5. **Global closed subscheme `X_{f,g} ⊂ P`, fibration `π`, zero section `σ`, fibers, and Cartier
   section divisor (`weierstrassGlue`, `weierstrassScheme`, `weierstrassCY3`, `weierstrassIncl`,
   `weierstrassPi`, `weierstrassPiP2`, `weierstrassSigma`, `weierstrassSigmaP2`)**:
   - For arbitrary homogeneous `f ∈ H⁰(ℙ²_k, 𝒪(4m))` and `g ∈ H⁰(ℙ²_k, 𝒪(6m))`, the dehomogenized
     Weierstrass cubics scale by exact units across all overlaps, yielding a genuine closed
     immersion `ι : X_{f,g} ⟶ P`, fibration `π : X_{f,g} ⟶ B`, and zero section
     `σ : B ⟶ X_{f,g}` (`[0 : 1 : 0]`).
   - Exact scheme section identity `σ ≫ π = 𝟙 B`, surjectivity `Function.Surjective π.base`,
     and `hsec` over both `p2Base k` and `ProjectiveSpace k (Fin 3)`.
   - Closed-point fiber theorems: `k`-points of `X_{f,g}` over a `k`-point `b ∈ B(k)` satisfy the
     Weierstrass equation `y² z = x³ + f_i(b) x z² + g_i(b) z³`; `[0 : 1 : 0]` maps to `b ≫ σ`;
     for algebraically closed `k`, every fiber contains a point distinct from `σ(b)` and is
     infinite.
   - Cartier section ideal sheaf on `D(h_i)` inside chart `(i, 1)` (`y ≠ 0`):
     `h_i = 1 - f_i a b - g_i b²` is globally invariant, `a_j = u_{ij}^{-m} a_i` and
     `b_j = u_{ij}^{-3m} b_i`, `a_T` is a genuine non-zero-divisor (effective Cartier divisor),
     and `div(v) = 3 · div(u) = 3 · σ` as `Scheme.IdealSheafData` identities on `Spec T_i`.

6. **Partial `DemarkingCore` scheme-level wiring (`WeierstrassCY3DemarkingResidual`)**:
   Packages the exact remaining non-scheme fields (`π'`, `σ'`, `NS(X_{f,g})` pairing `I`,
   `hLES` via `R⁰π_* 𝒪_X(mσ) = 𝒪_B`, `hcurve_antisym`, `hsecond`, etc.) while filling `π`, `σ`,
   `hsec`, `h0ω = Ports.p2H0ω k`, and `h0ω_vanish = Ports.weierstrass_fano_h0omega_vanish k`
   from the genuine threefold `X_{f,g}` over `ProjectiveSpace k (Fin 3)` and sheaf cohomology.

## Honest scope notes

* Smoothness / Calabi–Yau discriminant non-vanishing on `(f, g)` is not imposed in the scheme
  construction: `X_{f,g}` is built as a genuine Weierstrass scheme for arbitrary homogeneous
  `(f, g)` of degrees `(4m, 6m)` (`m = 3` gives degrees `(12, 18)`).
* `WeierstrassCY3DemarkingResidual` records explicitly which fields of `DemarkingCore` remain
  open beyond the scheme-level fibration, section, and Fano `h0ω` vanishing proved here:
  `R⁰π_* 𝒪_X(mσ) = 𝒪_B` (for `h0_zero`, `hLES`, `h0_pos`, `hlinSys_unique`), the Néron–Severi
  intersection pairing `I`, `hsecond`, `hF_curve`, `hcurve_antisym`, `himage_point`, and `hdeg`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.ProjectiveSpace
open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace BirkarProblem6.StringTheory.WeierstrassScheme

/-! ## 1. Reusable affine `Scheme.GlueData` builder and quotient closed immersions -/

/-- Pullback of two principal open immersions `Spec A[1/a] ⟶ Spec A` and `Spec A[1/b] ⟶ Spec A`
is canonically isomorphic to `Spec A[1/(a * b)]`. -/
def specAwayPullbackIso (A : Type) [CommRing A] (a b : A) :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))))
      (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away b)))) ≅
      Spec (CommRingCat.of (Localization.Away (a * b))) :=
  IsOpenImmersion.isoOfRangeEq
    (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))))
        (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away b)))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))))
    (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (a * b)))))
    (by
      rw [IsOpenImmersion.range_pullback_to_base_of_left]
      change Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away a))) ∩
          Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away b))) =
        Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away (a * b))))
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away a) a,
        PrimeSpectrum.localization_away_comap_range (Localization.Away b) b,
        PrimeSpectrum.localization_away_comap_range (Localization.Away (a * b)) (a * b)]
      exact (congrArg SetLike.coe (PrimeSpectrum.basicOpen_mul a b)).symm)

@[reassoc (attr := simp)]
theorem specAwayPullbackIso_hom_toBase (A : Type) [CommRing A] (a b : A) :
    (specAwayPullbackIso A a b).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (a * b)))) =
    pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))))
        (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away b)))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))) :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

@[reassoc (attr := simp)]
theorem specAwayPullbackIso_hom_left (A : Type) [CommRing A] (a b : A) :
    (specAwayPullbackIso A a b).hom ≫
      Spec.map (CommRingCat.ofHom
        (IsLocalization.Away.awayToAwayRight (S := Localization.Away a)
          (P := Localization.Away (a * b)) a b)) =
    pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))))
      (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away b)))) := by
  have : Mono (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a)))) :=
    inferInstance
  rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a)))),
    Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hcomp :
      (IsLocalization.Away.awayToAwayRight (S := Localization.Away a)
        (P := Localization.Away (a * b)) a b).comp
        (algebraMap A (Localization.Away a)) =
      algebraMap A (Localization.Away (a * b)) := by
    ext x
    exact IsLocalization.Away.awayToAwayRight_eq a b x
  rw [hcomp, specAwayPullbackIso_hom_toBase]

@[reassoc (attr := simp)]
theorem specAwayPullbackIso_hom_right (A : Type) [CommRing A] (a b : A) :
    (specAwayPullbackIso A a b).hom ≫
      Spec.map (CommRingCat.ofHom
        (IsLocalization.Away.awayToAwayLeft (S := Localization.Away b)
          (P := Localization.Away (a * b)) b a)) =
    pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))))
      (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away b)))) := by
  have : Mono (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away b)))) :=
    inferInstance
  rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away b)))),
    Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hcomp :
      (IsLocalization.Away.awayToAwayLeft (S := Localization.Away b)
        (P := Localization.Away (a * b)) b a).comp
        (algebraMap A (Localization.Away b)) =
      algebraMap A (Localization.Away (a * b)) := by
    ext x
    exact IsLocalization.Away.awayToAwayLeft_eq b a x
  rw [hcomp, ← pullback.condition, specAwayPullbackIso_hom_toBase]

@[reassoc (attr := simp)]
theorem specAwayPullbackIso_inv_fst (A : Type) [CommRing A] (a b : A) :
    (specAwayPullbackIso A a b).inv ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))))
        (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away b)))) =
    Spec.map (CommRingCat.ofHom
      (IsLocalization.Away.awayToAwayRight (S := Localization.Away a)
        (P := Localization.Away (a * b)) a b)) := by
  rw [← specAwayPullbackIso_hom_left A a b, Iso.inv_hom_id_assoc]

@[reassoc (attr := simp)]
theorem specAwayPullbackIso_inv_snd (A : Type) [CommRing A] (a b : A) :
    (specAwayPullbackIso A a b).inv ≫
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))))
        (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away b)))) =
    Spec.map (CommRingCat.ofHom
      (IsLocalization.Away.awayToAwayLeft (S := Localization.Away b)
        (P := Localization.Away (a * b)) b a)) := by
  rw [← specAwayPullbackIso_hom_right A a b, Iso.inv_hom_id_assoc]

/-- Ring-level specification for gluing affine schemes `Spec (R i)` along principal opens
`D(e i j) = Spec (Localization.Away (e i j))`. The transition homomorphism `φ i j` pulls
functions on `V (j, i)` back to functions on `V (i, j)`, inducing `t i j : V (i, j) ⟶ V (j, i)`. -/
structure AffineGlueSpec where
  /-- Chart index type. -/
  J : Type
  /-- Coordinate ring of each affine chart. -/
  R : J → Type
  /-- Commutative ring structure on each chart ring. -/
  [commRing : ∀ i, CommRing (R i)]
  /-- Principal open generator cutting out `V (i, j) = D(e i j) ⊆ Spec (R i)`. -/
  e : ∀ i : J, J → R i
  /-- Self-overlap generator is a unit (so `V (i, i) ≅ U i`). -/
  e_self : ∀ i : J, IsUnit (e i i)
  /-- Pullback transition ring homomorphism `R(V (j, i)) →+* R(V (i, j))`. -/
  φ : ∀ i j : J, Localization.Away (e j i) →+* Localization.Away (e i j)
  /-- Self-transition is the identity ring homomorphism. -/
  φ_self : ∀ i : J, φ i i = RingHom.id _
  /-- Pairwise transitions are mutual inverses. -/
  φ_inv : ∀ i j : J, (φ i j).comp (φ j i) = RingHom.id _
  /-- On `V (i, j) ∩ V (i, k)`, the pulled-back generator `e j k` becomes a unit. -/
  hunit_e : ∀ i j k : J,
    IsUnit
      (IsLocalization.Away.awayToAwayRight (S := Localization.Away (e i j))
        (P := Localization.Away (e i j * e i k)) (e i j) (e i k)
        (φ i j (algebraMap (R j) (Localization.Away (e j i)) (e j k))))

attribute [instance] AffineGlueSpec.commRing

/-- On `V (i, j) ∩ V (i, k)`, the pulled-back product `e j k * e j i` is a unit. -/
theorem AffineGlueSpec.tripleUnit (S : AffineGlueSpec) (i j k : S.J) :
    IsUnit
      (((IsLocalization.Away.awayToAwayRight (S := Localization.Away (S.e i j))
          (P := Localization.Away (S.e i j * S.e i k)) (S.e i j) (S.e i k)).comp
        ((S.φ i j).comp (algebraMap (S.R j) (Localization.Away (S.e j i)))))
        (S.e j k * S.e j i)) := by
  simp only [RingHom.comp_apply, map_mul]
  refine (S.hunit_e i j k).mul ?_
  have h1 : IsUnit (algebraMap (S.R j) (Localization.Away (S.e j i)) (S.e j i)) :=
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (S.e j i)) (S.e j i)
  exact h1.map ((IsLocalization.Away.awayToAwayRight (S := Localization.Away (S.e i j))
    (P := Localization.Away (S.e i j * S.e i k)) (S.e i j) (S.e i k)).comp (S.φ i j))

/-- Induced triple-overlap transition homomorphism
`R(V (j, k) ∩ V (j, i)) →+* R(V (i, j) ∩ V (i, k))`. -/
def AffineGlueSpec.tripleTrans (S : AffineGlueSpec) (i j k : S.J) :
    Localization.Away (S.e j k * S.e j i) →+* Localization.Away (S.e i j * S.e i k) :=
  Localization.awayLift
    ((IsLocalization.Away.awayToAwayRight (S := Localization.Away (S.e i j))
        (P := Localization.Away (S.e i j * S.e i k)) (S.e i j) (S.e i k)).comp
      ((S.φ i j).comp (algebraMap (S.R j) (Localization.Away (S.e j i)))))
    (S.e j k * S.e j i)
    (S.tripleUnit i j k)

@[simp]
theorem AffineGlueSpec.tripleTrans_algebraMap (S : AffineGlueSpec) (i j k : S.J) (r : S.R j) :
    S.tripleTrans i j k (algebraMap (S.R j) (Localization.Away (S.e j k * S.e j i)) r) =
      IsLocalization.Away.awayToAwayRight (S := Localization.Away (S.e i j))
        (P := Localization.Away (S.e i j * S.e i k)) (S.e i j) (S.e i k)
        (S.φ i j (algebraMap (S.R j) (Localization.Away (S.e j i)) r)) :=
  IsLocalization.Away.lift_eq (S.e j k * S.e j i) (S.tripleUnit i j k) r

theorem AffineGlueSpec.tripleTrans_comp_left (S : AffineGlueSpec) (i j k : S.J) :
    (S.tripleTrans i j k).comp
      (IsLocalization.Away.awayToAwayLeft (S := Localization.Away (S.e j i))
        (P := Localization.Away (S.e j k * S.e j i)) (S.e j i) (S.e j k)) =
    (IsLocalization.Away.awayToAwayRight (S := Localization.Away (S.e i j))
        (P := Localization.Away (S.e i j * S.e i k)) (S.e i j) (S.e i k)).comp
      (S.φ i j) := by
  apply IsLocalization.ringHom_ext (M := Submonoid.powers (S.e j i))
  ext r
  simp only [RingHom.comp_apply, IsLocalization.Away.awayToAwayLeft_eq,
    S.tripleTrans_algebraMap]

/-- Assemble an `AffineGlueSpec` with its triple-overlap cocycle identity into a genuine
Mathlib `Scheme.GlueData`. -/
def AffineGlueSpec.toGlueData (S : AffineGlueSpec)
    (hcocycle : ∀ i j k : S.J, ∀ r : S.R i,
      S.tripleTrans i j k (S.tripleTrans j k i
        (S.tripleTrans k i j (algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r))) =
      algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r) :
    Scheme.GlueData.{0} where
  J := S.J
  U i := Spec (CommRingCat.of (S.R i))
  V ij := Spec (CommRingCat.of (Localization.Away (S.e ij.1 ij.2)))
  f i j := Spec.map (CommRingCat.ofHom (algebraMap (S.R i) (Localization.Away (S.e i j))))
  f_open i j := inferInstance
  f_id i := by
    let e := (IsLocalization.atUnit (S.R i) (Localization.Away (S.e i i))
      (S.e i i) (S.e_self i)).toRingEquiv
    have hEq : CommRingCat.ofHom (algebraMap (S.R i) (Localization.Away (S.e i i))) =
        e.toCommRingCatIso.hom := by
      ext x
      exact ((IsLocalization.atUnit (S.R i) (Localization.Away (S.e i i))
        (S.e i i) (S.e_self i)).commutes x).symm
    rw [hEq]
    change IsIso (Scheme.Spec.map e.toCommRingCatIso.hom.op)
    infer_instance
  t i j := Spec.map (CommRingCat.ofHom (S.φ i j))
  t_id i := by
    rw [S.φ_self i, CommRingCat.ofHom_id, Spec.map_id]
  t' i j k :=
    (specAwayPullbackIso (S.R i) (S.e i j) (S.e i k)).hom ≫
      Spec.map (CommRingCat.ofHom (S.tripleTrans i j k)) ≫
      (specAwayPullbackIso (S.R j) (S.e j k) (S.e j i)).inv
  t_fac i j k := by
    rw [Category.assoc, Category.assoc, specAwayPullbackIso_inv_snd,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      S.tripleTrans_comp_left i j k,
      CommRingCat.ofHom_comp, Spec.map_comp,
      ← Category.assoc, specAwayPullbackIso_hom_left]
  cocycle i j k := by
    have hring :
        (S.tripleTrans i j k).comp ((S.tripleTrans j k i).comp (S.tripleTrans k i j)) =
          RingHom.id (Localization.Away (S.e i j * S.e i k)) := by
      apply IsLocalization.ringHom_ext (M := Submonoid.powers (S.e i j * S.e i k))
      ext r
      exact hcocycle i j k r
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (Spec.map (CommRingCat.ofHom (S.tripleTrans j k i))),
      ← Category.assoc (Spec.map (CommRingCat.ofHom (S.tripleTrans i j k))),
      ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      hring, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp, Iso.hom_inv_id]

theorem AffineGlueSpec.t_inv_of_spec (S : AffineGlueSpec)
    (hcocycle : ∀ i j k : S.J, ∀ r : S.R i,
      S.tripleTrans i j k (S.tripleTrans j k i
        (S.tripleTrans k i j (algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r))) =
      algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r)
    (i j : S.J) :
    (S.toGlueData hcocycle).t i j ≫ (S.toGlueData hcocycle).t j i = 𝟙 _ := by
  change Spec.map (CommRingCat.ofHom (S.φ i j)) ≫ Spec.map (CommRingCat.ofHom (S.φ j i)) = 𝟙 _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, S.φ_inv i j, CommRingCat.ofHom_id, Spec.map_id]

/-- Membership of a chart point `y ∈ U_q` in the open chart `U_p` of a glued affine scheme is
exactly non-vanishing of the overlap generator `S.e q p` at `y`. -/
theorem AffineGlueSpec.mem_opensRange_ι_iff (S : AffineGlueSpec)
    (hcocycle : ∀ i j k : S.J, ∀ r : S.R i,
      S.tripleTrans i j k (S.tripleTrans j k i
        (S.tripleTrans k i j (algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r))) =
      algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r)
    (p q : S.J) (y : PrimeSpectrum (S.R q)) :
    (S.toGlueData hcocycle).ι q y ∈ ((S.toGlueData hcocycle).ι p).opensRange ↔
      S.e q p ∉ y.asIdeal := by
  let D := S.toGlueData hcocycle
  constructor
  · rintro ⟨z, hz⟩
    change D.ι p z = D.ι q y at hz
    rw [D.ι_eq_iff] at hz
    obtain ⟨w, _, hw⟩ := hz
    have hy : y ∈ Set.range (D.f q p) := by
      refine ⟨D.t p q w, ?_⟩
      change (D.t p q ≫ D.f q p) w = y
      exact hw
    change y ∈ Set.range (PrimeSpectrum.comap (algebraMap (S.R q) (Localization.Away (S.e q p)))) at hy
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (S.e q p)) (S.e q p),
      SetLike.mem_coe, PrimeSpectrum.mem_basicOpen] at hy
    exact hy
  · intro hne
    have hy : y ∈ Set.range (D.f q p) := by
      change y ∈ Set.range (PrimeSpectrum.comap (algebraMap (S.R q) (Localization.Away (S.e q p))))
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (S.e q p)) (S.e q p),
        SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
      exact hne
    obtain ⟨u, hu⟩ := hy
    refine ⟨(D.t q p ≫ D.f p q) u, ?_⟩
    change (D.t q p ≫ D.f p q ≫ D.ι p) u = D.ι q y
    rw [D.glue_condition q p]
    change D.ι q (D.f q p u) = D.ι q y
    rw [hu]

/-- The chart opens of any `Scheme.GlueData` cover the glued scheme. -/
theorem glueData_iSup_opensRange_eq_top (D : Scheme.GlueData.{0}) :
    (⨆ i : D.J, (D.ι i).opensRange) = ⊤ := by
  ext x
  constructor
  · intro _; trivial
  · intro _
    obtain ⟨i, y, rfl⟩ := D.ι_jointly_surjective x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ⟨y, rfl⟩⟩

/-- Canonical localization homomorphism lifting `Ideal.Quotient.mk I : R →+* R ⧸ I` from
`Localization.Away r` to `Localization.Away (mk I r)`. -/
def quotientAwayHom {R : Type} [CommRing R] (I : Ideal R) (r : R) :
    Localization.Away r →+* Localization.Away (Ideal.Quotient.mk I r) :=
  Localization.awayLift
    ((algebraMap (R ⧸ I) (Localization.Away (Ideal.Quotient.mk I r))).comp (Ideal.Quotient.mk I))
    r
    (IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (Ideal.Quotient.mk I r)) (Ideal.Quotient.mk I r))

@[simp]
theorem quotientAwayHom_algebraMap {R : Type} [CommRing R] (I : Ideal R) (r x : R) :
    quotientAwayHom I r (algebraMap R (Localization.Away r) x) =
      algebraMap (R ⧸ I) (Localization.Away (Ideal.Quotient.mk I r)) (Ideal.Quotient.mk I x) :=
  IsLocalization.Away.lift_eq r
    (IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (Ideal.Quotient.mk I r)) (Ideal.Quotient.mk I r))
    x

/-- Quotient an `AffineGlueSpec` by a family of ideals `I p ◁ S.R p` preserved under all
overlap transition homomorphisms. -/
def AffineGlueSpec.quotient (S : AffineGlueSpec) (I : ∀ p : S.J, Ideal (S.R p))
    (hI : ∀ p q : S.J, ∀ r ∈ I q,
      quotientAwayHom (I p) (S.e p q)
        (S.φ p q (algebraMap (S.R q) (Localization.Away (S.e q p)) r)) = 0) :
    AffineGlueSpec where
  J := S.J
  R p := S.R p ⧸ I p
  e p q := Ideal.Quotient.mk (I p) (S.e p q)
  e_self p := (S.e_self p).map (Ideal.Quotient.mk (I p))
  φ p q :=
    Localization.awayLift
      (Ideal.Quotient.lift (I q)
        ((quotientAwayHom (I p) (S.e p q)).comp
          ((S.φ p q).comp (algebraMap (S.R q) (Localization.Away (S.e q p)))))
        (hI p q))
      (Ideal.Quotient.mk (I q) (S.e q p))
      (by
        rw [Ideal.Quotient.lift_mk]
        simp only [RingHom.comp_apply]
        exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (S.e q p))
          (S.e q p)).map (S.φ p q)).map (quotientAwayHom (I p) (S.e p q)))
  φ_self p := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers (Ideal.Quotient.mk (I p) (S.e p p)))
    apply Ideal.Quotient.ringHom_ext
    ext r
    simp only [RingHom.comp_apply, RingHom.id_apply, IsLocalization.Away.lift_eq,
      Ideal.Quotient.lift_mk, S.φ_self p, quotientAwayHom_algebraMap]
  φ_inv p q := by
    have hcomp : ∀ a b : S.J,
        ((Localization.awayLift
            (Ideal.Quotient.lift (I b)
              ((quotientAwayHom (I a) (S.e a b)).comp
                ((S.φ a b).comp (algebraMap (S.R b) (Localization.Away (S.e b a)))))
              (hI a b))
            (Ideal.Quotient.mk (I b) (S.e b a))
            (by
              rw [Ideal.Quotient.lift_mk]
              simp only [RingHom.comp_apply]
              exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (S.e b a))
                (S.e b a)).map (S.φ a b)).map (quotientAwayHom (I a) (S.e a b)))).comp
          (quotientAwayHom (I b) (S.e b a))) =
        (quotientAwayHom (I a) (S.e a b)).comp (S.φ a b) := by
      intro a b
      apply IsLocalization.ringHom_ext (M := Submonoid.powers (S.e b a))
      ext r
      simp only [RingHom.comp_apply, quotientAwayHom_algebraMap,
        IsLocalization.Away.lift_eq, Ideal.Quotient.lift_mk]
    apply IsLocalization.ringHom_ext (M := Submonoid.powers (Ideal.Quotient.mk (I p) (S.e p q)))
    apply Ideal.Quotient.ringHom_ext
    ext r
    have h1 := RingHom.congr_fun (hcomp p q) (S.φ q p (algebraMap (S.R p) _ r))
    have hinv := RingHom.congr_fun (S.φ_inv p q) (algebraMap (S.R p) _ r)
    simp only [RingHom.comp_apply, RingHom.id_apply] at h1 hinv
    simp only [RingHom.comp_apply, RingHom.id_apply, IsLocalization.Away.lift_eq,
      Ideal.Quotient.lift_mk]
    rw [h1, hinv, quotientAwayHom_algebraMap]
  hunit_e p q k := by
    let T := Localization.Away (Ideal.Quotient.mk (I p) (S.e p q) *
      Ideal.Quotient.mk (I p) (S.e p k))
    let l1 := IsLocalization.Away.awayToAwayRight
      (S := Localization.Away (Ideal.Quotient.mk (I p) (S.e p q)))
      (P := T)
      (Ideal.Quotient.mk (I p) (S.e p q)) (Ideal.Quotient.mk (I p) (S.e p k))
    have hqTrip_unit :
        IsUnit (((algebraMap (S.R p ⧸ I p) T).comp (Ideal.Quotient.mk (I p)))
          (S.e p q * S.e p k)) := by
      change IsUnit (algebraMap (S.R p ⧸ I p) T (Ideal.Quotient.mk (I p) (S.e p q * S.e p k)))
      rw [map_mul]
      exact IsLocalization.Away.algebraMap_isUnit (S := T)
        (Ideal.Quotient.mk (I p) (S.e p q) * Ideal.Quotient.mk (I p) (S.e p k))
    let qTrip : Localization.Away (S.e p q * S.e p k) →+* T :=
      Localization.awayLift
        ((algebraMap (S.R p ⧸ I p) T).comp (Ideal.Quotient.mk (I p)))
        (S.e p q * S.e p k)
        hqTrip_unit
    have hcomm : l1.comp (quotientAwayHom (I p) (S.e p q)) =
        qTrip.comp (IsLocalization.Away.awayToAwayRight (S := Localization.Away (S.e p q))
          (P := Localization.Away (S.e p q * S.e p k)) (S.e p q) (S.e p k)) := by
      apply IsLocalization.ringHom_ext (M := Submonoid.powers (S.e p q))
      ext r
      change l1 (quotientAwayHom (I p) (S.e p q) (algebraMap (S.R p) _ r)) =
        qTrip (IsLocalization.Away.awayToAwayRight (S := Localization.Away (S.e p q))
          (P := Localization.Away (S.e p q * S.e p k)) (S.e p q) (S.e p k)
          (algebraMap (S.R p) _ r))
      rw [quotientAwayHom_algebraMap, IsLocalization.Away.awayToAwayRight_eq,
        IsLocalization.Away.awayToAwayRight_eq]
      exact (IsLocalization.Away.lift_eq (S.e p q * S.e p k) hqTrip_unit r).symm
    simp only [IsLocalization.Away.lift_eq, Ideal.Quotient.lift_mk, RingHom.comp_apply]
    change IsUnit (l1 (quotientAwayHom (I p) (S.e p q)
      (S.φ p q (algebraMap (S.R q) _ (S.e q k)))))
    have h := RingHom.congr_fun hcomm (S.φ p q (algebraMap (S.R q) _ (S.e q k)))
    simp only [RingHom.comp_apply] at h
    rw [h]
    exact (S.hunit_e p q k).map qTrip

theorem AffineGlueSpec.quotient_φ_algebraMap (S : AffineGlueSpec)
    (I : ∀ p : S.J, Ideal (S.R p))
    (hI : ∀ p q : S.J, ∀ r ∈ I q,
      quotientAwayHom (I p) (S.e p q)
        (S.φ p q (algebraMap (S.R q) (Localization.Away (S.e q p)) r)) = 0)
    (p q : S.J) (r : S.R q) :
    (S.quotient I hI).φ p q
        (algebraMap (S.R q ⧸ I q) (Localization.Away (Ideal.Quotient.mk (I q) (S.e q p)))
          (Ideal.Quotient.mk (I q) r)) =
      quotientAwayHom (I p) (S.e p q) (S.φ p q (algebraMap (S.R q) _ r)) := by
  dsimp only [AffineGlueSpec.quotient]
  rw [IsLocalization.Away.lift_eq, Ideal.Quotient.lift_mk]
  rfl

private theorem quotientTripleHom_unit (S : AffineGlueSpec)
    (I : ∀ p : S.J, Ideal (S.R p))
    (hI : ∀ p q : S.J, ∀ r ∈ I q,
      quotientAwayHom (I p) (S.e p q)
        (S.φ p q (algebraMap (S.R q) (Localization.Away (S.e q p)) r)) = 0)
    (a b c : S.J) :
    IsUnit (((algebraMap ((S.quotient I hI).R a)
      (Localization.Away ((S.quotient I hI).e a b * (S.quotient I hI).e a c))).comp
        (Ideal.Quotient.mk (I a))) (S.e a b * S.e a c)) := by
  change IsUnit (algebraMap ((S.quotient I hI).R a)
    (Localization.Away ((S.quotient I hI).e a b * (S.quotient I hI).e a c))
    ((Ideal.Quotient.mk (I a)) (S.e a b * S.e a c)))
  rw [map_mul]
  exact IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away ((S.quotient I hI).e a b * (S.quotient I hI).e a c))
    ((S.quotient I hI).e a b * (S.quotient I hI).e a c)

private def quotientTripleHom (S : AffineGlueSpec)
    (I : ∀ p : S.J, Ideal (S.R p))
    (hI : ∀ p q : S.J, ∀ r ∈ I q,
      quotientAwayHom (I p) (S.e p q)
        (S.φ p q (algebraMap (S.R q) (Localization.Away (S.e q p)) r)) = 0)
    (a b c : S.J) :
    Localization.Away (S.e a b * S.e a c) →+*
      Localization.Away ((S.quotient I hI).e a b * (S.quotient I hI).e a c) :=
  Localization.awayLift
    ((algebraMap ((S.quotient I hI).R a)
      (Localization.Away ((S.quotient I hI).e a b * (S.quotient I hI).e a c))).comp
        (Ideal.Quotient.mk (I a)))
    (S.e a b * S.e a c)
    (quotientTripleHom_unit S I hI a b c)

theorem AffineGlueSpec.quotient_tripleTrans_comm (S : AffineGlueSpec)
    (I : ∀ p : S.J, Ideal (S.R p))
    (hI : ∀ p q : S.J, ∀ r ∈ I q,
      quotientAwayHom (I p) (S.e p q)
        (S.φ p q (algebraMap (S.R q) (Localization.Away (S.e q p)) r)) = 0)
    (i j k : S.J) :
    ((S.quotient I hI).tripleTrans i j k).comp (quotientTripleHom S I hI j k i) =
      (quotientTripleHom S I hI i j k).comp (S.tripleTrans i j k) := by
  apply IsLocalization.ringHom_ext (M := Submonoid.powers (S.e j k * S.e j i))
  ext r
  have hsq :
      (IsLocalization.Away.awayToAwayRight
        (S := Localization.Away ((S.quotient I hI).e i j))
        (P := Localization.Away ((S.quotient I hI).e i j * (S.quotient I hI).e i k))
        ((S.quotient I hI).e i j) ((S.quotient I hI).e i k)).comp
      (quotientAwayHom (I i) (S.e i j)) =
      (quotientTripleHom S I hI i j k).comp
        (IsLocalization.Away.awayToAwayRight (S := Localization.Away (S.e i j))
          (P := Localization.Away (S.e i j * S.e i k)) (S.e i j) (S.e i k)) := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers (S.e i j))
    ext x
    dsimp only [AffineGlueSpec.quotient]
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
      IsLocalization.Away.awayToAwayRight_eq,
      quotientAwayHom_algebraMap (I i) (S.e i j) x,
      IsLocalization.Away.awayToAwayRight_eq]
    dsimp only [quotientTripleHom, Localization.awayLift, AffineGlueSpec.quotient]
    exact (IsLocalization.Away.lift_eq (S := Localization.Away (S.e i j * S.e i k))
      (S.e i j * S.e i k) (quotientTripleHom_unit S I hI i j k) x).symm
  change (S.quotient I hI).tripleTrans i j k
      (quotientTripleHom S I hI j k i
        (algebraMap (S.R j) (Localization.Away (S.e j k * S.e j i)) r)) =
    quotientTripleHom S I hI i j k (S.tripleTrans i j k
      (algebraMap (S.R j) (Localization.Away (S.e j k * S.e j i)) r))
  rw [show quotientTripleHom S I hI j k i
        (algebraMap (S.R j) (Localization.Away (S.e j k * S.e j i)) r) =
      algebraMap ((S.quotient I hI).R j)
        (Localization.Away ((S.quotient I hI).e j k * (S.quotient I hI).e j i))
        (Ideal.Quotient.mk (I j) r) from
      IsLocalization.Away.lift_eq (S := Localization.Away (S.e j k * S.e j i))
        (S.e j k * S.e j i) (quotientTripleHom_unit S I hI j k i) r]
  rw [show (S.quotient I hI).tripleTrans i j k
        (algebraMap ((S.quotient I hI).R j)
          (Localization.Away ((S.quotient I hI).e j k * (S.quotient I hI).e j i))
          (Ideal.Quotient.mk (I j) r)) =
      IsLocalization.Away.awayToAwayRight
        (S := Localization.Away ((S.quotient I hI).e i j))
        (P := Localization.Away ((S.quotient I hI).e i j * (S.quotient I hI).e i k))
        ((S.quotient I hI).e i j) ((S.quotient I hI).e i k)
        ((S.quotient I hI).φ i j
          (algebraMap ((S.quotient I hI).R j) (Localization.Away ((S.quotient I hI).e j i))
            (Ideal.Quotient.mk (I j) r))) from
      (S.quotient I hI).tripleTrans_algebraMap i j k (Ideal.Quotient.mk (I j) r)]
  rw [show (S.quotient I hI).φ i j
        (algebraMap ((S.quotient I hI).R j) (Localization.Away ((S.quotient I hI).e j i))
          (Ideal.Quotient.mk (I j) r)) =
      quotientAwayHom (I i) (S.e i j) (S.φ i j (algebraMap (S.R j) _ r)) from
      S.quotient_φ_algebraMap I hI i j r,
    S.tripleTrans_algebraMap i j k r]
  exact RingHom.congr_fun hsq (S.φ i j (algebraMap (S.R j) _ r))

theorem AffineGlueSpec.quotient_hcocycle (S : AffineGlueSpec)
    (hcocycle : ∀ i j k : S.J, ∀ r : S.R i,
      S.tripleTrans i j k (S.tripleTrans j k i
        (S.tripleTrans k i j (algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r))) =
      algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r)
    (I : ∀ p : S.J, Ideal (S.R p))
    (hI : ∀ p q : S.J, ∀ r ∈ I q,
      quotientAwayHom (I p) (S.e p q)
        (S.φ p q (algebraMap (S.R q) (Localization.Away (S.e q p)) r)) = 0)
    (i j k : (S.quotient I hI).J) (r : (S.quotient I hI).R i) :
    (S.quotient I hI).tripleTrans i j k ((S.quotient I hI).tripleTrans j k i
      ((S.quotient I hI).tripleTrans k i j
        (algebraMap ((S.quotient I hI).R i)
          (Localization.Away ((S.quotient I hI).e i j * (S.quotient I hI).e i k)) r))) =
    algebraMap ((S.quotient I hI).R i)
      (Localization.Away ((S.quotient I hI).e i j * (S.quotient I hI).e i k)) r := by
  let r' : S.R i ⧸ I i := r
  obtain ⟨r₀, hr₀⟩ := Ideal.Quotient.mk_surjective r'
  have hr : r = Ideal.Quotient.mk (I i) r₀ := hr₀.symm
  rw [hr]
  have h1 := RingHom.congr_fun (S.quotient_tripleTrans_comm I hI k i j)
    (algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r₀)
  have h2 := RingHom.congr_fun (S.quotient_tripleTrans_comm I hI j k i)
    (S.tripleTrans k i j (algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r₀))
  have h3 := RingHom.congr_fun (S.quotient_tripleTrans_comm I hI i j k)
    (S.tripleTrans j k i (S.tripleTrans k i j
      (algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r₀)))
  simp only [RingHom.comp_apply] at h1 h2 h3
  have h0 : algebraMap ((S.quotient I hI).R i)
        (Localization.Away ((S.quotient I hI).e i j * (S.quotient I hI).e i k))
        (Ideal.Quotient.mk (I i) r₀) =
      quotientTripleHom S I hI i j k
        (algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r₀) := by
    dsimp only [quotientTripleHom]
    exact (IsLocalization.Away.lift_eq (S := Localization.Away (S.e i j * S.e i k))
      (S.e i j * S.e i k) (quotientTripleHom_unit S I hI i j k) r₀).symm
  rw [h0, h1, h2, h3, hcocycle i j k r₀]

/-- Canonical morphism from the quotient glued scheme to the ambient glued scheme. -/
def AffineGlueSpec.quotientIncl (S : AffineGlueSpec)
    (hcocycle : ∀ i j k : S.J, ∀ r : S.R i,
      S.tripleTrans i j k (S.tripleTrans j k i
        (S.tripleTrans k i j (algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r))) =
      algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r)
    (I : ∀ p : S.J, Ideal (S.R p))
    (hI : ∀ p q : S.J, ∀ r ∈ I q,
      quotientAwayHom (I p) (S.e p q)
        (S.φ p q (algebraMap (S.R q) (Localization.Away (S.e q p)) r)) = 0) :
    ((S.quotient I hI).toGlueData (S.quotient_hcocycle hcocycle I hI)).glued ⟶
      (S.toGlueData hcocycle).glued := by
  let DP := S.toGlueData hcocycle
  let DQ := (S.quotient I hI).toGlueData (S.quotient_hcocycle hcocycle I hI)
  refine Multicoequalizer.desc DQ.diagram DP.glued
    (fun p => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I p))) ≫ DP.ι p) ?_
  have hcompat : ∀ (p q : S.J),
      Spec.map (CommRingCat.ofHom (algebraMap (S.R p ⧸ I p)
          (Localization.Away (Ideal.Quotient.mk (I p) (S.e p q))))) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I p))) ≫ DP.ι p =
      Spec.map (CommRingCat.ofHom ((S.quotient I hI).φ p q)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (S.R q ⧸ I q)
          (Localization.Away (Ideal.Quotient.mk (I q) (S.e q p))))) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I q))) ≫ DP.ι q := by
    intro p q
    have hl :
        Spec.map (CommRingCat.ofHom (algebraMap (S.R p ⧸ I p)
            (Localization.Away (Ideal.Quotient.mk (I p) (S.e p q))))) ≫
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I p))) =
        Spec.map (CommRingCat.ofHom (quotientAwayHom (I p) (S.e p q))) ≫ DP.f p q := by
      change Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom _) =
        Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom _)
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext r
      exact (quotientAwayHom_algebraMap (I p) (S.e p q) r).symm
    have hr :
        Spec.map (CommRingCat.ofHom ((S.quotient I hI).φ p q)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap (S.R q ⧸ I q)
            (Localization.Away (Ideal.Quotient.mk (I q) (S.e q p))))) ≫
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I q))) =
        Spec.map (CommRingCat.ofHom (quotientAwayHom (I p) (S.e p q))) ≫
          DP.t p q ≫ DP.f q p := by
      change Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom _) ≫
          Spec.map (CommRingCat.ofHom _) =
        Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom _) ≫
          Spec.map (CommRingCat.ofHom _)
      rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext r
      exact S.quotient_φ_algebraMap I hI p q r
    rw [← Category.assoc, hl, Category.assoc, ← DP.glue_condition p q,
      ← Category.assoc (DP.t p q),
      ← Category.assoc (Spec.map (CommRingCat.ofHom (quotientAwayHom (I p) (S.e p q)))),
      ← hr]
    simp only [Category.assoc]
  exact fun ⟨p, q⟩ => hcompat p q

@[reassoc (attr := simp)]
theorem AffineGlueSpec.ι_quotientIncl (S : AffineGlueSpec)
    (hcocycle : ∀ i j k : S.J, ∀ r : S.R i,
      S.tripleTrans i j k (S.tripleTrans j k i
        (S.tripleTrans k i j (algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r))) =
      algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r)
    (I : ∀ p : S.J, Ideal (S.R p))
    (hI : ∀ p q : S.J, ∀ r ∈ I q,
      quotientAwayHom (I p) (S.e p q)
        (S.φ p q (algebraMap (S.R q) (Localization.Away (S.e q p)) r)) = 0)
    (p : S.J) :
    ((S.quotient I hI).toGlueData (S.quotient_hcocycle hcocycle I hI)).ι p ≫
      S.quotientIncl hcocycle I hI =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I p))) ≫ (S.toGlueData hcocycle).ι p := by
  dsimp only [AffineGlueSpec.quotientIncl]
  exact Multicoequalizer.π_desc
    ((S.quotient I hI).toGlueData (S.quotient_hcocycle hcocycle I hI)).diagram _ _ _ p

theorem AffineGlueSpec.quotientIncl_preimage_opensRange (S : AffineGlueSpec)
    (hcocycle : ∀ i j k : S.J, ∀ r : S.R i,
      S.tripleTrans i j k (S.tripleTrans j k i
        (S.tripleTrans k i j (algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r))) =
      algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r)
    (I : ∀ p : S.J, Ideal (S.R p))
    (hI : ∀ p q : S.J, ∀ r ∈ I q,
      quotientAwayHom (I p) (S.e p q)
        (S.φ p q (algebraMap (S.R q) (Localization.Away (S.e q p)) r)) = 0)
    (p : S.J) :
    S.quotientIncl hcocycle I hI ⁻¹ᵁ ((S.toGlueData hcocycle).ι p).opensRange =
      (((S.quotient I hI).toGlueData (S.quotient_hcocycle hcocycle I hI)).ι p).opensRange := by
  let DP := S.toGlueData hcocycle
  let DQ := (S.quotient I hI).toGlueData (S.quotient_hcocycle hcocycle I hI)
  let ι := S.quotientIncl hcocycle I hI
  ext x
  obtain ⟨q, y, rfl⟩ := DQ.ι_jointly_surjective x
  change ι (DQ.ι q y) ∈ (DP.ι p).opensRange ↔ DQ.ι q y ∈ (DQ.ι p).opensRange
  have hval : ι (DQ.ι q y) =
      DP.ι q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I q))) y) := by
    change (DQ.ι q ≫ ι) y = _
    rw [S.ι_quotientIncl hcocycle I hI q]
    rfl
  rw [hval, S.mem_opensRange_ι_iff hcocycle p q,
    (S.quotient I hI).mem_opensRange_ι_iff (S.quotient_hcocycle hcocycle I hI) p q]
  rfl

/-- The canonical morphism `DQ.glued ⟶ DP.glued` of a quotient affine gluing is a genuine
`IsClosedImmersion` (checked Zariski-locally on the ambient chart cover). -/
instance AffineGlueSpec.quotientIncl_isClosedImmersion (S : AffineGlueSpec)
    (hcocycle : ∀ i j k : S.J, ∀ r : S.R i,
      S.tripleTrans i j k (S.tripleTrans j k i
        (S.tripleTrans k i j (algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r))) =
      algebraMap (S.R i) (Localization.Away (S.e i j * S.e i k)) r)
    (I : ∀ p : S.J, Ideal (S.R p))
    (hI : ∀ p q : S.J, ∀ r ∈ I q,
      quotientAwayHom (I p) (S.e p q)
        (S.φ p q (algebraMap (S.R q) (Localization.Away (S.e q p)) r)) = 0) :
    IsClosedImmersion (S.quotientIncl hcocycle I hI) := by
  let DP := S.toGlueData hcocycle
  let DQ := (S.quotient I hI).toGlueData (S.quotient_hcocycle hcocycle I hI)
  let ι := S.quotientIncl hcocycle I hI
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (fun p : S.J => (DP.ι p).opensRange)
    (glueData_iSup_opensRange_eq_top DP) fun p => ?_
  have hpre := S.quotientIncl_preimage_opensRange hcocycle I hI p
  let eSrc : DQ.U p ≅ (ι ⁻¹ᵁ (DP.ι p).opensRange).toScheme :=
    IsOpenImmersion.isoOfRangeEq (DQ.ι p) (ι ⁻¹ᵁ (DP.ι p).opensRange).ι
      (by
        change Set.range (DQ.ι p) = Set.range (ι ⁻¹ᵁ (DP.ι p).opensRange).ι
        rw [Scheme.Opens.range_ι]
        exact (congrArg (fun U : DQ.glued.Opens => (U : Set DQ.glued)) hpre).symm)
  let eTgt : DP.U p ≅ (DP.ι p).opensRange.toScheme :=
    IsOpenImmersion.isoOfRangeEq (DP.ι p) (DP.ι p).opensRange.ι
      (by
        rw [Scheme.Opens.range_ι]
        rfl)
  have hfac : eSrc.hom ≫ (ι ∣_ (DP.ι p).opensRange) ≫ eTgt.inv =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I p))) := by
    rw [← cancel_mono (DP.ι p), Category.assoc, Category.assoc,
      IsOpenImmersion.isoOfRangeEq_inv_fac, morphismRestrict_ι,
      IsOpenImmersion.isoOfRangeEq_hom_fac_assoc]
    exact S.ι_quotientIncl hcocycle I hI p
  have hEq : ι ∣_ (DP.ι p).opensRange =
      eSrc.inv ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I p))) ≫ eTgt.hom := by
    rw [← hfac]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  rw [hEq]
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I p)))) :=
    IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of (S.R p)) (I p)
  infer_instance

/-! ## 2. Standard 3-chart cover of `ℙ²_k` and isomorphism with `ProjectiveSpace k (Fin 3)` -/

/-- Explicit bijection `Fin 2 ≃ {j : Fin 3 // j ≠ i}` ordering the remaining coordinates. -/
def p2OtherIdx : ∀ i : Fin 3, Fin 2 ≃ {j : Fin 3 // j ≠ i}
  | 0 =>
    { toFun := fun | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩
      invFun := fun | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨0, h⟩ => (h rfl).elim
      left_inv := fun r => by fin_cases r <;> rfl
      right_inv := fun ⟨j, hj⟩ => by fin_cases j <;> first | exact (hj rfl).elim | rfl }
  | 1 =>
    { toFun := fun | 0 => ⟨0, by decide⟩ | 1 => ⟨2, by decide⟩
      invFun := fun | ⟨0, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨1, h⟩ => (h rfl).elim
      left_inv := fun r => by fin_cases r <;> rfl
      right_inv := fun ⟨j, hj⟩ => by fin_cases j <;> first | exact (hj rfl).elim | rfl }
  | 2 =>
    { toFun := fun | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩
      invFun := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, h⟩ => (h rfl).elim
      left_inv := fun r => by fin_cases r <;> rfl
      right_inv := fun ⟨j, hj⟩ => by fin_cases j <;> first | exact (hj rfl).elim | rfl }

/-- Dehomogenization `k[x₀, x₁, x₂] →+* k[s, t]` on the standard chart `U_i = D₊(x_i)`. -/
def dehomP2 (k : Type) [CommRing k] (i : Fin 3) :
    MvPolynomial (Fin 3) k →+* MvPolynomial (Fin 2) k :=
  (MvPolynomial.renameEquiv k (p2OtherIdx i).symm).toRingHom.comp
    (ProjectiveSpace.dehomogenize k (Fin 3) i)

@[simp]
theorem dehomP2_C (k : Type) [CommRing k] (i : Fin 3) (c : k) :
    dehomP2 k i (C c) = C c := by
  simp [dehomP2]

@[simp]
theorem dehomP2_X_self (k : Type) [CommRing k] (i : Fin 3) :
    dehomP2 k i (X i) = 1 := by
  simp [dehomP2]

@[simp]
theorem dehomP2_X_other (k : Type) [CommRing k] (i : Fin 3) (r : Fin 2) :
    dehomP2 k i (X (p2OtherIdx i r).1) = X r := by
  simp [dehomP2, ProjectiveSpace.dehomogenize_X_ne]

/-- The element `x_j / x_i` on chart `U_i`, cutting out the overlap `U_i ∩ U_j = D(baseElem i j)`. -/
def baseElem (k : Type) [CommRing k] (i j : Fin 3) : MvPolynomial (Fin 2) k :=
  dehomP2 k i (X j)

@[simp]
theorem baseElem_self (k : Type) [CommRing k] (i : Fin 3) : baseElem k i i = 1 :=
  dehomP2_X_self k i

private theorem baseElem_1_0 (k : Type) [CommRing k] : baseElem k 1 0 = X 0 := by
  rw [baseElem, show (0 : Fin 3) = (p2OtherIdx 1 0).1 from rfl, dehomP2_X_other]

theorem baseElem_ne_zero (k : Type) [Field k] (i j : Fin 3) : baseElem k i j ≠ 0 := by
  fin_cases i <;> fin_cases j
  · change baseElem k 0 0 ≠ 0; rw [baseElem_self]; exact one_ne_zero
  · change dehomP2 k 0 (X 1) ≠ 0; rw [show (1 : Fin 3) = (p2OtherIdx 0 0).1 from rfl, dehomP2_X_other]; exact X_ne_zero 0
  · change dehomP2 k 0 (X 2) ≠ 0; rw [show (2 : Fin 3) = (p2OtherIdx 0 1).1 from rfl, dehomP2_X_other]; exact X_ne_zero 1
  · change baseElem k 1 0 ≠ 0; rw [baseElem_1_0]; exact X_ne_zero 0
  · change baseElem k 1 1 ≠ 0; rw [baseElem_self]; exact one_ne_zero
  · change dehomP2 k 1 (X 2) ≠ 0; rw [show (2 : Fin 3) = (p2OtherIdx 1 1).1 from rfl, dehomP2_X_other]; exact X_ne_zero 1
  · change dehomP2 k 2 (X 0) ≠ 0; rw [show (0 : Fin 3) = (p2OtherIdx 2 0).1 from rfl, dehomP2_X_other]; exact X_ne_zero 0
  · change dehomP2 k 2 (X 1) ≠ 0; rw [show (1 : Fin 3) = (p2OtherIdx 2 1).1 from rfl, dehomP2_X_other]; exact X_ne_zero 1
  · change baseElem k 2 2 ≠ 0; rw [baseElem_self]; exact one_ne_zero

/-- The transition unit `u_{ij} = x_i / x_j = (baseElem i j)⁻¹` in `Localization.Away (baseElem i j)`. -/
def baseUnit (k : Type) [CommRing k] (i j : Fin 3) : Localization.Away (baseElem k i j) :=
  IsLocalization.Away.invSelf (S := Localization.Away (baseElem k i j)) (baseElem k i j)

theorem baseUnit_mul_baseElem (k : Type) [CommRing k] (i j : Fin 3) :
    baseUnit k i j * algebraMap (MvPolynomial (Fin 2) k) _ (baseElem k i j) = 1 := by
  rw [mul_comm]
  exact IsLocalization.Away.mul_invSelf (baseElem k i j)

theorem baseUnit_isUnit (k : Type) [CommRing k] (i j : Fin 3) : IsUnit (baseUnit k i j) :=
  isUnit_iff_exists_inv.mpr ⟨_, baseUnit_mul_baseElem k i j⟩

/-- Polynomial map pulling `U_j` coordinates back to `U_i ∩ U_j`:
`s_j, t_j ↦ u_{ij} * (x_l / x_i)` for `l ≠ j`. -/
def baseChartToOverlap (k : Type) [CommRing k] (i j : Fin 3) :
    MvPolynomial (Fin 2) k →+* Localization.Away (baseElem k i j) :=
  eval₂Hom ((algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j))).comp C)
    (fun r => baseUnit k i j * algebraMap (MvPolynomial (Fin 2) k) _ (baseElem k i (p2OtherIdx j r).1))

@[simp]
theorem baseChartToOverlap_C (k : Type) [CommRing k] (i j : Fin 3) (c : k) :
    baseChartToOverlap k i j (C c) = algebraMap (MvPolynomial (Fin 2) k) _ (C c) := by
  simp [baseChartToOverlap]

theorem baseChartToOverlap_dehomP2_X (k : Type) [CommRing k] (i j l : Fin 3) :
    baseChartToOverlap k i j (dehomP2 k j (X l)) =
      baseUnit k i j * algebraMap (MvPolynomial (Fin 2) k) _ (baseElem k i l) := by
  by_cases hlj : l = j
  · subst hlj
    rw [dehomP2_X_self, map_one]
    exact (baseUnit_mul_baseElem k i l).symm
  · have h := (p2OtherIdx j).apply_symm_apply ⟨l, hlj⟩
    have hl : (p2OtherIdx j ((p2OtherIdx j).symm ⟨l, hlj⟩)).1 = l := congrArg Subtype.val h
    rw [← hl, dehomP2_X_other]
    simp only [baseChartToOverlap, eval₂Hom_X']

/-- For every homogeneous polynomial `F` of degree `d`, pulling back `F_j` into `U_{ij}` multiplies
`F_i` by `u_{ij}^d`. -/
theorem baseChartToOverlap_dehomP2_homogeneous (k : Type) [CommRing k] (i j : Fin 3)
    {d : ℕ} {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous d) :
    baseChartToOverlap k i j (dehomP2 k j F) =
      baseUnit k i j ^ d * algebraMap (MvPolynomial (Fin 2) k) _ (dehomP2 k i F) := by
  have h1 : (baseChartToOverlap k i j).comp (dehomP2 k j) =
      eval₂Hom ((algebraMap (MvPolynomial (Fin 2) k) _).comp C)
        (fun l => baseUnit k i j * algebraMap (MvPolynomial (Fin 2) k) _ (baseElem k i l)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro l
      simpa only [RingHom.comp_apply, eval₂Hom_X'] using baseChartToOverlap_dehomP2_X k i j l
  have h2 : (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j))).comp
      (dehomP2 k i) =
      eval₂Hom ((algebraMap (MvPolynomial (Fin 2) k) _).comp C)
        (fun l => algebraMap (MvPolynomial (Fin 2) k) _ (baseElem k i l)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro l; simp [baseElem]
  have hL := RingHom.congr_fun h1 F
  have hR := RingHom.congr_fun h2 F
  simp only [RingHom.comp_apply] at hL hR
  rw [hL, hR]
  exact hF.eval₂_mul ((algebraMap (MvPolynomial (Fin 2) k) _).comp C)
    (fun l => algebraMap (MvPolynomial (Fin 2) k) _ (baseElem k i l)) (baseUnit k i j)

private theorem baseChartToOverlap_baseElem_unit (k : Type) [CommRing k] (i j : Fin 3) :
    IsUnit (baseChartToOverlap k i j (baseElem k j i)) := by
  change IsUnit (baseChartToOverlap k i j (dehomP2 k j (X i)))
  rw [baseChartToOverlap_dehomP2_X, baseElem_self, map_one, mul_one]
  exact baseUnit_isUnit k i j

/-- Explicit transition ring isomorphism `k[U_{ji}] →+* k[U_{ij}]`:
on `U₀ ∩ U₁`, `s₁ ↦ s₀⁻¹`, `t₁ ↦ t₀ s₀⁻¹`. -/
def baseTrans (k : Type) [CommRing k] (i j : Fin 3) :
    Localization.Away (baseElem k j i) →+* Localization.Away (baseElem k i j) :=
  Localization.awayLift (baseChartToOverlap k i j) (baseElem k j i)
    (baseChartToOverlap_baseElem_unit k i j)

@[simp]
theorem baseTrans_algebraMap (k : Type) [CommRing k] (i j : Fin 3) (p : MvPolynomial (Fin 2) k) :
    baseTrans k i j (algebraMap (MvPolynomial (Fin 2) k) _ p) = baseChartToOverlap k i j p :=
  IsLocalization.Away.lift_eq (baseElem k j i) (baseChartToOverlap_baseElem_unit k i j) p

theorem baseTrans_baseUnit (k : Type) [CommRing k] (i j : Fin 3) :
    baseTrans k i j (baseUnit k j i) =
      algebraMap (MvPolynomial (Fin 2) k) _ (baseElem k i j) := by
  have h1 : baseTrans k i j (baseUnit k j i) * baseUnit k i j = 1 := by
    have hmul := congrArg (baseTrans k i j) (baseUnit_mul_baseElem k j i)
    rw [map_mul, map_one, baseTrans_algebraMap] at hmul
    change baseTrans k i j (baseUnit k j i) * baseChartToOverlap k i j (dehomP2 k j (X i)) = 1 at hmul
    rw [baseChartToOverlap_dehomP2_X, baseElem_self, map_one, mul_one] at hmul
    exact hmul
  have h2 := baseUnit_mul_baseElem k i j
  calc baseTrans k i j (baseUnit k j i)
      = baseTrans k i j (baseUnit k j i) *
          (baseUnit k i j * algebraMap (MvPolynomial (Fin 2) k) _ (baseElem k i j)) := by
            rw [h2, mul_one]
    _ = (baseTrans k i j (baseUnit k j i) * baseUnit k i j) *
          algebraMap (MvPolynomial (Fin 2) k) _ (baseElem k i j) := by ring
    _ = algebraMap (MvPolynomial (Fin 2) k) _ (baseElem k i j) := by rw [h1, one_mul]

/-- Homogeneity transition rule under `baseTrans`: for `F` homogeneous of degree `d`,
`baseTrans i j (F_j) = u_{ij}^d * F_i`. -/
theorem baseTrans_dehomP2_homogeneous (k : Type) [CommRing k] (i j : Fin 3)
    {d : ℕ} {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous d) :
    baseTrans k i j (algebraMap (MvPolynomial (Fin 2) k) _ (dehomP2 k j F)) =
      baseUnit k i j ^ d * algebraMap (MvPolynomial (Fin 2) k) _ (dehomP2 k i F) := by
  rw [baseTrans_algebraMap]
  exact baseChartToOverlap_dehomP2_homogeneous k i j hF

/-- The standard 3-chart affine gluing specification of `ℙ²_k`. -/
abbrev p2GlueSpec (k : Type) [CommRing k] : AffineGlueSpec where
  J := Fin 3
  R _ := MvPolynomial (Fin 2) k
  e i j := baseElem k i j
  e_self i := by rw [baseElem_self]; exact isUnit_one
  φ i j := baseTrans k i j
  φ_self i := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers (baseElem k i i))
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro r
      simp only [RingHom.comp_apply, RingHom.id_apply, baseTrans_algebraMap]
      have h := baseChartToOverlap_dehomP2_X k i i (p2OtherIdx i r).1
      rw [dehomP2_X_other] at h
      have hu : baseUnit k i i = 1 := by
        have h0 := baseUnit_mul_baseElem k i i
        rw [congrArg (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i i)))
            (baseElem_self k i), map_one, mul_one] at h0
        exact h0
      rw [hu, one_mul] at h
      simpa [baseElem] using h
  φ_inv i j := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers (baseElem k i j))
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro r
      simp only [RingHom.comp_apply, RingHom.id_apply, baseTrans_algebraMap]
      have h1 := baseChartToOverlap_dehomP2_X k j i (p2OtherIdx i r).1
      rw [dehomP2_X_other] at h1
      rw [h1, map_mul, baseTrans_baseUnit, baseTrans_algebraMap]
      change algebraMap (MvPolynomial (Fin 2) k) _ (baseElem k i j) *
        baseChartToOverlap k i j (dehomP2 k j (X (p2OtherIdx i r).1)) = _
      rw [baseChartToOverlap_dehomP2_X, ← mul_assoc, mul_comm _ (baseUnit k i j),
        baseUnit_mul_baseElem, one_mul]
      simp [baseElem]
  hunit_e i j l := by
    rw [baseTrans_algebraMap]
    change IsUnit (IsLocalization.Away.awayToAwayRight
      (S := Localization.Away (baseElem k i j))
      (P := Localization.Away (baseElem k i j * baseElem k i l))
      (baseElem k i j) (baseElem k i l)
      (baseChartToOverlap k i j (dehomP2 k j (X l))))
    rw [baseChartToOverlap_dehomP2_X, map_mul]
    refine ((baseUnit_isUnit k i j).map _).mul ?_
    rw [IsLocalization.Away.awayToAwayRight_eq]
    exact IsLocalization.Away.isUnit_of_dvd (baseElem k i j * baseElem k i l) (dvd_mul_left _ _)

private theorem p2GlueSpec_tripleTrans_algebraMap (k : Type) [CommRing k]
    (i j l : Fin 3) (r : MvPolynomial (Fin 2) k) :
    ((p2GlueSpec k).tripleTrans i j l :
        Localization.Away (baseElem k j l * baseElem k j i) →+*
          Localization.Away (baseElem k i j * baseElem k i l))
      (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k j l * baseElem k j i)) r) =
    IsLocalization.Away.awayToAwayRight (S := Localization.Away (baseElem k i j))
      (P := Localization.Away (baseElem k i j * baseElem k i l)) (baseElem k i j) (baseElem k i l)
      (baseTrans k i j (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k j i)) r)) :=
  (p2GlueSpec k).tripleTrans_algebraMap i j l r

private theorem p2GlueSpec_tripleTrans_comp_left (k : Type) [CommRing k]
    (i j l : Fin 3) (x : Localization.Away (baseElem k j i)) :
    ((p2GlueSpec k).tripleTrans i j l :
        Localization.Away (baseElem k j l * baseElem k j i) →+*
          Localization.Away (baseElem k i j * baseElem k i l))
      (IsLocalization.Away.awayToAwayLeft (S := Localization.Away (baseElem k j i))
        (P := Localization.Away (baseElem k j l * baseElem k j i)) (baseElem k j i) (baseElem k j l) x) =
    IsLocalization.Away.awayToAwayRight (S := Localization.Away (baseElem k i j))
      (P := Localization.Away (baseElem k i j * baseElem k i l)) (baseElem k i j) (baseElem k i l)
      (baseTrans k i j x) :=
  RingHom.congr_fun ((p2GlueSpec k).tripleTrans_comp_left i j l) x

/-- Helper: on triple overlaps of `ℙ²_k`, `tripleTrans i j l (baseUnit j l) = baseElem i j * baseUnit i l`. -/
theorem p2_tripleTrans_baseUnit (k : Type) [CommRing k] (i j l : Fin 3) :
    ((p2GlueSpec k).tripleTrans i j l :
        Localization.Away (baseElem k j l * baseElem k j i) →+*
          Localization.Away (baseElem k i j * baseElem k i l))
      (IsLocalization.Away.awayToAwayRight
        (S := Localization.Away (baseElem k j l))
        (P := Localization.Away (baseElem k j l * baseElem k j i))
        (baseElem k j l) (baseElem k j i) (baseUnit k j l)) =
    algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j * baseElem k i l))
        (baseElem k i j) *
      IsLocalization.Away.awayToAwayLeft (S := Localization.Away (baseElem k i l))
        (P := Localization.Away (baseElem k i j * baseElem k i l))
        (baseElem k i l) (baseElem k i j) (baseUnit k i l) := by
  let t1 : Localization.Away (baseElem k j l * baseElem k j i) →+*
      Localization.Away (baseElem k i j * baseElem k i l) :=
    (p2GlueSpec k).tripleTrans i j l
  let rR := IsLocalization.Away.awayToAwayRight (S := Localization.Away (baseElem k i j))
    (P := Localization.Away (baseElem k i j * baseElem k i l)) (baseElem k i j) (baseElem k i l)
  let rL := IsLocalization.Away.awayToAwayLeft (S := Localization.Away (baseElem k i l))
    (P := Localization.Away (baseElem k i j * baseElem k i l)) (baseElem k i l) (baseElem k i j)
  let alg : MvPolynomial (Fin 2) k →+* Localization.Away (baseElem k i j * baseElem k i l) :=
    algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j * baseElem k i l))
  have hjl : t1 (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k j l * baseElem k j i))
        (baseElem k j l)) =
      rR (baseUnit k i j) * alg (baseElem k i l) := by
    dsimp only [t1]
    rw [p2GlueSpec_tripleTrans_algebraMap]
    change rR (baseTrans k i j (algebraMap (MvPolynomial (Fin 2) k) _ (dehomP2 k j (X l)))) = _
    rw [baseTrans_algebraMap, baseChartToOverlap_dehomP2_X, map_mul]
    dsimp only [rR, alg]
    rw [IsLocalization.Away.awayToAwayRight_eq]
  have hmul1 : t1 (IsLocalization.Away.awayToAwayRight (S := Localization.Away (baseElem k j l))
        (P := Localization.Away (baseElem k j l * baseElem k j i))
        (baseElem k j l) (baseElem k j i) (baseUnit k j l)) *
      (rR (baseUnit k i j) * alg (baseElem k i l)) = 1 := by
    rw [← hjl, ← map_mul]
    have h0 := congrArg (IsLocalization.Away.awayToAwayRight
      (S := Localization.Away (baseElem k j l))
      (P := Localization.Away (baseElem k j l * baseElem k j i))
      (baseElem k j l) (baseElem k j i)) (baseUnit_mul_baseElem k j l)
    rw [map_mul, map_one, IsLocalization.Away.awayToAwayRight_eq] at h0
    rw [h0, map_one]
  have hbu_j : rR (baseUnit k i j) * alg (baseElem k i j) = 1 := by
    have h0 := congrArg rR (baseUnit_mul_baseElem k i j)
    rw [map_mul, map_one] at h0
    dsimp only [rR] at h0 ⊢
    rwa [IsLocalization.Away.awayToAwayRight_eq] at h0
  have hbu_l : rL (baseUnit k i l) * alg (baseElem k i l) = 1 := by
    have h0 := congrArg rL (baseUnit_mul_baseElem k i l)
    rw [map_mul, map_one] at h0
    dsimp only [rL] at h0 ⊢
    rwa [IsLocalization.Away.awayToAwayLeft_eq] at h0
  have hinv : (alg (baseElem k i j) * rL (baseUnit k i l)) *
      (rR (baseUnit k i j) * alg (baseElem k i l)) = 1 := by
    calc (alg (baseElem k i j) * rL (baseUnit k i l)) *
          (rR (baseUnit k i j) * alg (baseElem k i l))
        = (rR (baseUnit k i j) * alg (baseElem k i j)) *
            (rL (baseUnit k i l) * alg (baseElem k i l)) := by ring
      _ = 1 := by rw [hbu_j, hbu_l, mul_one]
  calc t1 (IsLocalization.Away.awayToAwayRight (S := Localization.Away (baseElem k j l))
        (P := Localization.Away (baseElem k j l * baseElem k j i))
        (baseElem k j l) (baseElem k j i) (baseUnit k j l))
      = t1 (IsLocalization.Away.awayToAwayRight (S := Localization.Away (baseElem k j l))
          (P := Localization.Away (baseElem k j l * baseElem k j i))
          (baseElem k j l) (baseElem k j i) (baseUnit k j l)) *
        ((rR (baseUnit k i j) * alg (baseElem k i l)) *
          (alg (baseElem k i j) * rL (baseUnit k i l))) := by
            rw [mul_comm (rR (baseUnit k i j) * _), hinv, mul_one]
    _ = (t1 (IsLocalization.Away.awayToAwayRight (S := Localization.Away (baseElem k j l))
          (P := Localization.Away (baseElem k j l * baseElem k j i))
          (baseElem k j l) (baseElem k j i) (baseUnit k j l)) *
          (rR (baseUnit k i j) * alg (baseElem k i l))) *
          (alg (baseElem k i j) * rL (baseUnit k i l)) := by ring
    _ = alg (baseElem k i j) * rL (baseUnit k i l) := by
          rw [hmul1, one_mul]

private theorem p2GlueSpec_invSelf_mul (k : Type) [CommRing k]
    (a b : (p2GlueSpec k).J) :
    IsLocalization.Away.invSelf (S := Localization.Away ((p2GlueSpec k).e a b))
        ((p2GlueSpec k).e a b) *
      algebraMap ((p2GlueSpec k).R a) (Localization.Away ((p2GlueSpec k).e a b))
        ((p2GlueSpec k).e a b) = 1 := by
  rw [mul_comm]
  exact IsLocalization.Away.mul_invSelf ((p2GlueSpec k).e a b)

private theorem p2GlueSpec_φ_algebraMap_e (k : Type) [CommRing k]
    (a b c : (p2GlueSpec k).J) :
    (p2GlueSpec k).φ a b
      (algebraMap ((p2GlueSpec k).R b) (Localization.Away ((p2GlueSpec k).e b a))
        ((p2GlueSpec k).e b c)) =
    IsLocalization.Away.invSelf (S := Localization.Away ((p2GlueSpec k).e a b))
        ((p2GlueSpec k).e a b) *
      algebraMap ((p2GlueSpec k).R a) (Localization.Away ((p2GlueSpec k).e a b))
        ((p2GlueSpec k).e a c) := by
  dsimp only [p2GlueSpec]
  change baseTrans k a b (algebraMap (MvPolynomial (Fin 2) k) _ (dehomP2 k b (X c))) = _
  rw [baseTrans_algebraMap, baseChartToOverlap_dehomP2_X]
  rfl

private theorem p2GlueSpec_φ_invSelf (k : Type) [CommRing k]
    (a b : (p2GlueSpec k).J) :
    (p2GlueSpec k).φ a b
      (IsLocalization.Away.invSelf (S := Localization.Away ((p2GlueSpec k).e b a))
        ((p2GlueSpec k).e b a)) =
    algebraMap ((p2GlueSpec k).R a) (Localization.Away ((p2GlueSpec k).e a b))
      ((p2GlueSpec k).e a b) := by
  dsimp only [p2GlueSpec]
  exact baseTrans_baseUnit k a b

private theorem p2GlueSpec_φ_algebraMap_C (k : Type) [CommRing k]
    (a b : (p2GlueSpec k).J) (c : k) :
    (p2GlueSpec k).φ a b
      (algebraMap ((p2GlueSpec k).R b) (Localization.Away ((p2GlueSpec k).e b a))
        (C c : MvPolynomial (Fin 2) k)) =
    algebraMap ((p2GlueSpec k).R a) (Localization.Away ((p2GlueSpec k).e a b))
      (C c : MvPolynomial (Fin 2) k) := by
  dsimp only [p2GlueSpec]
  rw [baseTrans_algebraMap, baseChartToOverlap_C]

private theorem p2GlueSpec_ringHom_ext (k : Type) [CommRing k]
    (i : (p2GlueSpec k).J) {T : Type} [CommRing T]
    {f g : (p2GlueSpec k).R i →+* T}
    (hC : ∀ c : k, f (C c : MvPolynomial (Fin 2) k) = g (C c : MvPolynomial (Fin 2) k))
    (hX : ∀ r : Fin 2, f ((p2GlueSpec k).e i (p2OtherIdx i r).1) =
      g ((p2GlueSpec k).e i (p2OtherIdx i r).1)) :
    f = g := by
  dsimp only [p2GlueSpec] at f g hC hX
  apply MvPolynomial.ringHom_ext
  · exact hC
  · intro r
    have hXr : (X r : MvPolynomial (Fin 2) k) = baseElem k i (p2OtherIdx i r).1 := by
      simp [baseElem]
    rw [hXr]
    exact hX r

private theorem baseTrans_inv (k : Type) [CommRing k] (i j : Fin 3) :
    (baseTrans k i j).comp (baseTrans k j i) = RingHom.id _ :=
  (p2GlueSpec k).φ_inv i j

/-- Exact triple-overlap cocycle law on `ℙ²_k`: `(u_{ij} * u_{jl}) = u_{il}`. -/
theorem p2GlueSpec_hcocycle (k : Type) [CommRing k]
    (i j l : (p2GlueSpec k).J) (p : (p2GlueSpec k).R i) :
    (p2GlueSpec k).tripleTrans i j l
      ((p2GlueSpec k).tripleTrans j l i
        ((p2GlueSpec k).tripleTrans l i j
          (algebraMap ((p2GlueSpec k).R i)
            (Localization.Away ((p2GlueSpec k).e i j * (p2GlueSpec k).e i l)) p))) =
    algebraMap ((p2GlueSpec k).R i)
      (Localization.Away ((p2GlueSpec k).e i j * (p2GlueSpec k).e i l)) p := by
  let t : ∀ a b c : (p2GlueSpec k).J,
      Localization.Away ((p2GlueSpec k).e b c * (p2GlueSpec k).e b a) →+*
        Localization.Away ((p2GlueSpec k).e a b * (p2GlueSpec k).e a c) :=
    fun a b c => (p2GlueSpec k).tripleTrans a b c
  let rR : ∀ a b c : (p2GlueSpec k).J,
      Localization.Away ((p2GlueSpec k).e a b) →+*
        Localization.Away ((p2GlueSpec k).e a b * (p2GlueSpec k).e a c) :=
    fun a b c => IsLocalization.Away.awayToAwayRight
      (S := Localization.Away ((p2GlueSpec k).e a b))
      (P := Localization.Away ((p2GlueSpec k).e a b * (p2GlueSpec k).e a c))
      ((p2GlueSpec k).e a b) ((p2GlueSpec k).e a c)
  let rL : ∀ a b c : (p2GlueSpec k).J,
      Localization.Away ((p2GlueSpec k).e a c) →+*
        Localization.Away ((p2GlueSpec k).e a b * (p2GlueSpec k).e a c) :=
    fun a b c => IsLocalization.Away.awayToAwayLeft
      (S := Localization.Away ((p2GlueSpec k).e a c))
      (P := Localization.Away ((p2GlueSpec k).e a b * (p2GlueSpec k).e a c))
      ((p2GlueSpec k).e a c) ((p2GlueSpec k).e a b)
  let alg : ∀ a b c : (p2GlueSpec k).J,
      (p2GlueSpec k).R a →+* Localization.Away ((p2GlueSpec k).e a b * (p2GlueSpec k).e a c) :=
    fun a b c => algebraMap ((p2GlueSpec k).R a)
      (Localization.Away ((p2GlueSpec k).e a b * (p2GlueSpec k).e a c))
  let u : ∀ a b : (p2GlueSpec k).J, Localization.Away ((p2GlueSpec k).e a b) :=
    fun a b => IsLocalization.Away.invSelf (S := Localization.Away ((p2GlueSpec k).e a b))
      ((p2GlueSpec k).e a b)
  have hbu_r : ∀ a b c : (p2GlueSpec k).J,
      rR a b c (u a b) * alg a b c ((p2GlueSpec k).e a b) = 1 := by
    intro a b c
    have h0 := congrArg (rR a b c) (p2GlueSpec_invSelf_mul k a b)
    simp only [map_mul, map_one, rR, alg, u, IsLocalization.Away.awayToAwayRight_eq] at h0 ⊢
    exact h0
  have hbu_l : ∀ a b c : (p2GlueSpec k).J,
      rL a b c (u a c) * alg a b c ((p2GlueSpec k).e a c) = 1 := by
    intro a b c
    have h0 := congrArg (rL a b c) (p2GlueSpec_invSelf_mul k a c)
    simp only [map_mul, map_one, rL, alg, u, IsLocalization.Away.awayToAwayLeft_eq] at h0 ⊢
    exact h0
  have ht_u : ∀ a b c : (p2GlueSpec k).J,
      t a b c (rR b c a (u b c)) =
        alg a b c ((p2GlueSpec k).e a b) * rL a b c (u a c) := by
    intro a b c
    have hbc : t a b c (alg b c a ((p2GlueSpec k).e b c)) =
        rR a b c (u a b) * alg a b c ((p2GlueSpec k).e a c) := by
      dsimp only [t, alg]
      rw [(p2GlueSpec k).tripleTrans_algebraMap a b c ((p2GlueSpec k).e b c),
        p2GlueSpec_φ_algebraMap_e k a b c, map_mul]
      dsimp only [rR, u]
      rw [IsLocalization.Away.awayToAwayRight_eq]
    have hmul1 : t a b c (rR b c a (u b c)) *
        (rR a b c (u a b) * alg a b c ((p2GlueSpec k).e a c)) = 1 := by
      rw [← hbc, ← map_mul, hbu_r b c a, map_one]
    have hinv : (alg a b c ((p2GlueSpec k).e a b) * rL a b c (u a c)) *
        (rR a b c (u a b) * alg a b c ((p2GlueSpec k).e a c)) = 1 := by
      calc (alg a b c ((p2GlueSpec k).e a b) * rL a b c (u a c)) *
            (rR a b c (u a b) * alg a b c ((p2GlueSpec k).e a c))
          = (rR a b c (u a b) * alg a b c ((p2GlueSpec k).e a b)) *
              (rL a b c (u a c) * alg a b c ((p2GlueSpec k).e a c)) := by ring
        _ = 1 := by rw [hbu_r a b c, hbu_l a b c, mul_one]
    calc t a b c (rR b c a (u b c))
        = t a b c (rR b c a (u b c)) *
            ((rR a b c (u a b) * alg a b c ((p2GlueSpec k).e a c)) *
              (alg a b c ((p2GlueSpec k).e a b) * rL a b c (u a c))) := by
                rw [mul_comm (rR a b c (u a b) * _), hinv, mul_one]
      _ = (t a b c (rR b c a (u b c)) *
            (rR a b c (u a b) * alg a b c ((p2GlueSpec k).e a c))) *
            (alg a b c ((p2GlueSpec k).e a b) * rL a b c (u a c)) := by ring
      _ = alg a b c ((p2GlueSpec k).e a b) * rL a b c (u a c) := by
            rw [hmul1, one_mul]
  have htr_e : ∀ a b c d : (p2GlueSpec k).J,
      t a b c (alg b c a ((p2GlueSpec k).e b d)) =
        rR a b c (u a b) * alg a b c ((p2GlueSpec k).e a d) := by
    intro a b c d
    dsimp only [t, alg]
    rw [(p2GlueSpec k).tripleTrans_algebraMap a b c ((p2GlueSpec k).e b d),
      p2GlueSpec_φ_algebraMap_e k a b d, map_mul]
    dsimp only [rR, u]
    rw [IsLocalization.Away.awayToAwayRight_eq]
  have hgen : ∀ a : (p2GlueSpec k).J,
      t i j l (t j l i (t l i j (alg i j l ((p2GlueSpec k).e i a)))) =
        alg i j l ((p2GlueSpec k).e i a) := by
    intro a
    rw [htr_e l i j a, map_mul, map_mul, ht_u j l i, htr_e j l i a]
    simp only [map_mul]
    rw [show t i j l (rL j l i (u j i)) = rR i j l ((p2GlueSpec k).φ i j (u j i)) from
          RingHom.congr_fun ((p2GlueSpec k).tripleTrans_comp_left i j l) (u j i),
      p2GlueSpec_φ_invSelf k i j]
    dsimp only [rR]
    rw [IsLocalization.Away.awayToAwayRight_eq, ht_u i j l, htr_e i j l l, htr_e i j l a]
    calc ((rR i j l (u i j) * alg i j l ((p2GlueSpec k).e i l)) *
            alg i j l ((p2GlueSpec k).e i j)) *
          ((alg i j l ((p2GlueSpec k).e i j) * rL i j l (u i l)) *
            (rR i j l (u i j) * alg i j l ((p2GlueSpec k).e i a)))
        = (rR i j l (u i j) * alg i j l ((p2GlueSpec k).e i j)) *
            (rR i j l (u i j) * alg i j l ((p2GlueSpec k).e i j)) *
            (rL i j l (u i l) * alg i j l ((p2GlueSpec k).e i l)) *
            alg i j l ((p2GlueSpec k).e i a) := by ring
      _ = alg i j l ((p2GlueSpec k).e i a) := by
            rw [hbu_r i j l, hbu_l i j l]; ring
  have hhom :
      ((t i j l).comp ((t j l i).comp (t l i j))).comp (alg i j l) = alg i j l := by
    apply p2GlueSpec_ringHom_ext k i
    · intro c
      have hC : ∀ a b c' : (p2GlueSpec k).J,
          t a b c' (alg b c' a (C c : MvPolynomial (Fin 2) k)) =
            alg a b c' (C c : MvPolynomial (Fin 2) k) := by
        intro a b c'
        dsimp only [t, alg]
        rw [(p2GlueSpec k).tripleTrans_algebraMap a b c',
          p2GlueSpec_φ_algebraMap_C k a b c]
        dsimp only [rR]
        rw [IsLocalization.Away.awayToAwayRight_eq]
      simp only [RingHom.comp_apply, hC]
    · intro r
      simpa only [RingHom.comp_apply] using hgen (p2OtherIdx i r).1
  exact RingHom.congr_fun hhom p

/-- The glued `Scheme.GlueData` of `ℙ²_k` from the 3 standard affine charts `Spec k[s, t]`. -/
def p2Glue (k : Type) [CommRing k] : Scheme.GlueData.{0} :=
  (p2GlueSpec k).toGlueData (p2GlueSpec_hcocycle k)

/-- The base scheme `B = ℙ²_k` constructed by gluing the 3 standard affine charts `Spec k[s, t]`. -/
abbrev p2Base (k : Type) [CommRing k] : Scheme.{0} := (p2Glue k).glued

/-- Structural morphism `p2Base k ⟶ Spec k` glued from `C : k →+* k[s, t]`. -/
def p2BaseToSpec (k : Type) [CommRing k] : p2Base k ⟶ Spec (CommRingCat.of k) := by
  refine Multicoequalizer.desc (p2Glue k).diagram (Spec (CommRingCat.of k))
    (fun _ => Spec.map (CommRingCat.ofHom MvPolynomial.C)) ?_
  rintro ⟨i, j⟩
  change Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j)))) ≫
      Spec.map (CommRingCat.ofHom MvPolynomial.C) =
    Spec.map (CommRingCat.ofHom (baseTrans k i j)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k j i)))) ≫
      Spec.map (CommRingCat.ofHom MvPolynomial.C)
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext c
  simp [RingHom.comp_apply]

@[reassoc (attr := simp)]
theorem p2Glue_ι_toSpec (k : Type) [CommRing k] (i : Fin 3) :
    (p2Glue k).ι i ≫ p2BaseToSpec k = Spec.map (CommRingCat.ofHom MvPolynomial.C) := by
  dsimp only [p2BaseToSpec]
  exact Multicoequalizer.π_desc (p2Glue k).diagram _ _ _ i

/-- Ring equivalence identifying Aglib's native `coordinateRing k (Fin 3) i` with `k[s, t]`. -/
def p2CoordEquiv (k : Type) [CommRing k] (i : Fin 3) :
    ProjectiveSpace.coordinateRing k (Fin 3) i ≃+* MvPolynomial (Fin 2) k :=
  (ProjectiveSpace.coordinateRingEquivPolynomial k (Fin 3) i).trans
    (MvPolynomial.renameEquiv k (p2OtherIdx i).symm).toRingEquiv

theorem p2CoordEquiv_mk (k : Type) [CommRing k] (i : Fin 3) (n : ℕ)
    (p : MvPolynomial (Fin 3) k) (hp : p ∈ homogeneousSubmodule (Fin 3) k (n • 1)) :
    p2CoordEquiv k i (HomogeneousLocalization.Away.mk (homogeneousSubmodule (Fin 3) k)
      (isHomogeneous_X k i) n p hp) = dehomP2 k i p := by
  change (MvPolynomial.renameEquiv k (p2OtherIdx i).symm)
    (ProjectiveSpace.coordinateRingToPolynomial k (Fin 3) i
      (HomogeneousLocalization.Away.mk _ _ n p hp)) = _
  rw [ProjectiveSpace.coordinateRingToPolynomial_mk]
  rfl

theorem p2CoordEquiv_ratio (k : Type) [CommRing k] (i j : Fin 3) :
    p2CoordEquiv k i (ProjectiveSpace.coordinateRatio k (Fin 3) i j) = baseElem k i j := by
  exact p2CoordEquiv_mk k i 1 (X j) (by simpa using isHomogeneous_X k j)

/-- Bridge map from the overlap homogeneous localization `(k[x₀,x₁,x₂]_{x_i x_j})₀` to
`Localization.Away (baseElem k i j)`. -/
def p2OverlapToPoly (k : Type) [CommRing k] (i j : Fin 3) :
    ProjectiveSpace.coordinateOverlapRing k (Fin 3) i j →+*
      Localization.Away (baseElem k i j) :=
  (Localization.awayLift
    ((algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j))).comp (dehomP2 k i))
    (X i * X j)
    (by
      simp only [RingHom.comp_apply, map_mul, dehomP2_X_self, map_one, one_mul]
      exact IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (baseElem k i j)) (baseElem k i j))).comp
    (algebraMap (ProjectiveSpace.coordinateOverlapRing k (Fin 3) i j)
      (Localization.Away (X (R := k) i * X j)))

theorem p2OverlapToPoly_mk (k : Type) [CommRing k] (i j : Fin 3) (n : ℕ)
    (p : MvPolynomial (Fin 3) k) (hp : p ∈ homogeneousSubmodule (Fin 3) k (n • (1 + 1))) :
    p2OverlapToPoly k i j (HomogeneousLocalization.Away.mk (homogeneousSubmodule (Fin 3) k)
      ((isHomogeneous_X k i).mul (isHomogeneous_X k j)) n p hp) =
    algebraMap (MvPolynomial (Fin 2) k) _ (dehomP2 k i p) * baseUnit k i j ^ n := by
  have hv : ((algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j))).comp
        (dehomP2 k i)) (X i * X j) * baseUnit k i j = 1 := by
    simp only [RingHom.comp_apply, map_mul, dehomP2_X_self, map_one, one_mul]
    change algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j))
      (baseElem k i j) * baseUnit k i j = 1
    rw [mul_comm]
    exact baseUnit_mul_baseElem k i j
  change Localization.awayLift
      ((algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j))).comp (dehomP2 k i))
      (X i * X j) (isUnit_iff_exists_inv.mpr ⟨baseUnit k i j, hv⟩)
      (Localization.mk p ⟨(X i * X j) ^ n, n, rfl⟩) = _
  exact Localization.awayLift_mk
    ((algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j))).comp (dehomP2 k i))
    (X i * X j) p (baseUnit k i j) hv n

/-- Standard chart map `Spec k[s, t] ⟶ ProjectiveSpace k (Fin 3)`. -/
def p2ChartToProjectiveSpace (k : Type) [CommRing k] (i : Fin 3) :
    Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ ProjectiveSpace k (Fin 3) :=
  Spec.map (CommRingCat.ofHom (p2CoordEquiv k i).toRingHom) ≫
    Proj.awayι (homogeneousSubmodule (Fin 3) k) (X i) (isHomogeneous_X k i) Nat.zero_lt_one

/-- Glued morphism `p2Base k ⟶ ProjectiveSpace k (Fin 3)` identifying the explicit 3-chart
gluing with Aglib's native `Proj`. -/
def p2GlueToProjectiveSpace (k : Type) [CommRing k] :
    p2Base k ⟶ ProjectiveSpace k (Fin 3) := by
  refine Multicoequalizer.desc (p2Glue k).diagram (ProjectiveSpace k (Fin 3))
    (p2ChartToProjectiveSpace k) ?_
  have hcompat : ∀ (i j : Fin 3),
      Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) k)
          (Localization.Away (baseElem k i j)))) ≫ p2ChartToProjectiveSpace k i =
      Spec.map (CommRingCat.ofHom (baseTrans k i j)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) k)
          (Localization.Away (baseElem k j i)))) ≫ p2ChartToProjectiveSpace k j := by
    intro i j
    have hL : (p2OverlapToPoly k i j).comp (ProjectiveSpace.coordinateLeftToOverlap k (Fin 3) i j) =
        (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j))).comp
          (p2CoordEquiv k i).toRingHom := by
      apply RingHom.ext
      intro z
      obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
        (homogeneousSubmodule (Fin 3) k) (isHomogeneous_X k i) z
      simp only [RingHom.comp_apply, ProjectiveSpace.coordinateLeftToOverlap,
        HomogeneousLocalization.awayMap_mk]
      rw [p2OverlapToPoly_mk, map_mul, map_pow, map_mul, map_pow]
      change (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j)) (dehomP2 k i p) *
            algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j)) (baseElem k i j) ^ n) *
          baseUnit k i j ^ n =
        algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j))
          (p2CoordEquiv k i (HomogeneousLocalization.Away.mk _ _ n p hp))
      rw [p2CoordEquiv_mk, mul_assoc, ← mul_pow, mul_comm _ (baseUnit k i j),
        baseUnit_mul_baseElem, one_pow, mul_one]
    have hR : (p2OverlapToPoly k i j).comp (ProjectiveSpace.coordinateRightToOverlap k (Fin 3) i j) =
        (baseTrans k i j).comp
          ((algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k j i))).comp
            (p2CoordEquiv k j).toRingHom) := by
      apply RingHom.ext
      intro z
      obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
        (homogeneousSubmodule (Fin 3) k) (isHomogeneous_X k j) z
      have hdeg : p.IsHomogeneous n := by simpa using hp
      simp only [RingHom.comp_apply, ProjectiveSpace.coordinateRightToOverlap,
        HomogeneousLocalization.awayMap_mk]
      rw [p2OverlapToPoly_mk, map_mul, map_pow, dehomP2_X_self, one_pow, mul_one]
      change algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j)) (dehomP2 k i p) *
          baseUnit k i j ^ n =
        baseTrans k i j (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k j i))
          (p2CoordEquiv k j (HomogeneousLocalization.Away.mk _ _ n p hp)))
      rw [p2CoordEquiv_mk, baseTrans_dehomP2_homogeneous k i j hdeg, mul_comm]
    calc Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.Away (baseElem k i j)))) ≫ p2ChartToProjectiveSpace k i
        = Spec.map (CommRingCat.ofHom
            ((algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j))).comp
              (p2CoordEquiv k i).toRingHom)) ≫
            Proj.awayι (homogeneousSubmodule (Fin 3) k) (X i) (isHomogeneous_X k i) Nat.zero_lt_one := by
              rw [p2ChartToProjectiveSpace, ← Category.assoc, ← Spec.map_comp,
                ← CommRingCat.ofHom_comp]
      _ = Spec.map (CommRingCat.ofHom (p2OverlapToPoly k i j)) ≫
            Spec.map (CommRingCat.ofHom (ProjectiveSpace.coordinateLeftToOverlap k (Fin 3) i j)) ≫
            Proj.awayι (homogeneousSubmodule (Fin 3) k) (X i) (isHomogeneous_X k i) Nat.zero_lt_one := by
              rw [← hL, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
      _ = Spec.map (CommRingCat.ofHom (p2OverlapToPoly k i j)) ≫
            Proj.awayι (homogeneousSubmodule (Fin 3) k) (X i * X j)
              ((isHomogeneous_X k i).mul (isHomogeneous_X k j)) (by decide) := by
              rw [ProjectiveSpace.coordinateLeftToOverlap, Proj.SpecMap_awayMap_awayι]
      _ = Spec.map (CommRingCat.ofHom (p2OverlapToPoly k i j)) ≫
            Spec.map (CommRingCat.ofHom (ProjectiveSpace.coordinateRightToOverlap k (Fin 3) i j)) ≫
            Proj.awayι (homogeneousSubmodule (Fin 3) k) (X j) (isHomogeneous_X k j) Nat.zero_lt_one := by
              rw [ProjectiveSpace.coordinateRightToOverlap, Proj.SpecMap_awayMap_awayι]
      _ = Spec.map (CommRingCat.ofHom (baseTrans k i j)) ≫
            Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) k)
              (Localization.Away (baseElem k j i)))) ≫ p2ChartToProjectiveSpace k j := by
              rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hR,
                CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_comp, Spec.map_comp,
                Category.assoc, Category.assoc, p2ChartToProjectiveSpace]
  exact fun ⟨i, j⟩ => hcompat i j

@[reassoc (attr := simp)]
theorem p2Glue_ι_toProjectiveSpace (k : Type) [CommRing k] (i : Fin 3) :
    (p2Glue k).ι i ≫ p2GlueToProjectiveSpace k = p2ChartToProjectiveSpace k i := by
  dsimp only [p2GlueToProjectiveSpace]
  exact Multicoequalizer.π_desc (p2Glue k).diagram _ _ _ i

private theorem p2Glue_mem_opensRange_ι_iff (k : Type) [CommRing k] (i j : Fin 3)
    (y : PrimeSpectrum (MvPolynomial (Fin 2) k)) :
    (p2Glue k).ι j y ∈ ((p2Glue k).ι i).opensRange ↔ baseElem k j i ∉ y.asIdeal :=
  (p2GlueSpec k).mem_opensRange_ι_iff (p2GlueSpec_hcocycle k) i j y

theorem p2GlueToProjectiveSpace_preimage_coordinateOpen (k : Type) [CommRing k] (i : Fin 3) :
    p2GlueToProjectiveSpace k ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i =
      ((p2Glue k).ι i).opensRange := by
  ext x
  obtain ⟨j, y, rfl⟩ := (p2Glue k).ι_jointly_surjective x
  change (p2Glue k).ι j y ∈ p2GlueToProjectiveSpace k ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i ↔
    (p2Glue k).ι j y ∈ ((p2Glue k).ι i).opensRange
  rw [p2Glue_mem_opensRange_ι_iff k i j y]
  change y ∈ ((p2Glue k).ι j ≫ p2GlueToProjectiveSpace k) ⁻¹ᵁ
      ProjectiveSpace.coordinateOpen k (Fin 3) i ↔ _
  rw [p2Glue_ι_toProjectiveSpace k j, p2ChartToProjectiveSpace, Scheme.Hom.comp_preimage,
    ProjectiveSpace.coordinateChart_preimage_coordinateOpen]
  change PrimeSpectrum.comap (p2CoordEquiv k j).toRingHom y ∈
      PrimeSpectrum.basicOpen (ProjectiveSpace.coordinateRatio k (Fin 3) j i) ↔ _
  rw [PrimeSpectrum.mem_basicOpen]
  change (p2CoordEquiv k j) (ProjectiveSpace.coordinateRatio k (Fin 3) j i) ∉ y.asIdeal ↔ _
  rw [p2CoordEquiv_ratio]

/-- The glued 3-chart scheme `p2Base k` is isomorphic to Aglib's native `ProjectiveSpace k (Fin 3)`. -/
instance p2GlueToProjectiveSpace_isIso (k : Type) [CommRing k] :
    IsIso (p2GlueToProjectiveSpace k) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    (ProjectiveSpace.coordinateOpen k (Fin 3))
    (ProjectiveSpace.iSup_coordinateOpen_eq_top k (Fin 3)) fun i => ?_
  have hpre := p2GlueToProjectiveSpace_preimage_coordinateOpen k i
  let eSrc : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ≅
      (p2GlueToProjectiveSpace k ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i).toScheme :=
    IsOpenImmersion.isoOfRangeEq ((p2Glue k).ι i)
      (p2GlueToProjectiveSpace k ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i).ι
      (by
        change Set.range ((p2Glue k).ι i) =
          Set.range (p2GlueToProjectiveSpace k ⁻¹ᵁ ProjectiveSpace.coordinateOpen k (Fin 3) i).ι
        rw [Scheme.Opens.range_ι]
        exact (congrArg (fun U : (p2Base k).Opens => (U : Set (p2Base k))) hpre).symm)
  let eTgt : (ProjectiveSpace.coordinateOpen k (Fin 3) i).toScheme ≅
      Spec (CommRingCat.of (ProjectiveSpace.coordinateRing k (Fin 3) i)) :=
    Proj.basicOpenIsoSpec (homogeneousSubmodule (Fin 3) k) (X i)
      (isHomogeneous_X k i) Nat.zero_lt_one
  have hfac : eSrc.hom ≫ (p2GlueToProjectiveSpace k ∣_ ProjectiveSpace.coordinateOpen k (Fin 3) i) ≫
      eTgt.hom = Spec.map (CommRingCat.ofHom (p2CoordEquiv k i).toRingHom) := by
    rw [← cancel_mono (Proj.awayι (homogeneousSubmodule (Fin 3) k) (X i)
      (isHomogeneous_X k i) Nat.zero_lt_one)]
    have hinv : eTgt.hom ≫ Proj.awayι (homogeneousSubmodule (Fin 3) k) (X i)
        (isHomogeneous_X k i) Nat.zero_lt_one = (ProjectiveSpace.coordinateOpen k (Fin 3) i).ι := by
      change eTgt.hom ≫ eTgt.inv ≫ (ProjectiveSpace.coordinateOpen k (Fin 3) i).ι = _
      simp
    rw [Category.assoc, Category.assoc, hinv, morphismRestrict_ι,
      ← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]
    exact p2Glue_ι_toProjectiveSpace k i
  have hEq : p2GlueToProjectiveSpace k ∣_ ProjectiveSpace.coordinateOpen k (Fin 3) i =
      eSrc.inv ≫ Spec.map (CommRingCat.ofHom (p2CoordEquiv k i).toRingHom) ≫ eTgt.inv := by
    rw [← hfac]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
  change IsIso (p2GlueToProjectiveSpace k ∣_ ProjectiveSpace.coordinateOpen k (Fin 3) i)
  rw [hEq]
  have : IsIso (Spec.map (CommRingCat.ofHom (p2CoordEquiv k i).toRingHom)) := by
    change IsIso (Scheme.Spec.map (p2CoordEquiv k i).toCommRingCatIso.hom.op)
    infer_instance
  infer_instance

/-- Scheme isomorphism `p2Base k ≅ ProjectiveSpace k (Fin 3)`. -/
def p2BaseIsoProjectiveSpace (k : Type) [CommRing k] :
    p2Base k ≅ ProjectiveSpace k (Fin 3) :=
  asIso (p2GlueToProjectiveSpace k)

/-! ## 3. Global projective bundle scheme `P = ℙ_{ℙ²_k}(𝒪 ⊕ 𝒪(2m) ⊕ 𝒪(3m))` -/

/-- Base coordinate inclusion `k[s, t] →+* k[s, t, a, b]` (`X 0 ↦ X 0`, `X 1 ↦ X 1`). -/
def baseIncl (k : Type) [CommRing k] : MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 4) k :=
  eval₂Hom C (fun r => X (r.castAdd 2))

@[simp]
theorem baseIncl_C (k : Type) [CommRing k] (c : k) : baseIncl k (C c) = C c := by
  simp [baseIncl]

@[simp]
theorem baseIncl_X (k : Type) [CommRing k] (r : Fin 2) :
    baseIncl k (X r) = X (r.castAdd 2) := by
  simp [baseIncl]

/-- Fiber coordinate dehomogenization `k[X, Y, Z] →+* k[s, t, a, b]` on fiber chart `α : Fin 3`:
* `α = 0`: `X ↦ 1, Y ↦ a, Z ↦ b`
* `α = 1`: `X ↦ a, Y ↦ 1, Z ↦ b`
* `α = 2`: `X ↦ a, Y ↦ b, Z ↦ 1`. -/
def fiberDehom (k : Type) [CommRing k] (α : Fin 3) :
    MvPolynomial (Fin 3) k →+* MvPolynomial (Fin 4) k :=
  (eval₂Hom C (fun r : Fin 2 => X (r.natAdd 2))).comp (dehomP2 k α)

@[simp]
theorem fiberDehom_C (k : Type) [CommRing k] (α : Fin 3) (c : k) :
    fiberDehom k α (C c) = C c := by
  simp [fiberDehom]

@[simp]
theorem fiberDehom_X_self (k : Type) [CommRing k] (α : Fin 3) :
    fiberDehom k α (X α) = 1 := by
  simp [fiberDehom]

@[simp]
theorem fiberDehom_X_other (k : Type) [CommRing k] (α : Fin 3) (r : Fin 2) :
    fiberDehom k α (X (p2OtherIdx α r).1) = X (r.natAdd 2) := by
  simp [fiberDehom]

/-- Fiber overlap element `D_β / D_α` on fiber chart `α`. -/
def fiberElem (k : Type) [CommRing k] (α β : Fin 3) : MvPolynomial (Fin 4) k :=
  fiberDehom k α (X β)

@[simp]
theorem fiberElem_self (k : Type) [CommRing k] (α : Fin 3) : fiberElem k α α = 1 :=
  fiberDehom_X_self k α

private theorem fiberElem_0_1 (k : Type) [CommRing k] : fiberElem k 0 1 = X 2 := by
  rw [fiberElem, show (1 : Fin 3) = (p2OtherIdx 0 0).1 from rfl, fiberDehom_X_other]; rfl

private theorem fiberElem_0_2 (k : Type) [CommRing k] : fiberElem k 0 2 = X 3 := by
  rw [fiberElem, show (2 : Fin 3) = (p2OtherIdx 0 1).1 from rfl, fiberDehom_X_other]; rfl

private theorem fiberElem_1_0 (k : Type) [CommRing k] : fiberElem k 1 0 = X 2 := by
  rw [fiberElem, show (0 : Fin 3) = (p2OtherIdx 1 0).1 from rfl, fiberDehom_X_other]; rfl

private theorem fiberElem_1_2 (k : Type) [CommRing k] : fiberElem k 1 2 = X 3 := by
  rw [fiberElem, show (2 : Fin 3) = (p2OtherIdx 1 1).1 from rfl, fiberDehom_X_other]; rfl

private theorem fiberElem_2_0 (k : Type) [CommRing k] : fiberElem k 2 0 = X 2 := by
  rw [fiberElem, show (0 : Fin 3) = (p2OtherIdx 2 0).1 from rfl, fiberDehom_X_other]; rfl

private theorem fiberElem_2_1 (k : Type) [CommRing k] : fiberElem k 2 1 = X 3 := by
  rw [fiberElem, show (1 : Fin 3) = (p2OtherIdx 2 1).1 from rfl, fiberDehom_X_other]; rfl

/-- Weight exponent of the three homogeneous fiber coordinates `[X : Y : Z]` in
`ℙ_{ℙ²_k}(𝒪 ⊕ 𝒪(2m) ⊕ 𝒪(3m))`: `weightExp m = (2m, 3m, 0)`. -/
def weightExp (m : ℕ) : Fin 3 → ℕ
  | 0 => 2 * m
  | 1 => 3 * m
  | 2 => 0

/-- Overlap generator cutting out `(i, α) ∩ (j, β) = D(x_j/x_i * D_β/D_α)`. -/
def bundleElem (k : Type) [CommRing k] (p q : Fin 3 × Fin 3) : MvPolynomial (Fin 4) k :=
  baseIncl k (baseElem k p.1 q.1) * fiberElem k p.2 q.2

@[simp]
theorem bundleElem_self (k : Type) [CommRing k] (p : Fin 3 × Fin 3) : bundleElem k p p = 1 := by
  simp [bundleElem]

/-- The image of `x_j / x_i` in the overlap ring of `(i, α) ∩ (j, β)`. -/
def bE (k : Type) [CommRing k] (p q : Fin 3 × Fin 3) :
    Localization.Away (bundleElem k p q) :=
  algebraMap (MvPolynomial (Fin 4) k) (Localization.Away (bundleElem k p q))
    (baseIncl k (baseElem k p.1 q.1))

/-- The inverse unit `u_{ij} = x_i / x_j` in the overlap ring of `(i, α) ∩ (j, β)`. -/
def bU (k : Type) [CommRing k] (p q : Fin 3 × Fin 3) :
    Localization.Away (bundleElem k p q) :=
  algebraMap (MvPolynomial (Fin 4) k) (Localization.Away (bundleElem k p q))
    (fiberElem k p.2 q.2) *
    IsLocalization.Away.invSelf (S := Localization.Away (bundleElem k p q)) (bundleElem k p q)

/-- The image of `D_β / D_α` in the overlap ring of `(i, α) ∩ (j, β)`. -/
def fE (k : Type) [CommRing k] (p q : Fin 3 × Fin 3) :
    Localization.Away (bundleElem k p q) :=
  algebraMap (MvPolynomial (Fin 4) k) (Localization.Away (bundleElem k p q))
    (fiberElem k p.2 q.2)

/-- The inverse unit `D_α / D_β` in the overlap ring of `(i, α) ∩ (j, β)`. -/
def fV (k : Type) [CommRing k] (p q : Fin 3 × Fin 3) :
    Localization.Away (bundleElem k p q) :=
  algebraMap (MvPolynomial (Fin 4) k) (Localization.Away (bundleElem k p q))
    (baseIncl k (baseElem k p.1 q.1)) *
    IsLocalization.Away.invSelf (S := Localization.Away (bundleElem k p q)) (bundleElem k p q)

theorem bU_mul_bE (k : Type) [CommRing k] (p q : Fin 3 × Fin 3) :
    bU k p q * bE k p q = 1 := by
  let alg : MvPolynomial (Fin 4) k →+* Localization.Away (bundleElem k p q) :=
    algebraMap (MvPolynomial (Fin 4) k) (Localization.Away (bundleElem k p q))
  change (alg (fiberElem k p.2 q.2) *
      IsLocalization.Away.invSelf (S := Localization.Away (bundleElem k p q)) (bundleElem k p q)) *
    alg (baseIncl k (baseElem k p.1 q.1)) = 1
  calc (alg (fiberElem k p.2 q.2) *
          IsLocalization.Away.invSelf (S := Localization.Away (bundleElem k p q)) (bundleElem k p q)) *
        alg (baseIncl k (baseElem k p.1 q.1))
      = alg (baseIncl k (baseElem k p.1 q.1) * fiberElem k p.2 q.2) *
          IsLocalization.Away.invSelf (S := Localization.Away (bundleElem k p q)) (bundleElem k p q) := by
          rw [map_mul]; ring
    _ = alg (bundleElem k p q) *
          IsLocalization.Away.invSelf (S := Localization.Away (bundleElem k p q)) (bundleElem k p q) := rfl
    _ = 1 := IsLocalization.Away.mul_invSelf (bundleElem k p q)

theorem fV_mul_fE (k : Type) [CommRing k] (p q : Fin 3 × Fin 3) :
    fV k p q * fE k p q = 1 := by
  let alg : MvPolynomial (Fin 4) k →+* Localization.Away (bundleElem k p q) :=
    algebraMap (MvPolynomial (Fin 4) k) (Localization.Away (bundleElem k p q))
  change (alg (baseIncl k (baseElem k p.1 q.1)) *
      IsLocalization.Away.invSelf (S := Localization.Away (bundleElem k p q)) (bundleElem k p q)) *
    alg (fiberElem k p.2 q.2) = 1
  calc (alg (baseIncl k (baseElem k p.1 q.1)) *
          IsLocalization.Away.invSelf (S := Localization.Away (bundleElem k p q)) (bundleElem k p q)) *
        alg (fiberElem k p.2 q.2)
      = alg (baseIncl k (baseElem k p.1 q.1) * fiberElem k p.2 q.2) *
          IsLocalization.Away.invSelf (S := Localization.Away (bundleElem k p q)) (bundleElem k p q) := by
          rw [map_mul]; ring
    _ = alg (bundleElem k p q) *
          IsLocalization.Away.invSelf (S := Localization.Away (bundleElem k p q)) (bundleElem k p q) := rfl
    _ = 1 := IsLocalization.Away.mul_invSelf (bundleElem k p q)

theorem bU_isUnit (k : Type) [CommRing k] (p q : Fin 3 × Fin 3) : IsUnit (bU k p q) :=
  isUnit_iff_exists_inv.mpr ⟨_, bU_mul_bE k p q⟩

theorem bE_isUnit (k : Type) [CommRing k] (p q : Fin 3 × Fin 3) : IsUnit (bE k p q) :=
  isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm]; exact bU_mul_bE k p q⟩

theorem fV_isUnit (k : Type) [CommRing k] (p q : Fin 3 × Fin 3) : IsUnit (fV k p q) :=
  isUnit_iff_exists_inv.mpr ⟨_, fV_mul_fE k p q⟩

theorem fE_isUnit (k : Type) [CommRing k] (p q : Fin 3 × Fin 3) : IsUnit (fE k p q) :=
  isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm]; exact fV_mul_fE k p q⟩

/-- Polynomial map pulling chart `q = (j, β)` coordinates back to overlap `(i, α) ∩ (j, β)`
under the weighted scaling `(X_j, Y_j, Z_j) = (u_{ij}^{2m} X_i, u_{ij}^{3m} Y_i, Z_i)`. -/
def bundleChartToOverlap (k : Type) [CommRing k] (m : ℕ) (p q : Fin 3 × Fin 3) :
    MvPolynomial (Fin 4) k →+* Localization.Away (bundleElem k p q) :=
  eval₂Hom ((algebraMap (MvPolynomial (Fin 4) k) (Localization.Away (bundleElem k p q))).comp C)
    (fun idx : Fin 4 =>
      match idx with
      | 0 => bU k p q * algebraMap (MvPolynomial (Fin 4) k) _ (baseIncl k (baseElem k p.1 (p2OtherIdx q.1 0).1))
      | 1 => bU k p q * algebraMap (MvPolynomial (Fin 4) k) _ (baseIncl k (baseElem k p.1 (p2OtherIdx q.1 1).1))
      | 2 => bE k p q ^ weightExp m q.2 * bU k p q ^ weightExp m (p2OtherIdx q.2 0).1 *
               fV k p q * algebraMap (MvPolynomial (Fin 4) k) _ (fiberElem k p.2 (p2OtherIdx q.2 0).1)
      | 3 => bE k p q ^ weightExp m q.2 * bU k p q ^ weightExp m (p2OtherIdx q.2 1).1 *
               fV k p q * algebraMap (MvPolynomial (Fin 4) k) _ (fiberElem k p.2 (p2OtherIdx q.2 1).1))

@[simp]
theorem bundleChartToOverlap_C (k : Type) [CommRing k] (m : ℕ) (p q : Fin 3 × Fin 3) (c : k) :
    bundleChartToOverlap k m p q (C c) = algebraMap (MvPolynomial (Fin 4) k) _ (C c) := by
  simp [bundleChartToOverlap]

theorem bundleChartToOverlap_baseIncl_dehomP2_X (k : Type) [CommRing k] (m : ℕ)
    (p q : Fin 3 × Fin 3) (l : Fin 3) :
    bundleChartToOverlap k m p q (baseIncl k (dehomP2 k q.1 (X l))) =
      bU k p q * algebraMap (MvPolynomial (Fin 4) k) _ (baseIncl k (baseElem k p.1 l)) := by
  by_cases hl : l = q.1
  · subst hl
    rw [dehomP2_X_self, map_one, map_one]
    exact (bU_mul_bE k p q).symm
  · have h := (p2OtherIdx q.1).apply_symm_apply ⟨l, hl⟩
    have hl' : (p2OtherIdx q.1 ((p2OtherIdx q.1).symm ⟨l, hl⟩)).1 = l := congrArg Subtype.val h
    rw [← hl', dehomP2_X_other, baseIncl_X]
    clear h hl'
    generalize (p2OtherIdx q.1).symm ⟨l, hl⟩ = r
    fin_cases r
    · exact eval₂Hom_X' _ _ (0 : Fin 4)
    · exact eval₂Hom_X' _ _ (1 : Fin 4)

theorem bundleChartToOverlap_baseIncl_dehomP2_homogeneous (k : Type) [CommRing k] (m : ℕ)
    (p q : Fin 3 × Fin 3) {d : ℕ} {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous d) :
    bundleChartToOverlap k m p q (baseIncl k (dehomP2 k q.1 F)) =
      bU k p q ^ d * algebraMap (MvPolynomial (Fin 4) k) _ (baseIncl k (dehomP2 k p.1 F)) := by
  have h1 : (bundleChartToOverlap k m p q).comp ((baseIncl k).comp (dehomP2 k q.1)) =
      eval₂Hom ((algebraMap (MvPolynomial (Fin 4) k) _).comp C)
        (fun l => bU k p q * algebraMap (MvPolynomial (Fin 4) k) _ (baseIncl k (baseElem k p.1 l))) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro l
      simpa only [RingHom.comp_apply, eval₂Hom_X'] using
        bundleChartToOverlap_baseIncl_dehomP2_X k m p q l
  have h2 : (algebraMap (MvPolynomial (Fin 4) k) (Localization.Away (bundleElem k p q))).comp
      ((baseIncl k).comp (dehomP2 k p.1)) =
      eval₂Hom ((algebraMap (MvPolynomial (Fin 4) k) _).comp C)
        (fun l => algebraMap (MvPolynomial (Fin 4) k) _ (baseIncl k (baseElem k p.1 l))) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro l; simp [baseElem]
  have hL := RingHom.congr_fun h1 F
  have hR := RingHom.congr_fun h2 F
  simp only [RingHom.comp_apply] at hL hR
  rw [hL, hR]
  exact hF.eval₂_mul ((algebraMap (MvPolynomial (Fin 4) k) _).comp C)
    (fun l => algebraMap (MvPolynomial (Fin 4) k) _ (baseIncl k (baseElem k p.1 l))) (bU k p q)

theorem bundleChartToOverlap_fiberElem (k : Type) [CommRing k] (m : ℕ)
    (p q : Fin 3 × Fin 3) (l : Fin 3) :
    bundleChartToOverlap k m p q (fiberElem k q.2 l) =
      bE k p q ^ weightExp m q.2 * bU k p q ^ weightExp m l *
        fV k p q * algebraMap (MvPolynomial (Fin 4) k) _ (fiberElem k p.2 l) := by
  by_cases hl : l = q.2
  · subst hl
    rw [fiberElem_self, map_one]
    have hbu : bE k p q ^ weightExp m q.2 * bU k p q ^ weightExp m q.2 = 1 := by
      rw [← mul_pow, mul_comm, bU_mul_bE, one_pow]
    rw [hbu, one_mul]
    exact (fV_mul_fE k p q).symm
  · have h := (p2OtherIdx q.2).apply_symm_apply ⟨l, hl⟩
    have hl' : (p2OtherIdx q.2 ((p2OtherIdx q.2).symm ⟨l, hl⟩)).1 = l := congrArg Subtype.val h
    change bundleChartToOverlap k m p q (fiberDehom k q.2 (X l)) = _
    rw [← hl', fiberDehom_X_other]
    clear h hl'
    generalize (p2OtherIdx q.2).symm ⟨l, hl⟩ = r
    fin_cases r
    · exact eval₂Hom_X' _ _ (2 : Fin 4)
    · exact eval₂Hom_X' _ _ (3 : Fin 4)

theorem bundleChartToOverlap_bundleElem_unit (k : Type) [CommRing k] (m : ℕ)
    (p q : Fin 3 × Fin 3) :
    IsUnit (bundleChartToOverlap k m p q (bundleElem k q p)) := by
  have hdef : bundleElem k q p = baseIncl k (baseElem k q.1 p.1) * fiberElem k q.2 p.2 := rfl
  rw [hdef, map_mul]
  refine IsUnit.mul ?_ ?_
  · change IsUnit (bundleChartToOverlap k m p q (baseIncl k (dehomP2 k q.1 (X p.1))))
    rw [bundleChartToOverlap_baseIncl_dehomP2_X, baseElem_self, map_one, map_one, mul_one]
    exact bU_isUnit k p q
  · rw [bundleChartToOverlap_fiberElem, fiberElem_self, map_one, mul_one]
    exact (((bE_isUnit k p q).pow _).mul ((bU_isUnit k p q).pow _)).mul (fV_isUnit k p q)

/-- Explicit transition ring homomorphism on the 9-chart cover of `ℙ_{ℙ²_k}(𝒪 ⊕ 𝒪(2m) ⊕ 𝒪(3m))`. -/
def bundleTrans (k : Type) [CommRing k] (m : ℕ) (p q : Fin 3 × Fin 3) :
    Localization.Away (bundleElem k q p) →+* Localization.Away (bundleElem k p q) :=
  Localization.awayLift (bundleChartToOverlap k m p q) (bundleElem k q p)
    (bundleChartToOverlap_bundleElem_unit k m p q)

@[simp]
theorem bundleTrans_algebraMap (k : Type) [CommRing k] (m : ℕ) (p q : Fin 3 × Fin 3)
    (f : MvPolynomial (Fin 4) k) :
    bundleTrans k m p q (algebraMap (MvPolynomial (Fin 4) k) _ f) =
      bundleChartToOverlap k m p q f :=
  IsLocalization.Away.lift_eq (bundleElem k q p) (bundleChartToOverlap_bundleElem_unit k m p q) f

theorem bundleTrans_bE (k : Type) [CommRing k] (m : ℕ) (p q : Fin 3 × Fin 3) :
    bundleTrans k m p q (bE k q p) = bU k p q := by
  change bundleTrans k m p q (algebraMap _ _ (baseIncl k (dehomP2 k q.1 (X p.1)))) = _
  rw [bundleTrans_algebraMap, bundleChartToOverlap_baseIncl_dehomP2_X, baseElem_self,
    map_one, map_one, mul_one]

theorem bundleTrans_bU (k : Type) [CommRing k] (m : ℕ) (p q : Fin 3 × Fin 3) :
    bundleTrans k m p q (bU k q p) = bE k p q := by
  have h1 := congrArg (bundleTrans k m p q) (bU_mul_bE k q p)
  rw [map_mul, map_one, bundleTrans_bE] at h1
  calc bundleTrans k m p q (bU k q p)
      = bundleTrans k m p q (bU k q p) * (bU k p q * bE k p q) := by rw [bU_mul_bE, mul_one]
    _ = (bundleTrans k m p q (bU k q p) * bU k p q) * bE k p q := by ring
    _ = bE k p q := by rw [h1, one_mul]

theorem bundleTrans_fE (k : Type) [CommRing k] (m : ℕ) (p q : Fin 3 × Fin 3) :
    bundleTrans k m p q (fE k q p) =
      bE k p q ^ weightExp m q.2 * bU k p q ^ weightExp m p.2 * fV k p q := by
  change bundleTrans k m p q (algebraMap _ _ (fiberElem k q.2 p.2)) = _
  rw [bundleTrans_algebraMap, bundleChartToOverlap_fiberElem, fiberElem_self, map_one, mul_one]

theorem bundleTrans_fV (k : Type) [CommRing k] (m : ℕ) (p q : Fin 3 × Fin 3) :
    bundleTrans k m p q (fV k q p) =
      bU k p q ^ weightExp m q.2 * bE k p q ^ weightExp m p.2 * fE k p q := by
  have h1 := congrArg (bundleTrans k m p q) (fV_mul_fE k q p)
  rw [map_mul, map_one, bundleTrans_fE] at h1
  have hinv : (bU k p q ^ weightExp m q.2 * bE k p q ^ weightExp m p.2 * fE k p q) *
      (bE k p q ^ weightExp m q.2 * bU k p q ^ weightExp m p.2 * fV k p q) = 1 := by
    have hq : bU k p q ^ weightExp m q.2 * bE k p q ^ weightExp m q.2 = 1 := by
      rw [← mul_pow, bU_mul_bE, one_pow]
    have hp : bU k p q ^ weightExp m p.2 * bE k p q ^ weightExp m p.2 = 1 := by
      rw [← mul_pow, bU_mul_bE, one_pow]
    have hf : fV k p q * fE k p q = 1 := fV_mul_fE k p q
    calc (bU k p q ^ weightExp m q.2 * bE k p q ^ weightExp m p.2 * fE k p q) *
          (bE k p q ^ weightExp m q.2 * bU k p q ^ weightExp m p.2 * fV k p q)
        = (bU k p q ^ weightExp m q.2 * bE k p q ^ weightExp m q.2) *
            (bU k p q ^ weightExp m p.2 * bE k p q ^ weightExp m p.2) *
            (fV k p q * fE k p q) := by ring
      _ = 1 := by rw [hq, hp, hf]; ring
  calc bundleTrans k m p q (fV k q p)
      = bundleTrans k m p q (fV k q p) *
          ((bE k p q ^ weightExp m q.2 * bU k p q ^ weightExp m p.2 * fV k p q) *
            (bU k p q ^ weightExp m q.2 * bE k p q ^ weightExp m p.2 * fE k p q)) := by
              rw [mul_comm (bE k p q ^ _ * _ * _), hinv, mul_one]
    _ = (bundleTrans k m p q (fV k q p) *
          (bE k p q ^ weightExp m q.2 * bU k p q ^ weightExp m p.2 * fV k p q)) *
          (bU k p q ^ weightExp m q.2 * bE k p q ^ weightExp m p.2 * fE k p q) := by ring
    _ = bU k p q ^ weightExp m q.2 * bE k p q ^ weightExp m p.2 * fE k p q := by
          rw [h1, one_mul]

private theorem bundleGlueSpec_φ_self (k : Type) [CommRing k] (m : ℕ) (p : Fin 3 × Fin 3) :
    bundleTrans k m p p = RingHom.id _ := by
  have hbE : bE k p p = 1 := by
    change algebraMap (MvPolynomial (Fin 4) k) (Localization.Away (bundleElem k p p))
      (baseIncl k (baseElem k p.1 p.1)) = 1
    rw [baseElem_self, map_one, map_one]
  have hbU : bU k p p = 1 := by
    have h := bU_mul_bE k p p
    rw [hbE, mul_one] at h
    exact h
  have hfE : fE k p p = 1 := by
    change algebraMap (MvPolynomial (Fin 4) k) (Localization.Away (bundleElem k p p))
      (fiberElem k p.2 p.2) = 1
    rw [fiberElem_self, map_one]
  have hfV : fV k p p = 1 := by
    have h := fV_mul_fE k p p
    rw [hfE, mul_one] at h
    exact h
  apply IsLocalization.ringHom_ext (M := Submonoid.powers (bundleElem k p p))
  apply MvPolynomial.ringHom_ext
  · intro c
    change bundleTrans k m p p (algebraMap (MvPolynomial (Fin 4) k) _ (C c)) = _
    rw [bundleTrans_algebraMap, bundleChartToOverlap_C]
    rfl
  · intro idx
    change bundleTrans k m p p (algebraMap (MvPolynomial (Fin 4) k) _ (X idx)) =
      algebraMap (MvPolynomial (Fin 4) k) _ (X idx)
    rw [bundleTrans_algebraMap]
    fin_cases idx
    · change bundleChartToOverlap k m p p (X 0) = algebraMap (MvPolynomial (Fin 4) k) _ (X 0)
      have h0 : (X 0 : MvPolynomial (Fin 4) k) = baseIncl k (baseElem k p.1 (p2OtherIdx p.1 0).1) := by
        rw [baseElem, dehomP2_X_other, baseIncl_X]; rfl
      rw [h0]
      change bundleChartToOverlap k m p p (baseIncl k (dehomP2 k p.1 (X (p2OtherIdx p.1 0).1))) = _
      rw [bundleChartToOverlap_baseIncl_dehomP2_X, hbU, one_mul]
    · change bundleChartToOverlap k m p p (X 1) = algebraMap (MvPolynomial (Fin 4) k) _ (X 1)
      have h1 : (X 1 : MvPolynomial (Fin 4) k) = baseIncl k (baseElem k p.1 (p2OtherIdx p.1 1).1) := by
        rw [baseElem, dehomP2_X_other, baseIncl_X]; rfl
      rw [h1]
      change bundleChartToOverlap k m p p (baseIncl k (dehomP2 k p.1 (X (p2OtherIdx p.1 1).1))) = _
      rw [bundleChartToOverlap_baseIncl_dehomP2_X, hbU, one_mul]
    · change bundleChartToOverlap k m p p (X 2) = algebraMap (MvPolynomial (Fin 4) k) _ (X 2)
      have h2 : (X 2 : MvPolynomial (Fin 4) k) = fiberElem k p.2 (p2OtherIdx p.2 0).1 := by
        rw [fiberElem, fiberDehom_X_other]; rfl
      rw [h2, bundleChartToOverlap_fiberElem, hbE, hbU, hfV,
        one_pow, one_pow, one_mul, one_mul, one_mul]
    · change bundleChartToOverlap k m p p (X 3) = algebraMap (MvPolynomial (Fin 4) k) _ (X 3)
      have h3 : (X 3 : MvPolynomial (Fin 4) k) = fiberElem k p.2 (p2OtherIdx p.2 1).1 := by
        rw [fiberElem, fiberDehom_X_other]; rfl
      rw [h3, bundleChartToOverlap_fiberElem, hbE, hbU, hfV,
        one_pow, one_pow, one_mul, one_mul, one_mul]

private theorem bundleGlueSpec_φ_inv (k : Type) [CommRing k] (m : ℕ) (p q : Fin 3 × Fin 3) :
    (bundleTrans k m p q).comp (bundleTrans k m q p) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (M := Submonoid.powers (bundleElem k p q))
  apply MvPolynomial.ringHom_ext
  · intro c
    change bundleTrans k m p q (bundleTrans k m q p (algebraMap (MvPolynomial (Fin 4) k) _ (C c))) = _
    rw [bundleTrans_algebraMap, bundleChartToOverlap_C, bundleTrans_algebraMap, bundleChartToOverlap_C]
    rfl
  · intro idx
    have hbase_step : ∀ l : Fin 3,
        bundleTrans k m p q (bundleTrans k m q p (algebraMap (MvPolynomial (Fin 4) k) _
            (baseIncl k (baseElem k p.1 l)))) =
          algebraMap (MvPolynomial (Fin 4) k) _ (baseIncl k (baseElem k p.1 l)) := by
      intro l
      change bundleTrans k m p q (bundleTrans k m q p (algebraMap (MvPolynomial (Fin 4) k) _
          (baseIncl k (dehomP2 k p.1 (X l))))) = _
      rw [bundleTrans_algebraMap, bundleChartToOverlap_baseIncl_dehomP2_X, map_mul,
        bundleTrans_bU, bundleTrans_algebraMap]
      change bE k p q * bundleChartToOverlap k m p q (baseIncl k (dehomP2 k q.1 (X l))) = _
      rw [bundleChartToOverlap_baseIncl_dehomP2_X, ← mul_assoc, mul_comm (bE k p q),
        bU_mul_bE, one_mul]
    have hfiber_step : ∀ l : Fin 3,
        bundleTrans k m p q (bundleTrans k m q p (algebraMap (MvPolynomial (Fin 4) k) _
            (fiberElem k p.2 l))) =
          algebraMap (MvPolynomial (Fin 4) k) _ (fiberElem k p.2 l) := by
      intro l
      rw [bundleTrans_algebraMap, bundleChartToOverlap_fiberElem]
      simp only [map_mul, map_pow]
      rw [bundleTrans_bE, bundleTrans_bU, bundleTrans_fV, bundleTrans_algebraMap,
        bundleChartToOverlap_fiberElem]
      have h1 : bU k p q ^ weightExp m p.2 * bE k p q ^ weightExp m p.2 = 1 := by
        rw [← mul_pow, bU_mul_bE, one_pow]
      have h2 : bU k p q ^ weightExp m q.2 * bE k p q ^ weightExp m q.2 = 1 := by
        rw [← mul_pow, bU_mul_bE, one_pow]
      have h3 : bU k p q ^ weightExp m l * bE k p q ^ weightExp m l = 1 := by
        rw [← mul_pow, bU_mul_bE, one_pow]
      have h4 : fV k p q * fE k p q = 1 := fV_mul_fE k p q
      calc bU k p q ^ weightExp m p.2 * bE k p q ^ weightExp m l *
            (bU k p q ^ weightExp m q.2 * bE k p q ^ weightExp m p.2 * fE k p q) *
            (bE k p q ^ weightExp m q.2 * bU k p q ^ weightExp m l * fV k p q *
              algebraMap (MvPolynomial (Fin 4) k) _ (fiberElem k p.2 l))
          = (bU k p q ^ weightExp m p.2 * bE k p q ^ weightExp m p.2) *
              (bU k p q ^ weightExp m q.2 * bE k p q ^ weightExp m q.2) *
              (bU k p q ^ weightExp m l * bE k p q ^ weightExp m l) *
              (fV k p q * fE k p q) *
              algebraMap (MvPolynomial (Fin 4) k) _ (fiberElem k p.2 l) := by ring
        _ = algebraMap (MvPolynomial (Fin 4) k) _ (fiberElem k p.2 l) := by rw [h1, h2, h3, h4]; ring
    change bundleTrans k m p q (bundleTrans k m q p (algebraMap (MvPolynomial (Fin 4) k) _ (X idx))) =
      algebraMap (MvPolynomial (Fin 4) k) _ (X idx)
    fin_cases idx
    · change bundleTrans k m p q (bundleTrans k m q p (algebraMap (MvPolynomial (Fin 4) k) _ (X 0))) =
        algebraMap (MvPolynomial (Fin 4) k) _ (X 0)
      rw [show (X 0 : MvPolynomial (Fin 4) k) = baseIncl k (baseElem k p.1 (p2OtherIdx p.1 0).1) by
            rw [baseElem, dehomP2_X_other, baseIncl_X]; rfl]
      exact hbase_step (p2OtherIdx p.1 0).1
    · change bundleTrans k m p q (bundleTrans k m q p (algebraMap (MvPolynomial (Fin 4) k) _ (X 1))) =
        algebraMap (MvPolynomial (Fin 4) k) _ (X 1)
      rw [show (X 1 : MvPolynomial (Fin 4) k) = baseIncl k (baseElem k p.1 (p2OtherIdx p.1 1).1) by
            rw [baseElem, dehomP2_X_other, baseIncl_X]; rfl]
      exact hbase_step (p2OtherIdx p.1 1).1
    · change bundleTrans k m p q (bundleTrans k m q p (algebraMap (MvPolynomial (Fin 4) k) _ (X 2))) =
        algebraMap (MvPolynomial (Fin 4) k) _ (X 2)
      rw [show (X 2 : MvPolynomial (Fin 4) k) = fiberElem k p.2 (p2OtherIdx p.2 0).1 by
            rw [fiberElem, fiberDehom_X_other]; rfl]
      exact hfiber_step (p2OtherIdx p.2 0).1
    · change bundleTrans k m p q (bundleTrans k m q p (algebraMap (MvPolynomial (Fin 4) k) _ (X 3))) =
        algebraMap (MvPolynomial (Fin 4) k) _ (X 3)
      rw [show (X 3 : MvPolynomial (Fin 4) k) = fiberElem k p.2 (p2OtherIdx p.2 1).1 by
            rw [fiberElem, fiberDehom_X_other]; rfl]
      exact hfiber_step (p2OtherIdx p.2 1).1

private theorem bundleGlueSpec_hunit_e (k : Type) [CommRing k] (m : ℕ)
    (p q r : Fin 3 × Fin 3) :
    IsUnit
      (IsLocalization.Away.awayToAwayRight
        (S := Localization.Away (bundleElem k p q))
        (P := Localization.Away (bundleElem k p q * bundleElem k p r))
        (bundleElem k p q) (bundleElem k p r)
        (bundleTrans k m p q (algebraMap (MvPolynomial (Fin 4) k)
          (Localization.Away (bundleElem k q p)) (bundleElem k q r)))) := by
  let rR := IsLocalization.Away.awayToAwayRight
    (S := Localization.Away (bundleElem k p q))
    (P := Localization.Away (bundleElem k p q * bundleElem k p r))
    (bundleElem k p q) (bundleElem k p r)
  rw [bundleTrans_algebraMap]
  have hdef : bundleElem k q r = baseIncl k (baseElem k q.1 r.1) * fiberElem k q.2 r.2 := rfl
  rw [hdef, map_mul, map_mul]
  refine IsUnit.mul ?_ ?_
  · change IsUnit (rR (bundleChartToOverlap k m p q (baseIncl k (dehomP2 k q.1 (X r.1)))))
    rw [bundleChartToOverlap_baseIncl_dehomP2_X, map_mul]
    refine ((bU_isUnit k p q).map rR).mul ?_
    rw [IsLocalization.Away.awayToAwayRight_eq]
    have hdvd : baseIncl k (baseElem k p.1 r.1) ∣ bundleElem k p q * bundleElem k p r :=
      dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    exact IsLocalization.Away.isUnit_of_dvd
      (S := Localization.Away (bundleElem k p q * bundleElem k p r))
      (bundleElem k p q * bundleElem k p r) hdvd
  · rw [bundleChartToOverlap_fiberElem]
    simp only [map_mul, map_pow]
    refine (((((bE_isUnit k p q).map rR).pow _).mul (((bU_isUnit k p q).map rR).pow _)).mul
      ((fV_isUnit k p q).map rR)).mul ?_
    rw [IsLocalization.Away.awayToAwayRight_eq]
    have hdvd : fiberElem k p.2 r.2 ∣ bundleElem k p q * bundleElem k p r :=
      dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    exact IsLocalization.Away.isUnit_of_dvd
      (S := Localization.Away (bundleElem k p q * bundleElem k p r))
      (bundleElem k p q * bundleElem k p r) hdvd

/-- The 9-chart affine gluing specification of `P = ℙ_{ℙ²_k}(𝒪 ⊕ 𝒪(2m) ⊕ 𝒪(3m))`. -/
abbrev bundleGlueSpec (k : Type) [CommRing k] (m : ℕ) : AffineGlueSpec where
  J := Fin 3 × Fin 3
  R _ := MvPolynomial (Fin 4) k
  e p q := bundleElem k p q
  e_self p := by rw [bundleElem_self]; exact isUnit_one
  φ p q := bundleTrans k m p q
  φ_self p := bundleGlueSpec_φ_self k m p
  φ_inv p q := bundleGlueSpec_φ_inv k m p q
  hunit_e p q r := bundleGlueSpec_hunit_e k m p q r

private theorem bundleGlueSpec_tripleTrans_algebraMap (k : Type) [CommRing k] (m : ℕ)
    (a b c : Fin 3 × Fin 3) (f : MvPolynomial (Fin 4) k) :
    ((bundleGlueSpec k m).tripleTrans a b c :
        Localization.Away (bundleElem k b c * bundleElem k b a) →+*
          Localization.Away (bundleElem k a b * bundleElem k a c))
      (algebraMap (MvPolynomial (Fin 4) k)
        (Localization.Away (bundleElem k b c * bundleElem k b a)) f) =
    IsLocalization.Away.awayToAwayRight
      (S := Localization.Away (bundleElem k a b))
      (P := Localization.Away (bundleElem k a b * bundleElem k a c))
      (bundleElem k a b) (bundleElem k a c)
      (bundleTrans k m a b
        (algebraMap (MvPolynomial (Fin 4) k) (Localization.Away (bundleElem k b a)) f)) :=
  (bundleGlueSpec k m).tripleTrans_algebraMap a b c f

private theorem bundleGlueSpec_tripleTrans_comp_left (k : Type) [CommRing k] (m : ℕ)
    (a b c : Fin 3 × Fin 3) (x : Localization.Away (bundleElem k b a)) :
    ((bundleGlueSpec k m).tripleTrans a b c :
        Localization.Away (bundleElem k b c * bundleElem k b a) →+*
          Localization.Away (bundleElem k a b * bundleElem k a c))
      (IsLocalization.Away.awayToAwayLeft
        (S := Localization.Away (bundleElem k b a))
        (P := Localization.Away (bundleElem k b c * bundleElem k b a))
        (bundleElem k b a) (bundleElem k b c) x) =
    IsLocalization.Away.awayToAwayRight
      (S := Localization.Away (bundleElem k a b))
      (P := Localization.Away (bundleElem k a b * bundleElem k a c))
      (bundleElem k a b) (bundleElem k a c)
      (bundleTrans k m a b x) :=
  RingHom.congr_fun ((bundleGlueSpec k m).tripleTrans_comp_left a b c) x

private def bElemS (k : Type) [CommRing k] (m : ℕ)
    (a : (bundleGlueSpec k m).J) (l : Fin 3) : (bundleGlueSpec k m).R a :=
  baseIncl k (baseElem k a.1 l)

private def fElemS (k : Type) [CommRing k] (m : ℕ)
    (a : (bundleGlueSpec k m).J) (l : Fin 3) : (bundleGlueSpec k m).R a :=
  fiberElem k a.2 l

private def bUS (k : Type) [CommRing k] (m : ℕ)
    (a b : (bundleGlueSpec k m).J) : Localization.Away ((bundleGlueSpec k m).e a b) :=
  algebraMap ((bundleGlueSpec k m).R a) (Localization.Away ((bundleGlueSpec k m).e a b))
      (fElemS k m a b.2) *
    IsLocalization.Away.invSelf (S := Localization.Away ((bundleGlueSpec k m).e a b))
      ((bundleGlueSpec k m).e a b)

private def fVS (k : Type) [CommRing k] (m : ℕ)
    (a b : (bundleGlueSpec k m).J) : Localization.Away ((bundleGlueSpec k m).e a b) :=
  algebraMap ((bundleGlueSpec k m).R a) (Localization.Away ((bundleGlueSpec k m).e a b))
      (bElemS k m a b.1) *
    IsLocalization.Away.invSelf (S := Localization.Away ((bundleGlueSpec k m).e a b))
      ((bundleGlueSpec k m).e a b)

private theorem bUS_mul_bElemS (k : Type) [CommRing k] (m : ℕ)
    (a b : (bundleGlueSpec k m).J) :
    bUS k m a b *
      algebraMap ((bundleGlueSpec k m).R a) (Localization.Away ((bundleGlueSpec k m).e a b))
        (bElemS k m a b.1) = 1 := by
  dsimp only [bundleGlueSpec, bUS, bElemS, fElemS]
  exact bU_mul_bE k a b

private theorem fVS_mul_fElemS (k : Type) [CommRing k] (m : ℕ)
    (a b : (bundleGlueSpec k m).J) :
    fVS k m a b *
      algebraMap ((bundleGlueSpec k m).R a) (Localization.Away ((bundleGlueSpec k m).e a b))
        (fElemS k m a b.2) = 1 := by
  dsimp only [bundleGlueSpec, fVS, bElemS, fElemS]
  exact fV_mul_fE k a b

private theorem bundleGlueSpec_φ_C (k : Type) [CommRing k] (m : ℕ)
    (a b : (bundleGlueSpec k m).J) (c : k) :
    (bundleGlueSpec k m).φ a b
      (algebraMap ((bundleGlueSpec k m).R b) (Localization.Away ((bundleGlueSpec k m).e b a))
        (C c : MvPolynomial (Fin 4) k)) =
    algebraMap ((bundleGlueSpec k m).R a) (Localization.Away ((bundleGlueSpec k m).e a b))
      (C c : MvPolynomial (Fin 4) k) := by
  dsimp only [bundleGlueSpec]
  rw [bundleTrans_algebraMap, bundleChartToOverlap_C]

private theorem bundleGlueSpec_φ_bElem (k : Type) [CommRing k] (m : ℕ)
    (a b : (bundleGlueSpec k m).J) (l : Fin 3) :
    (bundleGlueSpec k m).φ a b
      (algebraMap ((bundleGlueSpec k m).R b) (Localization.Away ((bundleGlueSpec k m).e b a))
        (bElemS k m b l)) =
    bUS k m a b *
      algebraMap ((bundleGlueSpec k m).R a) (Localization.Away ((bundleGlueSpec k m).e a b))
        (bElemS k m a l) := by
  dsimp only [bundleGlueSpec, bUS, bElemS, fElemS]
  change bundleTrans k m a b (algebraMap (MvPolynomial (Fin 4) k) _ (baseIncl k (dehomP2 k b.1 (X l)))) = _
  rw [bundleTrans_algebraMap, bundleChartToOverlap_baseIncl_dehomP2_X]
  rfl

private theorem bundleGlueSpec_φ_fElem (k : Type) [CommRing k] (m : ℕ)
    (a b : (bundleGlueSpec k m).J) (l : Fin 3) :
    (bundleGlueSpec k m).φ a b
      (algebraMap ((bundleGlueSpec k m).R b) (Localization.Away ((bundleGlueSpec k m).e b a))
        (fElemS k m b l)) =
    algebraMap ((bundleGlueSpec k m).R a) (Localization.Away ((bundleGlueSpec k m).e a b))
        (bElemS k m a b.1) ^ weightExp m b.2 *
      bUS k m a b ^ weightExp m l *
      fVS k m a b *
      algebraMap ((bundleGlueSpec k m).R a) (Localization.Away ((bundleGlueSpec k m).e a b))
        (fElemS k m a l) := by
  dsimp only [bundleGlueSpec, bUS, fVS, bElemS, fElemS]
  rw [bundleTrans_algebraMap, bundleChartToOverlap_fiberElem]
  rfl

private theorem bundleGlueSpec_φ_bU (k : Type) [CommRing k] (m : ℕ)
    (a b : (bundleGlueSpec k m).J) :
    (bundleGlueSpec k m).φ a b (bUS k m b a) =
      algebraMap ((bundleGlueSpec k m).R a) (Localization.Away ((bundleGlueSpec k m).e a b))
        (bElemS k m a b.1) := by
  dsimp only [bundleGlueSpec, bUS, bElemS, fElemS]
  exact bundleTrans_bU k m a b

private theorem bundleGlueSpec_φ_fV (k : Type) [CommRing k] (m : ℕ)
    (a b : (bundleGlueSpec k m).J) :
    (bundleGlueSpec k m).φ a b (fVS k m b a) =
      bUS k m a b ^ weightExp m b.2 *
        algebraMap ((bundleGlueSpec k m).R a) (Localization.Away ((bundleGlueSpec k m).e a b))
          (bElemS k m a b.1) ^ weightExp m a.2 *
        algebraMap ((bundleGlueSpec k m).R a) (Localization.Away ((bundleGlueSpec k m).e a b))
          (fElemS k m a b.2) := by
  dsimp only [bundleGlueSpec, bUS, fVS, bElemS, fElemS]
  exact bundleTrans_fV k m a b

private theorem bundleGlueSpec_ringHom_ext (k : Type) [CommRing k] (m : ℕ)
    (p : (bundleGlueSpec k m).J) {T : Type} [CommRing T]
    {f g : (bundleGlueSpec k m).R p →+* T}
    (hC : ∀ c : k, f (C c : MvPolynomial (Fin 4) k) = g (C c : MvPolynomial (Fin 4) k))
    (hB : ∀ l : Fin 3, f (bElemS k m p l) = g (bElemS k m p l))
    (hF : ∀ l : Fin 3, f (fElemS k m p l) = g (fElemS k m p l)) :
    f = g := by
  dsimp only [bundleGlueSpec, bElemS, fElemS] at f g hC hB hF
  apply MvPolynomial.ringHom_ext
  · exact hC
  · intro idx
    fin_cases idx
    · change f (X 0) = g (X 0)
      rw [show (X 0 : MvPolynomial (Fin 4) k) = baseIncl k (baseElem k p.1 (p2OtherIdx p.1 0).1) by
            rw [baseElem, dehomP2_X_other, baseIncl_X]; rfl]
      exact hB (p2OtherIdx p.1 0).1
    · change f (X 1) = g (X 1)
      rw [show (X 1 : MvPolynomial (Fin 4) k) = baseIncl k (baseElem k p.1 (p2OtherIdx p.1 1).1) by
            rw [baseElem, dehomP2_X_other, baseIncl_X]; rfl]
      exact hB (p2OtherIdx p.1 1).1
    · change f (X 2) = g (X 2)
      rw [show (X 2 : MvPolynomial (Fin 4) k) = fiberElem k p.2 (p2OtherIdx p.2 0).1 by
            rw [fiberElem, fiberDehom_X_other]; rfl]
      exact hF (p2OtherIdx p.2 0).1
    · change f (X 3) = g (X 3)
      rw [show (X 3 : MvPolynomial (Fin 4) k) = fiberElem k p.2 (p2OtherIdx p.2 1).1 by
            rw [fiberElem, fiberDehom_X_other]; rfl]
      exact hF (p2OtherIdx p.2 1).1

/-- Triple-overlap identity for `bE`, `bU`, `fE`, `fV` and the exact cocycle identity for
`bundleGlueSpec k m`. -/
theorem bundleGlueSpec_hcocycle (k : Type) [CommRing k] (m : ℕ)
    (p q r : (bundleGlueSpec k m).J) (f : (bundleGlueSpec k m).R p) :
    (bundleGlueSpec k m).tripleTrans p q r
      ((bundleGlueSpec k m).tripleTrans q r p
        ((bundleGlueSpec k m).tripleTrans r p q
          (algebraMap ((bundleGlueSpec k m).R p)
            (Localization.Away ((bundleGlueSpec k m).e p q * (bundleGlueSpec k m).e p r)) f))) =
    algebraMap ((bundleGlueSpec k m).R p)
      (Localization.Away ((bundleGlueSpec k m).e p q * (bundleGlueSpec k m).e p r)) f := by
  let t : ∀ a b c : (bundleGlueSpec k m).J,
      Localization.Away ((bundleGlueSpec k m).e b c * (bundleGlueSpec k m).e b a) →+*
        Localization.Away ((bundleGlueSpec k m).e a b * (bundleGlueSpec k m).e a c) :=
    fun a b c => (bundleGlueSpec k m).tripleTrans a b c
  let rR : ∀ a b c : (bundleGlueSpec k m).J,
      Localization.Away ((bundleGlueSpec k m).e a b) →+*
        Localization.Away ((bundleGlueSpec k m).e a b * (bundleGlueSpec k m).e a c) :=
    fun a b c => IsLocalization.Away.awayToAwayRight
      (S := Localization.Away ((bundleGlueSpec k m).e a b))
      (P := Localization.Away ((bundleGlueSpec k m).e a b * (bundleGlueSpec k m).e a c))
      ((bundleGlueSpec k m).e a b) ((bundleGlueSpec k m).e a c)
  let rL : ∀ a b c : (bundleGlueSpec k m).J,
      Localization.Away ((bundleGlueSpec k m).e a c) →+*
        Localization.Away ((bundleGlueSpec k m).e a b * (bundleGlueSpec k m).e a c) :=
    fun a b c => IsLocalization.Away.awayToAwayLeft
      (S := Localization.Away ((bundleGlueSpec k m).e a c))
      (P := Localization.Away ((bundleGlueSpec k m).e a b * (bundleGlueSpec k m).e a c))
      ((bundleGlueSpec k m).e a c) ((bundleGlueSpec k m).e a b)
  let alg : ∀ a b c : (bundleGlueSpec k m).J,
      (bundleGlueSpec k m).R a →+*
        Localization.Away ((bundleGlueSpec k m).e a b * (bundleGlueSpec k m).e a c) :=
    fun a b c => algebraMap ((bundleGlueSpec k m).R a)
      (Localization.Away ((bundleGlueSpec k m).e a b * (bundleGlueSpec k m).e a c))
  have hbu_r : ∀ a b c : (bundleGlueSpec k m).J,
      rR a b c (bUS k m a b) * alg a b c (bElemS k m a b.1) = 1 := by
    intro a b c
    have h0 := congrArg (rR a b c) (bUS_mul_bElemS k m a b)
    simp only [map_mul, map_one, rR, alg, IsLocalization.Away.awayToAwayRight_eq] at h0 ⊢
    exact h0
  have hbu_l : ∀ a b c : (bundleGlueSpec k m).J,
      rL a b c (bUS k m a c) * alg a b c (bElemS k m a c.1) = 1 := by
    intro a b c
    have h0 := congrArg (rL a b c) (bUS_mul_bElemS k m a c)
    simp only [map_mul, map_one, rL, alg, IsLocalization.Away.awayToAwayLeft_eq] at h0 ⊢
    exact h0
  have hfv_r : ∀ a b c : (bundleGlueSpec k m).J,
      rR a b c (fVS k m a b) * alg a b c (fElemS k m a b.2) = 1 := by
    intro a b c
    have h0 := congrArg (rR a b c) (fVS_mul_fElemS k m a b)
    simp only [map_mul, map_one, rR, alg, IsLocalization.Away.awayToAwayRight_eq] at h0 ⊢
    exact h0
  have hfv_l : ∀ a b c : (bundleGlueSpec k m).J,
      rL a b c (fVS k m a c) * alg a b c (fElemS k m a c.2) = 1 := by
    intro a b c
    have h0 := congrArg (rL a b c) (fVS_mul_fElemS k m a c)
    simp only [map_mul, map_one, rL, alg, IsLocalization.Away.awayToAwayLeft_eq] at h0 ⊢
    exact h0
  have htr_b : ∀ (a b c : (bundleGlueSpec k m).J) (l : Fin 3),
      t a b c (alg b c a (bElemS k m b l)) =
        rR a b c (bUS k m a b) * alg a b c (bElemS k m a l) := by
    intro a b c l
    dsimp only [t, alg]
    rw [(bundleGlueSpec k m).tripleTrans_algebraMap a b c (bElemS k m b l),
      bundleGlueSpec_φ_bElem k m a b l, map_mul]
    dsimp only [rR]
    rw [IsLocalization.Away.awayToAwayRight_eq]
  have htr_f : ∀ (a b c : (bundleGlueSpec k m).J) (l : Fin 3),
      t a b c (alg b c a (fElemS k m b l)) =
        alg a b c (bElemS k m a b.1) ^ weightExp m b.2 *
          rR a b c (bUS k m a b) ^ weightExp m l *
          rR a b c (fVS k m a b) *
          alg a b c (fElemS k m a l) := by
    intro a b c l
    dsimp only [t, alg]
    rw [(bundleGlueSpec k m).tripleTrans_algebraMap a b c (fElemS k m b l),
      bundleGlueSpec_φ_fElem k m a b l]
    simp only [map_mul, map_pow, rR, IsLocalization.Away.awayToAwayRight_eq]
  have ht_bU : ∀ a b c : (bundleGlueSpec k m).J,
      t a b c (rR b c a (bUS k m b c)) =
        alg a b c (bElemS k m a b.1) * rL a b c (bUS k m a c) := by
    intro a b c
    have hmul : t a b c (rR b c a (bUS k m b c)) *
        (rR a b c (bUS k m a b) * alg a b c (bElemS k m a c.1)) = 1 := by
      rw [← htr_b a b c c.1, ← map_mul, hbu_r b c a, map_one]
    have hinv : (alg a b c (bElemS k m a b.1) * rL a b c (bUS k m a c)) *
        (rR a b c (bUS k m a b) * alg a b c (bElemS k m a c.1)) = 1 := by
      calc _ = (rR a b c (bUS k m a b) * alg a b c (bElemS k m a b.1)) *
              (rL a b c (bUS k m a c) * alg a b c (bElemS k m a c.1)) := by ring
        _ = 1 := by rw [hbu_r a b c, hbu_l a b c, mul_one]
    calc t a b c (rR b c a (bUS k m b c))
        = t a b c (rR b c a (bUS k m b c)) *
            ((rR a b c (bUS k m a b) * alg a b c (bElemS k m a c.1)) *
              (alg a b c (bElemS k m a b.1) * rL a b c (bUS k m a c))) := by
                rw [mul_comm (rR a b c _ * _), hinv, mul_one]
      _ = (t a b c (rR b c a (bUS k m b c)) *
            (rR a b c (bUS k m a b) * alg a b c (bElemS k m a c.1))) *
            (alg a b c (bElemS k m a b.1) * rL a b c (bUS k m a c)) := by ring
      _ = alg a b c (bElemS k m a b.1) * rL a b c (bUS k m a c) := by
            rw [hmul, one_mul]
  have ht_fV : ∀ a b c : (bundleGlueSpec k m).J,
      t a b c (rR b c a (fVS k m b c)) =
        rR a b c (bUS k m a b) ^ weightExp m b.2 *
          alg a b c (bElemS k m a b.1) ^ weightExp m c.2 *
          alg a b c (fElemS k m a b.2) *
          rL a b c (fVS k m a c) := by
    intro a b c
    let w := rR a b c (bUS k m a b) ^ weightExp m b.2 *
      alg a b c (bElemS k m a b.1) ^ weightExp m c.2 *
      alg a b c (fElemS k m a b.2) *
      rL a b c (fVS k m a c)
    let winv := alg a b c (bElemS k m a b.1) ^ weightExp m b.2 *
      rR a b c (bUS k m a b) ^ weightExp m c.2 *
      rR a b c (fVS k m a b) *
      alg a b c (fElemS k m a c.2)
    have hfe : t a b c (alg b c a (fElemS k m b c.2)) = winv := htr_f a b c c.2
    have hmul : t a b c (rR b c a (fVS k m b c)) * winv = 1 := by
      rw [← hfe, ← map_mul, hfv_r b c a, map_one]
    have hinv : w * winv = 1 := by
      dsimp only [w, winv]
      have h1 : (rR a b c (bUS k m a b) * alg a b c (bElemS k m a b.1)) ^ weightExp m b.2 = 1 := by
        rw [hbu_r a b c, one_pow]
      have h2 : (rR a b c (bUS k m a b) * alg a b c (bElemS k m a b.1)) ^ weightExp m c.2 = 1 := by
        rw [hbu_r a b c, one_pow]
      have h3 : rR a b c (fVS k m a b) * alg a b c (fElemS k m a b.2) = 1 := hfv_r a b c
      have h4 : rL a b c (fVS k m a c) * alg a b c (fElemS k m a c.2) = 1 := hfv_l a b c
      calc _ = (rR a b c (bUS k m a b) * alg a b c (bElemS k m a b.1)) ^ weightExp m b.2 *
              (rR a b c (bUS k m a b) * alg a b c (bElemS k m a b.1)) ^ weightExp m c.2 *
              (rR a b c (fVS k m a b) * alg a b c (fElemS k m a b.2)) *
              (rL a b c (fVS k m a c) * alg a b c (fElemS k m a c.2)) := by
                simp only [mul_pow]; ring
        _ = 1 := by rw [h1, h2, h3, h4]; ring
    calc t a b c (rR b c a (fVS k m b c))
        = t a b c (rR b c a (fVS k m b c)) * (winv * w) := by
            rw [mul_comm winv w, hinv, mul_one]
      _ = (t a b c (rR b c a (fVS k m b c)) * winv) * w := by ring
      _ = w := by rw [hmul, one_mul]
  have hcomp_base : ∀ (a b c : (bundleGlueSpec k m).J) (l : Fin 3),
      t a b c (t b c a (alg c a b (bElemS k m c l))) =
        rL a b c (bUS k m a c) * alg a b c (bElemS k m a l) := by
    intro a b c l
    rw [htr_b b c a l, map_mul, ht_bU a b c, htr_b a b c l]
    calc _ = (rR a b c (bUS k m a b) * alg a b c (bElemS k m a b.1)) *
            (rL a b c (bUS k m a c) * alg a b c (bElemS k m a l)) := by ring
      _ = rL a b c (bUS k m a c) * alg a b c (bElemS k m a l) := by
            rw [hbu_r a b c, one_mul]
  have hcomp_fiber : ∀ (a b c : (bundleGlueSpec k m).J) (l : Fin 3),
      t a b c (t b c a (alg c a b (fElemS k m c l))) =
        alg a b c (bElemS k m a c.1) ^ weightExp m c.2 *
          rL a b c (bUS k m a c) ^ weightExp m l *
          rL a b c (fVS k m a c) *
          alg a b c (fElemS k m a l) := by
    intro a b c l
    rw [htr_f b c a l]
    simp only [map_mul, map_pow]
    rw [htr_b a b c c.1, ht_bU a b c, ht_fV a b c, htr_f a b c l]
    have h1 : (rR a b c (bUS k m a b) * alg a b c (bElemS k m a b.1)) ^ weightExp m b.2 = 1 := by
      rw [hbu_r a b c, one_pow]
    have h2 : (rR a b c (bUS k m a b) * alg a b c (bElemS k m a b.1)) ^ weightExp m c.2 = 1 := by
      rw [hbu_r a b c, one_pow]
    have h3 : (rR a b c (bUS k m a b) * alg a b c (bElemS k m a b.1)) ^ weightExp m l = 1 := by
      rw [hbu_r a b c, one_pow]
    have h4 : rR a b c (fVS k m a b) * alg a b c (fElemS k m a b.2) = 1 := hfv_r a b c
    calc _ = (rR a b c (bUS k m a b) * alg a b c (bElemS k m a b.1)) ^ weightExp m b.2 *
            (rR a b c (bUS k m a b) * alg a b c (bElemS k m a b.1)) ^ weightExp m c.2 *
            (rR a b c (bUS k m a b) * alg a b c (bElemS k m a b.1)) ^ weightExp m l *
            (rR a b c (fVS k m a b) * alg a b c (fElemS k m a b.2)) *
            (alg a b c (bElemS k m a c.1) ^ weightExp m c.2 *
              rL a b c (bUS k m a c) ^ weightExp m l *
              rL a b c (fVS k m a c) *
              alg a b c (fElemS k m a l)) := by
              simp only [mul_pow]; ring
      _ = _ := by rw [h1, h2, h3, h4]; ring
  have htl_bU : t p q r (t q r p (rR r p q (bUS k m r p))) =
      alg p q r (bElemS k m p r.1) := by
    rw [ht_bU q r p, map_mul, htr_b p q r r.1,
      show t p q r (rL q r p (bUS k m q p)) = rR p q r ((bundleGlueSpec k m).φ p q (bUS k m q p)) from
        RingHom.congr_fun ((bundleGlueSpec k m).tripleTrans_comp_left p q r) (bUS k m q p),
      bundleGlueSpec_φ_bU k m p q]
    dsimp only [rR]
    rw [IsLocalization.Away.awayToAwayRight_eq]
    calc _ = (rR p q r (bUS k m p q) * alg p q r (bElemS k m p q.1)) *
            alg p q r (bElemS k m p r.1) := by ring
      _ = alg p q r (bElemS k m p r.1) := by rw [hbu_r p q r, one_mul]
  have hbase_fin : ∀ l : Fin 3,
      t p q r (t q r p (t r p q (alg p q r (bElemS k m p l)))) =
      alg p q r (bElemS k m p l) := by
    intro l
    rw [htr_b r p q l, map_mul, map_mul, hcomp_base p q r l, htl_bU]
    calc _ = (rL p q r (bUS k m p r) * alg p q r (bElemS k m p r.1)) *
            alg p q r (bElemS k m p l) := by ring
      _ = alg p q r (bElemS k m p l) := by rw [hbu_l p q r, one_mul]
  have hfiber_fin : ∀ l : Fin 3,
      t p q r (t q r p (t r p q (alg p q r (fElemS k m p l)))) =
      alg p q r (fElemS k m p l) := by
    intro l
    rw [htr_f r p q l]
    simp only [map_mul, map_pow]
    rw [hcomp_fiber p q r l]
    have htl_be : t p q r (t q r p (alg r p q (bElemS k m r p.1))) =
        rL p q r (bUS k m p r) := by
      rw [hcomp_base p q r p.1,
        show bElemS k m p p.1 = 1 by dsimp only [bElemS]; simp, map_one, mul_one]
    have htl_fV : t p q r (t q r p (rR r p q (fVS k m r p))) =
        rL p q r (bUS k m p r) ^ weightExp m r.2 *
          alg p q r (bElemS k m p r.1) ^ weightExp m p.2 *
          alg p q r (fElemS k m p r.2) := by
      rw [ht_fV q r p]
      simp only [map_mul, map_pow]
      have h4 : t p q r (rL q r p (fVS k m q p)) =
          rR p q r (bUS k m p q) ^ weightExp m q.2 *
            alg p q r (bElemS k m p q.1) ^ weightExp m p.2 *
            alg p q r (fElemS k m p q.2) := by
        rw [show t p q r (rL q r p (fVS k m q p)) = rR p q r ((bundleGlueSpec k m).φ p q (fVS k m q p)) from
              RingHom.congr_fun ((bundleGlueSpec k m).tripleTrans_comp_left p q r) (fVS k m q p),
          bundleGlueSpec_φ_fV k m p q]
        simp only [map_mul, map_pow, rR, alg, IsLocalization.Away.awayToAwayRight_eq]
      rw [ht_bU p q r, htr_b p q r r.1, htr_f p q r r.2, h4]
      have hu1 : (rR p q r (bUS k m p q) * alg p q r (bElemS k m p q.1)) ^ weightExp m q.2 = 1 := by
        rw [hbu_r p q r, one_pow]
      have hu2 : (rR p q r (bUS k m p q) * alg p q r (bElemS k m p q.1)) ^ weightExp m p.2 = 1 := by
        rw [hbu_r p q r, one_pow]
      have hu3 : (rR p q r (bUS k m p q) * alg p q r (bElemS k m p q.1)) ^ weightExp m r.2 = 1 := by
        rw [hbu_r p q r, one_pow]
      have hf1 : rR p q r (fVS k m p q) * alg p q r (fElemS k m p q.2) = 1 := hfv_r p q r
      calc _ = (rR p q r (bUS k m p q) * alg p q r (bElemS k m p q.1)) ^ weightExp m q.2 *
              (rR p q r (bUS k m p q) * alg p q r (bElemS k m p q.1)) ^ weightExp m p.2 *
              (rR p q r (bUS k m p q) * alg p q r (bElemS k m p q.1)) ^ weightExp m r.2 *
              (rR p q r (fVS k m p q) * alg p q r (fElemS k m p q.2)) *
              (rL p q r (bUS k m p r) ^ weightExp m r.2 *
                alg p q r (bElemS k m p r.1) ^ weightExp m p.2 *
                alg p q r (fElemS k m p r.2)) := by
                simp only [mul_pow]; ring
        _ = _ := by rw [hu1, hu2, hu3, hf1]; ring
    rw [htl_be, htl_bU, htl_fV]
    have hv1 : (rL p q r (bUS k m p r) * alg p q r (bElemS k m p r.1)) ^ weightExp m p.2 = 1 := by
      rw [hbu_l p q r, one_pow]
    have hv2 : (rL p q r (bUS k m p r) * alg p q r (bElemS k m p r.1)) ^ weightExp m r.2 = 1 := by
      rw [hbu_l p q r, one_pow]
    have hv3 : (rL p q r (bUS k m p r) * alg p q r (bElemS k m p r.1)) ^ weightExp m l = 1 := by
      rw [hbu_l p q r, one_pow]
    have hv4 : rL p q r (fVS k m p r) * alg p q r (fElemS k m p r.2) = 1 := hfv_l p q r
    calc _ = (rL p q r (bUS k m p r) * alg p q r (bElemS k m p r.1)) ^ weightExp m p.2 *
            (rL p q r (bUS k m p r) * alg p q r (bElemS k m p r.1)) ^ weightExp m r.2 *
            (rL p q r (bUS k m p r) * alg p q r (bElemS k m p r.1)) ^ weightExp m l *
            (rL p q r (fVS k m p r) * alg p q r (fElemS k m p r.2)) *
            alg p q r (fElemS k m p l) := by
            simp only [mul_pow]; ring
      _ = alg p q r (fElemS k m p l) := by rw [hv1, hv2, hv3, hv4]; ring
  have hhom :
      ((t p q r).comp ((t q r p).comp (t r p q))).comp (alg p q r) = alg p q r := by
    apply bundleGlueSpec_ringHom_ext k m p
    · intro c
      have hC : ∀ a b c' : (bundleGlueSpec k m).J,
          t a b c' (alg b c' a (C c : MvPolynomial (Fin 4) k)) =
            alg a b c' (C c : MvPolynomial (Fin 4) k) := by
        intro a b c'
        dsimp only [t, alg]
        rw [(bundleGlueSpec k m).tripleTrans_algebraMap a b c',
          bundleGlueSpec_φ_C k m a b c]
        simp only [IsLocalization.Away.awayToAwayRight_eq]
      simp only [RingHom.comp_apply, hC]
    · intro l; simpa only [RingHom.comp_apply] using hbase_fin l
    · intro l; simpa only [RingHom.comp_apply] using hfiber_fin l
  exact RingHom.congr_fun hhom f

/-- The 9-chart `Scheme.GlueData` of the projective bundle `P = ℙ_{ℙ²_k}(𝒪 ⊕ 𝒪(2m) ⊕ 𝒪(3m))`. -/
def bundleGlue (k : Type) [CommRing k] (m : ℕ) : Scheme.GlueData.{0} :=
  (bundleGlueSpec k m).toGlueData (bundleGlueSpec_hcocycle k m)

/-- The projective bundle scheme `P = ℙ_{ℙ²_k}(𝒪 ⊕ 𝒪(2m) ⊕ 𝒪(3m))`. -/
abbrev bundleScheme (k : Type) [CommRing k] (m : ℕ) : Scheme.{0} :=
  (bundleGlue k m).glued

/-- The Calabi–Yau threefold ambient 4-fold `P = ℙ_{ℙ²_k}(𝒪 ⊕ 𝒪(6) ⊕ 𝒪(9))` (`m = 3`). -/
abbrev cy3Ambient (k : Type) [CommRing k] : Scheme.{0} :=
  bundleScheme k 3

private theorem baseToBundleOverlap_unit (k : Type) [CommRing k] (p q : Fin 3 × Fin 3) :
    IsUnit (((algebraMap (MvPolynomial (Fin 4) k) (Localization.Away (bundleElem k p q))).comp
      (baseIncl k)) (baseElem k p.1 q.1)) :=
  bE_isUnit k p q

/-- Canonical localization homomorphism lifting `baseIncl` to the bundle overlap ring. -/
def baseToBundleOverlap (k : Type) [CommRing k] (p q : Fin 3 × Fin 3) :
    Localization.Away (baseElem k p.1 q.1) →+* Localization.Away (bundleElem k p q) :=
  Localization.awayLift
    ((algebraMap (MvPolynomial (Fin 4) k) (Localization.Away (bundleElem k p q))).comp (baseIncl k))
    (baseElem k p.1 q.1)
    (baseToBundleOverlap_unit k p q)

@[simp]
theorem baseToBundleOverlap_algebraMap (k : Type) [CommRing k] (p q : Fin 3 × Fin 3)
    (r : MvPolynomial (Fin 2) k) :
    baseToBundleOverlap k p q (algebraMap (MvPolynomial (Fin 2) k) _ r) =
      algebraMap (MvPolynomial (Fin 4) k) _ (baseIncl k r) :=
  IsLocalization.Away.lift_eq (baseElem k p.1 q.1) (baseToBundleOverlap_unit k p q) r

theorem baseToBundleOverlap_baseUnit (k : Type) [CommRing k] (p q : Fin 3 × Fin 3) :
    baseToBundleOverlap k p q (baseUnit k p.1 q.1) = bU k p q := by
  have h1 := congrArg (baseToBundleOverlap k p q) (baseUnit_mul_baseElem k p.1 q.1)
  rw [map_mul, map_one, baseToBundleOverlap_algebraMap] at h1
  change baseToBundleOverlap k p q (baseUnit k p.1 q.1) * bE k p q = 1 at h1
  calc baseToBundleOverlap k p q (baseUnit k p.1 q.1)
      = baseToBundleOverlap k p q (baseUnit k p.1 q.1) * (bE k p q * bU k p q) := by
          rw [mul_comm (bE k p q), bU_mul_bE, mul_one]
    _ = (baseToBundleOverlap k p q (baseUnit k p.1 q.1) * bE k p q) * bU k p q := by ring
    _ = bU k p q := by rw [h1, one_mul]

/-- The actual scheme projection `p_P : P = ℙ_{ℙ²_k}(𝒪 ⊕ 𝒪(2m) ⊕ 𝒪(3m)) ⟶ p2Base k`. -/
def bundleProj (k : Type) [CommRing k] (m : ℕ) :
    bundleScheme k m ⟶ p2Base k := by
  refine Multicoequalizer.desc (bundleGlue k m).diagram (p2Base k)
    (fun p => Spec.map (CommRingCat.ofHom (baseIncl k)) ≫ (p2Glue k).ι p.1) ?_
  have hcompat : ∀ (p q : Fin 3 × Fin 3),
      Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 4) k)
          (Localization.Away (bundleElem k p q)))) ≫
        Spec.map (CommRingCat.ofHom (baseIncl k)) ≫ (p2Glue k).ι p.1 =
      Spec.map (CommRingCat.ofHom (bundleTrans k m p q)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 4) k)
          (Localization.Away (bundleElem k q p)))) ≫
        Spec.map (CommRingCat.ofHom (baseIncl k)) ≫ (p2Glue k).ι q.1 := by
    intro p q
    have hl :
        Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 4) k)
            (Localization.Away (bundleElem k p q)))) ≫
          Spec.map (CommRingCat.ofHom (baseIncl k)) =
        Spec.map (CommRingCat.ofHom (baseToBundleOverlap k p q)) ≫ (p2Glue k).f p.1 q.1 := by
      change Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom _) =
        Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom _)
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact RingHom.ext fun r => (baseToBundleOverlap_algebraMap k p q r).symm
    have hr :
        Spec.map (CommRingCat.ofHom (bundleTrans k m p q)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 4) k)
            (Localization.Away (bundleElem k q p)))) ≫
          Spec.map (CommRingCat.ofHom (baseIncl k)) =
        Spec.map (CommRingCat.ofHom (baseToBundleOverlap k p q)) ≫
          (p2Glue k).t p.1 q.1 ≫ (p2Glue k).f q.1 p.1 := by
      change Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom _) ≫
          Spec.map (CommRingCat.ofHom _) =
        Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom _) ≫
          Spec.map (CommRingCat.ofHom _)
      rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, bundleTrans_algebraMap, baseTrans_algebraMap,
          baseIncl_C, bundleChartToOverlap_C, baseChartToOverlap_C, baseToBundleOverlap_algebraMap]
      · intro r
        simp only [RingHom.comp_apply, bundleTrans_algebraMap, baseTrans_algebraMap]
        have hL := bundleChartToOverlap_baseIncl_dehomP2_X k m p q (p2OtherIdx q.1 r).1
        rw [dehomP2_X_other] at hL
        have hR := baseChartToOverlap_dehomP2_X k p.1 q.1 (p2OtherIdx q.1 r).1
        rw [dehomP2_X_other] at hR
        rw [hL, hR, map_mul, baseToBundleOverlap_baseUnit, baseToBundleOverlap_algebraMap]
    rw [← Category.assoc, hl, Category.assoc, ← (p2Glue k).glue_condition p.1 q.1,
      ← Category.assoc ((p2Glue k).t p.1 q.1),
      ← Category.assoc (Spec.map (CommRingCat.ofHom (baseToBundleOverlap k p q))),
      ← hr]
    simp only [Category.assoc]
  exact fun ⟨p, q⟩ => hcompat p q

@[reassoc (attr := simp)]
theorem bundleGlue_ι_proj (k : Type) [CommRing k] (m : ℕ) (p : Fin 3 × Fin 3) :
    (bundleGlue k m).ι p ≫ bundleProj k m =
      Spec.map (CommRingCat.ofHom (baseIncl k)) ≫ (p2Glue k).ι p.1 := by
  dsimp only [bundleProj]
  exact Multicoequalizer.π_desc (bundleGlue k m).diagram _ _ _ p

/-- The projection morphism to Aglib's native `ProjectiveSpace k (Fin 3)`. -/
def bundleProjToP2 (k : Type) [CommRing k] (m : ℕ) :
    bundleScheme k m ⟶ ProjectiveSpace k (Fin 3) :=
  bundleProj k m ≫ p2GlueToProjectiveSpace k

/-! ## 4. Global weighted `𝒪_P(1)` pushforward decomposition (closing open item 4 on `ℙ²_k`) -/

/-- Integer power of the base transition unit `u_{ij} = x_i / x_j` on `U_i ∩ U_j`. -/
def baseUnitZPow (k : Type) [CommRing k] (i j : Fin 3) (d : ℤ) :
    Localization.Away (baseElem k i j) :=
  match d with
  | Int.ofNat n => baseUnit k i j ^ n
  | Int.negSucc n => algebraMap (MvPolynomial (Fin 2) k) _ (baseElem k i j) ^ (n + 1)

@[simp]
theorem baseUnitZPow_zero (k : Type) [CommRing k] (i j : Fin 3) :
    baseUnitZPow k i j 0 = 1 := by
  simp [baseUnitZPow]

@[simp]
theorem baseUnitZPow_natCast (k : Type) [CommRing k] (i j : Fin 3) (n : ℕ) :
    baseUnitZPow k i j (n : ℤ) = baseUnit k i j ^ n := by
  simp [baseUnitZPow]

theorem baseUnitZPow_neg_natCast (k : Type) [CommRing k] (i j : Fin 3) (n : ℕ) :
    baseUnitZPow k i j (-(n : ℤ)) =
      algebraMap (MvPolynomial (Fin 2) k) _ (baseElem k i j) ^ n := by
  cases n with
  | zero => simp [baseUnitZPow]
  | succ n =>
    change baseUnitZPow k i j (Int.negSucc n) = _
    rfl

theorem baseUnitZPow_add (k : Type) [CommRing k] (i j : Fin 3) (a b : ℤ) :
    baseUnitZPow k i j (a + b) = baseUnitZPow k i j a * baseUnitZPow k i j b := by
  let L := Localization.Away (baseElem k i j)
  let u : Lˣ := (baseUnit_isUnit k i j).unit
  let alg : MvPolynomial (Fin 2) k →+* L := algebraMap (MvPolynomial (Fin 2) k) L
  have hu_eq : ∀ d : ℤ, baseUnitZPow k i j d = ((u ^ d : Lˣ) : L) := by
    intro d
    cases d with
    | ofNat n =>
      change baseUnit k i j ^ n = ((u : L) ^ n)
      rfl
    | negSucc n =>
      change alg (baseElem k i j) ^ (n + 1) = (((u⁻¹ : Lˣ) : L) ^ (n + 1))
      have hinv : ((u⁻¹ : Lˣ) : L) = alg (baseElem k i j) := by
        have h1 : (u : L) * alg (baseElem k i j) = 1 := baseUnit_mul_baseElem k i j
        have h2 : (u : L) * ((u⁻¹ : Lˣ) : L) = 1 := u.mul_inv
        calc ((u⁻¹ : Lˣ) : L)
            = ((u⁻¹ : Lˣ) : L) * ((u : L) * alg (baseElem k i j)) := by rw [h1, mul_one]
          _ = ((u : L) * ((u⁻¹ : Lˣ) : L)) * alg (baseElem k i j) := by ring
          _ = alg (baseElem k i j) := by rw [h2, one_mul]
      rw [hinv]
  rw [hu_eq, hu_eq, hu_eq, zpow_add, Units.val_mul]

/-- Čech global sections of `𝒪_{ℙ²}(d)` on the standard 3-chart cover of `ℙ²_k`:
triples `s_i ∈ k[s, t]` transforming by `s_j|_{U_{ij}} = u_{ij}^d * s_i`. -/
structure CechTwistGlobal (k : Type) [CommRing k] (d : ℤ) where
  /-- Section on chart `U_i`. -/
  sec : Fin 3 → MvPolynomial (Fin 2) k
  /-- Overlap compatibility `s_j = u_{ij}^d * s_i` on `U_i ∩ U_j`. -/
  compat : ∀ i j : Fin 3,
    baseTrans k i j (algebraMap (MvPolynomial (Fin 2) k) _ (sec j)) =
      baseUnitZPow k i j d * algebraMap (MvPolynomial (Fin 2) k) _ (sec i)

@[ext]
theorem CechTwistGlobal.ext {k : Type} [CommRing k] {d : ℤ} {s t : CechTwistGlobal k d}
    (h : ∀ i, s.sec i = t.sec i) : s = t := by
  cases s; cases t; congr; funext i; exact h i

instance (k : Type) [CommRing k] (d : ℤ) : AddCommGroup (CechTwistGlobal k d) where
  zero := ⟨fun _ => 0, fun i j => by simp⟩
  add s t := ⟨fun i => s.sec i + t.sec i, fun i j => by
    simp only [map_add, s.compat i j, t.compat i j, mul_add]⟩
  neg s := ⟨fun i => -s.sec i, fun i j => by
    simp only [map_neg, s.compat i j, mul_neg]⟩
  sub s t := ⟨fun i => s.sec i - t.sec i, fun i j => by
    simp only [sub_eq_add_neg, map_add, map_neg, s.compat i j, t.compat i j, mul_add, mul_neg]⟩
  nsmul n s := ⟨fun i => n • s.sec i, fun i j => by
    simp only [nsmul_eq_mul, map_mul, map_natCast, s.compat i j]; ring⟩
  zsmul z s := ⟨fun i => z • s.sec i, fun i j => by
    simp only [zsmul_eq_mul, map_mul, map_intCast, s.compat i j]; ring⟩
  nsmul_zero _ := CechTwistGlobal.ext fun _ => zero_nsmul _
  nsmul_succ _ _ := CechTwistGlobal.ext fun _ => succ_nsmul _ _
  zsmul_zero' _ := CechTwistGlobal.ext fun _ => zero_zsmul _
  zsmul_succ' n s := CechTwistGlobal.ext fun i => SubNegMonoid.zsmul_succ' n (s.sec i)
  zsmul_neg' n s := CechTwistGlobal.ext fun i => SubNegMonoid.zsmul_neg' n (s.sec i)
  add_assoc _ _ _ := CechTwistGlobal.ext fun _ => add_assoc _ _ _
  zero_add _ := CechTwistGlobal.ext fun _ => zero_add _
  add_zero _ := CechTwistGlobal.ext fun _ => add_zero _
  neg_add_cancel _ := CechTwistGlobal.ext fun _ => neg_add_cancel _
  add_comm _ _ := CechTwistGlobal.ext fun _ => add_comm _ _
  sub_eq_add_neg _ _ := CechTwistGlobal.ext fun _ => sub_eq_add_neg _ _

instance (k : Type) [CommRing k] (d : ℤ) : Module k (CechTwistGlobal k d) where
  smul c s := ⟨fun i => C c * s.sec i, fun i j => by
    simp only [map_mul, baseTrans_algebraMap, baseChartToOverlap_C, s.compat i j]
    ring⟩
  one_smul _ := CechTwistGlobal.ext fun _ => by change C 1 * _ = _; simp
  mul_smul _ _ _ := CechTwistGlobal.ext fun _ => by
    change C (_ * _) * _ = C _ * (C _ * _)
    rw [map_mul, mul_assoc]
  smul_zero _ := CechTwistGlobal.ext fun _ => by change C _ * 0 = 0; simp
  smul_add _ _ _ := CechTwistGlobal.ext fun _ => by
    change C _ * (_ + _) = C _ * _ + C _ * _
    rw [mul_add]
  add_smul _ _ _ := CechTwistGlobal.ext fun _ => by
    change C (_ + _) * _ = C _ * _ + C _ * _
    rw [map_add, add_mul]
  zero_smul _ := CechTwistGlobal.ext fun _ => by change C 0 * _ = 0; simp

/-- The image of `x_j / x_i` in `Localization.Away (baseIncl (baseElem i j))`. -/
def bE2 (k : Type) [CommRing k] (i j : Fin 3) :
    Localization.Away (baseIncl k (baseElem k i j)) :=
  algebraMap (MvPolynomial (Fin 4) k) _ (baseIncl k (baseElem k i j))

/-- The inverse unit `u_{ij} = x_i / x_j` in `Localization.Away (baseIncl (baseElem i j))`. -/
def bU2 (k : Type) [CommRing k] (i j : Fin 3) :
    Localization.Away (baseIncl k (baseElem k i j)) :=
  IsLocalization.Away.invSelf (S := Localization.Away (baseIncl k (baseElem k i j)))
    (baseIncl k (baseElem k i j))

theorem bU2_mul_bE2 (k : Type) [CommRing k] (i j : Fin 3) :
    bU2 k i j * bE2 k i j = 1 := by
  rw [mul_comm]
  exact IsLocalization.Away.mul_invSelf (baseIncl k (baseElem k i j))

theorem bU2_isUnit (k : Type) [CommRing k] (i j : Fin 3) : IsUnit (bU2 k i j) :=
  isUnit_iff_exists_inv.mpr ⟨_, bU2_mul_bE2 k i j⟩

/-- On the `z ≠ 0` (`α = 2`) fiber chart of `U_i`, the transition map `bundleZ2Trans i j`
pulls `(s_j, t_j, x_j/z_j, y_j/z_j)` back to `(u_{ij} s_i, ..., u_{ij}^{2m} x_i/z_i, u_{ij}^{3m} y_i/z_i)`. -/
def bundleZ2Trans (k : Type) [CommRing k] (m : ℕ) (i j : Fin 3) :
    Localization.Away (baseIncl k (baseElem k j i)) →+*
      Localization.Away (baseIncl k (baseElem k i j)) :=
  Localization.awayLift
    (eval₂Hom ((algebraMap (MvPolynomial (Fin 4) k)
        (Localization.Away (baseIncl k (baseElem k i j)))).comp C)
      (fun idx : Fin 4 =>
        match idx with
        | 0 => bU2 k i j * algebraMap (MvPolynomial (Fin 4) k)
            (Localization.Away (baseIncl k (baseElem k i j)))
            (baseIncl k (baseElem k i (p2OtherIdx j 0).1))
        | 1 => bU2 k i j * algebraMap (MvPolynomial (Fin 4) k)
            (Localization.Away (baseIncl k (baseElem k i j)))
            (baseIncl k (baseElem k i (p2OtherIdx j 1).1))
        | 2 => bU2 k i j ^ (2 * m) * algebraMap (MvPolynomial (Fin 4) k)
            (Localization.Away (baseIncl k (baseElem k i j))) (X 2)
        | 3 => bU2 k i j ^ (3 * m) * algebraMap (MvPolynomial (Fin 4) k)
            (Localization.Away (baseIncl k (baseElem k i j))) (X 3)))
    (baseIncl k (baseElem k j i))
    (by
      have hX : ∀ l : Fin 3,
          eval₂Hom ((algebraMap (MvPolynomial (Fin 4) k)
              (Localization.Away (baseIncl k (baseElem k i j)))).comp C)
            (fun idx : Fin 4 =>
              match idx with
              | 0 => bU2 k i j * algebraMap (MvPolynomial (Fin 4) k)
                  (Localization.Away (baseIncl k (baseElem k i j)))
                  (baseIncl k (baseElem k i (p2OtherIdx j 0).1))
              | 1 => bU2 k i j * algebraMap (MvPolynomial (Fin 4) k)
                  (Localization.Away (baseIncl k (baseElem k i j)))
                  (baseIncl k (baseElem k i (p2OtherIdx j 1).1))
              | 2 => bU2 k i j ^ (2 * m) * algebraMap (MvPolynomial (Fin 4) k)
                  (Localization.Away (baseIncl k (baseElem k i j))) (X 2)
              | 3 => bU2 k i j ^ (3 * m) * algebraMap (MvPolynomial (Fin 4) k)
                  (Localization.Away (baseIncl k (baseElem k i j))) (X 3))
            (baseIncl k (dehomP2 k j (X l))) =
          bU2 k i j * algebraMap (MvPolynomial (Fin 4) k)
            (Localization.Away (baseIncl k (baseElem k i j)))
            (baseIncl k (baseElem k i l)) := by
        intro l
        by_cases hl : l = j
        · rw [hl, dehomP2_X_self]
          refine (congrArg _ (map_one (baseIncl k))).trans ?_
          exact (map_one _).trans (bU2_mul_bE2 k i j).symm
        · have hl' : (p2OtherIdx j ((p2OtherIdx j).symm ⟨l, hl⟩)).1 = l :=
            congrArg Subtype.val ((p2OtherIdx j).apply_symm_apply ⟨l, hl⟩)
          rw [← hl', dehomP2_X_other, baseIncl_X]
          clear hl'
          generalize (p2OtherIdx j).symm ⟨l, hl⟩ = r
          fin_cases r
          · change eval₂Hom _ _ (X (0 : Fin 4)) = _
            exact eval₂Hom_X' _ _ (0 : Fin 4)
          · change eval₂Hom _ _ (X (1 : Fin 4)) = _
            exact eval₂Hom_X' _ _ (1 : Fin 4)
      change IsUnit (eval₂Hom _ _ (baseIncl k (dehomP2 k j (X i))))
      rw [hX i, baseElem_self, map_one, map_one, mul_one]
      exact bU2_isUnit k i j)

/-- Base-inclusion ring homomorphism `Localization.Away (baseElem i j) →+* Localization.Away (baseIncl (baseElem i j))`. -/
def baseLocIncl4 (k : Type) [CommRing k] (i j : Fin 3) :
    Localization.Away (baseElem k i j) →+* Localization.Away (baseIncl k (baseElem k i j)) :=
  Localization.awayLift
    ((algebraMap (MvPolynomial (Fin 4) k) _).comp (baseIncl k))
    (baseElem k i j)
    (IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (baseIncl k (baseElem k i j))) (baseIncl k (baseElem k i j)))

@[simp]
theorem baseLocIncl4_algebraMap (k : Type) [CommRing k] (i j : Fin 3) (p : MvPolynomial (Fin 2) k) :
    baseLocIncl4 k i j (algebraMap (MvPolynomial (Fin 2) k) _ p) =
      algebraMap (MvPolynomial (Fin 4) k) _ (baseIncl k p) :=
  IsLocalization.Away.lift_eq (baseElem k i j)
    (IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (baseIncl k (baseElem k i j))) (baseIncl k (baseElem k i j))) p

theorem baseLocIncl4_baseUnit (k : Type) [CommRing k] (i j : Fin 3) :
    baseLocIncl4 k i j (baseUnit k i j) = bU2 k i j := by
  have h0 := congrArg (baseLocIncl4 k i j) (baseUnit_mul_baseElem k i j)
  rw [map_mul, map_one, baseLocIncl4_algebraMap] at h0
  change baseLocIncl4 k i j (baseUnit k i j) * bE2 k i j = 1 at h0
  calc baseLocIncl4 k i j (baseUnit k i j)
      = baseLocIncl4 k i j (baseUnit k i j) * (bE2 k i j * bU2 k i j) := by
          rw [mul_comm (bE2 k i j), bU2_mul_bE2, mul_one]
    _ = (baseLocIncl4 k i j (baseUnit k i j) * bE2 k i j) * bU2 k i j := by ring
    _ = bU2 k i j := by rw [h0, one_mul]

theorem bundleZ2Trans_baseIncl (k : Type) [CommRing k] (m : ℕ) (i j : Fin 3)
    (p : MvPolynomial (Fin 2) k) :
    bundleZ2Trans k m i j (algebraMap (MvPolynomial (Fin 4) k) _ (baseIncl k p)) =
      baseLocIncl4 k i j (baseTrans k i j (algebraMap (MvPolynomial (Fin 2) k) _ p)) := by
  have h1 : (bundleZ2Trans k m i j).comp ((algebraMap (MvPolynomial (Fin 4) k) _).comp (baseIncl k)) =
      (baseLocIncl4 k i j).comp ((baseTrans k i j).comp (algebraMap (MvPolynomial (Fin 2) k) _)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [RingHom.comp_apply, bundleZ2Trans, baseTrans_algebraMap, baseChartToOverlap_C,
        baseLocIncl4_algebraMap]
    · intro r
      fin_cases r
      · change bundleZ2Trans k m i j (algebraMap _ _ (baseIncl k (X (0 : Fin 2)))) =
          baseLocIncl4 k i j (baseTrans k i j (algebraMap _ _ (X (0 : Fin 2))))
        simp [bundleZ2Trans, baseTrans_algebraMap, baseChartToOverlap, baseLocIncl4_baseUnit,
          baseLocIncl4_algebraMap, baseIncl_X]
      · change bundleZ2Trans k m i j (algebraMap _ _ (baseIncl k (X (1 : Fin 2)))) =
          baseLocIncl4 k i j (baseTrans k i j (algebraMap _ _ (X (1 : Fin 2))))
        simp [bundleZ2Trans, baseTrans_algebraMap, baseChartToOverlap, baseLocIncl4_baseUnit,
          baseLocIncl4_algebraMap, baseIncl_X]
  exact RingHom.congr_fun h1 p

theorem bundleZ2Trans_X2 (k : Type) [CommRing k] (m : ℕ) (i j : Fin 3) :
    bundleZ2Trans k m i j (algebraMap (MvPolynomial (Fin 4) k) _ (X 2)) =
      baseLocIncl4 k i j (baseUnit k i j ^ (2 * m)) *
        algebraMap (MvPolynomial (Fin 4) k) _ (X 2) := by
  simp [bundleZ2Trans, baseLocIncl4_baseUnit, map_pow]

theorem bundleZ2Trans_X3 (k : Type) [CommRing k] (m : ℕ) (i j : Fin 3) :
    bundleZ2Trans k m i j (algebraMap (MvPolynomial (Fin 4) k) _ (X 3)) =
      baseLocIncl4 k i j (baseUnit k i j ^ (3 * m)) *
        algebraMap (MvPolynomial (Fin 4) k) _ (X 3) := by
  simp [bundleZ2Trans, baseLocIncl4_baseUnit, map_pow]

/-- Global sections of `𝒪_P(1) ⊗ p_P^* 𝒪_{ℙ²}(d)` on `P = ℙ_{ℙ²_k}(𝒪 ⊕ 𝒪(2m) ⊕ 𝒪(3m))`:
degree-1 homogeneous fiber linear forms `α_i X_i + β_i Y_i + γ_i Z_i` (written on `Z ≠ 0` as
`α_i (X/Z) + β_i (Y/Z) + γ_i`) transforming by `u_{ij}^d` under weighted scaling
`(X_j, Y_j, Z_j) = (u_{ij}^{2m} X_i, u_{ij}^{3m} Y_i, Z_i)`. -/
structure BundleO1TwistGlobal (k : Type) [CommRing k] (m : ℕ) (d : ℤ) where
  /-- Linear form `α_i (X/Z) + β_i (Y/Z) + γ_i` on chart `U_i`. -/
  form : Fin 3 → MvPolynomial (Fin 4) k
  /-- Each `form i` is affine-linear in the fiber variables `(X/Z, Y/Z) = (X 2, X 3)`. -/
  isLinear : ∀ i : Fin 3, ∃ α β γ : MvPolynomial (Fin 2) k,
    form i = baseIncl k α * X 2 + baseIncl k β * X 3 + baseIncl k γ
  /-- Overlap compatibility under weighted fiber scaling and twist `u_{ij}^d`. -/
  compat : ∀ i j : Fin 3,
    bundleZ2Trans k m i j (algebraMap (MvPolynomial (Fin 4) k) _ (form j)) =
      baseLocIncl4 k i j (baseUnitZPow k i j d) *
        algebraMap (MvPolynomial (Fin 4) k) _ (form i)

/-- Evaluate fiber variables `(X 2, X 3)` at `(x, y)` in `Localization.Away (baseElem i j)`
while keeping base variables `(X 0, X 1)` intact. -/
def evalFiberOverlap (k : Type) [CommRing k] (i j : Fin 3)
    (x y : Localization.Away (baseElem k i j)) :
    Localization.Away (baseIncl k (baseElem k i j)) →+* Localization.Away (baseElem k i j) :=
  Localization.awayLift
    (eval₂Hom ((algebraMap (MvPolynomial (Fin 2) k) _).comp C)
      (fun idx : Fin 4 =>
        match idx with
        | 0 => algebraMap (MvPolynomial (Fin 2) k) _ (X 0)
        | 1 => algebraMap (MvPolynomial (Fin 2) k) _ (X 1)
        | 2 => x
        | 3 => y))
    (baseIncl k (baseElem k i j))
    (by
      have h : (eval₂Hom ((algebraMap (MvPolynomial (Fin 2) k)
          (Localization.Away (baseElem k i j))).comp C)
          (fun idx : Fin 4 =>
            match idx with
            | 0 => algebraMap (MvPolynomial (Fin 2) k) _ (X 0)
            | 1 => algebraMap (MvPolynomial (Fin 2) k) _ (X 1)
            | 2 => x
            | 3 => y)).comp (baseIncl k) = algebraMap (MvPolynomial (Fin 2) k) _ := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [RingHom.comp_apply]
        · intro r; fin_cases r <;> simp [RingHom.comp_apply]
      have h0 := RingHom.congr_fun h (baseElem k i j)
      simp only [RingHom.comp_apply] at h0
      rw [h0]
      exact IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (baseElem k i j)) (baseElem k i j))

theorem evalFiberOverlap_baseLocIncl4 (k : Type) [CommRing k] (i j : Fin 3)
    (x y z : Localization.Away (baseElem k i j)) :
    evalFiberOverlap k i j x y (baseLocIncl4 k i j z) = z := by
  have h : (evalFiberOverlap k i j x y).comp (baseLocIncl4 k i j) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers (baseElem k i j))
    apply MvPolynomial.ringHom_ext
    · intro c; simp [RingHom.comp_apply, evalFiberOverlap]
    · intro r; fin_cases r <;> simp [RingHom.comp_apply, evalFiberOverlap]
  exact RingHom.congr_fun h z

theorem evalFiberOverlap_X2 (k : Type) [CommRing k] (i j : Fin 3)
    (x y : Localization.Away (baseElem k i j)) :
    evalFiberOverlap k i j x y (algebraMap (MvPolynomial (Fin 4) k) _ (X 2)) = x := by
  simp [evalFiberOverlap]

theorem evalFiberOverlap_X3 (k : Type) [CommRing k] (i j : Fin 3)
    (x y : Localization.Away (baseElem k i j)) :
    evalFiberOverlap k i j x y (algebraMap (MvPolynomial (Fin 4) k) _ (X 3)) = y := by
  simp [evalFiberOverlap]

/-- Evaluating fiber coordinates `(X 2, X 3)` at `(0, 0), (1, 0), (0, 1)` uniquely determines
the coefficients `(α, β, γ)` of an affine-linear fiber form over `Localization.Away (baseElem i j)`. -/
theorem linearForm_coeff_eq (k : Type) [CommRing k] (i j : Fin 3)
    {a₁ b₁ c₁ a₂ b₂ c₂ : Localization.Away (baseElem k i j)}
    (h : baseLocIncl4 k i j a₁ *
           algebraMap (MvPolynomial (Fin 4) k) (Localization.Away (baseIncl k (baseElem k i j))) (X 2) +
         baseLocIncl4 k i j b₁ *
           algebraMap (MvPolynomial (Fin 4) k) (Localization.Away (baseIncl k (baseElem k i j))) (X 3) +
         baseLocIncl4 k i j c₁ =
         baseLocIncl4 k i j a₂ *
           algebraMap (MvPolynomial (Fin 4) k) (Localization.Away (baseIncl k (baseElem k i j))) (X 2) +
         baseLocIncl4 k i j b₂ *
           algebraMap (MvPolynomial (Fin 4) k) (Localization.Away (baseIncl k (baseElem k i j))) (X 3) +
         baseLocIncl4 k i j c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hc : c₁ = c₂ := by
    have h0 := congrArg (evalFiberOverlap k i j 0 0) h
    simpa only [map_add, map_mul, evalFiberOverlap_baseLocIncl4, evalFiberOverlap_X2,
      evalFiberOverlap_X3, mul_zero, add_zero, zero_add] using h0
  have ha : a₁ = a₂ := by
    have h1 := congrArg (evalFiberOverlap k i j 1 0) h
    simp only [map_add, map_mul, evalFiberOverlap_baseLocIncl4, evalFiberOverlap_X2,
      evalFiberOverlap_X3, mul_one, mul_zero, add_zero, hc] at h1
    exact add_right_cancel h1
  have hb : b₁ = b₂ := by
    have h2 := congrArg (evalFiberOverlap k i j 0 1) h
    simp only [map_add, map_mul, evalFiberOverlap_baseLocIncl4, evalFiberOverlap_X2,
      evalFiberOverlap_X3, mul_one, mul_zero, zero_add, hc] at h2
    exact add_right_cancel h2
  exact ⟨ha, hb, hc⟩

@[ext]
theorem BundleO1TwistGlobal.ext {k : Type} [CommRing k] {m : ℕ} {d : ℤ}
    {s t : BundleO1TwistGlobal k m d} (h : ∀ i, s.form i = t.form i) : s = t := by
  cases s; cases t; congr; funext i; exact h i

instance (k : Type) [CommRing k] (m : ℕ) (d : ℤ) : AddCommGroup (BundleO1TwistGlobal k m d) where
  zero := ⟨fun _ => 0, fun _ => ⟨0, 0, 0, by simp⟩, fun _ _ => by simp⟩
  add s t :=
    ⟨fun i => s.form i + t.form i,
     fun i => by
       obtain ⟨a₁, b₁, c₁, h₁⟩ := s.isLinear i
       obtain ⟨a₂, b₂, c₂, h₂⟩ := t.isLinear i
       refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, ?_⟩
       rw [h₁, h₂, map_add, map_add, map_add]; ring,
     fun i j => by simp only [map_add, s.compat i j, t.compat i j, mul_add]⟩
  neg s :=
    ⟨fun i => -s.form i,
     fun i => by
       obtain ⟨a, b, c, h⟩ := s.isLinear i
       refine ⟨-a, -b, -c, ?_⟩
       rw [h, map_neg, map_neg, map_neg]; ring,
     fun i j => by simp only [map_neg, s.compat i j, mul_neg]⟩
  sub s t :=
    ⟨fun i => s.form i - t.form i,
     fun i => by
       obtain ⟨a₁, b₁, c₁, h₁⟩ := s.isLinear i
       obtain ⟨a₂, b₂, c₂, h₂⟩ := t.isLinear i
       refine ⟨a₁ - a₂, b₁ - b₂, c₁ - c₂, ?_⟩
       rw [h₁, h₂, map_sub, map_sub, map_sub]; ring,
     fun i j => by
       simp only [sub_eq_add_neg, map_add, map_neg, s.compat i j, t.compat i j, mul_add, mul_neg]⟩
  nsmul n s :=
    ⟨fun i => n • s.form i,
     fun i => by
       obtain ⟨a, b, c, h⟩ := s.isLinear i
       refine ⟨n • a, n • b, n • c, ?_⟩
       simp only [h, nsmul_eq_mul, map_mul, map_natCast]; ring,
     fun i j => by simp only [nsmul_eq_mul, map_mul, map_natCast, s.compat i j]; ring⟩
  zsmul z s :=
    ⟨fun i => z • s.form i,
     fun i => by
       obtain ⟨a, b, c, h⟩ := s.isLinear i
       refine ⟨z • a, z • b, z • c, ?_⟩
       simp only [h, zsmul_eq_mul, map_mul, map_intCast]; ring,
     fun i j => by simp only [zsmul_eq_mul, map_mul, map_intCast, s.compat i j]; ring⟩
  nsmul_zero _ := BundleO1TwistGlobal.ext fun _ => zero_nsmul _
  nsmul_succ _ _ := BundleO1TwistGlobal.ext fun _ => succ_nsmul _ _
  zsmul_zero' _ := BundleO1TwistGlobal.ext fun _ => zero_zsmul _
  zsmul_succ' n s := BundleO1TwistGlobal.ext fun i => SubNegMonoid.zsmul_succ' n (s.form i)
  zsmul_neg' n s := BundleO1TwistGlobal.ext fun i => SubNegMonoid.zsmul_neg' n (s.form i)
  add_assoc _ _ _ := BundleO1TwistGlobal.ext fun _ => add_assoc _ _ _
  zero_add _ := BundleO1TwistGlobal.ext fun _ => zero_add _
  add_zero _ := BundleO1TwistGlobal.ext fun _ => add_zero _
  neg_add_cancel _ := BundleO1TwistGlobal.ext fun _ => neg_add_cancel _
  add_comm _ _ := BundleO1TwistGlobal.ext fun _ => add_comm _ _
  sub_eq_add_neg _ _ := BundleO1TwistGlobal.ext fun _ => sub_eq_add_neg _ _

instance (k : Type) [CommRing k] (m : ℕ) (d : ℤ) : Module k (BundleO1TwistGlobal k m d) where
  smul r s :=
    ⟨fun i => C r * s.form i,
     fun i => by
       obtain ⟨a, b, c, h⟩ := s.isLinear i
       refine ⟨C r * a, C r * b, C r * c, ?_⟩
       rw [h, map_mul, map_mul, map_mul, baseIncl_C]; ring,
     fun i j => by
       simp only [map_mul, s.compat i j]
       have hC : bundleZ2Trans k m i j (algebraMap (MvPolynomial (Fin 4) k) _ (C r)) =
           algebraMap (MvPolynomial (Fin 4) k) _ (C r) := by
         simp [bundleZ2Trans]
       rw [hC]; ring⟩
  one_smul _ := BundleO1TwistGlobal.ext fun _ => by change C 1 * _ = _; simp
  mul_smul _ _ _ := BundleO1TwistGlobal.ext fun _ => by
    change C (_ * _) * _ = C _ * (C _ * _)
    rw [map_mul, mul_assoc]
  smul_zero _ := BundleO1TwistGlobal.ext fun _ => by change C _ * 0 = 0; simp
  smul_add _ _ _ := BundleO1TwistGlobal.ext fun _ => by
    change C _ * (_ + _) = C _ * _ + C _ * _
    rw [mul_add]
  add_smul _ _ _ := BundleO1TwistGlobal.ext fun _ => by
    change C (_ + _) * _ = C _ * _ + C _ * _
    rw [map_add, add_mul]
  zero_smul _ := BundleO1TwistGlobal.ext fun _ => by change C 0 * _ = 0; simp

/-- **Global weighted `𝒪_P(1)` pushforward identification (closing open item 4 of
`WeierstrassRelativeStructure.lean` over `B = ℙ²_k`)**:
for every `d : ℤ` and weight `m : ℕ`, global sections of `𝒪_P(1) ⊗ p_P^* 𝒪_{ℙ²}(d)` on
`P = ℙ_{ℙ²_k}(𝒪 ⊕ 𝒪(2m) ⊕ 𝒪(3m))` are `k`-linearly equivalent to
`H⁰(ℙ², 𝒪(d)) × H⁰(ℙ², 𝒪(d - 2m)) × H⁰(ℙ², 𝒪(d - 3m))`.
(Exact sign verification: `γ` is the coefficient of `Z`, `α` of `X`, `β` of `Y`.) -/
def bundleO1TwistGlobalEquiv (k : Type) [CommRing k] (m : ℕ) (d : ℤ) :
    BundleO1TwistGlobal k m d ≃ₗ[k]
      CechTwistGlobal k d × CechTwistGlobal k (d - 2 * m) × CechTwistGlobal k (d - 3 * m) where
  toFun s :=
    let α := fun i => (s.isLinear i).choose
    let β := fun i => (s.isLinear i).choose_spec.choose
    let γ := fun i => (s.isLinear i).choose_spec.choose_spec.choose
    have hform : ∀ i, s.form i = baseIncl k (α i) * X 2 + baseIncl k (β i) * X 3 + baseIncl k (γ i) :=
      fun i => (s.isLinear i).choose_spec.choose_spec.choose_spec
    have hcoef : ∀ i j,
        baseTrans k i j (algebraMap _ _ (α j)) * baseUnit k i j ^ (2 * m) =
          baseUnitZPow k i j d * algebraMap _ _ (α i) ∧
        baseTrans k i j (algebraMap _ _ (β j)) * baseUnit k i j ^ (3 * m) =
          baseUnitZPow k i j d * algebraMap _ _ (β i) ∧
        baseTrans k i j (algebraMap _ _ (γ j)) =
          baseUnitZPow k i j d * algebraMap _ _ (γ i) := by
      intro i j
      have h := s.compat i j
      rw [hform j, hform i] at h
      simp only [map_add, map_mul, bundleZ2Trans_baseIncl, bundleZ2Trans_X2, bundleZ2Trans_X3] at h
      apply linearForm_coeff_eq k i j
      simp only [map_mul, baseLocIncl4_algebraMap]
      linear_combination h
    have hcancel : ∀ (i j : Fin 3) (n : ℕ) (x y : Localization.Away (baseElem k i j)),
        x * baseUnit k i j ^ n = baseUnitZPow k i j d * y →
        x = baseUnitZPow k i j (d - (n : ℤ)) * y := by
      intro i j n x y hxy
      have h1 : baseUnitZPow k i j (-(n : ℤ)) * baseUnit k i j ^ n = 1 := by
        rw [← baseUnitZPow_natCast, ← baseUnitZPow_add, neg_add_cancel, baseUnitZPow_zero]
      calc x = (x * baseUnit k i j ^ n) * baseUnitZPow k i j (-(n : ℤ)) := by
              rw [mul_assoc, mul_comm _ (baseUnitZPow _ _ _ _), h1, mul_one]
        _ = (baseUnitZPow k i j d * y) * baseUnitZPow k i j (-(n : ℤ)) := by rw [hxy]
        _ = (baseUnitZPow k i j d * baseUnitZPow k i j (-(n : ℤ))) * y := by ring
        _ = baseUnitZPow k i j (d - (n : ℤ)) * y := by
              rw [← baseUnitZPow_add, ← sub_eq_add_neg]
    (⟨γ, fun i j => (hcoef i j).2.2⟩,
     ⟨α, fun i j => by
       have := hcancel i j (2 * m) _ _ (hcoef i j).1
       simpa only [Nat.cast_mul, Nat.cast_ofNat] using this⟩,
     ⟨β, fun i j => by
       have := hcancel i j (3 * m) _ _ (hcoef i j).2.1
       simpa only [Nat.cast_mul, Nat.cast_ofNat] using this⟩)
  invFun t :=
    ⟨fun i => baseIncl k (t.2.1.sec i) * X 2 + baseIncl k (t.2.2.sec i) * X 3 + baseIncl k (t.1.sec i),
     fun i => ⟨t.2.1.sec i, t.2.2.sec i, t.1.sec i, rfl⟩,
     fun i j => by
       simp only [map_add, map_mul, bundleZ2Trans_baseIncl, bundleZ2Trans_X2, bundleZ2Trans_X3]
       rw [t.2.1.compat i j, t.2.2.compat i j, t.1.compat i j]
       have h2 : baseUnitZPow k i j (d - 2 * m) * baseUnit k i j ^ (2 * m) = baseUnitZPow k i j d := by
         rw [← baseUnitZPow_natCast, ← baseUnitZPow_add]
         congr 1; push_cast; ring
       have h3 : baseUnitZPow k i j (d - 3 * m) * baseUnit k i j ^ (3 * m) = baseUnitZPow k i j d := by
         rw [← baseUnitZPow_natCast, ← baseUnitZPow_add]
         congr 1; push_cast; ring
       have h2' : baseLocIncl4 k i j (baseUnitZPow k i j (d - 2 * m)) *
             baseLocIncl4 k i j (baseUnit k i j ^ (2 * m)) =
           baseLocIncl4 k i j (baseUnitZPow k i j d) := by
         rw [← map_mul, h2]
       have h3' : baseLocIncl4 k i j (baseUnitZPow k i j (d - 3 * m)) *
             baseLocIncl4 k i j (baseUnit k i j ^ (3 * m)) =
           baseLocIncl4 k i j (baseUnitZPow k i j d) := by
         rw [← map_mul, h3]
       simp only [map_mul, baseLocIncl4_algebraMap]
       linear_combination
         (algebraMap (MvPolynomial (Fin 4) k) _ (baseIncl k (t.2.1.sec i)) *
           algebraMap (MvPolynomial (Fin 4) k) _ (X 2)) * h2' +
         (algebraMap (MvPolynomial (Fin 4) k) _ (baseIncl k (t.2.2.sec i)) *
           algebraMap (MvPolynomial (Fin 4) k) _ (X 3)) * h3'⟩
  left_inv s := by
    apply BundleO1TwistGlobal.ext
    intro i
    exact ((s.isLinear i).choose_spec.choose_spec.choose_spec).symm
  right_inv t := by
    have heq_form : ∀ i,
        ∀ a b c : MvPolynomial (Fin 2) k,
        baseIncl k (t.2.1.sec i) * X 2 + baseIncl k (t.2.2.sec i) * X 3 + baseIncl k (t.1.sec i) =
          baseIncl k a * X 2 + baseIncl k b * X 3 + baseIncl k c →
        a = t.2.1.sec i ∧ b = t.2.2.sec i ∧ c = t.1.sec i := by
      intro i a b c hf
      have hloc := congrArg (algebraMap (MvPolynomial (Fin 4) k)
        (Localization.Away (baseIncl k (baseElem k i i)))) hf
      simp only [map_add, map_mul] at hloc
      have hcoeff := linearForm_coeff_eq k i i
        (a₁ := algebraMap (MvPolynomial (Fin 2) k) _ (t.2.1.sec i))
        (b₁ := algebraMap (MvPolynomial (Fin 2) k) _ (t.2.2.sec i))
        (c₁ := algebraMap (MvPolynomial (Fin 2) k) _ (t.1.sec i))
        (a₂ := algebraMap (MvPolynomial (Fin 2) k) _ a)
        (b₂ := algebraMap (MvPolynomial (Fin 2) k) _ b)
        (c₂ := algebraMap (MvPolynomial (Fin 2) k) _ c)
        (by simpa only [baseLocIncl4_algebraMap] using hloc)
      have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 2) k)
          (Localization.Away (baseElem k i i))) :=
        IsLocalization.injective (Localization.Away (baseElem k i i))
          (Submonoid.powers_le.mpr
            (show baseElem k i i ∈ nonZeroDivisors (MvPolynomial (Fin 2) k) by
              rw [baseElem_self]; exact one_mem _))
      exact ⟨(hinj hcoeff.1).symm, (hinj hcoeff.2.1).symm, (hinj hcoeff.2.2).symm⟩
    let ex := fun i : Fin 3 =>
      (⟨t.2.1.sec i, t.2.2.sec i, t.1.sec i, rfl⟩ :
        ∃ α β γ : MvPolynomial (Fin 2) k,
          baseIncl k (t.2.1.sec i) * X 2 + baseIncl k (t.2.2.sec i) * X 3 + baseIncl k (t.1.sec i) =
            baseIncl k α * X 2 + baseIncl k β * X 3 + baseIncl k γ)
    have hspec := fun i =>
      heq_form i (ex i).choose (ex i).choose_spec.choose
        (ex i).choose_spec.choose_spec.choose (ex i).choose_spec.choose_spec.choose_spec
    refine Prod.ext (CechTwistGlobal.ext fun i => (hspec i).2.2)
      (Prod.ext (CechTwistGlobal.ext fun i => (hspec i).1)
        (CechTwistGlobal.ext fun i => (hspec i).2.1))
  map_add' s₁ s₂ := by
    have heq_sum : ∀ i,
        let a₁ := (s₁.isLinear i).choose; let b₁ := (s₁.isLinear i).choose_spec.choose
        let c₁ := (s₁.isLinear i).choose_spec.choose_spec.choose
        let a₂ := (s₂.isLinear i).choose; let b₂ := (s₂.isLinear i).choose_spec.choose
        let c₂ := (s₂.isLinear i).choose_spec.choose_spec.choose
        let a := ((s₁ + s₂).isLinear i).choose; let b := ((s₁ + s₂).isLinear i).choose_spec.choose
        let c := ((s₁ + s₂).isLinear i).choose_spec.choose_spec.choose
        a = a₁ + a₂ ∧ b = b₁ + b₂ ∧ c = c₁ + c₂ := by
      intro i
      have h1 := (s₁.isLinear i).choose_spec.choose_spec.choose_spec
      have h2 := (s₂.isLinear i).choose_spec.choose_spec.choose_spec
      have h12 := ((s₁ + s₂).isLinear i).choose_spec.choose_spec.choose_spec
      have hEq : baseIncl k ((s₁ + s₂).isLinear i).choose * X 2 +
            baseIncl k ((s₁ + s₂).isLinear i).choose_spec.choose * X 3 +
            baseIncl k ((s₁ + s₂).isLinear i).choose_spec.choose_spec.choose =
          baseIncl k ((s₁.isLinear i).choose + (s₂.isLinear i).choose) * X 2 +
            baseIncl k ((s₁.isLinear i).choose_spec.choose + (s₂.isLinear i).choose_spec.choose) * X 3 +
            baseIncl k ((s₁.isLinear i).choose_spec.choose_spec.choose +
              (s₂.isLinear i).choose_spec.choose_spec.choose) :=
        h12.symm.trans ((congrArg₂ (· + ·) h1 h2).trans (by simp only [map_add]; ring))
      have hloc := congrArg (algebraMap (MvPolynomial (Fin 4) k)
        (Localization.Away (baseIncl k (baseElem k i i)))) hEq
      simp only [map_add, map_mul] at hloc
      have hcoeff := linearForm_coeff_eq k i i
        (a₁ := algebraMap (MvPolynomial (Fin 2) k) _ ((s₁ + s₂).isLinear i).choose)
        (b₁ := algebraMap (MvPolynomial (Fin 2) k) _ ((s₁ + s₂).isLinear i).choose_spec.choose)
        (c₁ := algebraMap (MvPolynomial (Fin 2) k) _ ((s₁ + s₂).isLinear i).choose_spec.choose_spec.choose)
        (a₂ := algebraMap (MvPolynomial (Fin 2) k) _ ((s₁.isLinear i).choose + (s₂.isLinear i).choose))
        (b₂ := algebraMap (MvPolynomial (Fin 2) k) _ ((s₁.isLinear i).choose_spec.choose + (s₂.isLinear i).choose_spec.choose))
        (c₂ := algebraMap (MvPolynomial (Fin 2) k) _ ((s₁.isLinear i).choose_spec.choose_spec.choose + (s₂.isLinear i).choose_spec.choose_spec.choose))
        (by simpa only [baseLocIncl4_algebraMap, map_add, map_mul] using hloc)
      have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 2) k)
          (Localization.Away (baseElem k i i))) :=
        IsLocalization.injective (Localization.Away (baseElem k i i))
          (Submonoid.powers_le.mpr
            (show baseElem k i i ∈ nonZeroDivisors (MvPolynomial (Fin 2) k) by
              rw [baseElem_self]; exact one_mem _))
      exact ⟨hinj hcoeff.1, hinj hcoeff.2.1, hinj hcoeff.2.2⟩
    refine Prod.ext (CechTwistGlobal.ext fun i => (heq_sum i).2.2)
      (Prod.ext (CechTwistGlobal.ext fun i => (heq_sum i).1)
        (CechTwistGlobal.ext fun i => (heq_sum i).2.1))
  map_smul' r s := by
    have heq_smul : ∀ i,
        let a := (s.isLinear i).choose; let b := (s.isLinear i).choose_spec.choose
        let c := (s.isLinear i).choose_spec.choose_spec.choose
        let a' := ((r • s).isLinear i).choose; let b' := ((r • s).isLinear i).choose_spec.choose
        let c' := ((r • s).isLinear i).choose_spec.choose_spec.choose
        a' = C r * a ∧ b' = C r * b ∧ c' = C r * c := by
      intro i
      have hs := (s.isLinear i).choose_spec.choose_spec.choose_spec
      have hrs := ((r • s).isLinear i).choose_spec.choose_spec.choose_spec
      have hEq : baseIncl k ((r • s).isLinear i).choose * X 2 +
            baseIncl k ((r • s).isLinear i).choose_spec.choose * X 3 +
            baseIncl k ((r • s).isLinear i).choose_spec.choose_spec.choose =
          baseIncl k (C r * (s.isLinear i).choose) * X 2 +
            baseIncl k (C r * (s.isLinear i).choose_spec.choose) * X 3 +
            baseIncl k (C r * (s.isLinear i).choose_spec.choose_spec.choose) :=
        hrs.symm.trans ((congrArg (C r * ·) hs).trans (by simp only [map_mul, baseIncl_C]; ring))
      have hloc := congrArg (algebraMap (MvPolynomial (Fin 4) k)
        (Localization.Away (baseIncl k (baseElem k i i)))) hEq
      simp only [map_add, map_mul] at hloc
      have hcoeff := linearForm_coeff_eq k i i
        (a₁ := algebraMap (MvPolynomial (Fin 2) k) _ ((r • s).isLinear i).choose)
        (b₁ := algebraMap (MvPolynomial (Fin 2) k) _ ((r • s).isLinear i).choose_spec.choose)
        (c₁ := algebraMap (MvPolynomial (Fin 2) k) _ ((r • s).isLinear i).choose_spec.choose_spec.choose)
        (a₂ := algebraMap (MvPolynomial (Fin 2) k) _ (C r * (s.isLinear i).choose))
        (b₂ := algebraMap (MvPolynomial (Fin 2) k) _ (C r * (s.isLinear i).choose_spec.choose))
        (c₂ := algebraMap (MvPolynomial (Fin 2) k) _ (C r * (s.isLinear i).choose_spec.choose_spec.choose))
        (by simpa only [baseLocIncl4_algebraMap, map_add, map_mul] using hloc)
      have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 2) k)
          (Localization.Away (baseElem k i i))) :=
        IsLocalization.injective (Localization.Away (baseElem k i i))
          (Submonoid.powers_le.mpr
            (show baseElem k i i ∈ nonZeroDivisors (MvPolynomial (Fin 2) k) by
              rw [baseElem_self]; exact one_mem _))
      exact ⟨hinj hcoeff.1, hinj hcoeff.2.1, hinj hcoeff.2.2⟩
    refine Prod.ext (CechTwistGlobal.ext fun i => (heq_smul i).2.2)
      (Prod.ext (CechTwistGlobal.ext fun i => (heq_smul i).1)
        (CechTwistGlobal.ext fun i => (heq_smul i).2.1))

/-- Cast `CechTwistGlobal k d₁ ≃ₗ[k] CechTwistGlobal k d₂` along a degree equality `d₁ = d₂`. -/
def cechTwistCast (k : Type) [CommRing k] {d₁ d₂ : ℤ} (h : d₁ = d₂) :
    CechTwistGlobal k d₁ ≃ₗ[k] CechTwistGlobal k d₂ := by
  subst h
  exact LinearEquiv.refl k _

/-- Specializing `bundleO1TwistGlobalEquiv` to `d = 0`:
`H⁰(P, 𝒪_P(1)) ≃ₗ[k] H⁰(ℙ², 𝒪) × H⁰(ℙ², 𝒪(-2m)) × H⁰(ℙ², 𝒪(-3m))`
(literally `H⁰(ℙ², 𝒪 ⊕ L⁻² ⊕ L⁻³)` for `L = 𝒪(m)`). -/
def bundleO1GlobalEquiv (k : Type) [CommRing k] (m : ℕ) :
    BundleO1TwistGlobal k m 0 ≃ₗ[k]
      CechTwistGlobal k 0 × CechTwistGlobal k (-(2 * m : ℤ)) × CechTwistGlobal k (-(3 * m : ℤ)) :=
  (bundleO1TwistGlobalEquiv k m 0).trans <|
    (LinearEquiv.refl k (CechTwistGlobal k 0)).prodCongr <|
      (cechTwistCast k (by ring : (0 : ℤ) - 2 * m = -(2 * m : ℤ))).prodCongr
        (cechTwistCast k (by ring : (0 : ℤ) - 3 * m = -(3 * m : ℤ)))

/-- Helper: in `MvPolynomial (Fin 2) k`, clearing denominators in `X 0 ^ n * p(X 0⁻¹, X 1 / X 0) = X 0 ^ r * q`
forces `v 0 + v 1 + r ≤ n` for every monomial `v ∈ p.support`. -/
theorem mvPoly_deg_bound_of_transition (k : Type) [Field k] (p q : MvPolynomial (Fin 2) k)
    (n r : ℕ)
    (h : baseTrans k 1 0 (algebraMap (MvPolynomial (Fin 2) k) _ p) =
      baseUnit k 1 0 ^ n * algebraMap (MvPolynomial (Fin 2) k) _ (X 0 ^ r * q)) :
    ∀ v ∈ p.support, v 0 + v 1 + r ≤ n := by
  let alg : MvPolynomial (Fin 2) k →+* Localization.Away (baseElem k 1 0) :=
    algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k 1 0))
  let D : ℕ := max n p.totalDegree
  have hbe : baseElem k 1 0 = X 0 := baseElem_1_0 k
  have hX0 : alg (X 0) * baseUnit k 1 0 = 1 := by
    rw [← hbe, mul_comm]; exact baseUnit_mul_baseElem k 1 0
  let P : MvPolynomial (Fin 2) k :=
    ∑ w ∈ p.support, monomial (Finsupp.single 0 (D - (w 0 + w 1)) + Finsupp.single 1 (w 1)) (p.coeff w)
  have hP_eq : alg P = alg (X 0 ^ (D - n + r) * q) := by
    have hD_ge_n : n ≤ D := le_max_left _ _
    have hmapP : alg P =
        alg (X 0 ^ D) * baseTrans k 1 0 (algebraMap (MvPolynomial (Fin 2) k) _ p) := by
      conv_rhs => rw [p.as_sum]
      simp only [P, alg, map_sum, Finset.mul_sum, baseTrans_algebraMap]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hw_deg : w 0 + w 1 ≤ D := by
        have h1 : w.sum (fun _ e => e) ≤ p.totalDegree := le_totalDegree hw
        have h2 : w.sum (fun _ e => e) = w 0 + w 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        exact (h2 ▸ h1).trans (le_max_right _ _)
      have hs0 : baseChartToOverlap k 1 0 (X 0) = baseUnit k 1 0 := by
        have h0 := baseChartToOverlap_dehomP2_X k 1 0 1
        rw [show (1 : Fin 3) = (p2OtherIdx 0 0).1 from rfl, dehomP2_X_other,
          baseElem_self, map_one, mul_one] at h0
        exact h0
      have hs1 : baseChartToOverlap k 1 0 (X 1) = baseUnit k 1 0 * alg (X 1) := by
        have h1 := baseChartToOverlap_dehomP2_X k 1 0 2
        rw [show (2 : Fin 3) = (p2OtherIdx 0 1).1 from rfl, dehomP2_X_other] at h1
        have hbe2 : baseElem k 1 2 = X 1 := by
          rw [baseElem, show (2 : Fin 3) = (p2OtherIdx 1 1).1 from rfl, dehomP2_X_other]
        change baseChartToOverlap k 1 0 (X 1) = baseUnit k 1 0 * alg (baseElem k 1 2) at h1
        rw [hbe2] at h1
        exact h1
      change alg (monomial (Finsupp.single 0 (D - (w 0 + w 1)) + Finsupp.single 1 (w 1)) (p.coeff w)) =
        alg (X 0 ^ D) *
          eval₂Hom (alg.comp C)
            (fun r => baseUnit k 1 0 * alg (baseElem k 1 (p2OtherIdx 0 r).1))
            (monomial w (p.coeff w))
      rw [eval₂Hom_monomial, RingHom.comp_apply]
      have hprod : w.prod (fun i e => (baseUnit k 1 0 * alg (baseElem k 1 (p2OtherIdx 0 i).1)) ^ e) =
          baseUnit k 1 0 ^ (w 0 + w 1) * alg (X 1 ^ w 1) := by
        rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
        have he0 : baseUnit k 1 0 * alg (baseElem k 1 (p2OtherIdx 0 0).1) = baseUnit k 1 0 := by
          simpa [baseChartToOverlap, eval₂Hom_X'] using hs0
        have he1 : baseUnit k 1 0 * alg (baseElem k 1 (p2OtherIdx 0 1).1) = baseUnit k 1 0 * alg (X 1) := by
          simpa [baseChartToOverlap, eval₂Hom_X'] using hs1
        rw [he0, he1, mul_pow, map_pow, ← mul_assoc, ← pow_add]
      rw [hprod]
      have hmon : (monomial (Finsupp.single 0 (D - (w 0 + w 1)) + Finsupp.single 1 (w 1)) (p.coeff w) :
          MvPolynomial (Fin 2) k) = C (p.coeff w) * X 0 ^ (D - (w 0 + w 1)) * X 1 ^ w 1 := by
        simp [X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial]
      rw [hmon]
      simp only [map_mul, map_pow]
      have hsplit : alg (X 0) ^ D =
          alg (X 0) ^ (D - (w 0 + w 1)) * alg (X 0) ^ (w 0 + w 1) := by
        rw [← pow_add, Nat.sub_add_cancel hw_deg]
      rw [hsplit]
      have hcancel : alg (X 0) ^ (w 0 + w 1) * baseUnit k 1 0 ^ (w 0 + w 1) = 1 := by
        rw [← mul_pow, hX0, one_pow]
      change alg (C (p.coeff w)) * alg (X 0) ^ (D - (w 0 + w 1)) * alg (X 1) ^ w 1 =
        alg (X 0) ^ (D - (w 0 + w 1)) * alg (X 0) ^ (w 0 + w 1) *
          (alg (C (p.coeff w)) * (baseUnit k 1 0 ^ (w 0 + w 1) * alg (X 1) ^ w 1))
      calc alg (C (p.coeff w)) * alg (X 0) ^ (D - (w 0 + w 1)) * alg (X 1) ^ w 1
          = (alg (X 0) ^ (w 0 + w 1) * baseUnit k 1 0 ^ (w 0 + w 1)) *
              (alg (C (p.coeff w)) * alg (X 0) ^ (D - (w 0 + w 1)) * alg (X 1) ^ w 1) := by
                rw [hcancel, one_mul]
        _ = alg (X 0) ^ (D - (w 0 + w 1)) * alg (X 0) ^ (w 0 + w 1) *
              (alg (C (p.coeff w)) * (baseUnit k 1 0 ^ (w 0 + w 1) * alg (X 1) ^ w 1)) := by ring
    rw [hmapP, h]
    have hsplit : (X 0 : MvPolynomial (Fin 2) k) ^ D = X 0 ^ (D - n) * X 0 ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hD_ge_n]
    have hcancel : alg (X 0) ^ n * baseUnit k 1 0 ^ n = 1 := by
      rw [← mul_pow, hX0, one_pow]
    rw [hsplit]
    simp only [alg, map_mul, map_pow]
    change (alg (X 0) ^ (D - n) * alg (X 0) ^ n) *
          (baseUnit k 1 0 ^ n * (alg (X 0) ^ r * alg q)) =
        alg (X 0) ^ (D - n + r) * alg q
    calc (alg (X 0) ^ (D - n) * alg (X 0) ^ n) *
          (baseUnit k 1 0 ^ n * (alg (X 0) ^ r * alg q))
        = (alg (X 0) ^ n * baseUnit k 1 0 ^ n) *
            (alg (X 0) ^ (D - n) * alg (X 0) ^ r * alg q) := by ring
      _ = alg (X 0) ^ (D - n + r) * alg q := by rw [hcancel, one_mul, pow_add]
  have hinj : Function.Injective alg :=
    IsLocalization.injective (Localization.Away (baseElem k 1 0))
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (baseElem_ne_zero k 1 0)))
  have hpoly : P = X 0 ^ (D - n + r) * q := hinj hP_eq
  intro v hv
  by_contra hlt
  push Not at hlt
  have hdeg_v : v 0 + v 1 ≤ D := by
    have h1 : v.sum (fun _ e => e) ≤ p.totalDegree := le_totalDegree hv
    have h2 : v.sum (fun _ e => e) = v 0 + v 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    exact (h2 ▸ h1).trans (le_max_right _ _)
  let m0 : Fin 2 →₀ ℕ := Finsupp.single 0 (D - (v 0 + v 1)) + Finsupp.single 1 (v 1)
  have hcoeff_R : (X 0 ^ (D - n + r) * q).coeff m0 = 0 := by
    rw [X_pow_eq_monomial, coeff_monomial_mul']
    have hnot : ¬ Finsupp.single (0 : Fin 2) (D - n + r) ≤ m0 := by
      intro hle
      have h0 := hle 0
      simp only [m0, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne' (by decide : (1 : Fin 2) ≠ 0), add_zero] at h0
      omega
    exact ite_eq_right hnot
  have hcoeff_L : P.coeff m0 = p.coeff v := by
    rw [coeff_sum]
    have hsingle : ∀ w ∈ p.support,
        (monomial (Finsupp.single 0 (D - (w 0 + w 1)) + Finsupp.single 1 (w 1)) (p.coeff w)).coeff m0 =
          if w = v then p.coeff v else 0 := by
      intro w hw
      have hw_deg : w 0 + w 1 ≤ D := by
        have h1 : w.sum (fun _ e => e) ≤ p.totalDegree := le_totalDegree hw
        have h2 : w.sum (fun _ e => e) = w 0 + w 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        exact (h2 ▸ h1).trans (le_max_right _ _)
      rw [coeff_monomial]
      by_cases h1 : (Finsupp.single 0 (D - (w 0 + w 1)) + Finsupp.single 1 (w 1) : Fin 2 →₀ ℕ) = m0
      · rw [ite_eq_left h1]
        by_cases h2 : w = v
        · rw [ite_eq_left h2]; subst h2; rfl
        · rw [ite_eq_right h2]; exfalso; apply h2
          have c0 := DFunLike.congr_fun h1 0
          have c1 := DFunLike.congr_fun h1 1
          simp only [m0, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne' (by decide : (1 : Fin 2) ≠ 0),
            Finsupp.single_eq_of_ne' (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at c0 c1
          ext i; fin_cases i
          · change w 0 = v 0; omega
          · change w 1 = v 1; omega
      · rw [ite_eq_right h1]
        by_cases h2 : w = v
        · rw [ite_eq_left h2]; exfalso; apply h1; subst h2; rfl
        · rw [ite_eq_right h2]
    rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' p.support v]
    exact ite_eq_left hv
  have hzero : p.coeff v = 0 := by rw [← hcoeff_L, hpoly, hcoeff_R]
  exact (mem_support_iff.mp hv) hzero

/-- Negative twists on `ℙ²_k` have no nonzero Čech global sections (`H⁰(ℙ², 𝒪(d)) = 0` for `d < 0`). -/
theorem cechTwistGlobal_subsingleton_of_neg (k : Type) [Field k] {d : ℤ} (hd : d < 0) :
    Subsingleton (CechTwistGlobal k d) := by
  have hs0_zero : ∀ s : CechTwistGlobal k d, s.sec 0 = 0 := by
    intro s
    obtain ⟨r, hr⟩ : ∃ r : ℕ, d = -((r + 1 : ℕ) : ℤ) := ⟨(-d - 1).toNat, by omega⟩
    have hc := s.compat 1 0
    have hpow : baseUnitZPow k 1 0 d =
        algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k 1 0))
          (baseElem k 1 0) ^ (r + 1) := by
      rw [congrArg (baseUnitZPow k 1 0) hr, baseUnitZPow_neg_natCast]
    rw [hpow] at hc
    have hbe_alg := congrArg
      (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k 1 0)))
      (baseElem_1_0 k)
    rw [hbe_alg, ← map_pow, ← map_mul] at hc
    have hdeg := mvPoly_deg_bound_of_transition k (s.sec 0) (s.sec 1) 0 (r + 1) (by simpa using hc)
    by_contra hne
    have hsupp : (s.sec 0).support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      apply hne
      rw [(s.sec 0).as_sum, hempty, Finset.sum_empty]
    obtain ⟨v, hv⟩ := hsupp
    have := hdeg v hv
    omega
  refine Subsingleton.intro fun s t => CechTwistGlobal.ext fun i => ?_
  have hzero : ∀ u : CechTwistGlobal k d, u.sec i = 0 := by
    intro u
    have hc := u.compat 0 i
    rw [hs0_zero u, map_zero, mul_zero] at hc
    have hinv := RingHom.congr_fun (baseTrans_inv k i 0) (algebraMap _ _ (u.sec i))
    simp only [RingHom.comp_apply, RingHom.id_apply] at hinv
    have h1 : baseTrans k i 0 (baseTrans k 0 i (algebraMap _ _ (u.sec i))) =
        algebraMap _ _ (u.sec i) := hinv
    rw [hc, map_zero] at h1
    have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 2) k)
        (Localization.Away (baseElem k i 0))) :=
      IsLocalization.injective _
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (baseElem_ne_zero k i 0)))
    exact hinj (by rw [← h1, map_zero])
  rw [hzero s, hzero t]

/-- Homogenize a polynomial `p ∈ k[s, t]` of total degree `≤ n` into `homogeneousSubmodule (Fin 3) k n`. -/
def homogFromP2 (k : Type) [CommRing k] (n : ℕ) (p : MvPolynomial (Fin 2) k) :
    MvPolynomial (Fin 3) k :=
  ∑ v ∈ p.support,
    monomial (Finsupp.single 0 (n - (v 0 + v 1)) + Finsupp.single 1 (v 0) + Finsupp.single 2 (v 1))
      (p.coeff v)

theorem homogFromP2_isHomogeneous (k : Type) [CommRing k] (n : ℕ) (p : MvPolynomial (Fin 2) k)
    (hdeg : ∀ v ∈ p.support, v 0 + v 1 ≤ n) :
    (homogFromP2 k n p).IsHomogeneous n := by
  refine IsHomogeneous.sum p.support _ n fun v hv => ?_
  apply isHomogeneous_monomial
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne' (by decide : (1 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne' (by decide : (2 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne' (by decide : (0 : Fin 3) ≠ 1),
    Finsupp.single_eq_of_ne' (by decide : (2 : Fin 3) ≠ 1),
    Finsupp.single_eq_of_ne' (by decide : (0 : Fin 3) ≠ 2),
    Finsupp.single_eq_of_ne' (by decide : (1 : Fin 3) ≠ 2), add_zero, zero_add]
  have hv' := hdeg v hv
  omega

private theorem dehomP2_zero_eq_eval₂ (k : Type) [CommRing k] :
    dehomP2 k 0 = eval₂Hom (C : k →+* MvPolynomial (Fin 2) k)
      (fun i : Fin 3 =>
        match i with
        | 0 => (1 : MvPolynomial (Fin 2) k)
        | 1 => (X 0 : MvPolynomial (Fin 2) k)
        | 2 => (X 1 : MvPolynomial (Fin 2) k)) := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp
  · intro i
    fin_cases i
    · change dehomP2 k 0 (X 0) = eval₂Hom _ _ (X 0)
      rw [eval₂Hom_X']; exact dehomP2_X_self k 0
    · change dehomP2 k 0 (X 1) = eval₂Hom _ _ (X 1)
      rw [eval₂Hom_X']; exact dehomP2_X_other k 0 0
    · change dehomP2 k 0 (X 2) = eval₂Hom _ _ (X 2)
      rw [eval₂Hom_X']; exact dehomP2_X_other k 0 1

theorem dehomP2_zero_homogFromP2 (k : Type) [CommRing k] (n : ℕ) (p : MvPolynomial (Fin 2) k) :
    dehomP2 k 0 (homogFromP2 k n p) = p := by
  unfold homogFromP2
  rw [map_sum]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [dehomP2_zero_eq_eval₂ k, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp),
    Fin.prod_univ_three]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne' (by decide : (1 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne' (by decide : (2 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne' (by decide : (0 : Fin 3) ≠ 1),
    Finsupp.single_eq_of_ne' (by decide : (2 : Fin 3) ≠ 1),
    Finsupp.single_eq_of_ne' (by decide : (0 : Fin 3) ≠ 2),
    Finsupp.single_eq_of_ne' (by decide : (1 : Fin 3) ≠ 2), add_zero, zero_add, one_pow, one_mul]
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]

theorem homogFromP2_dehomP2_zero (k : Type) [CommRing k] (n : ℕ)
    {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous n) :
    homogFromP2 k n (dehomP2 k 0 F) = F := by
  have hdehom : dehomP2 k 0 F =
      ∑ w ∈ F.support, monomial (Finsupp.single 0 (w 1) + Finsupp.single 1 (w 2)) (F.coeff w) := by
    conv_lhs => rw [F.as_sum, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [dehomP2_zero_eq_eval₂ k, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp),
      Fin.prod_univ_three]
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne' (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne' (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add,
      one_pow, one_mul]
  have hlin : ∀ (p : MvPolynomial (Fin 2) k) (hdeg : ∀ v ∈ p.support, v 0 + v 1 ≤ n)
      (w : Fin 3 →₀ ℕ),
      (homogFromP2 k n p).coeff w =
        if w 0 + w 1 + w 2 = n then p.coeff (Finsupp.single 0 (w 1) + Finsupp.single 1 (w 2)) else 0 := by
    intro p hdeg w
    rw [homogFromP2, coeff_sum]
    let v0 : Fin 2 →₀ ℕ := Finsupp.single 0 (w 1) + Finsupp.single 1 (w 2)
    by_cases hw : w 0 + w 1 + w 2 = n
    · rw [ite_eq_left hw]
      have hterm : ∀ v ∈ p.support,
          (monomial (Finsupp.single 0 (n - (v 0 + v 1)) + Finsupp.single 1 (v 0) + Finsupp.single 2 (v 1))
            (p.coeff v)).coeff w = if v = v0 then p.coeff v0 else 0 := by
        intro v hv
        rw [coeff_monomial]
        by_cases h1 : (Finsupp.single 0 (n - (v 0 + v 1)) + Finsupp.single 1 (v 0) +
            Finsupp.single 2 (v 1) : Fin 3 →₀ ℕ) = w
        · rw [ite_eq_left h1]
          by_cases h2 : v = v0
          · rw [ite_eq_left h2]; subst h2; rfl
          · rw [ite_eq_right h2]; exfalso; apply h2
            have c1 := DFunLike.congr_fun h1 1
            have c2 := DFunLike.congr_fun h1 2
            simp only [Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne' (by decide : (0 : Fin 3) ≠ 1),
              Finsupp.single_eq_of_ne' (by decide : (2 : Fin 3) ≠ 1),
              Finsupp.single_eq_of_ne' (by decide : (0 : Fin 3) ≠ 2),
              Finsupp.single_eq_of_ne' (by decide : (1 : Fin 3) ≠ 2), add_zero, zero_add] at c1 c2
            ext r; fin_cases r
            · change v 0 = v0 0; simp [v0, c1]
            · change v 1 = v0 1; simp [v0, c2]
        · rw [ite_eq_right h1]
          by_cases h2 : v = v0
          · rw [ite_eq_left h2]; exfalso; apply h1; subst h2
            have hv0 : v0 0 = w 1 ∧ v0 1 = w 2 := by simp [v0]
            ext i; fin_cases i
            · change ((Finsupp.single 0 (n - (v0 0 + v0 1)) + Finsupp.single 1 (v0 0) +
                Finsupp.single 2 (v0 1)) : Fin 3 →₀ ℕ) 0 = w 0
              simp [hv0.1, hv0.2]; omega
            · change ((Finsupp.single 0 (n - (v0 0 + v0 1)) + Finsupp.single 1 (v0 0) +
                Finsupp.single 2 (v0 1)) : Fin 3 →₀ ℕ) 1 = w 1
              simp [hv0.1]
            · change ((Finsupp.single 0 (n - (v0 0 + v0 1)) + Finsupp.single 1 (v0 0) +
                Finsupp.single 2 (v0 1)) : Fin 3 →₀ ℕ) 2 = w 2
              simp [hv0.2]
          · rw [ite_eq_right h2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' p.support v0]
      split_ifs with hv0
      · rfl
      · exact (notMem_support_iff.mp hv0).symm
    · rw [ite_eq_right hw]
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [coeff_monomial]
      split_ifs with h1
      · exfalso; apply hw
        have c0 := DFunLike.congr_fun h1 0
        have c1 := DFunLike.congr_fun h1 1
        have c2 := DFunLike.congr_fun h1 2
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne' (by decide : (1 : Fin 3) ≠ 0),
          Finsupp.single_eq_of_ne' (by decide : (2 : Fin 3) ≠ 0),
          Finsupp.single_eq_of_ne' (by decide : (0 : Fin 3) ≠ 1),
          Finsupp.single_eq_of_ne' (by decide : (2 : Fin 3) ≠ 1),
          Finsupp.single_eq_of_ne' (by decide : (0 : Fin 3) ≠ 2),
          Finsupp.single_eq_of_ne' (by decide : (1 : Fin 3) ≠ 2), add_zero, zero_add] at c0 c1 c2
        have hv' := hdeg v hv
        omega
      · rfl
  have hdeg_dehom : ∀ v ∈ (dehomP2 k 0 F).support, v 0 + v 1 ≤ n := by
    intro v hv
    have hne := mem_support_iff.mp hv
    rw [hdehom, coeff_sum] at hne
    obtain ⟨w, hw, hcw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [coeff_monomial] at hcw
    split_ifs at hcw with hwv
    · have hd : w.degree = n := by
        rw [Finsupp.degree_eq_weight_one]; exact hF (mem_support_iff.mp hw)
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hd
      have c0 := DFunLike.congr_fun hwv 0
      have c1 := DFunLike.congr_fun hwv 1
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne' (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne' (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at c0 c1
      omega
    · exact (hcw rfl).elim
  ext w
  rw [hlin (dehomP2 k 0 F) hdeg_dehom w]
  by_cases hw : w 0 + w 1 + w 2 = n
  · rw [ite_eq_left hw, hdehom, coeff_sum]
    have hterm : ∀ u ∈ F.support,
        (monomial (Finsupp.single (0 : Fin 2) (u 1) + Finsupp.single (1 : Fin 2) (u 2)) (F.coeff u)).coeff
          (Finsupp.single (0 : Fin 2) (w 1) + Finsupp.single (1 : Fin 2) (w 2)) =
        if u = w then F.coeff w else 0 := by
      intro u hu
      rw [coeff_monomial]
      by_cases h1 : (Finsupp.single (0 : Fin 2) (u 1) + Finsupp.single (1 : Fin 2) (u 2)) =
          Finsupp.single (0 : Fin 2) (w 1) + Finsupp.single (1 : Fin 2) (w 2)
      · rw [ite_eq_left h1]
        by_cases h2 : u = w
        · rw [ite_eq_left h2]; subst h2; rfl
        · rw [ite_eq_right h2]; exfalso; apply h2
          have c0 := DFunLike.congr_fun h1 0
          have c1 := DFunLike.congr_fun h1 1
          simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne' (by decide : (1 : Fin 2) ≠ 0),
            Finsupp.single_eq_of_ne' (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at c0 c1
          have hu_d : u.degree = n := by
            rw [Finsupp.degree_eq_weight_one]; exact hF (mem_support_iff.mp hu)
          rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hu_d
          ext i; fin_cases i
          · change u 0 = w 0; omega
          · change u 1 = w 1; omega
          · change u 2 = w 2; omega
      · rw [ite_eq_right h1]
        by_cases h2 : u = w
        · rw [ite_eq_left h2]; exfalso; apply h1; subst h2; rfl
        · rw [ite_eq_right h2]
    refine (Finset.sum_congr rfl hterm).trans ?_
    rw [Finset.sum_ite_eq' F.support w]
    split_ifs with hmem
    · rfl
    · exact (notMem_support_iff.mp hmem).symm
  · rw [ite_eq_right hw]
    by_contra hne
    have hd : w.degree = n := by
      rw [Finsupp.degree_eq_weight_one]; exact hF (Ne.symm hne)
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hd
    exact hw hd

/-- For every natural `n : ℕ`, Čech global sections of `𝒪_{ℙ²}(n)` on the 3-chart cover are
`k`-linearly equivalent to homogeneous degree-`n` polynomials in `k[x₀, x₁, x₂]`. -/
def cechTwistGlobalEquivHomog (k : Type) [Field k] (n : ℕ) :
    CechTwistGlobal k (n : ℤ) ≃ₗ[k] homogeneousSubmodule (Fin 3) k n where
  toFun s :=
    ⟨homogFromP2 k n (s.sec 0),
     homogFromP2_isHomogeneous k n (s.sec 0) fun v hv => by
       have hc := s.compat 1 0
       rw [baseUnitZPow_natCast] at hc
       simpa using mvPoly_deg_bound_of_transition k (s.sec 0) (s.sec 1) n 0 (by simpa using hc) v hv⟩
  invFun F :=
    ⟨fun i => dehomP2 k i F.1, fun i j => by
      rw [baseUnitZPow_natCast]
      exact baseTrans_dehomP2_homogeneous k i j F.2⟩
  left_inv s := by
    apply CechTwistGlobal.ext
    intro i
    have h0 : dehomP2 k 0 (homogFromP2 k n (s.sec 0)) = s.sec 0 :=
      dehomP2_zero_homogFromP2 k n (s.sec 0)
    have hF : (homogFromP2 k n (s.sec 0)).IsHomogeneous n :=
      homogFromP2_isHomogeneous k n (s.sec 0) fun v hv => by
        have hc := s.compat 1 0
        rw [baseUnitZPow_natCast] at hc
        simpa using mvPoly_deg_bound_of_transition k (s.sec 0) (s.sec 1) n 0 (by simpa using hc) v hv
    have hc1 := baseTrans_dehomP2_homogeneous k 0 i hF
    rw [h0] at hc1
    have hc2 := s.compat 0 i
    rw [baseUnitZPow_natCast] at hc2
    have heq : baseTrans k 0 i (algebraMap _ _ (dehomP2 k i (homogFromP2 k n (s.sec 0)))) =
        baseTrans k 0 i (algebraMap _ _ (s.sec i)) := hc1.trans hc2.symm
    have hinv := congrArg (baseTrans k i 0) heq
    have hi0 := RingHom.congr_fun (baseTrans_inv k i 0)
    have h1 : baseTrans k i 0 (baseTrans k 0 i (algebraMap _ _ (dehomP2 k i (homogFromP2 k n (s.sec 0))))) =
        algebraMap _ _ (dehomP2 k i (homogFromP2 k n (s.sec 0))) := hi0 _
    have h2 : baseTrans k i 0 (baseTrans k 0 i (algebraMap _ _ (s.sec i))) =
        algebraMap _ _ (s.sec i) := hi0 _
    rw [h1, h2] at hinv
    have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 2) k)
        (Localization.Away (baseElem k i 0))) :=
      IsLocalization.injective _
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (baseElem_ne_zero k i 0)))
    exact hinj hinv
  right_inv F := Subtype.ext (by
    change homogFromP2 k n (dehomP2 k 0 F.1) = F.1
    exact homogFromP2_dehomP2_zero k n F.2)
  map_add' s t := Subtype.ext (by
    change homogFromP2 k n (s.sec 0 + t.sec 0) = homogFromP2 k n (s.sec 0) + homogFromP2 k n (t.sec 0)
    ext w
    have hdeg_s : ∀ v ∈ (s.sec 0).support, v 0 + v 1 ≤ n := fun v hv => by
      have hc := s.compat 1 0; rw [baseUnitZPow_natCast] at hc
      simpa using mvPoly_deg_bound_of_transition k (s.sec 0) (s.sec 1) n 0 (by simpa using hc) v hv
    have hdeg_t : ∀ v ∈ (t.sec 0).support, v 0 + v 1 ≤ n := fun v hv => by
      have hc := t.compat 1 0; rw [baseUnitZPow_natCast] at hc
      simpa using mvPoly_deg_bound_of_transition k (t.sec 0) (t.sec 1) n 0 (by simpa using hc) v hv
    have hdeg_st : ∀ v ∈ (s.sec 0 + t.sec 0).support, v 0 + v 1 ≤ n := fun v hv => by
      have hmem := Finset.mem_union.mp (support_add hv)
      exact hmem.elim (hdeg_s v) (hdeg_t v)
    have hcoeff : ∀ (p : MvPolynomial (Fin 2) k) (_ : ∀ v ∈ p.support, v 0 + v 1 ≤ n),
        (homogFromP2 k n p).coeff w =
          if w 0 + w 1 + w 2 = n then p.coeff (Finsupp.single 0 (w 1) + Finsupp.single 1 (w 2)) else 0 := by
      intro p hdeg
      rw [homogFromP2, coeff_sum]
      let v0 : Fin 2 →₀ ℕ := Finsupp.single 0 (w 1) + Finsupp.single 1 (w 2)
      by_cases hw : w 0 + w 1 + w 2 = n
      · rw [ite_eq_left hw]
        have hterm : ∀ v ∈ p.support,
            (monomial (Finsupp.single 0 (n - (v 0 + v 1)) + Finsupp.single 1 (v 0) + Finsupp.single 2 (v 1))
              (p.coeff v)).coeff w = if v = v0 then p.coeff v0 else 0 := by
          intro v hv
          rw [coeff_monomial]
          by_cases h1 : (Finsupp.single 0 (n - (v 0 + v 1)) + Finsupp.single 1 (v 0) +
              Finsupp.single 2 (v 1) : Fin 3 →₀ ℕ) = w
          · rw [ite_eq_left h1]
            by_cases h2 : v = v0
            · rw [ite_eq_left h2]; subst h2; rfl
            · rw [ite_eq_right h2]; exfalso; apply h2
              have c1 := DFunLike.congr_fun h1 1
              have c2 := DFunLike.congr_fun h1 2
              simp only [Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne' (by decide : (0 : Fin 3) ≠ 1),
                Finsupp.single_eq_of_ne' (by decide : (2 : Fin 3) ≠ 1),
                Finsupp.single_eq_of_ne' (by decide : (0 : Fin 3) ≠ 2),
                Finsupp.single_eq_of_ne' (by decide : (1 : Fin 3) ≠ 2), add_zero, zero_add] at c1 c2
              ext r; fin_cases r
              · change v 0 = v0 0; simp [v0, c1]
              · change v 1 = v0 1; simp [v0, c2]
          · rw [ite_eq_right h1]
            by_cases h2 : v = v0
            · rw [ite_eq_left h2]; exfalso; apply h1; subst h2
              have hv0 : v0 0 = w 1 ∧ v0 1 = w 2 := by simp [v0]
              ext i; fin_cases i
              · change ((Finsupp.single 0 (n - (v0 0 + v0 1)) + Finsupp.single 1 (v0 0) +
                  Finsupp.single 2 (v0 1)) : Fin 3 →₀ ℕ) 0 = w 0
                simp [hv0.1, hv0.2]; omega
              · change ((Finsupp.single 0 (n - (v0 0 + v0 1)) + Finsupp.single 1 (v0 0) +
                  Finsupp.single 2 (v0 1)) : Fin 3 →₀ ℕ) 1 = w 1
                simp [hv0.1]
              · change ((Finsupp.single 0 (n - (v0 0 + v0 1)) + Finsupp.single 1 (v0 0) +
                  Finsupp.single 2 (v0 1)) : Fin 3 →₀ ℕ) 2 = w 2
                simp [hv0.2]
            · rw [ite_eq_right h2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' p.support v0]
        split_ifs with hv0
        · rfl
        · exact (notMem_support_iff.mp hv0).symm
      · rw [ite_eq_right hw]
        refine Finset.sum_eq_zero fun v hv => ?_
        rw [coeff_monomial]
        split_ifs with h1
        · exfalso; apply hw
          have c0 := DFunLike.congr_fun h1 0
          have c1 := DFunLike.congr_fun h1 1
          have c2 := DFunLike.congr_fun h1 2
          simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne' (by decide : (1 : Fin 3) ≠ 0),
            Finsupp.single_eq_of_ne' (by decide : (2 : Fin 3) ≠ 0),
            Finsupp.single_eq_of_ne' (by decide : (0 : Fin 3) ≠ 1),
            Finsupp.single_eq_of_ne' (by decide : (2 : Fin 3) ≠ 1),
            Finsupp.single_eq_of_ne' (by decide : (0 : Fin 3) ≠ 2),
            Finsupp.single_eq_of_ne' (by decide : (1 : Fin 3) ≠ 2), add_zero, zero_add] at c0 c1 c2
          have hv' := hdeg v hv
          omega
        · rfl
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      hcoeff _ hdeg_st, hcoeff _ hdeg_s, hcoeff _ hdeg_t]
    by_cases hw : w 0 + w 1 + w 2 = n
    · rw [ite_eq_left hw, ite_eq_left hw, ite_eq_left hw,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    · rw [ite_eq_right hw, ite_eq_right hw, ite_eq_right hw, add_zero])
  map_smul' c s := Subtype.ext (by
    simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, smul_eq_C_mul]
    change homogFromP2 k n (C c * s.sec 0) = C c * homogFromP2 k n (s.sec 0)
    have hdeg_s : ∀ v ∈ (s.sec 0).support, v 0 + v 1 ≤ n := fun v hv => by
      have hc := s.compat 1 0; rw [baseUnitZPow_natCast] at hc
      simpa using mvPoly_deg_bound_of_transition k (s.sec 0) (s.sec 1) n 0 (by simpa using hc) v hv
    have hdeg_cs : ∀ v ∈ (C c * s.sec 0).support, v 0 + v 1 ≤ n := fun v hv =>
      hdeg_s v (by
        rw [mem_support_iff, coeff_C_mul] at hv
        exact mem_support_iff.mpr (right_ne_zero_of_mul hv))
    have hhom_s := homogFromP2_isHomogeneous k n (s.sec 0) hdeg_s
    have hhom_cs := homogFromP2_isHomogeneous k n (C c * s.sec 0) hdeg_cs
    have hhom_rhs : (C c * homogFromP2 k n (s.sec 0)).IsHomogeneous n := by
      simpa using (isHomogeneous_C (Fin 3) c).mul hhom_s
    rw [← homogFromP2_dehomP2_zero k n hhom_cs, ← homogFromP2_dehomP2_zero k n hhom_rhs,
      dehomP2_zero_homogFromP2, map_mul, dehomP2_C, dehomP2_zero_homogFromP2])

/-- Connection to Aglib's actual Zariski sheaf cohomology `CategoryTheory.Sheaf.H`:
for every `n : ℕ`, `CechTwistGlobal k n` is `k`-linearly equivalent to
`H⁰(ProjectiveSpace k (Fin 3), twistingSheaf k (Fin 3) n)`. -/
def cechTwistGlobalEquivH0 (k : Type) [Field k] (n : ℕ) :
    let α : k →+* Γ(ProjectiveSpace k (Fin 3), ⊤) :=
      (ProjectiveSpace.toSpec k (Fin 3)).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
    letI := Scheme.Cohomology.moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3)) α
      (ProjectiveSpace.twistingSheaf k (Fin 3) (n : ℤ)) 0
    CechTwistGlobal k (n : ℤ) ≃ₗ[k]
      CategoryTheory.Sheaf.H.{1}
        (Scheme.Cohomology.moduleAddSheaf (ProjectiveSpace k (Fin 3))
          (ProjectiveSpace.twistingSheaf k (Fin 3) (n : ℤ))) 0 := by
  let α : k →+* Γ(ProjectiveSpace k (Fin 3), ⊤) :=
    (ProjectiveSpace.toSpec k (Fin 3)).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  letI := Scheme.Cohomology.moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3)) α
    (ProjectiveSpace.twistingSheaf k (Fin 3) (n : ℤ)) 0
  exact (cechTwistGlobalEquivHomog k n).trans
    (Scheme.Cohomology.twistingH0PolynomialLinearEquiv k (Fin 3) (0 : Fin 3) n).symm

/-- For every positive weight `0 < m` (including `m = 3` for the CY3 ambient bundle
`ℙ_{ℙ²_k}(𝒪 ⊕ 𝒪(6) ⊕ 𝒪(9))`), `H⁰(P, 𝒪_P(1)) ≃ₗ[k] k`, confirming `π_* 𝒪_P(1) ≅ 𝒪 ⊕ L⁻² ⊕ L⁻³`
with `H⁰(L⁻²) = H⁰(L⁻³) = 0` and `H⁰(𝒪) = k`. -/
def bundleO1GlobalEquivField (k : Type) [Field k] (m : ℕ) (hm : 0 < m) :
    BundleO1TwistGlobal k m 0 ≃ₗ[k] k := by
  have h2 : Subsingleton (CechTwistGlobal k (-(2 * m : ℤ))) :=
    cechTwistGlobal_subsingleton_of_neg k (by omega)
  have h3 : Subsingleton (CechTwistGlobal k (-(3 * m : ℤ))) :=
    cechTwistGlobal_subsingleton_of_neg k (by omega)
  have e0 : CechTwistGlobal k 0 ≃ₗ[k] k :=
    (cechTwistGlobalEquivHomog k 0).trans
      { toFun := fun F => constantCoeff F.1
        invFun := fun c => ⟨C c, isHomogeneous_C (Fin 3) c⟩
        left_inv := fun F => Subtype.ext <|
          (homogeneousComponent_zero F.1).symm.trans (homogeneousComponent_eq_self F.2)
        right_inv := fun c => constantCoeff_C (Fin 3) c
        map_add' := fun F G => map_add constantCoeff F.1 G.1
        map_smul' := fun c F => by
          rw [RingHom.id_apply, Submodule.coe_smul_of_tower, MvPolynomial.smul_eq_C_mul,
            map_mul, constantCoeff_C, smul_eq_mul] }
  exact (bundleO1GlobalEquiv k m).trans
    { toFun := fun t => e0 t.1
      invFun := fun c => (e0.symm c, 0, 0)
      left_inv := fun ⟨t1, t2, t3⟩ =>
        Prod.ext (e0.symm_apply_apply t1)
          (Prod.ext (h2.elim 0 t2) (h3.elim 0 t3))
      right_inv := fun c => e0.apply_symm_apply c
      map_add' := fun s t => map_add e0 s.1 t.1
      map_smul' := fun c s => map_smul e0 c s.1 }

/-! ## 5. Global closed subscheme `X_{f,g} ⊂ P`, fibration `π`, zero section `σ` -/

/-- Dehomogenized Weierstrass cubic on chart `(i, α) : Fin 3 × Fin 3`:
`(Y² Z - X³ - f_i X Z² - g_i Z³) / D_α³`.
* `α = 0`: `a² b - 1 - f_i b² - g_i b³`
* `α = 1`: `b - a³ - f_i a b² - g_i b³`
* `α = 2`: `b² - a³ - f_i a - g_i`. -/
def weierstrassChartPoly (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k)
    (p : Fin 3 × Fin 3) : MvPolynomial (Fin 4) k :=
  fiberElem k p.2 1 ^ 2 * fiberElem k p.2 2 -
    fiberElem k p.2 0 ^ 3 -
    baseIncl k (dehomP2 k p.1 f) * fiberElem k p.2 0 * fiberElem k p.2 2 ^ 2 -
    baseIncl k (dehomP2 k p.1 g) * fiberElem k p.2 2 ^ 3

/-- Exact weighted-scaling transformation law for the Weierstrass cubic across all 81 chart
overlaps: pulling `W_{j, β}` back to `(i, α) ∩ (j, β)` multiplies `W_{i, α}` by the explicit
unit `(bE^{w_β} * fV)^3 * bU^{6m}`. -/
theorem bundleTrans_weierstrassChartPoly (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m))
    (p q : Fin 3 × Fin 3) :
    bundleTrans k m p q (algebraMap (MvPolynomial (Fin 4) k) _ (weierstrassChartPoly k f g q)) =
      (bE k p q ^ weightExp m q.2 * fV k p q) ^ 3 * bU k p q ^ (6 * m) *
        algebraMap (MvPolynomial (Fin 4) k) _ (weierstrassChartPoly k f g p) := by
  dsimp only [weierstrassChartPoly]
  simp only [map_sub, map_mul, map_pow, bundleTrans_algebraMap]
  rw [bundleChartToOverlap_fiberElem k m p q 0,
    bundleChartToOverlap_fiberElem k m p q 1,
    bundleChartToOverlap_fiberElem k m p q 2,
    bundleChartToOverlap_baseIncl_dehomP2_homogeneous k m p q hf,
    bundleChartToOverlap_baseIncl_dehomP2_homogeneous k m p q hg]
  dsimp only [weightExp]
  have hpow6 : ∀ (x : Localization.Away (bundleElem k p q)),
      x ^ (4 * m) * x ^ (2 * m) = x ^ (6 * m) := fun x => by
    rw [← pow_add]; congr 1; ring
  simp only [pow_zero, mul_one]
  linear_combination
    -(algebraMap _ _ (baseIncl k (dehomP2 k p.1 f)) *
      (bE k p q ^ weightExp m q.2 * fV k p q) ^ 3 *
      algebraMap _ _ (fiberElem k p.2 0) * algebraMap _ _ (fiberElem k p.2 2) ^ 2) *
      hpow6 (bU k p q)

/-- The principal ideal `(W_{i, α})` on chart `(i, α)`. -/
def weierstrassIdeal (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k)
    (p : Fin 3 × Fin 3) : Ideal (MvPolynomial (Fin 4) k) :=
  Ideal.span ({weierstrassChartPoly k f g p} : Set (MvPolynomial (Fin 4) k))

theorem weierstrassIdeal_compat (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m))
    (p q : Fin 3 × Fin 3) :
    ∀ r ∈ weierstrassIdeal k f g q,
      quotientAwayHom (weierstrassIdeal k f g p) (bundleElem k p q)
        ((bundleGlueSpec k m).φ p q
          (algebraMap (MvPolynomial (Fin 4) k) (Localization.Away (bundleElem k q p)) r)) = 0 := by
  intro r hr
  have hr' : r ∈ Ideal.span ({weierstrassChartPoly k f g q} : Set (MvPolynomial (Fin 4) k)) := hr
  rw [Ideal.mem_span_singleton] at hr'
  obtain ⟨c, rfl⟩ := hr'
  have hφ : (bundleGlueSpec k m).φ p q = bundleTrans k m p q := rfl
  rw [hφ, map_mul, map_mul, map_mul,
    bundleTrans_weierstrassChartPoly k m hf hg p q, map_mul, quotientAwayHom_algebraMap]
  have hzero : Ideal.Quotient.mk (weierstrassIdeal k f g p) (weierstrassChartPoly k f g p) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [weierstrassIdeal]; exact Ideal.mem_span_singleton_self _)
  rw [hzero, map_zero, mul_zero, zero_mul]

/-- The 9-chart affine gluing specification of the Weierstrass hypersurface `X_{f,g} ⊂ P`. -/
def weierstrassGlueSpec (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m)) : AffineGlueSpec :=
  (bundleGlueSpec k m).quotient (weierstrassIdeal k f g)
    (weierstrassIdeal_compat k m hf hg)

/-- The 9-chart `Scheme.GlueData` of `X_{f,g}`. -/
def weierstrassGlue (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m)) : Scheme.GlueData.{0} :=
  ((bundleGlueSpec k m).quotient (weierstrassIdeal k f g)
      (weierstrassIdeal_compat k m hf hg)).toGlueData
    ((bundleGlueSpec k m).quotient_hcocycle (bundleGlueSpec_hcocycle k m)
      (weierstrassIdeal k f g) (weierstrassIdeal_compat k m hf hg))

/-- The **genuine Weierstrass elliptic fibration scheme** `X_{f,g} ⊂ ℙ_{ℙ²_k}(𝒪 ⊕ 𝒪(2m) ⊕ 𝒪(3m))`. -/
abbrev weierstrassScheme (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m)) : Scheme.{0} :=
  (weierstrassGlue k m hf hg).glued

/-- The **Weierstrass elliptic Calabi–Yau threefold** `X_{f,g} ⊂ ℙ_{ℙ²_k}(𝒪 ⊕ 𝒪(6) ⊕ 𝒪(9))`
(`m = 3`, `f` homogeneous of degree `12`, `g` homogeneous of degree `18`). -/
abbrev weierstrassCY3 (k : Type) [CommRing k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) : Scheme.{0} :=
  weierstrassScheme k 3 hf hg

/-- The canonical closed immersion `ι : X_{f,g} ⟶ P`. -/
def weierstrassIncl (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m)) :
    weierstrassScheme k m hf hg ⟶ bundleScheme k m :=
  (bundleGlueSpec k m).quotientIncl (bundleGlueSpec_hcocycle k m)
    (weierstrassIdeal k f g) (weierstrassIdeal_compat k m hf hg)

/-- `ι : X_{f,g} ⟶ P` is a genuine Mathlib `IsClosedImmersion`. -/
instance weierstrassIncl_isClosedImmersion (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m)) :
    IsClosedImmersion (weierstrassIncl k m hf hg) :=
  (bundleGlueSpec k m).quotientIncl_isClosedImmersion (bundleGlueSpec_hcocycle k m)
    (weierstrassIdeal k f g) (weierstrassIdeal_compat k m hf hg)

/-- The genuine fibration morphism `π : X_{f,g} ⟶ p2Base k`. -/
def weierstrassPi (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m)) :
    weierstrassScheme k m hf hg ⟶ p2Base k :=
  weierstrassIncl k m hf hg ≫ bundleProj k m

/-- The genuine fibration morphism `π : X_{f,g} ⟶ ProjectiveSpace k (Fin 3)`. -/
def weierstrassPiP2 (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m)) :
    weierstrassScheme k m hf hg ⟶ ProjectiveSpace k (Fin 3) :=
  weierstrassPi k m hf hg ≫ p2GlueToProjectiveSpace k

private theorem weierstrassGlue_ι_incl (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m))
    (p : Fin 3 × Fin 3) :
    (weierstrassGlue k m hf hg).ι p ≫ weierstrassIncl k m hf hg =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (weierstrassIdeal k f g p))) ≫
        (bundleGlue k m).ι p :=
  (bundleGlueSpec k m).ι_quotientIncl (bundleGlueSpec_hcocycle k m)
    (weierstrassIdeal k f g) (weierstrassIdeal_compat k m hf hg) p

@[reassoc (attr := simp)]
theorem weierstrassGlue_ι_pi (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m))
    (p : Fin 3 × Fin 3) :
    (weierstrassGlue k m hf hg).ι p ≫ weierstrassPi k m hf hg =
      Spec.map (CommRingCat.ofHom
        ((Ideal.Quotient.mk (weierstrassIdeal k f g p)).comp (baseIncl k))) ≫
      (p2Glue k).ι p.1 := by
  dsimp only [weierstrassPi]
  rw [← Category.assoc]
  have hι := weierstrassGlue_ι_incl k m hf hg p
  rw [hι, Category.assoc, bundleGlue_ι_proj, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]

/-- Evaluation homomorphism `k[s, t, a, b] →+* k[s, t]` setting `(a, b) = (0, 0)` (the zero
section `[0 : 1 : 0]` in the `y ≠ 0` fiber chart `α = 1`). -/
def evalZeroFiber (k : Type) [CommRing k] :
    MvPolynomial (Fin 4) k →+* MvPolynomial (Fin 2) k :=
  eval₂Hom C (fun idx : Fin 4 =>
    match idx with | 0 => X 0 | 1 => X 1 | 2 => 0 | 3 => 0)

@[simp]
theorem evalZeroFiber_C (k : Type) [CommRing k] (c : k) :
    evalZeroFiber k (C c) = C c := by simp [evalZeroFiber]

@[simp]
theorem evalZeroFiber_baseIncl (k : Type) [CommRing k] (p : MvPolynomial (Fin 2) k) :
    evalZeroFiber k (baseIncl k p) = p := by
  have h : (evalZeroFiber k).comp (baseIncl k) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [RingHom.comp_apply]
    · intro r; fin_cases r <;> simp [RingHom.comp_apply, evalZeroFiber]
  exact RingHom.congr_fun h p

@[simp]
theorem evalZeroFiber_X2 (k : Type) [CommRing k] : evalZeroFiber k (X 2) = 0 := by
  simp [evalZeroFiber]

@[simp]
theorem evalZeroFiber_X3 (k : Type) [CommRing k] : evalZeroFiber k (X 3) = 0 := by
  simp [evalZeroFiber]

theorem evalZeroFiber_weierstrassChartPoly_one (k : Type) [CommRing k]
    (f g : MvPolynomial (Fin 3) k) (i : Fin 3) :
    evalZeroFiber k (weierstrassChartPoly k f g (i, 1)) = 0 := by
  dsimp only [weierstrassChartPoly]
  rw [fiberElem_1_0, fiberElem_self, fiberElem_1_2]
  simp

/-- Zero-section ring hom on chart `(i, 1)`: `k[s, t, a, b] / (W_{i, 1}) →+* k[s, t]`. -/
def sigmaChartHom (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3) :
    (MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g (i, 1)) →+* MvPolynomial (Fin 2) k :=
  Ideal.Quotient.lift (weierstrassIdeal k f g (i, 1)) (evalZeroFiber k) (by
    intro r hr
    rw [weierstrassIdeal, Ideal.mem_span_singleton] at hr
    obtain ⟨c, rfl⟩ := hr
    rw [map_mul, evalZeroFiber_weierstrassChartPoly_one, zero_mul])

@[simp]
theorem sigmaChartHom_mk (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k)
    (i : Fin 3) (p : MvPolynomial (Fin 4) k) :
    sigmaChartHom k f g i (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) p) =
      evalZeroFiber k p :=
  Ideal.Quotient.lift_mk _ _ _

/-- The actual scheme zero section `σ : p2Base k ⟶ X_{f,g}` (`[x : y : z] = [0 : 1 : 0]`). -/
def weierstrassSigma (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m)) :
    p2Base k ⟶ weierstrassScheme k m hf hg := by
  let DW := weierstrassGlue k m hf hg
  refine Multicoequalizer.desc (p2Glue k).diagram (weierstrassScheme k m hf hg)
    (fun i => Spec.map (CommRingCat.ofHom (sigmaChartHom k f g i)) ≫ DW.ι (i, 1)) ?_
  have hcompat : ∀ (i j : Fin 3),
      Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) k)
          (Localization.Away (baseElem k i j)))) ≫
        Spec.map (CommRingCat.ofHom (sigmaChartHom k f g i)) ≫ DW.ι (i, 1) =
      Spec.map (CommRingCat.ofHom (baseTrans k i j)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) k)
          (Localization.Away (baseElem k j i)))) ≫
        Spec.map (CommRingCat.ofHom (sigmaChartHom k f g j)) ≫ DW.ι (j, 1) := by
    intro i j
    have hunit_i : IsUnit
        (((algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j))).comp
          (sigmaChartHom k f g i))
          (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (j, 1)))) := by
      simp only [RingHom.comp_apply, sigmaChartHom_mk, bundleElem, fiberElem_self, mul_one,
        evalZeroFiber_baseIncl]
      exact IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (baseElem k i j)) (baseElem k i j)
    let σLoc : Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
          (bundleElem k (i, 1) (j, 1))) →+* Localization.Away (baseElem k i j) :=
      Localization.awayLift
        ((algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j))).comp
          (sigmaChartHom k f g i))
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (j, 1)))
        hunit_i
    have hl :
        Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.Away (baseElem k i j)))) ≫
          Spec.map (CommRingCat.ofHom (sigmaChartHom k f g i)) =
        Spec.map (CommRingCat.ofHom σLoc) ≫ DW.f (i, 1) (j, 1) := by
      change Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom _) =
        Spec.map (CommRingCat.ofHom σLoc) ≫ Spec.map (CommRingCat.ofHom _)
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact RingHom.ext fun r => by
        dsimp only [RingHom.comp_apply, σLoc]
        exact (IsLocalization.Away.lift_eq (S := Localization.Away
          (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (j, 1))))
          _ hunit_i r).symm
    have hr :
        Spec.map (CommRingCat.ofHom (baseTrans k i j)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.Away (baseElem k j i)))) ≫
          Spec.map (CommRingCat.ofHom (sigmaChartHom k f g j)) =
        Spec.map (CommRingCat.ofHom σLoc) ≫ DW.t (i, 1) (j, 1) ≫ DW.f (j, 1) (i, 1) := by
      change Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom _) ≫
          Spec.map (CommRingCat.ofHom _) =
        Spec.map (CommRingCat.ofHom σLoc) ≫ Spec.map (CommRingCat.ofHom _) ≫
          Spec.map (CommRingCat.ofHom _)
      rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, sigmaChartHom_mk, evalZeroFiber_C,
          baseTrans_algebraMap, baseChartToOverlap_C]
        have hφ := (bundleGlueSpec k m).quotient_φ_algebraMap (weierstrassIdeal k f g)
          (weierstrassIdeal_compat k m hf hg) (i, 1) (j, 1) (C c)
        refine Eq.trans ?_ (congrArg σLoc hφ).symm
        rw [bundleTrans_algebraMap, bundleChartToOverlap_C, quotientAwayHom_algebraMap]
        dsimp only [σLoc]
        rw [IsLocalization.Away.lift_eq (S := Localization.Away
          (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (j, 1))))
          _ hunit_i]
        simp only [RingHom.comp_apply, sigmaChartHom_mk, evalZeroFiber_C]
      · intro idx
        simp only [RingHom.comp_apply, sigmaChartHom_mk]
        have hφ := (bundleGlueSpec k m).quotient_φ_algebraMap (weierstrassIdeal k f g)
          (weierstrassIdeal_compat k m hf hg) (i, 1) (j, 1) (X idx)
        refine Eq.trans ?_ (congrArg σLoc hφ).symm
        have hunit_ev : IsUnit
            (((algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j))).comp
              (evalZeroFiber k)) (bundleElem k (i, 1) (j, 1))) := by
          simp only [RingHom.comp_apply, bundleElem, fiberElem_self, mul_one,
            evalZeroFiber_baseIncl]
          exact IsLocalization.Away.algebraMap_isUnit
            (S := Localization.Away (baseElem k i j)) (baseElem k i j)
        let evLoc : Localization.Away (bundleElem k (i, 1) (j, 1)) →+*
            Localization.Away (baseElem k i j) :=
          Localization.awayLift
            ((algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j))).comp
              (evalZeroFiber k))
            (bundleElem k (i, 1) (j, 1))
            hunit_ev
        let aB : MvPolynomial (Fin 2) k →+* Localization.Away (baseElem k i j) :=
          algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (baseElem k i j))
        let aF : MvPolynomial (Fin 4) k →+* Localization.Away (bundleElem k (i, 1) (j, 1)) :=
          algebraMap (MvPolynomial (Fin 4) k) (Localization.Away (bundleElem k (i, 1) (j, 1)))
        let aFj : MvPolynomial (Fin 4) k →+* Localization.Away (bundleElem k (j, 1) (i, 1)) :=
          algebraMap (MvPolynomial (Fin 4) k) (Localization.Away (bundleElem k (j, 1) (i, 1)))
        have hcomm_q : σLoc.comp (quotientAwayHom (weierstrassIdeal k f g (i, 1))
              (bundleElem k (i, 1) (j, 1))) = evLoc := by
          apply IsLocalization.ringHom_ext (M := Submonoid.powers (bundleElem k (i, 1) (j, 1)))
          refine RingHom.ext fun p => ?_
          simp only [RingHom.comp_apply, quotientAwayHom_algebraMap, σLoc, evLoc,
            IsLocalization.Away.lift_eq, sigmaChartHom_mk]
        rw [show σLoc (quotientAwayHom (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (j, 1))
              (bundleTrans k m (i, 1) (j, 1) (aFj (X idx)))) =
              evLoc (bundleTrans k m (i, 1) (j, 1) (aFj (X idx))) from
          RingHom.congr_fun hcomm_q _]
        have hbE : evLoc (bE k (i, 1) (j, 1)) = aB (baseElem k i j) := by
          dsimp only [bE, evLoc, aB]
          rw [IsLocalization.Away.lift_eq (S := Localization.Away (bundleElem k (i, 1) (j, 1)))
            _ hunit_ev, RingHom.comp_apply, evalZeroFiber_baseIncl]
        have hbu : evLoc (bU k (i, 1) (j, 1)) = baseUnit k i j := by
          have h0 := congrArg evLoc (bU_mul_bE k (i, 1) (j, 1))
          rw [map_mul, map_one, hbE] at h0
          calc evLoc (bU k (i, 1) (j, 1))
              = evLoc (bU k (i, 1) (j, 1)) * (aB (baseElem k i j) * baseUnit k i j) := by
                  rw [mul_comm (aB (baseElem k i j)), baseUnit_mul_baseElem, mul_one]
            _ = (evLoc (bU k (i, 1) (j, 1)) * aB (baseElem k i j)) * baseUnit k i j := by
                  rw [mul_assoc]
            _ = baseUnit k i j := by rw [h0, one_mul]
        have hfe2 : evLoc (aF (fiberElem k 1 (p2OtherIdx 1 0).1)) = 0 := by
          rw [show (p2OtherIdx 1 0).1 = (0 : Fin 3) from rfl, fiberElem_1_0]
          dsimp only [evLoc, aF]
          rw [IsLocalization.Away.lift_eq (S := Localization.Away (bundleElem k (i, 1) (j, 1)))
            _ hunit_ev, RingHom.comp_apply, evalZeroFiber_X2, map_zero]
        have hfe3 : evLoc (aF (fiberElem k 1 (p2OtherIdx 1 1).1)) = 0 := by
          rw [show (p2OtherIdx 1 1).1 = (2 : Fin 3) from rfl, fiberElem_1_2]
          dsimp only [evLoc, aF]
          rw [IsLocalization.Away.lift_eq (S := Localization.Away (bundleElem k (i, 1) (j, 1)))
            _ hunit_ev, RingHom.comp_apply, evalZeroFiber_X3, map_zero]
        fin_cases idx
        · change baseTrans k i j (algebraMap (MvPolynomial (Fin 2) k) _ (evalZeroFiber k (X (0 : Fin 4)))) =
            evLoc (bundleTrans k m (i, 1) (j, 1) (aFj (X (0 : Fin 4))))
          rw [show evalZeroFiber k (X 0) = X 0 by simp [evalZeroFiber],
            baseTrans_algebraMap, bundleTrans_algebraMap]
          simp only [baseChartToOverlap, bundleChartToOverlap, eval₂Hom_X', map_mul, hbu]
          congr 1
          dsimp only [evLoc]
          rw [IsLocalization.Away.lift_eq (S := Localization.Away (bundleElem k (i, 1) (j, 1)))
              _ hunit_ev _,
            RingHom.comp_apply, evalZeroFiber_baseIncl]
        · change baseTrans k i j (algebraMap (MvPolynomial (Fin 2) k) _ (evalZeroFiber k (X (1 : Fin 4)))) =
            evLoc (bundleTrans k m (i, 1) (j, 1) (aFj (X (1 : Fin 4))))
          rw [show evalZeroFiber k (X 1) = X 1 by simp [evalZeroFiber],
            baseTrans_algebraMap, bundleTrans_algebraMap]
          simp only [baseChartToOverlap, bundleChartToOverlap, eval₂Hom_X', map_mul, hbu]
          congr 1
          dsimp only [evLoc]
          rw [IsLocalization.Away.lift_eq (S := Localization.Away (bundleElem k (i, 1) (j, 1)))
              _ hunit_ev _,
            RingHom.comp_apply, evalZeroFiber_baseIncl]
        · change baseTrans k i j (algebraMap (MvPolynomial (Fin 2) k) _ (evalZeroFiber k (X (2 : Fin 4)))) =
            evLoc (bundleTrans k m (i, 1) (j, 1) (aFj (X (2 : Fin 4))))
          rw [evalZeroFiber_X2, map_zero, map_zero, bundleTrans_algebraMap]
          simp only [bundleChartToOverlap, eval₂Hom_X', map_mul]
          change 0 = _ * evLoc (aF (fiberElem k 1 ↑((p2OtherIdx 1) 0)))
          rw [hfe2, mul_zero]
        · change baseTrans k i j (algebraMap (MvPolynomial (Fin 2) k) _ (evalZeroFiber k (X (3 : Fin 4)))) =
            evLoc (bundleTrans k m (i, 1) (j, 1) (aFj (X (3 : Fin 4))))
          rw [evalZeroFiber_X3, map_zero, map_zero, bundleTrans_algebraMap]
          simp only [bundleChartToOverlap, eval₂Hom_X', map_mul]
          change 0 = _ * evLoc (aF (fiberElem k 1 ↑((p2OtherIdx 1) 1)))
          rw [hfe3, mul_zero]
    rw [← Category.assoc, hl, Category.assoc, ← DW.glue_condition (i, 1) (j, 1),
      ← Category.assoc (DW.t (i, 1) (j, 1)),
      ← Category.assoc (Spec.map (CommRingCat.ofHom σLoc)),
      ← hr]
    rw [Category.assoc, Category.assoc]
  exact fun ⟨i, j⟩ => hcompat i j

@[reassoc (attr := simp)]
theorem p2Glue_ι_sigma (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m))
    (i : Fin 3) :
    (p2Glue k).ι i ≫ weierstrassSigma k m hf hg =
      Spec.map (CommRingCat.ofHom (sigmaChartHom k f g i)) ≫
        (weierstrassGlue k m hf hg).ι (i, 1) := by
  dsimp only [weierstrassSigma]
  exact Multicoequalizer.π_desc (p2Glue k).diagram _ _ _ i

/-- The zero section `σ : ProjectiveSpace k (Fin 3) ⟶ X_{f,g}` over Aglib's native `ℙ²_k`. -/
def weierstrassSigmaP2 (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m)) :
    ProjectiveSpace k (Fin 3) ⟶ weierstrassScheme k m hf hg :=
  (p2BaseIsoProjectiveSpace k).inv ≫ weierstrassSigma k m hf hg

/-- **Exact scheme-level section identity**: `σ ≫ π = 𝟙 (p2Base k)`. -/
@[reassoc (attr := simp)]
theorem weierstrassSigma_comp_pi (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m)) :
    weierstrassSigma k m hf hg ≫ weierstrassPi k m hf hg = 𝟙 (p2Base k) := by
  apply Multicoequalizer.hom_ext
  intro i
  change (p2Glue k).ι i ≫ weierstrassSigma k m hf hg ≫ weierstrassPi k m hf hg =
    (p2Glue k).ι i ≫ 𝟙 (p2Base k)
  rw [Category.comp_id, ← Category.assoc, p2Glue_ι_sigma, Category.assoc, weierstrassGlue_ι_pi,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hid : (sigmaChartHom k f g i).comp
      ((Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))).comp (baseIncl k)) =
      RingHom.id (MvPolynomial (Fin 2) k) :=
    RingHom.ext fun p => by
      simp only [RingHom.comp_apply, RingHom.id_apply, sigmaChartHom_mk, evalZeroFiber_baseIncl]
  rw [hid, CommRingCat.ofHom_id, Spec.map_id]
  exact Category.id_comp ((p2Glue k).ι i)

/-- **Exact scheme-level section identity over `ProjectiveSpace k (Fin 3)`**:
`σ ≫ π = 𝟙 (ProjectiveSpace k (Fin 3))`. -/
@[reassoc (attr := simp)]
theorem weierstrassSigmaP2_comp_piP2 (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m)) :
    weierstrassSigmaP2 k m hf hg ≫ weierstrassPiP2 k m hf hg =
      𝟙 (ProjectiveSpace k (Fin 3)) := by
  dsimp only [weierstrassSigmaP2, weierstrassPiP2]
  rw [Category.assoc, ← Category.assoc (weierstrassSigma k m hf hg),
    weierstrassSigma_comp_pi, Category.id_comp]
  exact (p2BaseIsoProjectiveSpace k).inv_hom_id

/-- Surjectivity of `π : X_{f,g} ⟶ p2Base k` on underlying topological spaces (`hπ_surj`). -/
theorem weierstrassPi_surjective (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m)) :
    Function.Surjective (weierstrassPi k m hf hg).base := by
  intro b
  refine ⟨(weierstrassSigma k m hf hg).base b, ?_⟩
  change (weierstrassSigma k m hf hg ≫ weierstrassPi k m hf hg).base b = b
  rw [weierstrassSigma_comp_pi]
  rfl

/-- Surjectivity of `π : X_{f,g} ⟶ ProjectiveSpace k (Fin 3)` (`hπ_surj`). -/
theorem weierstrassPiP2_surjective (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m)) :
    Function.Surjective (weierstrassPiP2 k m hf hg).base := by
  intro b
  refine ⟨(weierstrassSigmaP2 k m hf hg).base b, ?_⟩
  change (weierstrassSigmaP2 k m hf hg ≫ weierstrassPiP2 k m hf hg).base b = b
  rw [weierstrassSigmaP2_comp_piP2]
  rfl

/-- The `hsec` section property of `DemarkingCore` on `X_{f,g} ⟶ p2Base k`. -/
theorem weierstrass_hsec (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m)) :
    (weierstrassPi k m hf hg).base '' Set.range (weierstrassSigma k m hf hg).base = Set.univ ∧
      Set.InjOn (weierstrassPi k m hf hg).base (Set.range (weierstrassSigma k m hf hg).base) := by
  have hcomp : ∀ b : p2Base k,
      (weierstrassPi k m hf hg).base ((weierstrassSigma k m hf hg).base b) = b := fun b => by
    change (weierstrassSigma k m hf hg ≫ weierstrassPi k m hf hg).base b = b
    rw [weierstrassSigma_comp_pi]
    rfl
  refine ⟨Set.eq_univ_iff_forall.mpr fun b => ⟨_, ⟨b, rfl⟩, hcomp b⟩, ?_⟩
  rintro _ ⟨b₁, rfl⟩ _ ⟨b₂, rfl⟩ h
  rw [hcomp b₁, hcomp b₂] at h
  rw [h]

/-- The `hsec` section property of `DemarkingCore` on `X_{f,g} ⟶ ProjectiveSpace k (Fin 3)`. -/
theorem weierstrass_hsecP2 (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m)) :
    (weierstrassPiP2 k m hf hg).base '' Set.range (weierstrassSigmaP2 k m hf hg).base = Set.univ ∧
      Set.InjOn (weierstrassPiP2 k m hf hg).base (Set.range (weierstrassSigmaP2 k m hf hg).base) := by
  have hcomp : ∀ b : ProjectiveSpace k (Fin 3),
      (weierstrassPiP2 k m hf hg).base ((weierstrassSigmaP2 k m hf hg).base b) = b := fun b => by
    change (weierstrassSigmaP2 k m hf hg ≫ weierstrassPiP2 k m hf hg).base b = b
    rw [weierstrassSigmaP2_comp_piP2]
    rfl
  refine ⟨Set.eq_univ_iff_forall.mpr fun b => ⟨_, ⟨b, rfl⟩, hcomp b⟩, ?_⟩
  rintro _ ⟨b₁, rfl⟩ _ ⟨b₂, rfl⟩ h
  rw [hcomp b₁, hcomp b₂] at h
  rw [h]

/-! ## 6. Closed-point fiber theorem over every `k`-rational point `b ∈ B(k)` -/

/-- The unique point `⟨⊥, Ideal.isPrime_bot⟩` of `Spec k` for a field `k`. -/
def specFieldPt (k : Type) [Field k] : PrimeSpectrum k := ⟨⊥, Ideal.isPrime_bot⟩

/-- A `k`-rational point of `p2Base k` lying in chart `U_i` at affine coordinates `(s₀, t₀) : k × k`. -/
def p2BasePt (k : Type) [CommRing k] (i : Fin 3) (s₀ t₀ : k) :
    Spec (CommRingCat.of k) ⟶ p2Base k :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval ![s₀, t₀])) ≫ (p2Glue k).ι i

/-- Every `k`-rational point `b : Spec k ⟶ p2Base k` over `Spec k` factors through some
standard chart `U_i` at affine coordinates `(s₀, t₀) : k × k`. -/
theorem p2BasePt_exists_of_overSpec (k : Type) [Field k]
    (b : Spec (CommRingCat.of k) ⟶ p2Base k)
    (hb : b ≫ p2BaseToSpec k = 𝟙 (Spec (CommRingCat.of k))) :
    ∃ (i : Fin 3) (s₀ t₀ : k), b = p2BasePt k i s₀ t₀ := by
  let x : p2Base k := b.base (specFieldPt k)
  obtain ⟨i, y, hy⟩ := (p2Glue k).ι_jointly_surjective x
  have hrange : Set.range b.base ⊆ Set.range ((p2Glue k).ι i).base := by
    rintro _ ⟨pt, rfl⟩
    have hpt : pt = specFieldPt k := Subsingleton.elim _ _
    subst hpt
    exact ⟨y, hy⟩
  let b₀ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) :=
    IsOpenImmersion.lift ((p2Glue k).ι i) b hrange
  obtain ⟨ev, hev⟩ := Spec.map_surjective b₀
  have hfac : Spec.map ev ≫ (p2Glue k).ι i = b := by
    rw [hev]
    exact IsOpenImmersion.lift_fac ((p2Glue k).ι i) b hrange
  have hconst : ∀ c : k, ev.hom (C c) = c := by
    intro c
    have hcomp : Spec.map (CommRingCat.ofHom MvPolynomial.C ≫ ev) = 𝟙 (Spec (CommRingCat.of k)) := by
      rw [Spec.map_comp, ← p2Glue_ι_toSpec k i, ← Category.assoc, hfac, hb]
    have hring : CommRingCat.ofHom MvPolynomial.C ≫ ev = 𝟙 (CommRingCat.of k) :=
      Spec.map_injective (hcomp.trans (Spec.map_id _).symm)
    exact congrArg (fun φ : CommRingCat.of k ⟶ CommRingCat.of k => φ c) hring
  have hev_eq : ev.hom = MvPolynomial.eval ![ev.hom (X 0), ev.hom (X 1)] := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [hconst c]
    · intro r; fin_cases r <;> simp
  refine ⟨i, ev.hom (X 0), ev.hom (X 1), ?_⟩
  rw [← hfac, p2BasePt]
  congr 2
  exact CommRingCat.hom_ext hev_eq

/-- Evaluation of `p2Base` polynomial at `(s₀, t₀)` and fiber affine coordinates `(a₀, b₀)`. -/
def eval4 (k : Type) [CommRing k] (s₀ t₀ a₀ b₀ : k) : MvPolynomial (Fin 4) k →+* k :=
  MvPolynomial.eval ![s₀, t₀, a₀, b₀]

/-- Fiber point in chart `(i, α)` of `X_{f,g}` lying over `p2BasePt k i s₀ t₀`, given affine
fiber coordinates `(a₀, b₀)` satisfying `weierstrassChartPoly = 0`. -/
def fiberAffPt (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m))
    (i α : Fin 3) (s₀ t₀ a₀ b₀ : k)
    (heq : eval4 k s₀ t₀ a₀ b₀ (weierstrassChartPoly k f g (i, α)) = 0) :
    Spec (CommRingCat.of k) ⟶ weierstrassScheme k m hf hg :=
  Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.lift (weierstrassIdeal k f g (i, α)) (eval4 k s₀ t₀ a₀ b₀) (by
      intro r hr
      rw [weierstrassIdeal, Ideal.mem_span_singleton] at hr
      obtain ⟨c, rfl⟩ := hr
      rw [map_mul, heq, zero_mul]))) ≫
    (weierstrassGlue k m hf hg).ι (i, α)

@[reassoc (attr := simp)]
theorem fiberAffPt_comp_pi (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m))
    (i α : Fin 3) (s₀ t₀ a₀ b₀ : k)
    (heq : eval4 k s₀ t₀ a₀ b₀ (weierstrassChartPoly k f g (i, α)) = 0) :
    fiberAffPt k m hf hg i α s₀ t₀ a₀ b₀ heq ≫ weierstrassPi k m hf hg =
      p2BasePt k i s₀ t₀ := by
  dsimp only [fiberAffPt, p2BasePt]
  rw [Category.assoc, weierstrassGlue_ι_pi, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro c; simp [RingHom.comp_apply, eval4]
  · intro r; fin_cases r <;> simp [RingHom.comp_apply, eval4]

/-- **Closed-point fiber theorem (forward direction)**: every `k`-point `q : Spec k ⟶ X_{f,g}`
in chart `(i, α)` over `p2BasePt k i s₀ t₀` yields a nonzero triple `(x₀, y₀, z₀) : k × k × k`
satisfying the exact homogeneous Weierstrass equation
`y₀² z₀ = x₀³ + f_i(s₀, t₀) x₀ z₀² + g_i(s₀, t₀) z₀³`. -/
theorem weierstrass_fiber_point_equation (k : Type) [Field k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m))
    (i α : Fin 3) (s₀ t₀ a₀ b₀ : k)
    (ev : (MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g (i, α)) →+* k)
    (hbase : ∀ r : MvPolynomial (Fin 2) k,
      ev (Ideal.Quotient.mk _ (baseIncl k r)) = MvPolynomial.eval ![s₀, t₀] r)
    (ha : ev (Ideal.Quotient.mk _ (X 2)) = a₀)
    (hb : ev (Ideal.Quotient.mk _ (X 3)) = b₀) :
    ∃ x₀ y₀ z₀ : k, (x₀ ≠ 0 ∨ y₀ ≠ 0 ∨ z₀ ≠ 0) ∧
      y₀ ^ 2 * z₀ =
        x₀ ^ 3 +
          MvPolynomial.eval ![s₀, t₀] (dehomP2 k i f) * x₀ * z₀ ^ 2 +
          MvPolynomial.eval ![s₀, t₀] (dehomP2 k i g) * z₀ ^ 3 := by
  have _ := hf
  have _ := hg
  have hW : ev (Ideal.Quotient.mk _ (weierstrassChartPoly k f g (i, α))) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [weierstrassIdeal]; exact Ideal.mem_span_singleton_self _),
      map_zero]
  dsimp only [weierstrassChartPoly] at hW
  simp only [map_sub, map_mul, map_pow, hbase] at hW
  fin_cases α
  · refine ⟨1, a₀, b₀, Or.inl one_ne_zero, ?_⟩
    change ev (Ideal.Quotient.mk _ (fiberElem k 0 1)) ^ 2 *
        ev (Ideal.Quotient.mk _ (fiberElem k 0 2)) -
      ev (Ideal.Quotient.mk _ (fiberElem k 0 0)) ^ 3 -
      MvPolynomial.eval ![s₀, t₀] (dehomP2 k i f) *
        ev (Ideal.Quotient.mk _ (fiberElem k 0 0)) *
        ev (Ideal.Quotient.mk _ (fiberElem k 0 2)) ^ 2 -
      MvPolynomial.eval ![s₀, t₀] (dehomP2 k i g) *
        ev (Ideal.Quotient.mk _ (fiberElem k 0 2)) ^ 3 = 0 at hW
    rw [fiberElem_self, fiberElem_0_1, fiberElem_0_2] at hW
    simp only [map_one, ha, hb] at hW
    linear_combination hW
  · refine ⟨a₀, 1, b₀, Or.inr (Or.inl one_ne_zero), ?_⟩
    change ev (Ideal.Quotient.mk _ (fiberElem k 1 1)) ^ 2 *
        ev (Ideal.Quotient.mk _ (fiberElem k 1 2)) -
      ev (Ideal.Quotient.mk _ (fiberElem k 1 0)) ^ 3 -
      MvPolynomial.eval ![s₀, t₀] (dehomP2 k i f) *
        ev (Ideal.Quotient.mk _ (fiberElem k 1 0)) *
        ev (Ideal.Quotient.mk _ (fiberElem k 1 2)) ^ 2 -
      MvPolynomial.eval ![s₀, t₀] (dehomP2 k i g) *
        ev (Ideal.Quotient.mk _ (fiberElem k 1 2)) ^ 3 = 0 at hW
    rw [fiberElem_1_0, fiberElem_self, fiberElem_1_2] at hW
    simp only [map_one, ha, hb] at hW
    linear_combination hW
  · refine ⟨a₀, b₀, 1, Or.inr (Or.inr one_ne_zero), ?_⟩
    change ev (Ideal.Quotient.mk _ (fiberElem k 2 1)) ^ 2 *
        ev (Ideal.Quotient.mk _ (fiberElem k 2 2)) -
      ev (Ideal.Quotient.mk _ (fiberElem k 2 0)) ^ 3 -
      MvPolynomial.eval ![s₀, t₀] (dehomP2 k i f) *
        ev (Ideal.Quotient.mk _ (fiberElem k 2 0)) *
        ev (Ideal.Quotient.mk _ (fiberElem k 2 2)) ^ 2 -
      MvPolynomial.eval ![s₀, t₀] (dehomP2 k i g) *
        ev (Ideal.Quotient.mk _ (fiberElem k 2 2)) ^ 3 = 0 at hW
    rw [fiberElem_2_0, fiberElem_2_1, fiberElem_self] at hW
    simp only [map_one, ha, hb] at hW
    linear_combination hW

/-- **Closed-point fiber theorem (zero section)**: `[0 : 1 : 0]` in chart `(i, 1)` equals
`p2BasePt k i s₀ t₀ ≫ weierstrassSigma`. -/
theorem fiberAffPt_zero_eq_sigma (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m))
    (i : Fin 3) (s₀ t₀ : k) :
    fiberAffPt k m hf hg i 1 s₀ t₀ 0 0
      (by
        have h := congrArg (MvPolynomial.eval ![s₀, t₀]) (evalZeroFiber_weierstrassChartPoly_one k f g i)
        have heq : (MvPolynomial.eval ![s₀, t₀]).comp (evalZeroFiber k) = eval4 k s₀ t₀ 0 0 := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [RingHom.comp_apply, eval4]
          · intro idx; fin_cases idx <;> simp [RingHom.comp_apply, evalZeroFiber, eval4]
        simpa only [RingHom.comp_apply, map_zero, ← heq] using h) =
    p2BasePt k i s₀ t₀ ≫ weierstrassSigma k m hf hg := by
  dsimp only [fiberAffPt, p2BasePt]
  rw [Category.assoc, p2Glue_ι_sigma, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro c; simp [RingHom.comp_apply, sigmaChartHom_mk, eval4]
  · intro idx; fin_cases idx <;> simp [RingHom.comp_apply, sigmaChartHom_mk, evalZeroFiber, eval4]

private theorem weierstrassGlue_mem_opensRange_ι_iff (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m))
    (p q : Fin 3 × Fin 3)
    (y : PrimeSpectrum (MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g q)) :
    (weierstrassGlue k m hf hg).ι q y ∈ ((weierstrassGlue k m hf hg).ι p).opensRange ↔
      Ideal.Quotient.mk (weierstrassIdeal k f g q) (bundleElem k q p) ∉ y.asIdeal :=
  ((bundleGlueSpec k m).quotient (weierstrassIdeal k f g)
      (weierstrassIdeal_compat k m hf hg)).mem_opensRange_ι_iff
    ((bundleGlueSpec k m).quotient_hcocycle (bundleGlueSpec_hcocycle k m)
      (weierstrassIdeal k f g) (weierstrassIdeal_compat k m hf hg))
    p q y

/-- **Non-triviality of every closed fiber over an algebraically closed field**:
for every `k`-point `b = p2BasePt k i s₀ t₀` of `ℙ²_k`, the affine Weierstrass curve in chart
`(i, 2)` (`z ≠ 0`) supplies a point in the fiber `π⁻¹(b)` distinct from `σ(b)`, and in fact the
entire fiber `π.base ⁻¹' {b.base (specFieldPt k)}` is **infinite** (in every characteristic!). -/
theorem weierstrass_fiber_infinite_and_ne_sigma (k : Type) [Field k] [IsAlgClosed k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m))
    (i : Fin 3) (s₀ t₀ : k) :
    let b := p2BasePt k i s₀ t₀
    (∃ q : Spec (CommRingCat.of k) ⟶ weierstrassScheme k m hf hg,
      q ≫ weierstrassPi k m hf hg = b ∧
      q.base (specFieldPt k) ≠ (b ≫ weierstrassSigma k m hf hg).base (specFieldPt k)) ∧
    Set.Infinite ((weierstrassPi k m hf hg).base ⁻¹' {b.base (specFieldPt k)}) := by
  intro b
  let fb := MvPolynomial.eval ![s₀, t₀] (dehomP2 k i f)
  let gb := MvPolynomial.eval ![s₀, t₀] (dehomP2 k i g)
  have hy_exists : ∀ x₀ : k, ∃ y₀ : k,
      eval4 k s₀ t₀ x₀ y₀ (weierstrassChartPoly k f g (i, 2)) = 0 := by
    intro x₀
    obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_pow_nat_eq (x₀ ^ 3 + fb * x₀ + gb) (by omega : 0 < 2)
    refine ⟨y₀, ?_⟩
    dsimp only [weierstrassChartPoly]
    rw [fiberElem_2_0, fiberElem_2_1, fiberElem_self]
    have hbase : ∀ r : MvPolynomial (Fin 2) k,
        eval4 k s₀ t₀ x₀ y₀ (baseIncl k r) = MvPolynomial.eval ![s₀, t₀] r := by
      intro r
      have h : (eval4 k s₀ t₀ x₀ y₀).comp (baseIncl k) = MvPolynomial.eval ![s₀, t₀] := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [RingHom.comp_apply, eval4]
        · intro idx; fin_cases idx <;> simp [RingHom.comp_apply, eval4]
      exact RingHom.congr_fun h r
    simp only [map_sub, map_mul, map_pow, map_one]
    rw [hbase (dehomP2 k i f), hbase (dehomP2 k i g)]
    simp only [eval4, eval_X, Matrix.cons_val, Fin.isValue]
    change y₀ ^ 2 * 1 - x₀ ^ 3 - fb * x₀ * 1 ^ 2 - gb * 1 ^ 3 = 0
    linear_combination hy₀
  choose yOf hyOf using hy_exists
  let ptOf : k → (Spec (CommRingCat.of k) ⟶ weierstrassScheme k m hf hg) :=
    fun x₀ => fiberAffPt k m hf hg i 2 s₀ t₀ x₀ (yOf x₀) (hyOf x₀)
  let baseOf : k → weierstrassScheme k m hf hg := fun x₀ => (ptOf x₀).base (specFieldPt k)
  have hmem : ∀ x₀ : k, baseOf x₀ ∈ (weierstrassPi k m hf hg).base ⁻¹' {b.base (specFieldPt k)} := by
    intro x₀
    change (ptOf x₀ ≫ weierstrassPi k m hf hg).base (specFieldPt k) = b.base (specFieldPt k)
    rw [fiberAffPt_comp_pi]
  have hker_proof : ∀ x₀ : k, ∀ a ∈ weierstrassIdeal k f g (i, 2),
      eval4 k s₀ t₀ x₀ (yOf x₀) a = 0 := by
    intro x₀ a ha
    rw [weierstrassIdeal, Ideal.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    rw [map_mul, hyOf x₀, zero_mul]
  have hinj : Function.Injective baseOf := by
    intro x₁ x₂ heq
    have hinj_ι : Function.Injective ((weierstrassGlue k m hf hg).ι (i, 2)).base :=
      ((weierstrassGlue k m hf hg).ι (i, 2)).isOpenEmbedding.injective
    have hp := hinj_ι heq
    have hker : RingHom.ker (Ideal.Quotient.lift (weierstrassIdeal k f g (i, 2))
          (eval4 k s₀ t₀ x₁ (yOf x₁)) (hker_proof x₁)) =
        RingHom.ker (Ideal.Quotient.lift (weierstrassIdeal k f g (i, 2))
          (eval4 k s₀ t₀ x₂ (yOf x₂)) (hker_proof x₂)) := by
      exact congrArg PrimeSpectrum.asIdeal hp
    have hmem1 : Ideal.Quotient.mk (weierstrassIdeal k f g (i, 2)) (X 2 - C x₁) ∈
        RingHom.ker (Ideal.Quotient.lift (weierstrassIdeal k f g (i, 2))
          (eval4 k s₀ t₀ x₁ (yOf x₁)) (hker_proof x₁)) := by
      rw [RingHom.mem_ker, Ideal.Quotient.lift_mk]
      simp [eval4]
    rw [hker, RingHom.mem_ker, Ideal.Quotient.lift_mk] at hmem1
    simp [eval4] at hmem1
    exact (sub_eq_zero.mp hmem1).symm
  have hne_sigma : baseOf 0 ≠ (b ≫ weierstrassSigma k m hf hg).base (specFieldPt k) := by
    intro heq
    have hsig_mem : (b ≫ weierstrassSigma k m hf hg).base (specFieldPt k) ∈
        ((weierstrassGlue k m hf hg).ι (i, 2)).opensRange := by
      rw [← heq]
      exact ⟨_, rfl⟩
    rw [show b ≫ weierstrassSigma k m hf hg =
          Spec.map (CommRingCat.ofHom
            ((MvPolynomial.eval ![s₀, t₀]).comp (sigmaChartHom k f g i))) ≫
            (weierstrassGlue k m hf hg).ι (i, 1) by
      dsimp only [b, p2BasePt]
      rw [Category.assoc, p2Glue_ι_sigma, ← Category.assoc, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]] at hsig_mem
    have hmem_iff := weierstrassGlue_mem_opensRange_ι_iff k m hf hg (i, 2) (i, 1)
      (Spec.map (CommRingCat.ofHom
        ((MvPolynomial.eval ![s₀, t₀]).comp (sigmaChartHom k f g i))) (specFieldPt k))
    have hnotmem := hmem_iff.mp hsig_mem
    apply hnotmem
    change (MvPolynomial.eval ![s₀, t₀]).comp (sigmaChartHom k f g i)
      (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (i, 2))) = 0
    rw [RingHom.comp_apply, sigmaChartHom_mk, bundleElem, fiberElem_1_2]
    simp
  exact ⟨⟨ptOf 0, fiberAffPt_comp_pi k m hf hg i 2 s₀ t₀ 0 (yOf 0) (hyOf 0), hne_sigma⟩,
    Set.infinite_of_injective_forall_mem hinj hmem⟩

/-! ## 7. Cartier section ideal sheaf `div(v) = 3 · div(u) = 3 · σ` across all 3 charts -/

/-- The coordinate ring of the `y ≠ 0` chart `(i, 1)` of `X_{f,g}`. -/
abbrev secChartRing (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3) : Type :=
  MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g (i, 1)

/-- The coordinate `u = x/y` in `secChartRing`. -/
def secU (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3) :
    secChartRing k f g i :=
  Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (X 2)

/-- The coordinate `v = z/y` in `secChartRing`. -/
def secV (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3) :
    secChartRing k f g i :=
  Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (X 3)

/-- The factor `h_i = 1 - f_i u v - g_i v²` cutting out the open neighborhood `D(h_i)` of `σ|_{U_i}`. -/
def secH (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3) :
    secChartRing k f g i :=
  1 -
    Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k (dehomP2 k i f)) *
      secU k f g i * secV k f g i -
    Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k (dehomP2 k i g)) *
      secV k f g i ^ 2

/-- **Exact cubic multiplicity-3 identity on every chart `(i, 1)`**: `v * h_i = u³`. -/
theorem secV_mul_secH (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3) :
    secV k f g i * secH k f g i = secU k f g i ^ 3 := by
  have hrel : Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
      (weierstrassChartPoly k f g (i, 1)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  dsimp only [weierstrassChartPoly] at hrel
  rw [fiberElem_1_0, fiberElem_self, fiberElem_1_2] at hrel
  simp only [map_sub, map_mul, map_pow, one_pow, one_mul] at hrel
  dsimp only [secU, secV, secH]
  linear_combination hrel

/-- `h_i` evaluates to `1` identically along the zero section `(u, v) = (0, 0)`, so `D(h_i)`
contains all of `σ(U_i)`. -/
@[simp]
theorem sigmaChartHom_secH (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3) :
    sigmaChartHom k f g i (secH k f g i) = 1 := by
  simp [secH, secU, secV, sigmaChartHom_mk]

/-- Global invariance of `h_i` across all 3 charts `U_i ∩ U_j`: `h_j = h_i` identically! -/
theorem secH_transition (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m))
    (i j : Fin 3) :
    (weierstrassGlueSpec k m hf hg).φ (i, 1) (j, 1)
        (algebraMap (secChartRing k f g j)
          (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (j, 1))
            (bundleElem k (j, 1) (i, 1)))) (secH k f g j)) =
      algebraMap (secChartRing k f g i)
        (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
          (bundleElem k (i, 1) (j, 1)))) (secH k f g i) := by
  dsimp only [weierstrassGlueSpec]
  have hfe1 : fiberElem k 1 1 = 1 := fiberElem_self k 1
  have hfe0 : fiberElem k 1 0 = X 2 := fiberElem_1_0 k
  have hfe2 : fiberElem k 1 2 = X 3 := fiberElem_1_2 k
  let qij := quotientAwayHom (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (j, 1))
  have hsecH : secH k f g j =
      Ideal.Quotient.mk (weierstrassIdeal k f g (j, 1))
        (1 - baseIncl k (dehomP2 k j f) * X 2 * X 3 -
          baseIncl k (dehomP2 k j g) * X 3 ^ 2) := by
    simp [secH, secU, secV]
  have hφ : ((bundleGlueSpec k m).quotient (weierstrassIdeal k f g)
        (weierstrassIdeal_compat k m hf hg)).φ (i, 1) (j, 1)
        (algebraMap (secChartRing k f g j)
          (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (j, 1))
            (bundleElem k (j, 1) (i, 1))))
          (Ideal.Quotient.mk (weierstrassIdeal k f g (j, 1))
            (1 - baseIncl k (dehomP2 k j f) * X 2 * X 3 -
              baseIncl k (dehomP2 k j g) * X 3 ^ 2))) =
      qij (bundleTrans k m (i, 1) (j, 1) (algebraMap (MvPolynomial (Fin 4) k) _
        (1 - baseIncl k (dehomP2 k j f) * X 2 * X 3 -
          baseIncl k (dehomP2 k j g) * X 3 ^ 2))) :=
    (bundleGlueSpec k m).quotient_φ_algebraMap (weierstrassIdeal k f g)
      (weierstrassIdeal_compat k m hf hg) (i, 1) (j, 1) _
  have hsecHi : secH k f g i =
      Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
        (1 - baseIncl k (dehomP2 k i f) * X 2 * X 3 -
          baseIncl k (dehomP2 k i g) * X 3 ^ 2) := by
    simp [secH, secU, secV]
  have htrans :
      bundleTrans k m (i, 1) (j, 1) (algebraMap (MvPolynomial (Fin 4) k)
          (Localization.Away (bundleElem k (j, 1) (i, 1)))
          (1 - baseIncl k (dehomP2 k j f) * X 2 * X 3 -
            baseIncl k (dehomP2 k j g) * X 3 ^ 2)) =
        algebraMap (MvPolynomial (Fin 4) k)
          (Localization.Away (bundleElem k (i, 1) (j, 1)))
          (1 - baseIncl k (dehomP2 k i f) * X 2 * X 3 -
            baseIncl k (dehomP2 k i g) * X 3 ^ 2) := by
    let alg : MvPolynomial (Fin 4) k →+* Localization.Away (bundleElem k (i, 1) (j, 1)) :=
      algebraMap (MvPolynomial (Fin 4) k) (Localization.Away (bundleElem k (i, 1) (j, 1)))
    rw [bundleTrans_algebraMap]
    simp only [map_sub, map_one, map_mul, map_pow]
    rw [bundleChartToOverlap_baseIncl_dehomP2_homogeneous k m (i, 1) (j, 1) hf,
      bundleChartToOverlap_baseIncl_dehomP2_homogeneous k m (i, 1) (j, 1) hg,
      ← hfe0, ← hfe2,
      bundleChartToOverlap_fiberElem k m (i, 1) (j, 1) 0,
      bundleChartToOverlap_fiberElem k m (i, 1) (j, 1) 2,
      hfe0, hfe2]
    have hbu : bU k (i, 1) (j, 1) * bE k (i, 1) (j, 1) = 1 := bU_mul_bE k (i, 1) (j, 1)
    have hfv_one : fV k (i, 1) (j, 1) = 1 := by
      have h := fV_mul_fE k (i, 1) (j, 1)
      simpa [fE, hfe1] using h
    have hf_term :
        (bU k (i, 1) (j, 1) ^ (4 * m) * alg (baseIncl k (dehomP2 k i f))) *
          (bE k (i, 1) (j, 1) ^ (3 * m) * bU k (i, 1) (j, 1) ^ (2 * m) * fV k (i, 1) (j, 1) *
            alg (X 2)) *
          (bE k (i, 1) (j, 1) ^ (3 * m) * bU k (i, 1) (j, 1) ^ 0 * fV k (i, 1) (j, 1) *
            alg (X 3)) =
        alg (baseIncl k (dehomP2 k i f)) * alg (X 2) * alg (X 3) := by
      have hkill : bU k (i, 1) (j, 1) ^ (4 * m) * bU k (i, 1) (j, 1) ^ (2 * m) *
          bE k (i, 1) (j, 1) ^ (3 * m) * bE k (i, 1) (j, 1) ^ (3 * m) = 1 := by
        have h1 : bU k (i, 1) (j, 1) ^ (4 * m) * bU k (i, 1) (j, 1) ^ (2 * m) =
            bU k (i, 1) (j, 1) ^ (6 * m) := by rw [← pow_add]; congr 1; ring
        have h2 : bE k (i, 1) (j, 1) ^ (3 * m) * bE k (i, 1) (j, 1) ^ (3 * m) =
            bE k (i, 1) (j, 1) ^ (6 * m) := by rw [← pow_add]; congr 1; ring
        calc _ = (bU k (i, 1) (j, 1) ^ (4 * m) * bU k (i, 1) (j, 1) ^ (2 * m)) *
                (bE k (i, 1) (j, 1) ^ (3 * m) * bE k (i, 1) (j, 1) ^ (3 * m)) := by ring
          _ = (bU k (i, 1) (j, 1) * bE k (i, 1) (j, 1)) ^ (6 * m) := by rw [h1, h2, mul_pow]
          _ = 1 := by rw [hbu, one_pow]
      simp only [pow_zero, mul_one, hfv_one]
      calc _ = (bU k (i, 1) (j, 1) ^ (4 * m) * bU k (i, 1) (j, 1) ^ (2 * m) *
                bE k (i, 1) (j, 1) ^ (3 * m) * bE k (i, 1) (j, 1) ^ (3 * m)) *
                (alg (baseIncl k (dehomP2 k i f)) * alg (X 2) * alg (X 3)) := by ring
        _ = _ := by rw [hkill, one_mul]
    have hg_term :
        (bU k (i, 1) (j, 1) ^ (6 * m) * alg (baseIncl k (dehomP2 k i g))) *
          (bE k (i, 1) (j, 1) ^ (3 * m) * bU k (i, 1) (j, 1) ^ 0 * fV k (i, 1) (j, 1) *
            alg (X 3)) ^ 2 =
        alg (baseIncl k (dehomP2 k i g)) * alg (X 3) ^ 2 := by
      have hkill : bU k (i, 1) (j, 1) ^ (6 * m) * (bE k (i, 1) (j, 1) ^ (3 * m)) ^ 2 = 1 := by
        have h2 : (bE k (i, 1) (j, 1) ^ (3 * m)) ^ 2 = bE k (i, 1) (j, 1) ^ (6 * m) := by
          rw [← pow_mul]; congr 1; ring
        rw [h2, ← mul_pow, hbu, one_pow]
      simp only [pow_zero, mul_one, hfv_one]
      calc _ = (bU k (i, 1) (j, 1) ^ (6 * m) * (bE k (i, 1) (j, 1) ^ (3 * m)) ^ 2) *
                (alg (baseIncl k (dehomP2 k i g)) * alg (X 3) ^ 2) := by ring
        _ = _ := by rw [hkill, one_mul]
    change (1 - (bU k (i, 1) (j, 1) ^ (4 * m) * alg (baseIncl k (dehomP2 k i f))) *
        (bE k (i, 1) (j, 1) ^ (3 * m) * bU k (i, 1) (j, 1) ^ (2 * m) * fV k (i, 1) (j, 1) *
          alg (X 2)) *
        (bE k (i, 1) (j, 1) ^ (3 * m) * bU k (i, 1) (j, 1) ^ 0 * fV k (i, 1) (j, 1) *
          alg (X 3)) -
      (bU k (i, 1) (j, 1) ^ (6 * m) * alg (baseIncl k (dehomP2 k i g))) *
        (bE k (i, 1) (j, 1) ^ (3 * m) * bU k (i, 1) (j, 1) ^ 0 * fV k (i, 1) (j, 1) *
          alg (X 3)) ^ 2) =
      1 - alg (baseIncl k (dehomP2 k i f)) * alg (X 2) * alg (X 3) -
        alg (baseIncl k (dehomP2 k i g)) * alg (X 3) ^ 2
    rw [hf_term, hg_term]
  rw [hsecH, hsecHi]
  exact hφ.trans ((congrArg qij htrans).trans (quotientAwayHom_algebraMap _ _ _))

/-- Transition law for the section generator `u = x/y` across all 3 charts:
`u_j = (x_j / x_i)^m * u_i = u_{ij}^{-m} * u_i` (so `I_σ / I_σ² ≅ 𝒪(m) = L` and
`N_{σ/X} ≅ L⁻¹ = 𝒪(-m)`, giving `ω_{ℙ²} = 𝒪(-3)` at `m = 3`). -/
theorem secU_transition (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m))
    (i j : Fin 3) :
    (weierstrassGlueSpec k m hf hg).φ (i, 1) (j, 1)
        (algebraMap (secChartRing k f g j)
          (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (j, 1))
            (bundleElem k (j, 1) (i, 1)))) (secU k f g j)) =
      algebraMap (secChartRing k f g i)
        (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
          (bundleElem k (i, 1) (j, 1))))
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k (baseElem k i j)) ^ m *
          secU k f g i) := by
  dsimp only [weierstrassGlueSpec]
  have hfe1 : fiberElem k 1 1 = 1 := fiberElem_self k 1
  have hfe0 : fiberElem k 1 0 = X 2 := fiberElem_1_0 k
  have hφ : ((bundleGlueSpec k m).quotient (weierstrassIdeal k f g)
        (weierstrassIdeal_compat k m hf hg)).φ (i, 1) (j, 1)
        (algebraMap (secChartRing k f g j)
          (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (j, 1))
            (bundleElem k (j, 1) (i, 1)))) (secU k f g j)) =
      quotientAwayHom (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (j, 1))
        (bundleTrans k m (i, 1) (j, 1) (algebraMap _ _ (fiberElem k 1 0))) := by
    simpa only [hfe0, secU] using
      (bundleGlueSpec k m).quotient_φ_algebraMap (weierstrassIdeal k f g)
        (weierstrassIdeal_compat k m hf hg) (i, 1) (j, 1) (fiberElem k 1 0)
  rw [hφ, bundleTrans_algebraMap, bundleChartToOverlap_fiberElem]
  have hfv_one : fV k (i, 1) (j, 1) = 1 := by
    have h := fV_mul_fE k (i, 1) (j, 1)
    simpa [fE, hfe1] using h
  have hcoef : bE k (i, 1) (j, 1) ^ (3 * m) * bU k (i, 1) (j, 1) ^ (2 * m) =
      bE k (i, 1) (j, 1) ^ m := by
    have hsplit : bE k (i, 1) (j, 1) ^ (3 * m) =
        bE k (i, 1) (j, 1) ^ m * bE k (i, 1) (j, 1) ^ (2 * m) := by
      rw [← pow_add]; congr 1; ring
    rw [hsplit, mul_assoc, ← mul_pow, mul_comm (bE k _ _), bU_mul_bE, one_pow, mul_one]
  simp only [weightExp, hfv_one, mul_one, hfe0]
  rw [hcoef]
  simp only [bE]
  rw [← map_pow, ← map_mul, quotientAwayHom_algebraMap]
  simp only [map_mul, map_pow, secU]

/-- Transition law for `v = z/y` across all 3 charts:
`v_j = (x_j / x_i)^{3m} * v_i = u_{ij}^{-3m} * v_i = (u_{ij}^{-m})^3 * v_i`, matching `3σ ∼ 𝒪_P(1)|_X`. -/
theorem secV_transition (k : Type) [CommRing k] (m : ℕ)
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous (4 * m)) (hg : g.IsHomogeneous (6 * m))
    (i j : Fin 3) :
    (weierstrassGlueSpec k m hf hg).φ (i, 1) (j, 1)
        (algebraMap (secChartRing k f g j)
          (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (j, 1))
            (bundleElem k (j, 1) (i, 1)))) (secV k f g j)) =
      algebraMap (secChartRing k f g i)
        (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))
          (bundleElem k (i, 1) (j, 1))))
        (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k (baseElem k i j)) ^ (3 * m) *
          secV k f g i) := by
  dsimp only [weierstrassGlueSpec]
  have hfe1 : fiberElem k 1 1 = 1 := fiberElem_self k 1
  have hfe2 : fiberElem k 1 2 = X 3 := fiberElem_1_2 k
  have hφ : ((bundleGlueSpec k m).quotient (weierstrassIdeal k f g)
        (weierstrassIdeal_compat k m hf hg)).φ (i, 1) (j, 1)
        (algebraMap (secChartRing k f g j)
          (Localization.Away (Ideal.Quotient.mk (weierstrassIdeal k f g (j, 1))
            (bundleElem k (j, 1) (i, 1)))) (secV k f g j)) =
      quotientAwayHom (weierstrassIdeal k f g (i, 1)) (bundleElem k (i, 1) (j, 1))
        (bundleTrans k m (i, 1) (j, 1) (algebraMap _ _ (fiberElem k 1 2))) := by
    simpa only [hfe2, secV] using
      (bundleGlueSpec k m).quotient_φ_algebraMap (weierstrassIdeal k f g)
        (weierstrassIdeal_compat k m hf hg) (i, 1) (j, 1) (fiberElem k 1 2)
  rw [hφ, bundleTrans_algebraMap, bundleChartToOverlap_fiberElem]
  have hfv_one : fV k (i, 1) (j, 1) = 1 := by
    have h := fV_mul_fE k (i, 1) (j, 1)
    simpa [fE, hfe1] using h
  simp only [weightExp, pow_zero, hfv_one, mul_one, bE, hfe2]
  rw [← map_pow, ← map_mul, quotientAwayHom_algebraMap]
  simp only [map_mul, map_pow, secV]

/-- On chart `(i, 1)`, the kernel of the zero-section map is `(u, v)`. -/
theorem sigmaChartHom_ker (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3) :
    RingHom.ker (sigmaChartHom k f g i) =
      Ideal.span ({secU k f g i, secV k f g i} : Set (secChartRing k f g i)) := by
  have hmem_poly : ∀ p : MvPolynomial (Fin 4) k,
      p - baseIncl k (evalZeroFiber k p) ∈
        Ideal.span ({(X 2 : MvPolynomial (Fin 4) k), X 3} : Set (MvPolynomial (Fin 4) k)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq =>
      have : p + q - baseIncl k (evalZeroFiber k (p + q)) =
          (p - baseIncl k (evalZeroFiber k p)) + (q - baseIncl k (evalZeroFiber k q)) := by
        simp only [map_add]; ring
      rw [this]; exact add_mem hp hq
    | mul_X p idx hp =>
      have hb0 : baseIncl k (X 0) = (X 0 : MvPolynomial (Fin 4) k) := by rw [baseIncl_X]; rfl
      have hb1 : baseIncl k (X 1) = (X 1 : MvPolynomial (Fin 4) k) := by rw [baseIncl_X]; rfl
      fin_cases idx
      · change p * X (0 : Fin 4) - baseIncl k (evalZeroFiber k (p * X (0 : Fin 4))) ∈ _
        have : p * X 0 - baseIncl k (evalZeroFiber k (p * X 0)) =
            (p - baseIncl k (evalZeroFiber k p)) * X 0 := by
          simp only [map_mul, evalZeroFiber, eval₂Hom_X', hb0]; ring
        rw [this]; exact Ideal.mul_mem_right _ _ hp
      · change p * X (1 : Fin 4) - baseIncl k (evalZeroFiber k (p * X (1 : Fin 4))) ∈ _
        have : p * X 1 - baseIncl k (evalZeroFiber k (p * X 1)) =
            (p - baseIncl k (evalZeroFiber k p)) * X 1 := by
          simp only [map_mul, evalZeroFiber, eval₂Hom_X', hb1]; ring
        rw [this]; exact Ideal.mul_mem_right _ _ hp
      · change p * X (2 : Fin 4) - baseIncl k (evalZeroFiber k (p * X (2 : Fin 4))) ∈ _
        simp only [map_mul, evalZeroFiber_X2, mul_zero, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ p (Ideal.subset_span (by simp))
      · change p * X (3 : Fin 4) - baseIncl k (evalZeroFiber k (p * X (3 : Fin 4))) ∈ _
        simp only [map_mul, evalZeroFiber_X3, mul_zero, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ p (Ideal.subset_span (by simp))
  apply le_antisymm
  · intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, sigmaChartHom_mk] at hx
    have hsub := hmem_poly p
    rw [hx, map_zero, sub_zero] at hsub
    have hmap := Ideal.mem_map_of_mem (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1))) hsub
    rw [Ideal.map_span] at hmap
    refine SetLike.le_def.mp ?_ hmap
    apply Ideal.span_mono
    rintro _ ⟨y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
    rcases hy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;>
      simp [RingHom.mem_ker, secU, secV, sigmaChartHom_mk]

/-- The localized neighborhood ring `T_i = (secChartRing i)[1/h_i]` around `σ(U_i)`. -/
abbrev secLocalRing (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3) : Type :=
  Localization.Away (secH k f g i)

/-- In `T_i = D(h_i)`, the principal ideal `(v)` equals `(u)^3`. -/
theorem secLocal_span_V_eq_pow (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3) :
    Ideal.span ({algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secV k f g i)} :
        Set (secLocalRing k f g i)) =
      (Ideal.span ({algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secU k f g i)} :
        Set (secLocalRing k f g i))) ^ 3 := by
  have hmap := congrArg (algebraMap (secChartRing k f g i) (secLocalRing k f g i))
    (secV_mul_secH k f g i)
  simp only [map_mul, map_pow] at hmap
  have hunit : IsUnit (algebraMap (secChartRing k f g i) (secLocalRing k f g i)
      (secH k f g i)) :=
    IsLocalization.Away.algebraMap_isUnit (S := secLocalRing k f g i) (secH k f g i)
  have h1 := Ideal.span_singleton_mul_right_unit hunit
    (algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secV k f g i))
  rw [hmap] at h1
  rw [← h1, ← Ideal.span_singleton_pow]

/-- Lifted section ring homomorphism `T_i →+* k[s, t]` on `D(h_i)`. -/
def secLocalSigmaHom (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3) :
    secLocalRing k f g i →+* MvPolynomial (Fin 2) k :=
  Localization.awayLift (sigmaChartHom k f g i) (secH k f g i)
    (by rw [sigmaChartHom_secH]; exact isUnit_one)

theorem secLocalSigmaHom_surjective (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k)
    (i : Fin 3) : Function.Surjective (secLocalSigmaHom k f g i) := by
  intro r
  refine ⟨algebraMap (secChartRing k f g i) (secLocalRing k f g i)
    (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (baseIncl k r)), ?_⟩
  simp [secLocalSigmaHom, IsLocalization.Away.lift_eq, sigmaChartHom_mk, evalZeroFiber_baseIncl]

/-- On `D(h_i)`, the kernel of the zero section is the principal ideal `(u)`. -/
theorem secLocalSigmaHom_ker (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3) :
    RingHom.ker (secLocalSigmaHom k f g i) =
      Ideal.span ({algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secU k f g i)} :
        Set (secLocalRing k f g i)) := by
  have hunit : IsUnit (algebraMap (secChartRing k f g i) (secLocalRing k f g i)
      (secH k f g i)) :=
    IsLocalization.Away.algebraMap_isUnit (S := secLocalRing k f g i) (secH k f g i)
  apply le_antisymm
  · intro s hs
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (x := secH k f g i) s
    have happ := congrArg (secLocalSigmaHom k f g i) ha
    rw [map_mul, map_pow, RingHom.mem_ker.mp hs, zero_mul] at happ
    simp only [secLocalSigmaHom, IsLocalization.Away.lift_eq] at happ
    have ha_mem : a ∈ Ideal.span ({secU k f g i, secV k f g i} : Set (secChartRing k f g i)) := by
      rw [← sigmaChartHom_ker k f g i, RingHom.mem_ker]
      exact happ.symm
    have ha_map : algebraMap (secChartRing k f g i) (secLocalRing k f g i) a ∈
        Ideal.span ({algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secU k f g i),
          algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secV k f g i)} :
          Set (secLocalRing k f g i)) := by
      have hm := Ideal.mem_map_of_mem (algebraMap (secChartRing k f g i) (secLocalRing k f g i)) ha_mem
      rw [Ideal.map_span] at hm
      refine SetLike.le_def.mp ?_ hm
      apply Ideal.span_mono
      rintro _ ⟨y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      rcases hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hv_mem : algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secV k f g i) ∈
        Ideal.span ({algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secU k f g i)} :
          Set (secLocalRing k f g i)) := by
      have hpow := secLocal_span_V_eq_pow k f g i
      have hv_in : algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secV k f g i) ∈
          (Ideal.span ({algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secU k f g i)} :
            Set (secLocalRing k f g i))) ^ 3 := by
        rw [← hpow]; exact Ideal.mem_span_singleton_self _
      exact Ideal.pow_le_self (by decide) hv_in
    have hpair_le : Ideal.span ({algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secU k f g i),
            algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secV k f g i)} :
          Set (secLocalRing k f g i)) ≤
        Ideal.span ({algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secU k f g i)} :
          Set (secLocalRing k f g i)) := by
      rw [Ideal.span_le]
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact Ideal.mem_span_singleton_self _
      · exact hv_mem
    have hs_mul : s * (algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secH k f g i)) ^ n ∈
        Ideal.span ({algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secU k f g i)} :
          Set (secLocalRing k f g i)) := by
      rw [ha]; exact hpair_le ha_map
    obtain ⟨u, hu⟩ := hunit.pow n
    have hs_eq : s = (s * (algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secH k f g i)) ^ n) *
        (u⁻¹ : (secLocalRing k f g i)ˣ) := by
      rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [hs_eq]
    exact Ideal.mul_mem_right _ _ hs_mul
  · rw [Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    simp [RingHom.mem_ker, secLocalSigmaHom, IsLocalization.Away.lift_eq, secU, sigmaChartHom_mk]

/-- **Genuine effective Cartier divisor regularity**: `u_T = x/y` is a **non-zero-divisor** in
`T_i = Localization.Away h_i` for ALL `f, g` and ALL fields `k` (even in char 2, 3 and over
singular fibers!). -/
theorem secLocal_u_mem_nonZeroDivisors (k : Type) [Field k]
    (f g : MvPolynomial (Fin 3) k) (i : Fin 3) :
    algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secU k f g i) ∈
      nonZeroDivisors (secLocalRing k f g i) := by
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  obtain ⟨n, a, ha'⟩ := IsLocalization.Away.surj (x := secH k f g i) x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hu_mul : algebraMap (secChartRing k f g i) (secLocalRing k f g i)
      (secU k f g i * Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) p) = 0 := by
    rw [map_mul, ← ha']
    calc algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secU k f g i) *
            (x * algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secH k f g i) ^ n)
        = (algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secU k f g i) * x) *
            algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secH k f g i) ^ n := by ring
      _ = 0 := by rw [hx, zero_mul]
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (secH k f g i))] at hu_mul
  obtain ⟨⟨_, r, rfl⟩, hr⟩ := hu_mul
  let Hpoly : MvPolynomial (Fin 4) k :=
    1 - baseIncl k (dehomP2 k i f) * X 2 * X 3 - baseIncl k (dehomP2 k i g) * X 3 ^ 2
  have hH_mk : Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) Hpoly = secH k f g i := by
    simp [Hpoly, secH, secU, secV]
  have hmemI : X 2 * (Hpoly ^ r * p) ∈ weierstrassIdeal k f g (i, 1) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simp only [map_mul, map_pow, hH_mk]
    calc secU k f g i * (secH k f g i ^ r *
            Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) p)
        = secH k f g i ^ r * (secU k f g i *
            Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) p) := by ring
      _ = 0 := hr
  rw [weierstrassIdeal, Ideal.mem_span_singleton] at hmemI
  obtain ⟨q, hq⟩ := hmemI
  let ev0 : MvPolynomial (Fin 4) k →+* MvPolynomial (Fin 3) k :=
    eval₂Hom (C : k →+* MvPolynomial (Fin 3) k) (fun idx : Fin 4 =>
      match idx with
      | 0 => (X 0 : MvPolynomial (Fin 3) k)
      | 1 => (X 1 : MvPolynomial (Fin 3) k)
      | 2 => (0 : MvPolynomial (Fin 3) k)
      | 3 => (X 2 : MvPolynomial (Fin 3) k))
  have hev0_W : ev0 (weierstrassChartPoly k f g (i, 1)) =
      X 2 - (eval₂Hom C (fun idx : Fin 2 => X idx.castSucc) (dehomP2 k i g)) * X 2 ^ 3 := by
    have hb : ∀ u : MvPolynomial (Fin 2) k,
        ev0 (baseIncl k u) = eval₂Hom C (fun idx : Fin 2 => X idx.castSucc) u := by
      intro u
      have h : ev0.comp (baseIncl k) = eval₂Hom C (fun idx : Fin 2 => X idx.castSucc) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [RingHom.comp_apply, ev0]
        · intro idx
          fin_cases idx
          · change ev0 (baseIncl k (X (0 : Fin 2))) = eval₂Hom _ _ (X (0 : Fin 2))
            rw [baseIncl_X]; change ev0 (X (0 : Fin 4)) = _; simp [ev0]
          · change ev0 (baseIncl k (X (1 : Fin 2))) = eval₂Hom _ _ (X (1 : Fin 2))
            rw [baseIncl_X]; change ev0 (X (1 : Fin 4)) = _; simp [ev0]
      exact RingHom.congr_fun h u
    have hfe0 : fiberElem k 1 0 = X 2 := fiberElem_1_0 k
    have hfe1 : fiberElem k 1 1 = 1 := fiberElem_self k 1
    have hfe2 : fiberElem k 1 2 = X 3 := fiberElem_1_2 k
    dsimp only [weierstrassChartPoly]
    rw [hfe0, hfe1, hfe2]
    simp only [map_sub, map_mul, map_pow, map_one, hb]
    simp only [ev0, eval₂Hom_X']
    ring
  have hev0_W_ne : ev0 (weierstrassChartPoly k f g (i, 1)) ≠ 0 := by
    intro h0
    have hc := congrArg (fun u : MvPolynomial (Fin 3) k => u.coeff (Finsupp.single (2 : Fin 3) 1)) h0
    rw [hev0_W, coeff_sub] at hc
    change (X 2 : MvPolynomial (Fin 3) k).coeff (Finsupp.single (2 : Fin 3) 1) -
      (eval₂Hom C (fun idx : Fin 2 => X idx.castSucc) (dehomP2 k i g) * X 2 ^ 3).coeff
        (Finsupp.single (2 : Fin 3) 1) = 0 at hc
    have hc1 : (X 2 : MvPolynomial (Fin 3) k).coeff (Finsupp.single (2 : Fin 3) 1) = 1 := by
      rw [X, coeff_monomial, ite_eq_left rfl]
    have hc2 : (eval₂Hom C (fun idx : Fin 2 => X idx.castSucc) (dehomP2 k i g) * X 2 ^ 3).coeff
        (Finsupp.single (2 : Fin 3) 1) = 0 := by
      rw [mul_comm, X_pow_eq_monomial, coeff_monomial_mul']
      have hnot : ¬ Finsupp.single (2 : Fin 3) 3 ≤ Finsupp.single (2 : Fin 3) 1 := by
        intro hle
        have h2 := hle 2
        simp only [Finsupp.single_eq_same] at h2
        omega
      exact ite_eq_right hnot
    rw [hc1, hc2, sub_zero] at hc
    exact one_ne_zero hc
  have hev0_q : ev0 q = 0 := by
    have h0 := congrArg ev0 hq
    simp only [map_mul, show ev0 (X 2) = 0 by simp [ev0], zero_mul] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left hev0_W_ne
  have hdvd : (X 2 : MvPolynomial (Fin 4) k) ∣ q := by
    have hsub : ∀ s : MvPolynomial (Fin 4) k,
        ∃ t : MvPolynomial (Fin 4) k,
          s = (eval₂Hom (C : k →+* MvPolynomial (Fin 4) k) (fun idx : Fin 3 =>
                match idx with
                | 0 => (X 0 : MvPolynomial (Fin 4) k)
                | 1 => (X 1 : MvPolynomial (Fin 4) k)
                | 2 => (X 3 : MvPolynomial (Fin 4) k))) (ev0 s) + X 2 * t := by
      intro s
      induction s using MvPolynomial.induction_on with
      | C c => exact ⟨0, by simp [ev0]⟩
      | add s₁ s₂ ih₁ ih₂ =>
        obtain ⟨t₁, ht₁⟩ := ih₁
        obtain ⟨t₂, ht₂⟩ := ih₂
        exact ⟨t₁ + t₂, by simp only [map_add]; linear_combination ht₁ + ht₂⟩
      | mul_X s idx ih =>
        obtain ⟨t, ht⟩ := ih
        fin_cases idx
        · refine ⟨t * X 0, ?_⟩
          change s * X (0 : Fin 4) = _
          simp only [map_mul, ev0, eval₂Hom_X']
          linear_combination ht * (X 0 : MvPolynomial (Fin 4) k)
        · refine ⟨t * X 1, ?_⟩
          change s * X (1 : Fin 4) = _
          simp only [map_mul, ev0, eval₂Hom_X']
          linear_combination ht * (X 1 : MvPolynomial (Fin 4) k)
        · refine ⟨s, ?_⟩
          change s * X (2 : Fin 4) = _
          simp only [map_mul, ev0, eval₂Hom_X', map_zero]; ring
        · refine ⟨t * X 3, ?_⟩
          change s * X (3 : Fin 4) = _
          simp only [map_mul, ev0, eval₂Hom_X']
          linear_combination ht * (X 3 : MvPolynomial (Fin 4) k)
    obtain ⟨t, ht⟩ := hsub q
    rw [hev0_q, map_zero, zero_add] at ht
    exact ⟨t, ht⟩
  obtain ⟨q', rfl⟩ := hdvd
  have hcancel : Hpoly ^ r * p = weierstrassChartPoly k f g (i, 1) * q' := by
    apply mul_left_cancel₀ (X_ne_zero (2 : Fin 4) : (X 2 : MvPolynomial (Fin 4) k) ≠ 0)
    linear_combination hq
  have hp_zero : algebraMap (secChartRing k f g i) (secLocalRing k f g i)
      (Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) p) = 0 := by
    rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (secH k f g i))]
    refine ⟨⟨secH k f g i ^ r, r, rfl⟩, ?_⟩
    have : Ideal.Quotient.mk (weierstrassIdeal k f g (i, 1)) (Hpoly ^ r * p) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, hcancel, weierstrassIdeal, Ideal.mem_span_singleton]
      exact ⟨q', rfl⟩
    simpa only [map_mul, map_pow, hH_mk] using this
  have hunit : IsUnit (algebraMap (secChartRing k f g i) (secLocalRing k f g i)
      (secH k f g i) ^ n) :=
    (IsLocalization.Away.algebraMap_isUnit (S := secLocalRing k f g i) (secH k f g i)).pow n
  obtain ⟨u, hu⟩ := hunit
  calc x = (x * algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secH k f g i) ^ n) *
          (u⁻¹ : (secLocalRing k f g i)ˣ) := by
          rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    _ = 0 := by rw [ha', hp_zero, zero_mul]

private theorem idealSheafData_eq_of_top_map' {A : CommRingCat.{0}}
    {I J : (Spec A).IdealSheafData}
    (h : (I.ideal ⟨⊤, isAffineOpen_top (Spec A)⟩).map (Scheme.ΓSpecIso A).hom.hom =
      (J.ideal ⟨⊤, isAffineOpen_top (Spec A)⟩).map (Scheme.ΓSpecIso A).hom.hom) : I = J := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  have hc := congrArg (Ideal.comap (Scheme.ΓSpecIso A).hom.hom) h
  rw [Ideal.comap_map_of_bijective (Scheme.ΓSpecIso A).hom.hom
      (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.bijective,
    Ideal.comap_map_of_bijective (Scheme.ΓSpecIso A).hom.hom
      (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.bijective] at hc
  exact hc

private theorem specMap_ker_ideal_top_map' {A B : CommRingCat.{0}} (g : A →+* B)
    (J : Ideal A) (hg : RingHom.ker g = J) (hsurj : Function.Surjective g) :
    ((Spec.map (CommRingCat.ofHom g)).ker.ideal
      ⟨⊤, isAffineOpen_top (Spec A)⟩).map (Scheme.ΓSpecIso A).hom.hom = J := by
  let q : A ⟶ B := CommRingCat.ofHom g
  have : IsClosedImmersion (Spec.map q) := IsClosedImmersion.spec_of_surjective _ hsurj
  have htop : (Spec.map q).ker.ideal ⟨⊤, isAffineOpen_top (Spec A)⟩ =
      RingHom.ker (Spec.map q).appTop.hom :=
    Scheme.Hom.ker_apply (Spec.map q) ⟨⊤, isAffineOpen_top (Spec A)⟩
  rw [htop]
  have hker : RingHom.ker (Spec.map q).appTop.hom = J.comap (Scheme.ΓSpecIso A).hom.hom := by
    ext a
    change (Spec.map q).appTop a = 0 ↔ (Scheme.ΓSpecIso A).hom a ∈ J
    have hinj := (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv.injective
    have h0 : (Spec.map q).appTop a = 0 ↔ (Scheme.ΓSpecIso B).hom ((Spec.map q).appTop a) = 0 :=
      ⟨fun ha => by simp [ha], fun ha => hinj (ha.trans (map_zero _).symm)⟩
    rw [h0]
    have hnat := congrArg (fun φ : Γ(Spec A, ⊤) ⟶ B => φ a) (Scheme.ΓSpecIso_naturality q)
    change (Scheme.ΓSpecIso B).hom ((Spec.map q).appTop a) = q ((Scheme.ΓSpecIso A).hom a) at hnat
    rw [hnat]
    change g ((Scheme.ΓSpecIso A).hom a) = 0 ↔ (Scheme.ΓSpecIso A).hom a ∈ J
    rw [← RingHom.mem_ker, hg]
  rw [hker]
  exact Ideal.map_comap_of_surjective (Scheme.ΓSpecIso A).hom.hom
    (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.surjective J

/-- The section `σ` restricted to `Spec T_i = D(h_i)`. -/
def secLocalSigma (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3) :=
  Spec.map (CommRingCat.ofHom (secLocalSigmaHom k f g i))

/-- The principal Cartier divisor `div(u)` on `Spec T_i`. -/
def secLocalDivU (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
    (Ideal.span ({algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secU k f g i)} :
      Set (secLocalRing k f g i)))))

/-- The principal Cartier divisor `div(v)` (i.e. `div(z)|_{D(h_i)}`) on `Spec T_i`. -/
def secLocalDivV (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
    (Ideal.span ({algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secV k f g i)} :
      Set (secLocalRing k f g i)))))

/-- **`div(u) = σ` as `Scheme.IdealSheafData` on `Spec T_i`** across all 3 base charts `i : Fin 3`. -/
theorem secLocalDivU_ker_eq (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3) :
    (secLocalDivU k f g i).ker = (secLocalSigma k f g i).ker := by
  let Iu : Ideal (secLocalRing k f g i) :=
    Ideal.span ({algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secU k f g i)} :
      Set (secLocalRing k f g i))
  apply idealSheafData_eq_of_top_map'
  have h1 := specMap_ker_ideal_top_map'
    (A := CommRingCat.of (secLocalRing k f g i))
    (B := CommRingCat.of (secLocalRing k f g i ⧸ Iu))
    (Ideal.Quotient.mk Iu) Iu Ideal.mk_ker Ideal.Quotient.mk_surjective
  have h2 := specMap_ker_ideal_top_map'
    (A := CommRingCat.of (secLocalRing k f g i))
    (B := CommRingCat.of (MvPolynomial (Fin 2) k))
    (secLocalSigmaHom k f g i) Iu (secLocalSigmaHom_ker k f g i)
    (secLocalSigmaHom_surjective k f g i)
  exact h1.trans h2.symm

/-- **`div(z) = 3 · div(u)` as `Scheme.IdealSheafData` on `Spec T_i`** across all 3 base charts. -/
theorem secLocalDivV_ker_eq_pow (k : Type) [CommRing k] (f g : MvPolynomial (Fin 3) k) (i : Fin 3) :
    (secLocalDivV k f g i).ker = (secLocalDivU k f g i).ker ^ 3 := by
  let T := CommRingCat.of (secLocalRing k f g i)
  let U₀ : (Spec T).affineOpens := ⟨⊤, isAffineOpen_top (Spec T)⟩
  let gΓ := (Scheme.ΓSpecIso T).hom.hom
  let Iu : Ideal (secLocalRing k f g i) :=
    Ideal.span ({algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secU k f g i)} :
      Set (secLocalRing k f g i))
  let Iv : Ideal (secLocalRing k f g i) :=
    Ideal.span ({algebraMap (secChartRing k f g i) (secLocalRing k f g i) (secV k f g i)} :
      Set (secLocalRing k f g i))
  have hku := specMap_ker_ideal_top_map' (A := T)
    (B := CommRingCat.of (secLocalRing k f g i ⧸ Iu))
    (Ideal.Quotient.mk Iu) Iu Ideal.mk_ker Ideal.Quotient.mk_surjective
  have hkv := specMap_ker_ideal_top_map' (A := T)
    (B := CommRingCat.of (secLocalRing k f g i ⧸ Iv))
    (Ideal.Quotient.mk Iv) Iv Ideal.mk_ker Ideal.Quotient.mk_surjective
  apply idealSheafData_eq_of_top_map'
  change Ideal.map gΓ ((secLocalDivV k f g i).ker.ideal U₀) =
      Ideal.map gΓ (((secLocalDivU k f g i).ker ^ 3).ideal U₀)
  have e1 : (((secLocalDivU k f g i).ker ^ 3).ideal U₀).map gΓ =
      ((secLocalDivU k f g i).ker.ideal U₀).map gΓ ^ 3 :=
    map_pow (Ideal.mapHom gΓ) ((secLocalDivU k f g i).ker.ideal U₀) 3
  have hku' : Ideal.map gΓ ((secLocalDivU k f g i).ker.ideal U₀) = Iu := hku
  have hkv' : Ideal.map gΓ ((secLocalDivV k f g i).ker.ideal U₀) = Iv := hkv
  rw [hkv', e1, hku']
  exact secLocal_span_V_eq_pow k f g i

/-- **`div(z) = 3 · σ` as `Scheme.IdealSheafData` on `Spec T_i`** across all 3 base charts
(global Cartier realization of `3σ ∼ 𝒪_P(1)|_X`). -/
theorem secLocalDivV_ker_eq_sigma_ker_pow (k : Type) [CommRing k]
    (f g : MvPolynomial (Fin 3) k) (i : Fin 3) :
    (secLocalDivV k f g i).ker = (secLocalSigma k f g i).ker ^ 3 := by
  rw [secLocalDivV_ker_eq_pow, secLocalDivU_ker_eq]

/-! ## 8. Partial `DemarkingCore` scheme-level wiring on the genuine threefold `X_{f,g}` -/

/-- Exact residual fields of `DemarkingCore` that remain open when `X = weierstrassCY3 k hf hg`,
`B = ProjectiveSpace k (Fin 3)`, `π = (weierstrassPiP2 k 3 hf hg).base`,
`σ = Set.range (weierstrassSigmaP2 k 3 hf hg).base`, `hsec = weierstrass_hsecP2 k 3 hf hg`,
`h0ω = Ports.p2H0ω k`, and `h0ω_vanish = Ports.weierstrass_fano_h0omega_vanish k` are all supplied
by the genuine scheme-level elliptic threefold and sheaf cohomology.

Open items captured here (nothing misrepresented):
* `R⁰π_* 𝒪_X(mσ) = 𝒪_B` (needed for `h0_zero`, `hLES`, `h0_pos`, `hlinSys_unique`);
* Néron–Severi intersection pairing `I` on `NS(X_{f,g})` and numerical bounds
  (`hb`, `hA`, `hA'`, `hDnef_def`, `hsigF`, `hkBF'`, `hnef`, `hproj`, `hdeg`);
* Irreducible-curve predicates and fiber rigidity (`hF_curve`, `hcurve_antisym`, `himage_point`);
* Second candidate fibration `(π', σ', hsec')` and `hsecond`. -/
structure WeierstrassCY3DemarkingResidual (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (B' : Type) (N : Type) [AddCommGroup N] (Div : Type) [AddCommMonoid Div] where
  /-- Second fibration `π' : X_{f,g} → B'`. -/
  π' : ↥(weierstrassCY3 k hf hg) → B'
  /-- Candidate second section `σ' ⊆ X_{f,g}`. -/
  σ' : Set ↥(weierstrassCY3 k hf hg)
  /-- Intersection pairing `D · C` on `NS(X_{f,g})`. -/
  I : N →+ N →+ ℤ
  /-- Polarized divisor class `A`. -/
  A : N
  /-- Numerical class of `σ`. -/
  sigCls : N
  /-- Numerical class of `σ'`. -/
  sigCls' : N
  /-- `kB = π^*(-K_B)`. -/
  kB : N
  /-- `kB' = π'^*(-K_{B'})`. -/
  kB' : N
  /-- `Dnef = σ + π^*(-K_B)`. -/
  Dnef : N
  /-- Polarization coefficient `b ≥ 2`. -/
  b : ℤ
  /-- Fibre class `F'_{b'}`. -/
  fibreClass : B' → N
  /-- Degree `(-K_B)·π_*(F'_{b'})`. -/
  degC : B' → ℤ
  /-- Curve predicate on `B = ProjectiveSpace k (Fin 3)`. -/
  IsCurveB : Set ↥(ProjectiveSpace k (Fin 3)) → Prop
  /-- Irreducible curve predicate on `X_{f,g}`. -/
  IsCurveX : Set ↥(weierstrassCY3 k hf hg) → Prop
  /-- Dimension `h⁰(X_{f,g}, 𝒪(D))`. -/
  h0 : Div → ℕ
  /-- Effective Cartier divisor corresponding to `σ`. -/
  σd : Div
  /-- Support of an effective divisor. -/
  supp : Div → Set ↥(weierstrassCY3 k hf hg)
  /-- Linear equivalence of effective divisors. -/
  LinearlyEquivalent : Div → Div → Prop
  hb : 2 ≤ b
  hA : A = sigCls + b • kB
  hA' : A = sigCls' + b • kB'
  hDnef_def : Dnef = sigCls + kB
  hsigF : ∀ b' : B', I sigCls' (fibreClass b') = 1
  hkBF' : ∀ b' : B', I kB' (fibreClass b') = 0
  hnef : ∀ b' : B', 0 ≤ I Dnef (fibreClass b')
  hproj : ∀ b' : B', I kB (fibreClass b') = degC b'
  hdeg : ∀ b' : B',
    IsCurveB ((weierstrassPiP2 k 3 hf hg).base '' (π' ⁻¹' {b'})) → 3 ≤ degC b'
  hF_curve : ∀ p : ↥(ProjectiveSpace k (Fin 3)),
    IsCurveX ((weierstrassPiP2 k 3 hf hg).base ⁻¹' {p})
  hcurve_antisym : ∀ S T : Set ↥(weierstrassCY3 k hf hg),
    IsCurveX S → IsCurveX T → S ⊆ T → S = T
  himage_point : ∀ b' : B',
    ¬ IsCurveB ((weierstrassPiP2 k 3 hf hg).base '' (π' ⁻¹' {b'})) →
    ∃ p : ↥(ProjectiveSpace k (Fin 3)),
      (weierstrassPiP2 k 3 hf hg).base '' (π' ⁻¹' {b'}) = {p}
  hsec' : π' '' σ' = Set.univ ∧ Set.InjOn π' σ'
  h0_zero : h0 0 = 1
  hLES : ∀ r : ℕ, h0 ((r + 1) • σd) ≤ h0 (r • σd) + BirkarProblem6.Ports.p2H0ω k (r + 1)
  h0_pos : ∀ D : Div, 1 ≤ h0 D
  hlinSys_unique : ∀ U V : Div, h0 U = 1 → LinearlyEquivalent V U → V = U
  hsupp_smul : ∀ (r : ℕ), 1 ≤ r → supp (r • σd) = supp σd
  hsupp_σd : supp σd = Set.range (weierstrassSigmaP2 k 3 hf hg).base
  hsecond : ∀ r : ℕ, 1 ≤ r → σ' ≠ Set.range (weierstrassSigmaP2 k 3 hf hg).base →
    ∃ E : Div, LinearlyEquivalent E (r • σd) ∧ σ' ⊆ supp E

/-- Assemble a `DemarkingCore` on the genuine Weierstrass threefold `X_{f,g}` over
`B = ProjectiveSpace k (Fin 3)`, discharging `π`, `σ`, `hsec`, `h0ω`, and `h0ω_vanish` from
the scheme-level fibration/section and Kodaira vanishing in `Ports/Kodaira.lean`. -/
def WeierstrassCY3DemarkingResidual.toDemarkingCore {k : Type} [Field k]
    {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18}
    {B' N : Type} [AddCommGroup N] {Div : Type} [AddCommMonoid Div]
    (R : WeierstrassCY3DemarkingResidual k hf hg B' N Div) :
    BirkarProblem6.StringTheory.DemarkingCore
      ↥(weierstrassCY3 k hf hg) ↥(ProjectiveSpace k (Fin 3)) B' N Div where
  π := (weierstrassPiP2 k 3 hf hg).base
  π' := R.π'
  σ := Set.range (weierstrassSigmaP2 k 3 hf hg).base
  σ' := R.σ'
  I := R.I
  A := R.A
  sigCls := R.sigCls
  sigCls' := R.sigCls'
  kB := R.kB
  kB' := R.kB'
  Dnef := R.Dnef
  b := R.b
  fibreClass := R.fibreClass
  degC := R.degC
  IsCurveB := R.IsCurveB
  IsCurveX := R.IsCurveX
  h0 := R.h0
  h0ω := BirkarProblem6.Ports.p2H0ω k
  σd := R.σd
  supp := R.supp
  LinearlyEquivalent := R.LinearlyEquivalent
  hb := R.hb
  hA := R.hA
  hA' := R.hA'
  hDnef_def := R.hDnef_def
  hsigF := R.hsigF
  hkBF' := R.hkBF'
  hnef := R.hnef
  hproj := R.hproj
  hdeg := R.hdeg
  hF_curve := R.hF_curve
  hcurve_antisym := R.hcurve_antisym
  himage_point := R.himage_point
  hsec := weierstrass_hsecP2 k 3 hf hg
  hsec' := R.hsec'
  h0_zero := R.h0_zero
  hLES := R.hLES
  h0ω_vanish := BirkarProblem6.Ports.weierstrass_fano_h0omega_vanish k
  h0_pos := R.h0_pos
  hlinSys_unique := R.hlinSys_unique
  hsupp_smul := R.hsupp_smul
  hsupp_σd := R.hsupp_σd
  hsecond := R.hsecond

/-- **Scheme-level de-marking theorem modulo `WeierstrassCY3DemarkingResidual`**:
for any genuine Weierstrass threefold `X_{f,g} ⊂ ℙ_{ℙ²_k}(𝒪 ⊕ 𝒪(6) ⊕ 𝒪(9))` equipped with
its residual data `R`, the second section equals the scheme-level zero section
`Set.range (weierstrassSigmaP2 k 3 hf hg).base`, and `π'` factors through a bijection
`α : ↥(ProjectiveSpace k (Fin 3)) ≃ B'` with the scheme fibration `weierstrassPiP2`. -/
theorem weierstrass_cy3_demarking_of_residual {k : Type} [Field k]
    {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18}
    {B' N : Type} [AddCommGroup N] {Div : Type} [AddCommMonoid Div]
    (R : WeierstrassCY3DemarkingResidual k hf hg B' N Div) :
    R.σ' = Set.range (weierstrassSigmaP2 k 3 hf hg).base ∧
      ∃ α : ↥(ProjectiveSpace k (Fin 3)) ≃ B',
        R.π' = (α : ↥(ProjectiveSpace k (Fin 3)) → B') ∘ (weierstrassPiP2 k 3 hf hg).base :=
  BirkarProblem6.StringTheory.weierstrass_cy3_demarking_core R.toDemarkingCore

end BirkarProblem6.StringTheory.WeierstrassScheme

end
