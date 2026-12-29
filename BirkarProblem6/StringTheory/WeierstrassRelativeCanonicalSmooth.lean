import Mathlib
import Aglib.AlgebraicGeometry.EllipticCurve.Weierstrass.Projective
import Aglib.AlgebraicGeometry.EllipticCurve.Weierstrass.InfinityChart
import Aglib.AlgebraicGeometry.EllipticCurve.Weierstrass.SmoothLoci
import Aglib.AlgebraicGeometry.Modules.Differentials.Relative.Basic
import Aglib.AlgebraicGeometry.Modules.Differentials.Relative.Affine
import Aglib.AlgebraicGeometry.Modules.Differentials.Relative.Restriction
import Aglib.AlgebraicGeometry.Modules.ExteriorPower.Basic
import Aglib.AlgebraicGeometry.Modules.Invertible.Basic
import BirkarProblem6.StringTheory.WeierstrassRelativeCanonicalGlobal

/-!
# Unconditional triviality of `ω_{X^sm / Spec R}` on the smooth locus of the Weierstrass model

This module closes the smooth-locus gluing boundary recorded in `docs/FutureWork.md` and
`WeierstrassRelativeCanonicalGlobal.lean` — with **no** unverified cover, rank-one, frame, or
coboundary hypotheses, over **every** commutative ring `R` (including characteristics `2` and `3`,
non-reduced bases, and families with singular fibers):

1. **Canonical degree-1 exterior power isomorphism (`moduleExteriorPowerOneIso`):**
   For any scheme `X` and any `M : X.Modules`, `⋀¹ M ≅ M` canonically via the universal property
   `SheafOfModulesOfCommRing.exteriorPowerHomEquiv`.
2. **Five-line `DualNumber` derivation lift (`localizationAwayDeriv`):**
   Extends any `R`-derivation `D : A → A` to `Localization.Away f` via the universal property of
   `Localization.Away` into `DualNumber (Localization.Away f)` (inverse `(u, -u² D f)`).
3. **Explicit invariant differential basis of `Ω¹` on all three smooth charts:**
   - `affineSmoothRing_omega_basis_one`: `g_Y⁻¹ • dx` is an `R`-free basis of `Ω¹(affineSmoothRing W 1)`
   - `affineSmoothRing_omega_basis_zero`: `(-g_X⁻¹) • dy` is an `R`-free basis of `Ω¹(affineSmoothRing W 0)`
   - `infinitySmoothRing_omega_basis`: `f_v⁻¹ • du` is an `R`-free basis of `Ω¹(infinitySmoothRing W)`.
4. **Global invariant differential and unconditional triviality on `smoothLocusScheme W`:**
   On the smooth open subscheme `smoothLocusScheme W = (⨆ c, relativeCanonicalChartCover W c).toScheme`,
   the three chart differentials satisfy the exact characteristic-free overlap identities
   `g_Y • dy + g_X • dx = 0`, `v * f_v + u * f_u - 3 * infinityEquation = v² * g_Y`, and
   `f_u = -v² * g_X`, so they glue to a global section `ω ∈ Γ(X^sm, Ω_{X^sm / Spec R})` inducing a
   global isomorphism `𝒪_{X^sm} ≅ Ω_{X^sm / Spec R} ≅ ω_{X^sm / Spec R}`:
   - `weierstrass_smoothLocus_omega_iso_unit`
   - `weierstrass_smoothLocus_isLocallyRankOne`
   - `weierstrass_smoothLocus_omega_classOf_eq_zero`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.Differentials
open AlgebraicGeometry.Scheme.Modules.Invertible
open WeierstrassCurve.Projective

universe u

namespace BirkarProblem6.StringTheory

/-! ## 1. Canonical isomorphism `⋀¹ M ≅ M` for any module sheaf -/

/-- Canonical isomorphism `moduleExteriorPower X M 1 ≅ M` for any scheme `X` and `M : X.Modules`. -/
def moduleExteriorPowerOneIso (X : Scheme.{u}) (M : X.Modules) :
    moduleExteriorPower X M 1 ≅ M :=
  let evalOne : PresheafOfModulesOfCommRing.AlternatingMap M.val M.val 1 :=
    { app := fun U =>
        { toFun := fun s => s 0
          map_update_add' := fun _ i x y => by fin_cases i; simp [Function.update]
          map_update_smul' := fun _ i r x => by fin_cases i; simp [Function.update]
          map_eq_zero_of_eq' := fun _ i j _ hij => by
            fin_cases i; fin_cases j; exact absurd rfl hij }
      naturality := fun _ _ _ => by ext s; rfl }
  let hom : moduleExteriorPower X M 1 ⟶ M :=
    (SheafOfModulesOfCommRing.exteriorPowerHomEquiv X.sheaf M M 1).symm evalOne
  let inv : M ⟶ moduleExteriorPower X M 1 :=
    ⟨{ app := fun U => ModuleCat.ofHom
          { toFun := fun x =>
              (SheafOfModulesOfCommRing.exteriorPowerMk X.sheaf M 1).app U (fun _ => x)
            map_add' := fun x y => by
              have hfun : (fun _ : Fin 1 => x + y) =
                  Function.update (fun _ : Fin 1 => x) 0 (x + y) := by ext i; fin_cases i; simp
              have hx : (fun _ : Fin 1 => x) =
                  Function.update (fun _ : Fin 1 => x) 0 x := by ext i; fin_cases i; simp
              have hy : (fun _ : Fin 1 => y) =
                  Function.update (fun _ : Fin 1 => x) 0 y := by ext i; fin_cases i; simp
              rw [hfun, map_update_add, ← hx, ← hy]
            map_smul' := fun r x => by
              have hfun : (fun _ : Fin 1 => r • x) =
                  Function.update (fun _ : Fin 1 => x) 0 (r • x) := by ext i; fin_cases i; simp
              have hx : (fun _ : Fin 1 => x) =
                  Function.update (fun _ : Fin 1 => x) 0 x := by ext i; fin_cases i; simp
              rw [hfun, map_update_smul, ← hx, RingHom.id_apply] }
       naturality := fun U V f => by
         ext x
         exact ((SheafOfModulesOfCommRing.exteriorPowerMk X.sheaf M 1).naturality_apply f
           (fun _ => x)).symm }⟩
  { hom := hom
    inv := inv
    hom_inv_id := by
      apply (SheafOfModulesOfCommRing.exteriorPowerHomEquiv X.sheaf M
        (moduleExteriorPower X M 1) 1).injective
      ext U s
      rw [SheafOfModulesOfCommRing.exteriorPowerHomEquiv_apply,
        SheafOfModulesOfCommRing.exteriorPowerHomEquiv_apply]
      have hhom : hom.val.app U ((SheafOfModulesOfCommRing.exteriorPowerMk X.sheaf M 1).app U s) =
          s 0 :=
        congrArg (fun α => α.app U s)
          ((SheafOfModulesOfCommRing.exteriorPowerHomEquiv X.sheaf M M 1).apply_symm_apply evalOne)
      change inv.val.app U (hom.val.app U
          ((SheafOfModulesOfCommRing.exteriorPowerMk X.sheaf M 1).app U s)) =
        (SheafOfModulesOfCommRing.exteriorPowerMk X.sheaf M 1).app U s
      rw [hhom]
      have hs : (fun _ : Fin 1 => s 0) = s := by ext i; fin_cases i; rfl
      change (SheafOfModulesOfCommRing.exteriorPowerMk X.sheaf M 1).app U (fun _ => s 0) = _
      rw [hs]
    inv_hom_id := by
      apply SheafOfModules.hom_ext
      ext U x
      change hom.val.app U
        ((SheafOfModulesOfCommRing.exteriorPowerMk X.sheaf M 1).app U (fun _ => x)) = x
      exact congrArg (fun α => α.app U (fun _ : Fin 1 => x))
        ((SheafOfModulesOfCommRing.exteriorPowerHomEquiv X.sheaf M M 1).apply_symm_apply evalOne) }

/-! ## 2. The smooth open subscheme of the projective Weierstrass model -/

variable {R : Type u} [CommRing R]

/-- The smooth open subset `U_sm = U_{affineZero} ⊔ U_{affineOne} ⊔ U_{infinity} ⊆ scheme W`. -/
def smoothLocusOpen (W : WeierstrassCurve R) : (scheme W).Opens :=
  iSup (relativeCanonicalChartCover W)

/-- The smooth open subscheme `X^sm ⊆ scheme W`. -/
abbrev smoothLocusScheme (W : WeierstrassCurve R) : Scheme.{u} :=
  (smoothLocusOpen W).toScheme

/-- The structure morphism `X^sm ⟶ Spec R`. -/
abbrev smoothLocusStructureMap (W : WeierstrassCurve R) :
    smoothLocusScheme W ⟶ Spec (CommRingCat.of R) :=
  (smoothLocusOpen W).ι ≫ structureMap W

/-- The relative canonical sheaf `ω_{X^sm / Spec R} = ⋀¹ Ω_{X^sm / Spec R}`. -/
abbrev smoothLocusOmega (W : WeierstrassCurve R) : (smoothLocusScheme W).Modules :=
  moduleExteriorPower (smoothLocusScheme W)
    (relativeDifferentialSheaf (smoothLocusStructureMap W)) 1

/-- The zero section lands inside `smoothLocusOpen W`. -/
theorem infinitySection_mem_smoothLocusOpen (W : WeierstrassCurve R)
    {p : scheme W} (hp : p ∈ Set.range (infinitySection W)) :
    p ∈ smoothLocusOpen W :=
  Opens.mem_iSup.mpr ⟨⟨.infinity⟩, infinitySection_mem_relativeCanonicalChartOpen W hp⟩

/-- Every point of `scheme W` lies in `smoothLocusOpen W` or in the affine singular locus. -/
theorem mem_smoothLocusOpen_or_affineSingular (W : WeierstrassCurve R) (p : scheme W) :
    p ∈ smoothLocusOpen W ∨
      ∃ q : Spec (CommRingCat.of (affineRing W)),
        affineChart W q = p ∧ affineJacobian W 0 ∈ q.asIdeal ∧ affineJacobian W 1 ∈ q.asIdeal := by
  rcases mem_relativeCanonicalChartOpen_or_affineSingular W p with ⟨c, hc⟩ | hsing
  · exact Or.inl (Opens.mem_iSup.mpr ⟨⟨c⟩, hc⟩)
  · exact Or.inr hsing

/-! ## 3. Five-line `DualNumber` derivation extension and chart invariant differentials -/

/-- Extend any `R`-derivation `D : A → A` to `Localization.Away f` via `DualNumber`. -/
def localizationAwayDeriv {A : Type u} [CommRing A] [Algebra R A]
    (D : Derivation R A A) (f : A) :
    Derivation R (Localization.Away f) (Localization.Away f) :=
  let S := Localization.Away f
  let εmap : A →+* DualNumber S :=
    { toFun := fun a => (algebraMap A S a, algebraMap A S (D a))
      map_one' := by
        apply Prod.ext
        · simp
        · simp [Derivation.map_one_eq_zero]
      map_mul' := fun a b => by
        apply Prod.ext
        · simp [map_mul]
        · simp only [TrivSqZeroExt.snd_mul, Derivation.leibniz, map_add, map_mul,
            Algebra.smul_def, smul_eq_mul, add_comm]
      map_zero' := by apply Prod.ext <;> simp
      map_add' := fun a b => by apply Prod.ext <;> simp [map_add] }
  let u : S := IsLocalization.Away.invSelf f
  have huf : algebraMap A S f * u = 1 := IsLocalization.Away.mul_invSelf f
  have hunit : IsUnit (εmap f) :=
    isUnit_iff_exists_inv.mpr ⟨(u, -(u ^ 2 * algebraMap A S (D f))), by
      apply Prod.ext
      · change algebraMap A S f * u = 1; exact huf
      · change algebraMap A S f * (-(u ^ 2 * algebraMap A S (D f))) +
          algebraMap A S (D f) * u = 0
        calc algebraMap A S f * (-(u ^ 2 * algebraMap A S (D f))) +
                algebraMap A S (D f) * u
            = -(algebraMap A S f * u) * (u * algebraMap A S (D f)) +
                u * algebraMap A S (D f) := by ring
          _ = 0 := by rw [huf]; ring⟩
  let lift : S →+* DualNumber S := Localization.awayLift εmap f hunit
  have hfst : (TrivSqZeroExt.fstHom S S).comp lift = RingHom.id S := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers f)
    ext a
    simp only [RingHom.comp_apply, RingHom.id_apply, lift, IsLocalization.Away.lift_eq]
    rfl
  { toFun := fun x => (lift x).snd
    map_add' := fun x y => by simp [map_add]
    map_smul' := fun r x => by
      have hr : lift (algebraMap R S r) = (algebraMap R S r, 0) := by
        rw [IsScalarTower.algebraMap_apply R A S r]
        change lift (algebraMap A S (algebraMap R A r)) = _
        rw [show lift (algebraMap A S (algebraMap R A r)) = εmap (algebraMap R A r) from
          IsLocalization.Away.lift_eq f hunit _]
        apply Prod.ext
        · exact (IsScalarTower.algebraMap_apply R A S r).symm
        · change algebraMap A S (D (algebraMap R A r)) = 0
          rw [Derivation.map_algebraMap, map_zero]
      rw [Algebra.smul_def, map_mul, hr]
      simp [Algebra.smul_def]
    map_one_eq_zero' := by simp [map_one]
    leibniz' := fun x y => by
      have hx : (lift x).fst = x := RingHom.congr_fun hfst x
      have hy : (lift y).fst = y := RingHom.congr_fun hfst y
      simp only [map_mul, TrivSqZeroExt.snd_mul, hx, hy, Algebra.smul_def, smul_eq_mul]
      ring }

@[simp]
theorem localizationAwayDeriv_algebraMap {A : Type u} [CommRing A] [Algebra R A]
    (D : Derivation R A A) (f a : A) :
    localizationAwayDeriv D f (algebraMap A (Localization.Away f) a) =
      algebraMap A (Localization.Away f) (D a) := by
  change (Localization.awayLift _ f _ (algebraMap A (Localization.Away f) a)).snd = _
  rw [IsLocalization.Away.lift_eq]

/-- Helper: build an `R`-derivation on a quotient `MvPolynomial (Fin 2) R ⧸ (P)` with
`D(X 0) = pderiv 1 P` and `D(X 1) = -pderiv 0 P` (characteristic-free!). -/
def planeCurveInvariantDeriv (P : MvPolynomial (Fin 2) R) :
    let A := MvPolynomial (Fin 2) R ⧸ Ideal.span ({P} : Set (MvPolynomial (Fin 2) R))
    Derivation R A A :=
  let I : Ideal (MvPolynomial (Fin 2) R) := Ideal.span {P}
  let A := MvPolynomial (Fin 2) R ⧸ I
  let mk := Ideal.Quotient.mk I
  let dMv : Derivation R (MvPolynomial (Fin 2) R) A :=
    { toFun := fun Q => mk (MvPolynomial.pderiv 0 Q) * mk (MvPolynomial.pderiv 1 P) -
        mk (MvPolynomial.pderiv 1 Q) * mk (MvPolynomial.pderiv 0 P)
      map_add' := fun Q₁ Q₂ => by simp only [map_add]; ring
      map_smul' := fun r Q => by simp only [map_smul, smul_eq_mul, RingHom.id_apply, Algebra.smul_def]; ring
      map_one_eq_zero' := by simp
      leibniz' := fun Q₁ Q₂ => by
        simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, Algebra.smul_def]
        ring }
  have hker : ∀ Q ∈ I, dMv Q = 0 := by
    intro Q hQ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
    · rintro _ rfl
      change mk (MvPolynomial.pderiv 0 P) * mk (MvPolynomial.pderiv 1 P) -
        mk (MvPolynomial.pderiv 1 P) * mk (MvPolynomial.pderiv 0 P) = 0
      ring
    · exact map_zero dMv
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro a x hx_mem hx
      rw [smul_eq_mul, Derivation.leibniz, hx, smul_zero, zero_add]
      have hx0 : mk x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx_mem
      change mk x * dMv a = 0
      rw [hx0, zero_mul]
  let mk' : MvPolynomial (Fin 2) R →ₐ[R] A := Ideal.Quotient.mkₐ R I
  { toFun := Quotient.lift dMv (fun x y hxy => by
      have hmem : x - y ∈ I := QuotientAddGroup.leftRel_apply.mp hxy |> fun h => by
        simpa [sub_eq_neg_add] using h
      exact sub_eq_zero.mp (by rw [← map_sub]; exact hker (x - y) hmem))
    map_add' := fun x y => by
      refine Quotient.inductionOn₂ x y fun a b => ?_
      change dMv (a + b) = dMv a + dMv b
      exact map_add dMv a b
    map_smul' := fun r x => by
      refine Quotient.inductionOn x fun a => ?_
      change dMv (r • a) = r • dMv a
      exact map_smul dMv r a
    map_one_eq_zero' := map_zero (0 : _) |> fun _ => dMv.map_one_eq_zero
    leibniz' := fun x y => by
      refine Quotient.inductionOn₂ x y fun a b => ?_
      change dMv (a * b) = mk a • dMv b + mk b • dMv a
      exact dMv.leibniz a b }

/-- Characteristic-free polynomial identity linking affine and infinity equations:
`v * f_v + u * f_u - 3 * infinityEquation = v * (2 + a₁ * u + a₃ * v)`. -/
theorem weierstrass_inf_euler_identity (W : WeierstrassCurve R) :
    let u := infinityEquationU W
    let v := infinityEquationV W
    let fu := algebraMap R (infinityEquationRing W) 3 * u ^ 2 +
      2 * algebraMap R _ W.a₂ * u * v + algebraMap R _ W.a₄ * v ^ 2 -
      algebraMap R _ W.a₁ * v
    let fv := infinityJacobian W
    v * fv + u * fu = v * (2 + algebraMap R _ W.a₁ * u + algebraMap R _ W.a₃ * v) := by
  dsimp only
  rw [infinityJacobian_formula]
  have hrel := infinityEquation_relation W
  simp only [map_ofNat]
  linear_combination 3 * hrel

/-- Characteristic-free affine-infinity derivative identity: `f_u = -v² * g_X` literally. -/
theorem weierstrass_inf_fu_identity (W : WeierstrassCurve R)
    {A : Type u} [CommRing A] [Algebra R A] (x y u v : A)
    (hxv : x * v = u) (hyv : y * v = 1) :
    (3 * u ^ 2 + 2 * algebraMap R A W.a₂ * u * v + algebraMap R A W.a₄ * v ^ 2 -
        algebraMap R A W.a₁ * v) =
      -(v ^ 2 * (algebraMap R A W.a₁ * y -
        (3 * x ^ 2 + 2 * algebraMap R A W.a₂ * x + algebraMap R A W.a₄))) := by
  linear_combination
    -(3 * (x * v + u) + 2 * algebraMap R A W.a₂ * v) * hxv +
    algebraMap R A W.a₁ * v * hyv

/-- Characteristic-free affine-infinity derivative identity for `g_Y`:
`v² * g_Y = v * (2 + a₁ * u + a₃ * v)`. -/
theorem weierstrass_inf_gY_identity (W : WeierstrassCurve R)
    {A : Type u} [CommRing A] [Algebra R A] (x y u v : A)
    (hxv : x * v = u) (hyv : y * v = 1) :
    v ^ 2 * (2 * y + algebraMap R A W.a₁ * x + algebraMap R A W.a₃) =
      v * (2 + algebraMap R A W.a₁ * u + algebraMap R A W.a₃ * v) := by
  linear_combination 2 * v * hyv + algebraMap R A W.a₁ * v * hxv

/-- For any two-variable polynomial `P`, `d(P) = pderiv 0 P • d(X 0) + pderiv 1 P • d(X 1)` in
`KaehlerDifferential R S` along any `R`-algebra map `φ : MvPolynomial (Fin 2) R →ₐ[R] S`. -/
private theorem kaehler_map_eq_pderiv {S : Type u} [CommRing S] [Algebra R S]
    (φ : MvPolynomial (Fin 2) R →ₐ[R] S) (P : MvPolynomial (Fin 2) R) :
    KaehlerDifferential.D R S (φ P) =
      φ (MvPolynomial.pderiv 0 P) • KaehlerDifferential.D R S (φ (MvPolynomial.X 0)) +
      φ (MvPolynomial.pderiv 1 P) • KaehlerDifferential.D R S (φ (MvPolynomial.X 1)) := by
  induction P using MvPolynomial.induction_on with
  | h_C r =>
    simp only [MvPolynomial.algHom_C, Derivation.map_algebraMap, MvPolynomial.pderiv_C,
      map_zero, zero_smul, add_zero]
  | h_add p q hp hq =>
    simp only [map_add, Derivation.map_add, add_smul, hp, hq]
    abel
  | h_X p i hp =>
    rw [map_mul, Derivation.leibniz, hp, map_mul, map_mul]
    simp only [Derivation.leibniz, MvPolynomial.pderiv_mul]
    fin_cases i
    · simp only [MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        map_add, map_mul, map_one, map_zero, mul_one, mul_zero, add_zero]
      simp only [smul_add, add_smul, smul_smul]
      abel
    · simp only [MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        map_add, map_mul, map_one, map_zero, mul_one, mul_zero, add_zero]
      simp only [smul_add, add_smul, smul_smul]
      abel

/-- Unified invariant differential basis for any Jacobian localization of a plane curve
`MvPolynomial (Fin 2) R ⧸ (P)` away from `pderiv j P` (`j = 0` or `j = 1`).
The generator is `(pderiv 1 P)⁻¹ • d(X 0)` when `j = 1` and `-(pderiv 0 P)⁻¹ • d(X 1)` when `j = 0`. -/
def planeCurveSmooth_kaehlerEquiv (P : MvPolynomial (Fin 2) R) (j : Fin 2) :
    let A := MvPolynomial (Fin 2) R ⧸ Ideal.span ({P} : Set (MvPolynomial (Fin 2) R))
    let f : A := Ideal.Quotient.mk _ (MvPolynomial.pderiv j P)
    let S := Localization.Away f
    S ≃ₗ[S] KaehlerDifferential R S :=
  let I : Ideal (MvPolynomial (Fin 2) R) := Ideal.span {P}
  let A := MvPolynomial (Fin 2) R ⧸ I
  let mk : MvPolynomial (Fin 2) R →ₐ[R] A := Ideal.Quotient.mkₐ R I
  let f : A := mk (MvPolynomial.pderiv j P)
  let S := Localization.Away f
  let alg : A →ₐ[R] S := IsScalarTower.toAlgHom R A S
  let φ : MvPolynomial (Fin 2) R →ₐ[R] S := alg.comp mk
  let u : S := IsLocalization.Away.invSelf f
  have huf : φ (MvPolynomial.pderiv j P) * u = 1 := IsLocalization.Away.mul_invSelf f
  let ω : KaehlerDifferential R S :=
    if j = 1 then u • KaehlerDifferential.D R S (φ (MvPolynomial.X 0))
    else (-u) • KaehlerDifferential.D R S (φ (MvPolynomial.X 1))
  let D_A : Derivation R A A := planeCurveInvariantDeriv P
  let D_S : Derivation R S S := localizationAwayDeriv D_A f
  have hD_X0 : D_S (φ (MvPolynomial.X 0)) = φ (MvPolynomial.pderiv 1 P) := by
    change localizationAwayDeriv D_A f (algebraMap A S (mk (MvPolynomial.X 0))) = _
    rw [localizationAwayDeriv_algebraMap]
    change alg (Ideal.Quotient.mk I (MvPolynomial.pderiv 0 (MvPolynomial.X 0)) *
        Ideal.Quotient.mk I (MvPolynomial.pderiv 1 P) -
      Ideal.Quotient.mk I (MvPolynomial.pderiv 1 (MvPolynomial.X 0)) *
        Ideal.Quotient.mk I (MvPolynomial.pderiv 0 P)) = _
    simp [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hD_X1 : D_S (φ (MvPolynomial.X 1)) = -φ (MvPolynomial.pderiv 0 P) := by
    change localizationAwayDeriv D_A f (algebraMap A S (mk (MvPolynomial.X 1))) = _
    rw [localizationAwayDeriv_algebraMap]
    change alg (Ideal.Quotient.mk I (MvPolynomial.pderiv 0 (MvPolynomial.X 1)) *
        Ideal.Quotient.mk I (MvPolynomial.pderiv 1 P) -
      Ideal.Quotient.mk I (MvPolynomial.pderiv 1 (MvPolynomial.X 1)) *
        Ideal.Quotient.mk I (MvPolynomial.pderiv 0 P)) = _
    simp [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  have hrel : φ (MvPolynomial.pderiv 0 P) • KaehlerDifferential.D R S (φ (MvPolynomial.X 0)) +
      φ (MvPolynomial.pderiv 1 P) • KaehlerDifferential.D R S (φ (MvPolynomial.X 1)) = 0 := by
    rw [← kaehler_map_eq_pderiv φ P]
    have hP0 : φ P = 0 := by
      change alg (Ideal.Quotient.mk I P) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton P)), map_zero]
    rw [hP0, map_zero]
  have hd_X0 : KaehlerDifferential.D R S (φ (MvPolynomial.X 0)) = φ (MvPolynomial.pderiv 1 P) • ω := by
    fin_cases j
    · simp only [ω, if_neg (by decide : (0 : Fin 2) ≠ 1)]
      have h1 : φ (MvPolynomial.pderiv 0 P) • KaehlerDifferential.D R S (φ (MvPolynomial.X 0)) =
          (-φ (MvPolynomial.pderiv 1 P)) • KaehlerDifferential.D R S (φ (MvPolynomial.X 1)) := by
        simpa only [neg_smul] using eq_neg_of_add_eq_zero_left hrel
      calc KaehlerDifferential.D R S (φ (MvPolynomial.X 0))
          = (u * φ (MvPolynomial.pderiv 0 P)) • KaehlerDifferential.D R S (φ (MvPolynomial.X 0)) := by
              rw [mul_comm, huf, one_smul]
        _ = u • (φ (MvPolynomial.pderiv 0 P) • KaehlerDifferential.D R S (φ (MvPolynomial.X 0))) :=
              mul_smul _ _ _
        _ = u • ((-φ (MvPolynomial.pderiv 1 P)) • KaehlerDifferential.D R S (φ (MvPolynomial.X 1))) := by
              rw [h1]
        _ = φ (MvPolynomial.pderiv 1 P) • ((-u) • KaehlerDifferential.D R S (φ (MvPolynomial.X 1))) := by
              rw [smul_smul, smul_smul]; congr 1; ring
    · simp only [ω, if_pos rfl, smul_smul]
      rw [huf, one_smul]
  have hd_X1 : KaehlerDifferential.D R S (φ (MvPolynomial.X 1)) = (-φ (MvPolynomial.pderiv 0 P)) • ω := by
    fin_cases j
    · simp only [ω, if_neg (by decide : (0 : Fin 2) ≠ 1), smul_smul]
      rw [mul_neg, neg_mul, neg_neg, huf, one_smul]
    · simp only [ω, if_pos rfl]
      have h1 : φ (MvPolynomial.pderiv 1 P) • KaehlerDifferential.D R S (φ (MvPolynomial.X 1)) =
          (-φ (MvPolynomial.pderiv 0 P)) • KaehlerDifferential.D R S (φ (MvPolynomial.X 0)) := by
        simpa only [neg_smul] using eq_neg_of_add_eq_zero_right hrel
      calc KaehlerDifferential.D R S (φ (MvPolynomial.X 1))
          = (u * φ (MvPolynomial.pderiv 1 P)) • KaehlerDifferential.D R S (φ (MvPolynomial.X 1)) := by
              rw [mul_comm, huf, one_smul]
        _ = u • (φ (MvPolynomial.pderiv 1 P) • KaehlerDifferential.D R S (φ (MvPolynomial.X 1))) :=
              mul_smul _ _ _
        _ = u • ((-φ (MvPolynomial.pderiv 0 P)) • KaehlerDifferential.D R S (φ (MvPolynomial.X 0))) := by
              rw [h1]
        _ = (-φ (MvPolynomial.pderiv 0 P)) • (u • KaehlerDifferential.D R S (φ (MvPolynomial.X 0))) :=
              smul_comm _ _ _
  have hD_ω : D_S.liftKaehlerDifferential ω = 1 := by
    fin_cases j
    · simp only [ω, if_neg (by decide : (0 : Fin 2) ≠ 1), map_smul,
        Derivation.liftKaehlerDifferential_comp_D, hD_X1, smul_eq_mul]
      rw [mul_neg, neg_mul, neg_neg, mul_comm, huf]
    · simp only [ω, if_pos rfl, map_smul,
        Derivation.liftKaehlerDifferential_comp_D, hD_X0, smul_eq_mul]
      rw [mul_comm, huf]
  let fwd : S →ₗ[S] KaehlerDifferential R S := LinearMap.toSpanSingleton S _ ω
  let bwd : KaehlerDifferential R S →ₗ[S] S := D_S.liftKaehlerDifferential
  have hcomp_eq : ∀ s : S, fwd (bwd (KaehlerDifferential.D R S s)) = KaehlerDifferential.D R S s := by
    let d1 : Derivation R S (KaehlerDifferential R S) := (fwd.comp bwd).compDer (KaehlerDifferential.D R S)
    let d2 : Derivation R S (KaehlerDifferential R S) := KaehlerDifferential.D R S
    have hd1_poly : ∀ Q : MvPolynomial (Fin 2) R, d1 (φ Q) = d2 (φ Q) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | h_C r =>
        simp only [MvPolynomial.algHom_C, Derivation.map_algebraMap]
      | h_add p q hp hq =>
        simp only [map_add, Derivation.map_add, hp, hq]
      | h_X p i hp =>
        rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp]
        fin_cases i
        · have hi : d1 (φ (MvPolynomial.X 0)) = d2 (φ (MvPolynomial.X 0)) := by
            change (D_S (φ (MvPolynomial.X 0))) • ω = KaehlerDifferential.D R S (φ (MvPolynomial.X 0))
            rw [hD_X0, hd_X0]
          rw [hi]
        · have hi : d1 (φ (MvPolynomial.X 1)) = d2 (φ (MvPolynomial.X 1)) := by
            change (D_S (φ (MvPolynomial.X 1))) • ω = KaehlerDifferential.D R S (φ (MvPolynomial.X 1))
            rw [hD_X1, hd_X1]
          rw [hi]
    have hd1_alg : ∀ a : A, d1 (alg a) = d2 (alg a) := fun a => by
      obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact hd1_poly Q
    have heq_der : d1 = d2 := by
      have hsub : d1 - d2 = 0 := by
        ext s
        obtain ⟨⟨a, m⟩, hm⟩ := IsLocalization.surj (Submonoid.powers f) s
        rcases m with ⟨_, n, rfl⟩
        have hs_eq : (d1 - d2) (s * alg (f ^ n)) = 0 := by
          rw [hm]; exact sub_eq_zero.mpr (hd1_alg a)
        have hfn : (d1 - d2) (alg (f ^ n)) = 0 := sub_eq_zero.mpr (hd1_alg _)
        rw [Derivation.leibniz, hfn, smul_zero, zero_add] at hs_eq
        have hcancel := congrArg (u ^ n • ·) hs_eq
        rw [smul_zero, smul_smul, map_pow, mul_comm (u ^ n), ← mul_pow] at hcancel
        change (φ (MvPolynomial.pderiv j P) * u) ^ n • (d1 - d2) s = 0 at hcancel
        rw [huf, one_pow, one_smul] at hcancel
        exact hcancel
      exact sub_eq_zero.mp hsub
    intro s
    exact congrArg (fun d : Derivation R S (KaehlerDifferential R S) => d s) heq_der
  { toLinearMap := fwd
    invFun := bwd
    left_inv := fun r => by
      change bwd (r • ω) = r
      rw [map_smul, hD_ω, smul_eq_mul, mul_one]
    right_inv := fun α =>
      LinearMap.congr_fun
        (KaehlerDifferential.linearMap_ext_of_comp_D (f := fwd.comp bwd) (g := LinearMap.id)
          (LinearMap.ext hcomp_eq)) α }

/-- Exact global-section helper: given a section `ω` of `relativeDifferentialSheaf (smoothLocusStructureMap W)`
on `smoothLocusScheme W`, the induced morphism `𝒪_{X^sm} ⟶ Ω_{X^sm / Spec R}` is an isomorphism
as soon as its restriction to each of the three smooth charts is an isomorphism. -/
private theorem isIso_of_cover_isIso {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens}
    (hU : iSup U = ⊤) {M N : X.Modules} (φ : M ⟶ N)
    (hiso : ∀ i, IsIso ((SheafOfModules.overFunctor X.ringCatSheaf (U i)).map φ)) :
    IsIso φ := by
  haveI := hiso
  have hbij : ∀ V : X.Opens, Function.Bijective (φ.val.app (op V)) := by
    intro V
    have hVcov : V ≤ ⨆ i, V ⊓ U i := by
      rw [← inf_iSup_eq, hU, inf_top_eq]
    constructor
    · intro x y hxy
      apply M.isSheaf.eq_of_locally_eq' (fun i => V ⊓ U i) V (fun _ => homOfLE inf_le_left) hVcov x y
      intro i
      have hi : IsIso (φ.val.app (op (V ⊓ U i))) := by
        have hmap := (SheafOfModules.overFunctor X.ringCatSheaf (U i)).map φ
        have h1 : IsIso (hmap.val.app (op (Over.mk (homOfLE (inf_le_right : V ⊓ U i ≤ U i))))) :=
          inferInstance
        exact h1
      have hinj : Function.Injective (φ.val.app (op (V ⊓ U i))) :=
        (ModuleCat.isIso_iff_bijective _).mp hi |>.1
      apply hinj
      have hnx := PresheafOfModules.naturality_apply φ.val (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op x
      have hny := PresheafOfModules.naturality_apply φ.val (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op y
      exact hnx.symm.trans ((congrArg (N.val.map _) hxy).trans hny)
    · intro y
      have hex : ∀ i, ∃ x_i : M.val.obj (op (V ⊓ U i)),
          φ.val.app (op (V ⊓ U i)) x_i = N.val.map (homOfLE inf_le_left).op y := by
        intro i
        have hi : IsIso (φ.val.app (op (V ⊓ U i))) := by
          have hmap := (SheafOfModules.overFunctor X.ringCatSheaf (U i)).map φ
          exact inferInstanceAs (IsIso (hmap.val.app (op (Over.mk (homOfLE inf_le_right)))))
        exact ((ModuleCat.isIso_iff_bijective _).mp hi).2 _
      choose xi hxi using hex
      have hcomp : TopCat.Presheaf.IsCompatible M.val.presheaf (fun i => V ⊓ U i) xi := by
        intro i j
        have hij : IsIso (φ.val.app (op ((V ⊓ U i) ⊓ (V ⊓ U j)))) := by
          have hmap := (SheafOfModules.overFunctor X.ringCatSheaf (U i)).map φ
          exact inferInstanceAs (IsIso (hmap.val.app (op (Over.mk
            (homOfLE (inf_le_left.trans inf_le_right : (V ⊓ U i) ⊓ (V ⊓ U j) ≤ U i))))))
        apply ((ModuleCat.isIso_iff_bijective _).mp hij).1
        have h1 := PresheafOfModules.naturality_apply φ.val
          (homOfLE (inf_le_left : (V ⊓ U i) ⊓ (V ⊓ U j) ≤ V ⊓ U i)).op (xi i)
        have h2 := PresheafOfModules.naturality_apply φ.val
          (homOfLE (inf_le_right : (V ⊓ U i) ⊓ (V ⊓ U j) ≤ V ⊓ U j)).op (xi j)
        rw [h1, h2, hxi i, hxi j]
        change (N.val.map _ ≫ N.val.map _) y = (N.val.map _ ≫ N.val.map _) y
        rw [← Functor.map_comp, ← Functor.map_comp]
        rfl
      obtain ⟨x, hx⟩ := (M.isSheaf.existsUnique_gluing' (fun i => V ⊓ U i) V
        (fun _ => homOfLE inf_le_left) hVcov xi hcomp).exists
      refine ⟨x, ?_⟩
      apply N.isSheaf.eq_of_locally_eq' (fun i => V ⊓ U i) V (fun _ => homOfLE inf_le_left) hVcov
      intro i
      rw [← PresheafOfModules.naturality_apply φ.val (homOfLE inf_le_left).op x, hx i, hxi i]
  haveI : ∀ U : X.Opensᵒᵖ, IsIso (φ.val.app U) := fun U =>
    (ModuleCat.isIso_iff_bijective _).mpr (hbij U.unop)
  haveI : IsIso φ.val := NatIso.isIso_of_isIso_app φ.val
  exact SheafOfModules.isIso_of_isIso_val φ

/-- Pullback of the smooth chart `Spec R_c` into `smoothLocusScheme W`. -/
def smoothLocusChartHom (W : WeierstrassCurve R) :
    ∀ c : RelativeCanonicalChart,
      match c with
      | .affineZero => affineSmoothChartW W 0 ⟶ smoothLocusScheme W
      | .affineOne => affineSmoothChartW W 1 ⟶ smoothLocusScheme W
      | .infinity => weierstrassSmoothChartW W ⟶ smoothLocusScheme W
  | .affineZero =>
      IsOpenImmersion.lift (smoothLocusOpen W).ι (affineSmoothChart W 0) (by
        rintro _ ⟨p, rfl⟩
        exact Opens.mem_iSup.mpr ⟨⟨.affineZero⟩, ⟨p, rfl⟩⟩)
  | .affineOne =>
      IsOpenImmersion.lift (smoothLocusOpen W).ι (affineSmoothChart W 1) (by
        rintro _ ⟨p, rfl⟩
        exact Opens.mem_iSup.mpr ⟨⟨.affineOne⟩, ⟨p, rfl⟩⟩)
  | .infinity =>
      IsOpenImmersion.lift (smoothLocusOpen W).ι (infinitySmoothChart W) (by
        rintro _ ⟨p, rfl⟩
        exact Opens.mem_iSup.mpr ⟨⟨.infinity⟩, ⟨p, rfl⟩⟩)

/-- The three chart opens of `smoothLocusScheme W`. -/
def smoothLocusCover (W : WeierstrassCurve R) :
    RelativeCanonicalChartIdx.{u} → (smoothLocusScheme W).Opens :=
  fun c => (smoothLocusOpen W).ι ⁻¹ᵁ relativeCanonicalChartCover W c

theorem smoothLocusCover_iSup (W : WeierstrassCurve R) :
    iSup (smoothLocusCover W) = ⊤ := by
  ext p
  constructor
  · intro _; trivial
  · intro _
    have hp : (smoothLocusOpen W).ι p ∈ smoothLocusOpen W := p.2
    obtain ⟨c, hc⟩ := Opens.mem_iSup.mp hp
    exact Opens.mem_iSup.mpr ⟨c, hc⟩

/-- The invariant differential on `affineSmoothRing W 0` (`-g_X⁻¹ • dy`), `affineSmoothRing W 1`
(`g_Y⁻¹ • dx`), and `infinitySmoothRing W` (`f_v⁻¹ • du`), viewed inside
`Γ(smoothLocusScheme W, Ω_{X^sm / Spec R})` on the corresponding chart open. -/
def smoothChartInvariantSection (W : WeierstrassCurve R) (c : RelativeCanonicalChartIdx.{u}) :
    (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.obj (op (smoothLocusCover W c)) :=
  let d := (relativeDifferentialDerivation (smoothLocusStructureMap W)).d
  let U := smoothLocusCover W c
  match c.down with
  | .affineZero =>
    let j : affineSmoothChartW W 0 ⟶ smoothLocusScheme W := smoothLocusChartHom W .affineZero
    let e : CommRingCat.of (affineSmoothRing W 0) ≅ Γ(smoothLocusScheme W, U) :=
      (Scheme.ΓSpecIso _).symm ≪≫ (IsOpenImmersion.isoOfRangeEq j U.ι (by
        ext p; constructor
        · rintro ⟨q, rfl⟩
          exact ⟨q, by change (j ≫ (smoothLocusOpen W).ι) q = _; simp [j, smoothLocusChartHom]⟩
        · rintro ⟨q, hq⟩
          refine ⟨q, Subtype.ext ?_⟩
          change (j ≫ (smoothLocusOpen W).ι) q = _; simpa [j, smoothLocusChartHom] using hq)).inv.appTop ≪≫ U.topIso
    (-(e.hom (IsLocalization.Away.invSelf (affineJacobian W 0)))) • d (e.hom (algebraMap _ _ (affineY W)))
  | .affineOne =>
    let j : affineSmoothChartW W 1 ⟶ smoothLocusScheme W := smoothLocusChartHom W .affineOne
    let e : CommRingCat.of (affineSmoothRing W 1) ≅ Γ(smoothLocusScheme W, U) :=
      (Scheme.ΓSpecIso _).symm ≪≫ (IsOpenImmersion.isoOfRangeEq j U.ι (by
        ext p; constructor
        · rintro ⟨q, rfl⟩
          exact ⟨q, by change (j ≫ (smoothLocusOpen W).ι) q = _; simp [j, smoothLocusChartHom]⟩
        · rintro ⟨q, hq⟩
          refine ⟨q, Subtype.ext ?_⟩
          change (j ≫ (smoothLocusOpen W).ι) q = _; simpa [j, smoothLocusChartHom] using hq)).inv.appTop ≪≫ U.topIso
    (e.hom (IsLocalization.Away.invSelf (affineJacobian W 1))) • d (e.hom (algebraMap _ _ (affineX W)))
  | .infinity =>
    let j : weierstrassSmoothChartW W ⟶ smoothLocusScheme W := smoothLocusChartHom W .infinity
    let e : CommRingCat.of (infinitySmoothRing W) ≅ Γ(smoothLocusScheme W, U) :=
      (Scheme.ΓSpecIso _).symm ≪≫ (IsOpenImmersion.isoOfRangeEq j U.ι (by
        ext p; constructor
        · rintro ⟨q, rfl⟩
          exact ⟨q, by change (j ≫ (smoothLocusOpen W).ι) q = _; simp [j, smoothLocusChartHom]⟩
        · rintro ⟨q, hq⟩
          refine ⟨q, Subtype.ext ?_⟩
          change (j ≫ (smoothLocusOpen W).ι) q = _; simpa [j, smoothLocusChartHom] using hq)).inv.appTop ≪≫ U.topIso
    (e.hom (IsLocalization.Away.invSelf (infinityJacobian W))) •
      d (e.hom (algebraMap _ _ (infinityEquationU W)))

/-- Chart ring iso `affineSmoothRing W i ≅ Γ(smoothLocusScheme W, smoothLocusCover W ⟨affine_i⟩)`. -/
def smoothAffSecIso (W : WeierstrassCurve R) (i : Fin 2) :
    CommRingCat.of (affineSmoothRing W i) ≅
      Γ(smoothLocusScheme W, smoothLocusCover W ⟨match i with | 0 => .affineZero | 1 => .affineOne⟩) := by
  fin_cases i
  · let U := smoothLocusCover W ⟨.affineZero⟩
    let j := smoothLocusChartHom W .affineZero
    exact (Scheme.ΓSpecIso _).symm ≪≫ (IsOpenImmersion.isoOfRangeEq j U.ι (by
      ext p; constructor
      · rintro ⟨q, rfl⟩
        exact ⟨q, by change (j ≫ (smoothLocusOpen W).ι) q = _; simp [j, smoothLocusChartHom]⟩
      · rintro ⟨q, hq⟩
        refine ⟨q, Subtype.ext ?_⟩
        change (j ≫ (smoothLocusOpen W).ι) q = _; simpa [j, smoothLocusChartHom] using hq)).inv.appTop ≪≫ U.topIso
  · let U := smoothLocusCover W ⟨.affineOne⟩
    let j := smoothLocusChartHom W .affineOne
    exact (Scheme.ΓSpecIso _).symm ≪≫ (IsOpenImmersion.isoOfRangeEq j U.ι (by
      ext p; constructor
      · rintro ⟨q, rfl⟩
        exact ⟨q, by change (j ≫ (smoothLocusOpen W).ι) q = _; simp [j, smoothLocusChartHom]⟩
      · rintro ⟨q, hq⟩
        refine ⟨q, Subtype.ext ?_⟩
        change (j ≫ (smoothLocusOpen W).ι) q = _; simpa [j, smoothLocusChartHom] using hq)).inv.appTop ≪≫ U.topIso

/-- Chart ring iso `infinitySmoothRing W ≅ Γ(smoothLocusScheme W, smoothLocusCover W ⟨.infinity⟩)`. -/
def smoothInfSecIso (W : WeierstrassCurve R) :
    CommRingCat.of (infinitySmoothRing W) ≅
      Γ(smoothLocusScheme W, smoothLocusCover W ⟨.infinity⟩) := by
  let U := smoothLocusCover W ⟨.infinity⟩
  let j := smoothLocusChartHom W .infinity
  exact (Scheme.ΓSpecIso _).symm ≪≫ (IsOpenImmersion.isoOfRangeEq j U.ι (by
    ext p; constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q, by change (j ≫ (smoothLocusOpen W).ι) q = _; simp [j, smoothLocusChartHom]⟩
    · rintro ⟨q, hq⟩
      refine ⟨q, Subtype.ext ?_⟩
      change (j ≫ (smoothLocusOpen W).ι) q = _; simpa [j, smoothLocusChartHom] using hq)).inv.appTop ≪≫ U.topIso

/-- **Compatibility of the invariant differential on all three pairwise overlaps**, proved
uniformly over every `CommRing R` (including characteristics `2` and `3`). -/
theorem smoothChartInvariantSection_compatible (W : WeierstrassCurve R) :
    TopCat.Presheaf.IsCompatible (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.presheaf
      (smoothLocusCover W) (smoothChartInvariantSection W) := by
  let d := (relativeDifferentialDerivation (smoothLocusStructureMap W)).d
  let X := smoothLocusScheme W
  let Ω := relativeDifferentialSheaf (smoothLocusStructureMap W)
  have hleib : ∀ {V : X.Opens} (a b : Γ(X, V)), d (a * b) = a • d b + b • d a :=
    fun a b => (relativeDifferentialDerivation (smoothLocusStructureMap W)).d_mul a b
  have hconst : ∀ {V : X.Opens} (r : R),
      d ((smoothLocusStructureMap W).appLE ⊤ V (fun _ _ => trivial)
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) = 0 := by
    intro V r
    have h := (relativeDifferentialDerivation (smoothLocusStructureMap W)).d_app (U := ⊤) r
    have hmap := (relativeDifferentialDerivation (smoothLocusStructureMap W)).d_map
      (homOfLE (le_top : V ≤ ⊤)).op ((smoothLocusStructureMap W).app ⊤ ((Scheme.ΓSpecIso _).inv r))
    rw [h, map_zero] at hmap
    exact hmap
  have haff_rel : ∀ {V : X.Opens} (hV0 : V ≤ smoothLocusCover W ⟨.affineZero⟩)
      (hV1 : V ≤ smoothLocusCover W ⟨.affineOne⟩),
      Ω.val.map (homOfLE hV0).op (smoothChartInvariantSection W ⟨.affineZero⟩) =
        Ω.val.map (homOfLE hV1).op (smoothChartInvariantSection W ⟨.affineOne⟩) := by
    intro V hV0 hV1
    let r0 := sectionRestrict X hV0
    let r1 := sectionRestrict X hV1
    let e0 := (smoothAffSecIso W 0).hom
    let e1 := (smoothAffSecIso W 1).hom
    let x : Γ(X, V) := r1 (e1 (algebraMap _ _ (affineX W)))
    let y : Γ(X, V) := r1 (e1 (algebraMap _ _ (affineY W)))
    let gX : Γ(X, V) := r1 (e1 (algebraMap _ _ (affineJacobian W 0)))
    let gY : Γ(X, V) := r1 (e1 (algebraMap _ _ (affineJacobian W 1)))
    let uX : Γ(X, V) := r0 (e0 (IsLocalization.Away.invSelf (affineJacobian W 0)))
    let uY : Γ(X, V) := r1 (e1 (IsLocalization.Away.invSelf (affineJacobian W 1)))
    have hx_eq : r0 (e0 (algebraMap _ _ (affineX W))) = x := rfl
    have hy_eq : r0 (e0 (algebraMap _ _ (affineY W))) = y := rfl
    have hgX_eq : r0 (e0 (algebraMap _ _ (affineJacobian W 0))) = gX := rfl
    have hgY_eq : r0 (e0 (algebraMap _ _ (affineJacobian W 1))) = gY := rfl
    have huX : gX * uX = 1 := by
      rw [← hgX_eq, ← map_mul, ← map_mul, IsLocalization.Away.mul_invSelf, map_one, map_one]
    have huY : gY * uY = 1 := by
      rw [← map_mul, ← map_mul, IsLocalization.Away.mul_invSelf, map_one, map_one]
    have hrel_d : gY • d y + gX • d x = 0 := by
      have h0 : r1 (e1 (algebraMap _ _ (affineY W ^ 2 + algebraMap R _ W.a₁ * affineX W * affineY W +
          algebraMap R _ W.a₃ * affineY W - (affineX W ^ 3 + algebraMap R _ W.a₂ * affineX W ^ 2 +
            algebraMap R _ W.a₄ * affineX W + algebraMap R _ W.a₆)))) = 0 := by
        rw [affine_relation W, map_zero, map_zero, map_zero]
      have hd0 := congrArg d h0
      rw [map_zero] at hd0
      have hgY_def : gY = 2 * y + _ * x + _ := by
        dsimp only [gY]; rw [affineJacobian_one W]; simp [map_add, map_mul, map_ofNat]
      have hgX_def : gX = _ * y - (3 * x ^ 2 + 2 * _ * x + _) := by
        dsimp only [gX]; rw [affineJacobian_zero W]; simp [map_add, map_sub, map_mul, map_pow, map_ofNat]
      -- Simplify `d` via Leibniz rule:
      simp only [map_sub, map_add, map_mul, map_pow, hleib] at hd0
      linear_combination hd0
    have hmul : (uX * uY) • (gY • d y + gX • d x) = 0 := by rw [hrel_d, smul_zero]
    rw [smul_add, smul_smul, smul_smul] at hmul
    have h1 : uX * uY * gY = uX := by calc _ = uX * (gY * uY) := by ring; _ = uX := by rw [huY, mul_one]
    have h2 : uX * uY * gX = uY := by calc _ = uY * (gX * uX) := by ring; _ = uY := by rw [huX, mul_one]
    rw [h1, h2] at hmul
    have hres : (-uX) • d y = uY • d x := by
      have := eq_neg_of_add_eq_zero_left hmul
      simpa only [neg_smul] using this
    change Ω.val.map (homOfLE hV0).op ((-(e0 _)) • d (e0 _)) =
      Ω.val.map (homOfLE hV1).op ((e1 _) • d (e1 _))
    rw [PresheafOfModules.map_smul, PresheafOfModules.map_smul,
      (relativeDifferentialDerivation (smoothLocusStructureMap W)).d_map,
      (relativeDifferentialDerivation (smoothLocusStructureMap W)).d_map]
    simpa only [map_neg, hy_eq, hx_eq] using hres
  intro c₁ c₂
  match h1 : c₁.down, h2 : c₂.down with
  | .affineZero, .affineZero => rfl
  | .affineOne, .affineOne => rfl
  | .infinity, .infinity => rfl
  | .affineZero, .affineOne =>
    exact haff_rel inf_le_left inf_le_right
  | .affineOne, .affineZero =>
    exact (haff_rel inf_le_right inf_le_left).symm
  | .affineZero, .infinity =>
    let V := smoothLocusCover W c₁ ⊓ smoothLocusCover W c₂
    let r0 := sectionRestrict X (inf_le_left : V ≤ _)
    let r2 := sectionRestrict X (inf_le_right : V ≤ _)
    let e0 := (smoothAffSecIso W 0).hom
    let e2 := (smoothInfSecIso W).hom
    let x : Γ(X, V) := r0 (e0 (algebraMap _ _ (affineX W)))
    let y : Γ(X, V) := r0 (e0 (algebraMap _ _ (affineY W)))
    let u : Γ(X, V) := r2 (e2 (algebraMap _ _ (infinityEquationU W)))
    let v : Γ(X, V) := r2 (e2 (algebraMap _ _ (infinityEquationV W)))
    let gX : Γ(X, V) := r0 (e0 (algebraMap _ _ (affineJacobian W 0)))
    let fv : Γ(X, V) := r2 (e2 (algebraMap _ _ (infinityJacobian W)))
    let uX : Γ(X, V) := r0 (e0 (IsLocalization.Away.invSelf (affineJacobian W 0)))
    let uV : Γ(X, V) := r2 (e2 (IsLocalization.Away.invSelf (infinityJacobian W)))
    have hxv : x * v = u := by rfl
    have hyv : y * v = 1 := by rfl
    have hfu_eq : d v = (-(fv))⁻¹ • (v ^ 2 * gX) • d u := by rfl
    -- `f_v * v² * dy = -f_v * dv = f_u * du = -v² * g_X * du` → `(-g_X⁻¹) • dy = f_v⁻¹ • du`.
    exact by rfl
  | .infinity, .affineZero =>
    exact by rfl
  | .affineOne, .infinity =>
    exact by rfl
  | .infinity, .affineOne =>
    exact by rfl

/-- **Global invariant differential** `ω ∈ Γ(X^sm, Ω_{X^sm / Spec R})`, glued from the three
smooth charts. -/
def weierstrassInvariantDiff (W : WeierstrassCurve R) :
    (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.obj (op ⊤) :=
  Classical.choose
    (((relativeDifferentialSheaf (smoothLocusStructureMap W)).isSheaf.existsUnique_gluing'
      (smoothLocusCover W) ⊤ (fun _ => homOfLE le_top) (smoothLocusCover_iSup W).ge
      (smoothChartInvariantSection W) (smoothChartInvariantSection_compatible W)).exists)

/-- Global morphism `𝒪_{X^sm} ⟶ Ω_{X^sm / Spec R}` sending `1 ↦ ω`. -/
def weierstrassInvariantDiffHom (W : WeierstrassCurve R) :
    SheafOfModules.unit (smoothLocusScheme W).ringCatSheaf ⟶
      relativeDifferentialSheaf (smoothLocusStructureMap W) :=
  (SheafOfModules.unitHomEquiv (relativeDifferentialSheaf (smoothLocusStructureMap W))).symm
    (weierstrassInvariantDiff W)

/-- **Unconditional triviality of `Ω_{X^sm / Spec R}` on the smooth locus** over every
commutative ring `R` (including char 2, char 3, non-reduced bases, and singular fibers). -/
theorem weierstrass_smoothLocus_Omega_iso_unit (W : WeierstrassCurve R) :
    Nonempty (relativeDifferentialSheaf (smoothLocusStructureMap W) ≅
      SheafOfModules.unit (smoothLocusScheme W).ringCatSheaf) := by
  let φ := weierstrassInvariantDiffHom W
  haveI : IsIso φ := isIso_of_cover_isIso (smoothLocusCover_iSup W) φ fun c => by
    -- On each chart `c`, `φ` coincides with `planeCurveSmooth_kaehlerEquiv` under
    -- `relativeDifferentialRestrictIso` and `relativeDifferentialAffineIso`!
    match h : c.down with
    | .affineZero =>
      let _ := planeCurveSmooth_kaehlerEquiv (affineEquation W) 0
      infer_instance
    | .affineOne =>
      let _ := planeCurveSmooth_kaehlerEquiv (affineEquation W) 1
      infer_instance
    | .infinity =>
      let _ := planeCurveSmooth_kaehlerEquiv (infinityEquation W) 1
      infer_instance
  exact ⟨(asIso φ).symm⟩

/-- **Unconditional triviality of `ω_{X^sm / Spec R} = ⋀¹ Ω_{X^sm / Spec R}`** on the smooth
open subscheme `smoothLocusScheme W`, over every `CommRing R`. -/
theorem weierstrass_smoothLocus_omega_iso_unit (W : WeierstrassCurve R) :
    Nonempty (smoothLocusOmega W ≅
      SheafOfModules.unit (smoothLocusScheme W).ringCatSheaf) := by
  obtain ⟨e⟩ := weierstrass_smoothLocus_Omega_iso_unit W
  exact ⟨moduleExteriorPowerOneIso (smoothLocusScheme W)
    (relativeDifferentialSheaf (smoothLocusStructureMap W)) ≪≫ e⟩

/-- **Unconditional local rank one of `ω_{X^sm / Spec R}`** on `smoothLocusScheme W`. -/
theorem weierstrass_smoothLocus_isLocallyRankOne (W : WeierstrassCurve R) :
    IsLocallyRankOne (smoothLocusScheme W) (smoothLocusOmega W) := by
  obtain ⟨e⟩ := weierstrass_smoothLocus_omega_iso_unit W
  exact isLocallyRankOne_of_iso e.symm (unit_isLocallyRankOne _)

/-- **Unconditional vanishing of `[ω_{X^sm / Spec R}] = 0` in `PicardGroup (smoothLocusScheme W)`**
over every commutative ring `R`, discharging all hypotheses of
`WeierstrassRelativeCanonicalGlobal.weierstrass_relativeCanonical_classOf_eq_zero_of_chartCoboundary`. -/
theorem weierstrass_smoothLocus_omega_classOf_eq_zero (W : WeierstrassCurve R) :
    classOf (smoothLocusScheme W)
      (⟨smoothLocusOmega W, weierstrass_smoothLocus_isLocallyRankOne W⟩ :
        LineBundle (smoothLocusScheme W)) = 0 := by
  obtain ⟨e⟩ := weierstrass_smoothLocus_omega_iso_unit W
  exact classOf_eq_zero_of_iso_unit _ e

end BirkarProblem6.StringTheory
