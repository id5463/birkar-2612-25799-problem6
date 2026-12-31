import Mathlib
import Aglib.AlgebraicGeometry.EllipticCurve.Weierstrass.Projective
import Aglib.AlgebraicGeometry.EllipticCurve.Weierstrass.InfinityChart
import Aglib.AlgebraicGeometry.EllipticCurve.Weierstrass.SmoothLoci
import Aglib.AlgebraicGeometry.Modules.Differentials.Relative.Basic
import Aglib.AlgebraicGeometry.Modules.Differentials.Relative.Affine
import Aglib.AlgebraicGeometry.Modules.Differentials.Relative.Restriction
import Aglib.AlgebraicGeometry.Modules.ExteriorPower.Restriction
import Aglib.AlgebraicGeometry.Modules.Pullback.OpenRestriction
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
  let N := moduleExteriorPower X M 1
  let evalOne : PresheafOfModulesOfCommRing.AlternatingMap M.val M.val 1 :=
    { app := fun _ =>
        { toFun := fun s => s 0
          map_update_add' := fun _ i _ _ => by fin_cases i; simp [Function.update]
          map_update_smul' := fun _ i _ _ => by fin_cases i; simp [Function.update]
          map_eq_zero_of_eq' := fun _ i j _ hij => by
            fin_cases i; fin_cases j; exact absurd rfl hij }
      naturality := fun _ _ => rfl }
  let hom : N ⟶ M :=
    SheafOfModulesOfCommRing.exteriorPowerDesc X.sheaf M M 1 evalOne
  let invApp (U : X.Opensᵒᵖ) : M.val.obj U ⟶ N.val.obj U :=
    let R_U := X.ringCatSheaf.obj.obj U
    let f : (M.val.obj U : Type u) →ₗ[R_U] (N.val.obj U : Type u) :=
      { toFun := fun x =>
          (SheafOfModulesOfCommRing.exteriorPowerMk X.sheaf M 1).app U (fun _ => x)
        map_add' := fun x y => by
          have hfun : (fun _ : Fin 1 => x + y) =
              Function.update (fun _ : Fin 1 => x) 0 (x + y) := by ext i; fin_cases i; simp
          have hx : (fun _ : Fin 1 => x) =
              Function.update (fun _ : Fin 1 => x) 0 x := by ext i; fin_cases i; simp
          have hy : (fun _ : Fin 1 => y) =
              Function.update (fun _ : Fin 1 => x) 0 y := by ext i; fin_cases i; simp
          rw [hfun, ((SheafOfModulesOfCommRing.exteriorPowerMk X.sheaf M 1).app U).map_update_add,
            ← hx, ← hy]
        map_smul' := fun r x => by
          have hfun : (fun _ : Fin 1 => r • x) =
              Function.update (fun _ : Fin 1 => x) 0 (r • x) := by ext i; fin_cases i; simp
          have hx : (fun _ : Fin 1 => x) =
              Function.update (fun _ : Fin 1 => x) 0 x := by ext i; fin_cases i; simp
          rw [hfun, ((SheafOfModulesOfCommRing.exteriorPowerMk X.sheaf M 1).app U).map_update_smul,
            ← hx, RingHom.id_apply] }
    ModuleCat.ofHom (X := M.val.obj U) (Y := N.val.obj U) f
  let inv : M ⟶ N :=
    ⟨{ app := invApp
       naturality := fun {_ _} f => by
         ext x
         exact (SheafOfModulesOfCommRing.exteriorPowerMk_naturality X.sheaf M 1 f
           (fun _ => x)).symm }⟩
  { hom := hom
    inv := inv
    hom_inv_id := by
      apply SheafOfModulesOfCommRing.exteriorPower_hom_ext X.sheaf M N 1
      intro U s
      have hdesc := SheafOfModulesOfCommRing.exteriorPowerDesc_mk X.sheaf M M 1 evalOne U s
      have hval : (hom.val.app U)
          ((SheafOfModulesOfCommRing.exteriorPowerMk X.sheaf M 1).app U s) = s 0 := hdesc
      change (invApp U) ((hom.val.app U)
          ((SheafOfModulesOfCommRing.exteriorPowerMk X.sheaf M 1).app U s)) =
        (SheafOfModulesOfCommRing.exteriorPowerMk X.sheaf M 1).app U s
      rw [hval]
      change (SheafOfModulesOfCommRing.exteriorPowerMk X.sheaf M 1).app U (fun _ => s 0) = _
      have hs : (fun _ : Fin 1 => s 0) = s := by ext i; fin_cases i; rfl
      rw [hs]
    inv_hom_id := by
      apply SheafOfModules.hom_ext
      ext U x
      change (hom.val.app U) ((invApp U) x) = x
      exact SheafOfModulesOfCommRing.exteriorPowerDesc_mk X.sheaf M M 1 evalOne U (fun _ => x) }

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
        apply TrivSqZeroExt.ext
        · simp
        · simp [Derivation.map_one_eq_zero]
      map_mul' := fun a b => by
        apply TrivSqZeroExt.ext
        · simp [map_mul]
        · simp only [TrivSqZeroExt.snd_mul, Derivation.leibniz, smul_eq_mul,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
            map_add, map_mul]
          exact congrArg (algebraMap A S a * algebraMap A S (D b) + ·) (mul_comm _ _)
      map_zero' := by apply TrivSqZeroExt.ext <;> simp
      map_add' := fun a b => by apply TrivSqZeroExt.ext <;> simp [map_add] }
  let u : S := IsLocalization.Away.invSelf f
  have huf : algebraMap A S f * u = 1 := IsLocalization.Away.mul_invSelf f
  have hunit : IsUnit (εmap f) :=
    isUnit_iff_exists_inv.mpr ⟨(u, -(u ^ 2 * algebraMap A S (D f))), by
      apply TrivSqZeroExt.ext
      · change algebraMap A S f * u = 1; exact huf
      · change algebraMap A S f * (-(u ^ 2 * algebraMap A S (D f))) +
          algebraMap A S (D f) * u = 0
        have h0 : algebraMap A S f * (-(u ^ 2 * algebraMap A S (D f))) +
            algebraMap A S (D f) * u =
            -(u * algebraMap A S (D f) * (algebraMap A S f * u)) +
              u * algebraMap A S (D f) := by
          congr 1
          · rw [mul_neg, sq]; congr 1; ac_rfl
          · exact mul_comm _ _
        rw [h0, huf, mul_one, neg_add_cancel]⟩
  let lift : S →+* DualNumber S := Localization.awayLift εmap f hunit
  have hfst : (TrivSqZeroExt.fstHom S S S).toRingHom.comp lift = RingHom.id S := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers f)
    ext a
    change (lift (algebraMap A S a)).fst = algebraMap A S a
    rw [show lift (algebraMap A S a) = εmap a from IsLocalization.Away.lift_eq f hunit a]
    rfl
  { toFun := fun x => (lift x).snd
    map_add' := fun x y => by simp [map_add]
    map_smul' := fun r x => by
      have hr : lift (algebraMap R S r) = (algebraMap R S r, 0) := by
        rw [IsScalarTower.algebraMap_apply R A S r]
        change lift (algebraMap A S (algebraMap R A r)) = _
        rw [show lift (algebraMap A S (algebraMap R A r)) = εmap (algebraMap R A r) from
          IsLocalization.Away.lift_eq f hunit _]
        apply TrivSqZeroExt.ext
        · exact (IsScalarTower.algebraMap_apply R A S r).symm
        · change algebraMap A S (D (algebraMap R A r)) = 0
          rw [Derivation.map_algebraMap, map_zero]
      rw [Algebra.smul_def, map_mul, hr]
      simp [Algebra.smul_def]
      rfl
    map_one_eq_zero' := by simp [map_one]
    leibniz' := fun x y => by
      have hx : (lift x).fst = x := RingHom.congr_fun hfst x
      have hy : (lift y).fst = y := RingHom.congr_fun hfst y
      change TrivSqZeroExt.snd (lift (x * y)) =
        algebraMap S S x * TrivSqZeroExt.snd (lift y) +
          algebraMap S S y * TrivSqZeroExt.snd (lift x)
      simp only [map_mul, TrivSqZeroExt.snd_mul, hx, hy, Algebra.algebraMap_self,
        RingHom.id_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      exact congrArg (x * TrivSqZeroExt.snd (lift y) + ·) (mul_comm _ _) }

@[simp]
theorem localizationAwayDeriv_algebraMap {A : Type u} [CommRing A] [Algebra R A]
    (D : Derivation R A A) (f a : A) :
    localizationAwayDeriv D f (algebraMap A (Localization.Away f) a) =
      algebraMap A (Localization.Away f) (D a) := by
  change TrivSqZeroExt.snd (Localization.awayLift _ f _ (algebraMap A (Localization.Away f) a)) = _
  rw [IsLocalization.Away.lift_eq]
  rfl

/-- Helper: build an `R`-derivation on a quotient `MvPolynomial (Fin 2) R ⧸ (P)` with
`D(X 0) = pderiv 1 P` and `D(X 1) = -pderiv 0 P` (characteristic-free!). -/
def planeCurveInvariantDeriv (P : MvPolynomial (Fin 2) R) :
    let A := MvPolynomial (Fin 2) R ⧸ Ideal.span ({P} : Set (MvPolynomial (Fin 2) R))
    Derivation R A A :=
  let I : Ideal (MvPolynomial (Fin 2) R) := Ideal.span {P}
  let A := MvPolynomial (Fin 2) R ⧸ I
  let mk : MvPolynomial (Fin 2) R →ₐ[R] A := Ideal.Quotient.mkₐ R I
  let dMv : Derivation R (MvPolynomial (Fin 2) R) A :=
    { toFun := fun Q => mk (MvPolynomial.pderiv 0 Q) * mk (MvPolynomial.pderiv 1 P) -
        mk (MvPolynomial.pderiv 1 Q) * mk (MvPolynomial.pderiv 0 P)
      map_add' := fun Q₁ Q₂ => by simp only [map_add]; ring
      map_smul' := fun r Q => by
        simp only [Algebra.smul_def, Derivation.leibniz, Derivation.map_algebraMap,
          smul_eq_mul, mul_zero, add_zero, map_mul, AlgHom.commutes, mul_sub, mul_assoc,
          Algebra.algebraMap_self, RingHom.id_apply]
        rw [← mul_sub, ← Algebra.smul_def]
      map_one_eq_zero' := by simp
      leibniz' := fun Q₁ Q₂ => by
        change mk (MvPolynomial.pderiv 0 (Q₁ * Q₂)) * mk (MvPolynomial.pderiv 1 P) -
            mk (MvPolynomial.pderiv 1 (Q₁ * Q₂)) * mk (MvPolynomial.pderiv 0 P) =
          mk Q₁ * (mk (MvPolynomial.pderiv 0 Q₂) * mk (MvPolynomial.pderiv 1 P) -
            mk (MvPolynomial.pderiv 1 Q₂) * mk (MvPolynomial.pderiv 0 P)) +
          mk Q₂ * (mk (MvPolynomial.pderiv 0 Q₁) * mk (MvPolynomial.pderiv 1 P) -
            mk (MvPolynomial.pderiv 1 Q₁) * mk (MvPolynomial.pderiv 0 P))
        rw [Derivation.leibniz, Derivation.leibniz]
        simp only [map_add, map_mul, smul_eq_mul]
        ring }
  have hker : ∀ Q ∈ I, dMv Q = 0 := by
    intro Q hQ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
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
  { toFun := Quotient.lift dMv (fun x y hxy => by
      have hmem0 : -x + y ∈ I := QuotientAddGroup.leftRel_apply.mp hxy
      have hmem : x - y ∈ I := by
        simpa [sub_eq_neg_add, add_comm, neg_add] using I.neg_mem hmem0
      exact sub_eq_zero.mp (by rw [← map_sub]; exact hker (x - y) hmem))
    map_add' := fun x y => by
      refine Quotient.inductionOn₂ x y fun a b => ?_
      change dMv (a + b) = dMv a + dMv b
      exact map_add dMv a b
    map_smul' := fun r x => by
      refine Quotient.inductionOn x fun a => ?_
      change dMv (r • a) = r • dMv a
      exact dMv.map_smul r a
    map_one_eq_zero' := dMv.map_one_eq_zero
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
  | C r =>
    simp only [MvPolynomial.algHom_C, Derivation.map_algebraMap, MvPolynomial.pderiv_C,
      map_zero, zero_smul, add_zero]
  | add p q hp hq =>
    simp only [map_add, Derivation.map_add, add_smul, hp, hq]
    abel
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, hp]
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul]
    fin_cases i
    · simp only [Fin.zero_eta, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        map_add, map_mul, map_one, map_zero, mul_one, mul_zero, zero_smul, add_zero, zero_add,
        smul_add, add_smul, smul_smul]
      rw [mul_comm (φ (MvPolynomial.X 0)), mul_comm (φ (MvPolynomial.X 0))]
      abel
    · simp only [Fin.mk_one, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        map_add, map_mul, map_one, map_zero, mul_one, mul_zero, zero_smul, add_zero, zero_add,
        smul_add, add_smul, smul_smul]
      rw [mul_comm (φ (MvPolynomial.X 1)), mul_comm (φ (MvPolynomial.X 1))]
      abel

abbrev planeCurveQuot (P : MvPolynomial (Fin 2) R) :=
  MvPolynomial (Fin 2) R ⧸ Ideal.span ({P} : Set (MvPolynomial (Fin 2) R))

abbrev planeCurveJac (P : MvPolynomial (Fin 2) R) (j : Fin 2) : planeCurveQuot P :=
  Ideal.Quotient.mk (Ideal.span ({P} : Set (MvPolynomial (Fin 2) R))) (MvPolynomial.pderiv j P)

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- Explicit invariant differential generator in `KaehlerDifferential R (Localization.Away f)`. -/
private def planeCurveSmoothOmega (P : MvPolynomial (Fin 2) R) (j : Fin 2) :
    KaehlerDifferential R (Localization.Away (planeCurveJac P j)) :=
  let I : Ideal (MvPolynomial (Fin 2) R) := Ideal.span ({P} : Set (MvPolynomial (Fin 2) R))
  let A := planeCurveQuot P
  let f : A := planeCurveJac P j
  let S := Localization.Away f
  let u : S := IsLocalization.Away.invSelf (S := S) f
  if j = 1 then
    u • KaehlerDifferential.D R S
      (algebraMap A S (Ideal.Quotient.mk I (MvPolynomial.X (0 : Fin 2))))
  else
    -(u • KaehlerDifferential.D R S
      (algebraMap A S (Ideal.Quotient.mk I (MvPolynomial.X (1 : Fin 2)))))

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 1600000 in
/-- Bijectivity of `r ↦ r • planeCurveSmoothOmega P j`, kept as a theorem so its proof stays
opaque and never slows down callers via `whnf`. -/
private theorem planeCurveSmooth_kaehlerEquiv_bijective (P : MvPolynomial (Fin 2) R) (j : Fin 2) :
    Function.Bijective
      (LinearMap.toSpanSingleton (Localization.Away (planeCurveJac P j))
        (KaehlerDifferential R (Localization.Away (planeCurveJac P j)))
        (planeCurveSmoothOmega P j)) := by
  let I : Ideal (MvPolynomial (Fin 2) R) := Ideal.span ({P} : Set (MvPolynomial (Fin 2) R))
  let A := planeCurveQuot P
  let f : A := planeCurveJac P j
  let S := Localization.Away f
  let mk : MvPolynomial (Fin 2) R →ₐ[R] A := Ideal.Quotient.mkₐ R I
  let alg : A →ₐ[R] S := IsScalarTower.toAlgHom R A S
  let φ : MvPolynomial (Fin 2) R →ₐ[R] S := alg.comp mk
  let u : S := IsLocalization.Away.invSelf f
  have huf : φ (MvPolynomial.pderiv j P) * u = 1 := IsLocalization.Away.mul_invSelf f
  let ω : KaehlerDifferential R S := planeCurveSmoothOmega P j
  let D_A : Derivation R A A := planeCurveInvariantDeriv P
  let D_S : Derivation R S S := localizationAwayDeriv D_A f
  have hD_X0 : D_S (φ (MvPolynomial.X 0)) = φ (MvPolynomial.pderiv 1 P) := by
    change localizationAwayDeriv D_A f (algebraMap A S (mk (MvPolynomial.X 0))) = _
    rw [localizationAwayDeriv_algebraMap]
    change alg (Ideal.Quotient.mk I (MvPolynomial.pderiv 0 (MvPolynomial.X 0)) *
        Ideal.Quotient.mk I (MvPolynomial.pderiv 1 P) -
      Ideal.Quotient.mk I (MvPolynomial.pderiv 1 (MvPolynomial.X 0)) *
        Ideal.Quotient.mk I (MvPolynomial.pderiv 0 P)) = _
    simp [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    rfl
  have hD_X1 : D_S (φ (MvPolynomial.X 1)) = -φ (MvPolynomial.pderiv 0 P) := by
    change localizationAwayDeriv D_A f (algebraMap A S (mk (MvPolynomial.X 1))) = _
    rw [localizationAwayDeriv_algebraMap]
    change alg (Ideal.Quotient.mk I (MvPolynomial.pderiv 0 (MvPolynomial.X 1)) *
        Ideal.Quotient.mk I (MvPolynomial.pderiv 1 P) -
      Ideal.Quotient.mk I (MvPolynomial.pderiv 1 (MvPolynomial.X 1)) *
        Ideal.Quotient.mk I (MvPolynomial.pderiv 0 P)) = _
    simp [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    rfl
  have hrel : φ (MvPolynomial.pderiv 0 P) • KaehlerDifferential.D R S (φ (MvPolynomial.X 0)) +
      φ (MvPolynomial.pderiv 1 P) • KaehlerDifferential.D R S (φ (MvPolynomial.X 1)) = 0 := by
    rw [← kaehler_map_eq_pderiv φ P]
    have hP0 : φ P = 0 := by
      change alg (Ideal.Quotient.mk I P) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton P)), map_zero]
    rw [hP0, map_zero]
  have hd_X0 : KaehlerDifferential.D R S (φ (MvPolynomial.X 0)) = φ (MvPolynomial.pderiv 1 P) • ω := by
    fin_cases j
    · have huf0 : φ (MvPolynomial.pderiv 0 P) * u = 1 := huf
      have hω0 : ω = -(u • KaehlerDifferential.D R S (φ (MvPolynomial.X 1))) := by
        dsimp only [ω, planeCurveSmoothOmega]; split_ifs with hj
        · exact absurd hj (by decide)
        · rfl
      rw [hω0]
      have h1 : φ (MvPolynomial.pderiv 0 P) • KaehlerDifferential.D R S (φ (MvPolynomial.X 0)) =
          (-φ (MvPolynomial.pderiv 1 P)) • KaehlerDifferential.D R S (φ (MvPolynomial.X 1)) := by
        simpa only [neg_smul] using eq_neg_of_add_eq_zero_left hrel
      calc KaehlerDifferential.D R S (φ (MvPolynomial.X 0))
          = (u * φ (MvPolynomial.pderiv 0 P)) • KaehlerDifferential.D R S (φ (MvPolynomial.X 0)) := by
              rw [mul_comm, huf0, one_smul]
        _ = u • (φ (MvPolynomial.pderiv 0 P) • KaehlerDifferential.D R S (φ (MvPolynomial.X 0))) :=
              mul_smul _ _ _
        _ = u • ((-φ (MvPolynomial.pderiv 1 P)) • KaehlerDifferential.D R S (φ (MvPolynomial.X 1))) := by
              rw [h1]
        _ = -(φ (MvPolynomial.pderiv 1 P) • (u • KaehlerDifferential.D R S (φ (MvPolynomial.X 1)))) := by
              rw [neg_smul, smul_neg, smul_comm]
        _ = φ (MvPolynomial.pderiv 1 P) • (-(u • KaehlerDifferential.D R S (φ (MvPolynomial.X 1)))) :=
              (smul_neg _ _).symm
    · have huf1 : φ (MvPolynomial.pderiv 1 P) * u = 1 := huf
      have hω1 : ω = u • KaehlerDifferential.D R S (φ (MvPolynomial.X 0)) := by
        dsimp only [ω, planeCurveSmoothOmega]; split_ifs with hj
        · rfl
        · exact absurd rfl hj
      rw [hω1, smul_smul, huf1, one_smul]
  have hd_X1 : KaehlerDifferential.D R S (φ (MvPolynomial.X 1)) = (-φ (MvPolynomial.pderiv 0 P)) • ω := by
    fin_cases j
    · have huf0 : φ (MvPolynomial.pderiv 0 P) * u = 1 := huf
      have hω0 : ω = -(u • KaehlerDifferential.D R S (φ (MvPolynomial.X 1))) := by
        dsimp only [ω, planeCurveSmoothOmega]; split_ifs with hj
        · exact absurd hj (by decide)
        · rfl
      rw [hω0, smul_neg, neg_smul, neg_neg, smul_smul, huf0, one_smul]
    · have huf1 : φ (MvPolynomial.pderiv 1 P) * u = 1 := huf
      have hω1 : ω = u • KaehlerDifferential.D R S (φ (MvPolynomial.X 0)) := by
        dsimp only [ω, planeCurveSmoothOmega]; split_ifs with hj
        · rfl
        · exact absurd rfl hj
      rw [hω1]
      have h1 : φ (MvPolynomial.pderiv 1 P) • KaehlerDifferential.D R S (φ (MvPolynomial.X 1)) =
          (-φ (MvPolynomial.pderiv 0 P)) • KaehlerDifferential.D R S (φ (MvPolynomial.X 0)) := by
        simpa only [neg_smul] using eq_neg_of_add_eq_zero_right hrel
      calc KaehlerDifferential.D R S (φ (MvPolynomial.X 1))
          = (u * φ (MvPolynomial.pderiv 1 P)) • KaehlerDifferential.D R S (φ (MvPolynomial.X 1)) := by
              rw [mul_comm, huf1, one_smul]
        _ = u • (φ (MvPolynomial.pderiv 1 P) • KaehlerDifferential.D R S (φ (MvPolynomial.X 1))) :=
              mul_smul _ _ _
        _ = u • ((-φ (MvPolynomial.pderiv 0 P)) • KaehlerDifferential.D R S (φ (MvPolynomial.X 0))) := by
              rw [h1]
        _ = (-φ (MvPolynomial.pderiv 0 P)) • (u • KaehlerDifferential.D R S (φ (MvPolynomial.X 0))) :=
              smul_comm _ _ _
  have hD_ω : D_S.liftKaehlerDifferential ω = 1 := by
    fin_cases j
    · have huf0 : φ (MvPolynomial.pderiv 0 P) * u = 1 := huf
      have hω0 : ω = -(u • KaehlerDifferential.D R S (φ (MvPolynomial.X 1))) := by
        dsimp only [ω, planeCurveSmoothOmega]; split_ifs with hj
        · exact absurd hj (by decide)
        · rfl
      rw [hω0, map_neg, _root_.map_smul, Derivation.liftKaehlerDifferential_comp_D, hD_X1,
        smul_eq_mul, mul_neg, neg_neg, mul_comm, huf0]
    · have huf1 : φ (MvPolynomial.pderiv 1 P) * u = 1 := huf
      have hω1 : ω = u • KaehlerDifferential.D R S (φ (MvPolynomial.X 0)) := by
        dsimp only [ω, planeCurveSmoothOmega]; split_ifs with hj
        · rfl
        · exact absurd rfl hj
      rw [hω1, _root_.map_smul, Derivation.liftKaehlerDifferential_comp_D, hD_X0,
        smul_eq_mul, mul_comm, huf1]
  let fwd : S →ₗ[S] KaehlerDifferential R S := LinearMap.toSpanSingleton S _ ω
  let bwd : KaehlerDifferential R S →ₗ[S] S := D_S.liftKaehlerDifferential
  have hcomp_eq : ∀ s : S, fwd (bwd (KaehlerDifferential.D R S s)) = KaehlerDifferential.D R S s := by
    let d1 : Derivation R S (KaehlerDifferential R S) := (fwd.comp bwd).compDer (KaehlerDifferential.D R S)
    let d2 : Derivation R S (KaehlerDifferential R S) := KaehlerDifferential.D R S
    have hd1_poly : ∀ Q : MvPolynomial (Fin 2) R, d1 (φ Q) = d2 (φ Q) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C r =>
        simp only [MvPolynomial.algHom_C, Derivation.map_algebraMap]
      | add p q hp hq =>
        simp only [map_add, Derivation.map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp]
        fin_cases i
        · have hi : d1 (φ (MvPolynomial.X 0)) = d2 (φ (MvPolynomial.X 0)) := by
            change (bwd (KaehlerDifferential.D R S (φ (MvPolynomial.X 0)))) • ω =
              KaehlerDifferential.D R S (φ (MvPolynomial.X 0))
            dsimp only [bwd]
            rw [Derivation.liftKaehlerDifferential_comp_D, hD_X0, hd_X0]
          exact congrArg (fun x => φ p • x + φ (MvPolynomial.X 0) • d2 (φ p)) hi
        · have hi : d1 (φ (MvPolynomial.X 1)) = d2 (φ (MvPolynomial.X 1)) := by
            change (bwd (KaehlerDifferential.D R S (φ (MvPolynomial.X 1)))) • ω =
              KaehlerDifferential.D R S (φ (MvPolynomial.X 1))
            dsimp only [bwd]
            rw [Derivation.liftKaehlerDifferential_comp_D, hD_X1, hd_X1]
          exact congrArg (fun x => φ p • x + φ (MvPolynomial.X 1) • d2 (φ p)) hi
    have hd1_alg : ∀ a : A, d1 (alg a) = d2 (alg a) := fun a => by
      obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact hd1_poly Q
    have heq_der : d1 = d2 := by
      have hsub : d1 - d2 = 0 := by
        ext s
        obtain ⟨⟨a, m⟩, hm⟩ := IsLocalization.surj (Submonoid.powers f) s
        rcases m with ⟨_, n, rfl⟩
        have hs_eq : (d1 - d2) (s * alg (f ^ n)) = 0 := by
          have hs' : s * alg (f ^ n) = alg a := hm
          rw [hs']; exact sub_eq_zero.mpr (hd1_alg a)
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
  have hleft : ∀ r : S, bwd (fwd r) = r := fun r => by
    change bwd (r • ω) = r
    rw [_root_.map_smul, hD_ω, smul_eq_mul, mul_one]
  have hright : ∀ α : KaehlerDifferential R S, fwd (bwd α) = α := by
    have h : fwd.comp bwd = LinearMap.id := by
      apply (KaehlerDifferential.linearMapEquivDerivation R S).injective
      ext s
      exact hcomp_eq s
    exact fun α => LinearMap.congr_fun h α
  exact ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 1600000 in
/-- Unified invariant differential basis for any Jacobian localization of a plane curve
`MvPolynomial (Fin 2) R ⧸ (P)` away from `pderiv j P` (`j = 0` or `j = 1`).
The generator is `(pderiv 1 P)⁻¹ • d(X 0)` when `j = 1` and `-(pderiv 0 P)⁻¹ • d(X 1)` when `j = 0`. -/
def planeCurveSmooth_kaehlerEquiv (P : MvPolynomial (Fin 2) R) (j : Fin 2) :
    let S := Localization.Away (planeCurveJac P j)
    S ≃ₗ[S] KaehlerDifferential R S :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton (Localization.Away (planeCurveJac P j))
      (KaehlerDifferential R (Localization.Away (planeCurveJac P j)))
      (planeCurveSmoothOmega P j))
    (planeCurveSmooth_kaehlerEquiv_bijective P j)

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- Exact image of `1` under `planeCurveSmooth_kaehlerEquiv`, kept separate so callers never
unfold the equivalence proof. -/
theorem planeCurveSmooth_kaehlerEquiv_one (P : MvPolynomial (Fin 2) R) (j : Fin 2) :
    let I : Ideal (MvPolynomial (Fin 2) R) := Ideal.span ({P} : Set (MvPolynomial (Fin 2) R))
    let A := planeCurveQuot P
    let f : A := planeCurveJac P j
    let S := Localization.Away f
    planeCurveSmooth_kaehlerEquiv P j 1 =
      if j = 1 then
        IsLocalization.Away.invSelf (S := S) f • KaehlerDifferential.D R S
          (algebraMap A S (Ideal.Quotient.mk I (MvPolynomial.X (0 : Fin 2))))
      else
        -(IsLocalization.Away.invSelf (S := S) f • KaehlerDifferential.D R S
          (algebraMap A S (Ideal.Quotient.mk I (MvPolynomial.X (1 : Fin 2))))) := by
  dsimp only [planeCurveSmooth_kaehlerEquiv, LinearEquiv.ofBijective_apply,
    LinearMap.toSpanSingleton_apply, planeCurveSmoothOmega]
  exact one_smul (Localization.Away (planeCurveJac P j)) _

/-- Native affine coordinate `x` in `affineRing W` via `affineEquationToRing`. -/
private abbrev affX (W : WeierstrassCurve R) : affineRing W :=
  affineEquationToRing W (affineEquationX W)

/-- Native affine coordinate `y` in `affineRing W` via `affineEquationToRing`. -/
private abbrev affY (W : WeierstrassCurve R) : affineRing W :=
  affineEquationToRing W (affineEquationY W)

/-- Induced isomorphism on global sections `Γ(Y, ⊤) ≅ Γ(X, ⊤)` for any scheme isomorphism `X ≅ Y`. -/
private def topIsoOfSchemeIso {X Y : Scheme.{u}} (e : X ≅ Y) :
    Γ(Y, ⊤) ≅ Γ(X, ⊤) where
  hom := e.hom.appTop
  inv := e.inv.appTop
  hom_inv_id := by rw [← Scheme.Hom.comp_appTop, e.inv_hom_id, Scheme.Hom.id_appTop]
  inv_hom_id := by rw [← Scheme.Hom.comp_appTop, e.hom_inv_id, Scheme.Hom.id_appTop]

/-- Pullback of the smooth chart `Spec R_c` into `smoothLocusScheme W`. -/
def smoothLocusChartHom (W : WeierstrassCurve R) :
    ∀ c : RelativeCanonicalChart,
      match c with
      | .affineZero => affineSmoothChartW W 0 ⟶ smoothLocusScheme W
      | .affineOne => affineSmoothChartW W 1 ⟶ smoothLocusScheme W
      | .infinity => weierstrassSmoothChartW W ⟶ smoothLocusScheme W
  | .affineZero =>
      IsOpenImmersion.lift (smoothLocusOpen W).ι (affineSmoothChart W 0) (by
        rintro x ⟨p, rfl⟩
        rw [Scheme.Opens.range_ι]
        exact Opens.mem_iSup.mpr ⟨(ULift.up .affineZero : RelativeCanonicalChartIdx.{u}),
          show affineSmoothChart W 0 p ∈ relativeCanonicalChartCover W (ULift.up .affineZero) from
            ⟨p, rfl⟩⟩)
  | .affineOne =>
      IsOpenImmersion.lift (smoothLocusOpen W).ι (affineSmoothChart W 1) (by
        rintro x ⟨p, rfl⟩
        rw [Scheme.Opens.range_ι]
        exact Opens.mem_iSup.mpr ⟨(ULift.up .affineOne : RelativeCanonicalChartIdx.{u}),
          show affineSmoothChart W 1 p ∈ relativeCanonicalChartCover W (ULift.up .affineOne) from
            ⟨p, rfl⟩⟩)
  | .infinity =>
      IsOpenImmersion.lift (smoothLocusOpen W).ι (infinitySmoothChart W) (by
        rintro x ⟨p, rfl⟩
        rw [Scheme.Opens.range_ι]
        exact Opens.mem_iSup.mpr ⟨(ULift.up .infinity : RelativeCanonicalChartIdx.{u}),
          show infinitySmoothChart W p ∈ relativeCanonicalChartCover W (ULift.up .infinity) from
            ⟨p, rfl⟩⟩)

/-- Each lifted smooth chart is an open immersion into `smoothLocusScheme W`. -/
instance smoothLocusChartHom_isOpenImmersion_aff0 (W : WeierstrassCurve R) :
    IsOpenImmersion (smoothLocusChartHom W .affineZero) := by
  dsimp only [smoothLocusChartHom]; infer_instance

instance smoothLocusChartHom_isOpenImmersion_aff1 (W : WeierstrassCurve R) :
    IsOpenImmersion (smoothLocusChartHom W .affineOne) := by
  dsimp only [smoothLocusChartHom]; infer_instance

instance smoothLocusChartHom_isOpenImmersion_inf (W : WeierstrassCurve R) :
    IsOpenImmersion (smoothLocusChartHom W .infinity) := by
  dsimp only [smoothLocusChartHom]; infer_instance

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

/-- Range equality for the three smooth chart immersions into `smoothLocusScheme W`. -/
private lemma smoothLocusChartHom_range_aff0 (W : WeierstrassCurve R) :
    Set.range (smoothLocusChartHom W .affineZero) =
      Set.range (smoothLocusCover W ⟨.affineZero⟩).ι := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨⟨smoothLocusChartHom W .affineZero q, ⟨q, ?_⟩⟩, rfl⟩
    symm
    change (smoothLocusChartHom W .affineZero ≫ (smoothLocusOpen W).ι) q = _
    simp [smoothLocusChartHom]
  · rintro ⟨⟨p', q, hq⟩, rfl⟩
    refine ⟨q, Subtype.ext ?_⟩
    change (smoothLocusChartHom W .affineZero ≫ (smoothLocusOpen W).ι) q = _
    simpa [smoothLocusChartHom] using hq

private lemma smoothLocusChartHom_range_aff1 (W : WeierstrassCurve R) :
    Set.range (smoothLocusChartHom W .affineOne) =
      Set.range (smoothLocusCover W ⟨.affineOne⟩).ι := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨⟨smoothLocusChartHom W .affineOne q, ⟨q, ?_⟩⟩, rfl⟩
    symm
    change (smoothLocusChartHom W .affineOne ≫ (smoothLocusOpen W).ι) q = _
    simp [smoothLocusChartHom]
  · rintro ⟨⟨p', q, hq⟩, rfl⟩
    refine ⟨q, Subtype.ext ?_⟩
    change (smoothLocusChartHom W .affineOne ≫ (smoothLocusOpen W).ι) q = _
    simpa [smoothLocusChartHom] using hq

private lemma smoothLocusChartHom_range_inf (W : WeierstrassCurve R) :
    Set.range (smoothLocusChartHom W .infinity) =
      Set.range (smoothLocusCover W ⟨.infinity⟩).ι := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨⟨smoothLocusChartHom W .infinity q, ⟨q, ?_⟩⟩, rfl⟩
    symm
    change (smoothLocusChartHom W .infinity ≫ (smoothLocusOpen W).ι) q = _
    simp [smoothLocusChartHom]
  · rintro ⟨⟨p', q, hq⟩, rfl⟩
    refine ⟨q, Subtype.ext ?_⟩
    change (smoothLocusChartHom W .infinity ≫ (smoothLocusOpen W).ι) q = _
    simpa [smoothLocusChartHom] using hq

/-- Iso between the chart scheme `Spec (affineSmoothRing W i)` and the corresponding open subscheme
of `smoothLocusScheme W`. -/
def smoothAffChartIso (W : WeierstrassCurve R) :
    ∀ i : Fin 2, affineSmoothChartW W i ≅
      (smoothLocusCover W ⟨match i with | 0 => .affineZero | 1 => .affineOne⟩).toScheme
  | ⟨0, _⟩ => IsOpenImmersion.isoOfRangeEq (smoothLocusChartHom W .affineZero)
      (smoothLocusCover W ⟨.affineZero⟩).ι (smoothLocusChartHom_range_aff0 W)
  | ⟨1, _⟩ => IsOpenImmersion.isoOfRangeEq (smoothLocusChartHom W .affineOne)
      (smoothLocusCover W ⟨.affineOne⟩).ι (smoothLocusChartHom_range_aff1 W)

/-- Iso between `weierstrassSmoothChartW W` and the infinity open subscheme of `smoothLocusScheme W`. -/
def smoothInfChartIso (W : WeierstrassCurve R) :
    weierstrassSmoothChartW W ≅ (smoothLocusCover W ⟨.infinity⟩).toScheme :=
  IsOpenImmersion.isoOfRangeEq (smoothLocusChartHom W .infinity)
    (smoothLocusCover W ⟨.infinity⟩).ι (smoothLocusChartHom_range_inf W)

/-- Chart ring iso `affineSmoothRing W i ≅ Γ(smoothLocusScheme W, smoothLocusCover W ⟨affine_i⟩)`. -/
def smoothAffSecIso (W : WeierstrassCurve R) (i : Fin 2) :
    CommRingCat.of (affineSmoothRing W i) ≅
      Γ(smoothLocusScheme W, smoothLocusCover W ⟨match i with | 0 => .affineZero | 1 => .affineOne⟩) :=
  (Scheme.ΓSpecIso _).symm ≪≫ topIsoOfSchemeIso (smoothAffChartIso W i).symm ≪≫
    (smoothLocusCover W ⟨match i with | 0 => .affineZero | 1 => .affineOne⟩).topIso

/-- Chart ring iso `infinitySmoothRing W ≅ Γ(smoothLocusScheme W, smoothLocusCover W ⟨.infinity⟩)`. -/
def smoothInfSecIso (W : WeierstrassCurve R) :
    CommRingCat.of (infinitySmoothRing W) ≅
      Γ(smoothLocusScheme W, smoothLocusCover W ⟨.infinity⟩) :=
  (Scheme.ΓSpecIso _).symm ≪≫ topIsoOfSchemeIso (smoothInfChartIso W).symm ≪≫
    (smoothLocusCover W ⟨.infinity⟩).topIso

/-- The invariant differential on the `affineZero` chart (`-g_X⁻¹ • dy`), as a standalone
definition. Splitting the three charts into separate definitions keeps the `match` in
`smoothChartInvariantSection` down to a choice between three *names*, so unfolding it in a goal
costs no scheme-level work. -/
private def smoothChartInvariantSection0 (W : WeierstrassCurve R) :
    (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.obj
      (op (smoothLocusCover W ⟨.affineZero⟩)) :=
  let e := (smoothAffSecIso W 0).hom
  let d := (relativeDifferentialDerivation (smoothLocusStructureMap W)).d
  Neg.neg (e (IsLocalization.Away.invSelf (affineJacobian W 0)) • d (e (algebraMap _ _ (affY W))))

/-- The invariant differential on the `affineOne` chart (`g_Y⁻¹ • dx`), as a standalone
definition. -/
private def smoothChartInvariantSection1 (W : WeierstrassCurve R) :
    (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.obj
      (op (smoothLocusCover W ⟨.affineOne⟩)) :=
  let e := (smoothAffSecIso W 1).hom
  let d := (relativeDifferentialDerivation (smoothLocusStructureMap W)).d
  (e (IsLocalization.Away.invSelf (affineJacobian W 1))) • d (e (algebraMap _ _ (affX W)))

/-- The invariant differential on the `infinity` chart (`f_v⁻¹ • du`), as a standalone
definition. -/
private def smoothChartInvariantSectionInf (W : WeierstrassCurve R) :
    (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.obj
      (op (smoothLocusCover W ⟨.infinity⟩)) :=
  let e := (smoothInfSecIso W).hom
  let d := (relativeDifferentialDerivation (smoothLocusStructureMap W)).d
  (e (IsLocalization.Away.invSelf (infinityJacobian W))) • d (e (algebraMap _ _ (infinityEquationU W)))

/-- The invariant differential on `affineSmoothRing W 0` (`-g_X⁻¹ • dy`), `affineSmoothRing W 1`
(`g_Y⁻¹ • dx`), and `infinitySmoothRing W` (`f_v⁻¹ • du`), viewed inside
`Γ(smoothLocusScheme W, Ω_{X^sm / Spec R})` on the corresponding chart open. -/
def smoothChartInvariantSection (W : WeierstrassCurve R) (c : RelativeCanonicalChartIdx.{u}) :
    (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.obj (op (smoothLocusCover W c)) :=
  match c with
  | ⟨.affineZero⟩ => smoothChartInvariantSection0 W
  | ⟨.affineOne⟩ => smoothChartInvariantSection1 W
  | ⟨.infinity⟩ => smoothChartInvariantSectionInf W

/-- `Proj.awayToSection` followed by `(Proj.awayι).appLE` is `(Scheme.ΓSpecIso _).inv`. -/
private lemma awayToSection_comp_awayι_appLE (W : WeierstrassCurve R)
    (f : homogeneousCoordinateRing W) (hf : f ∈ grading W 1) :
    Proj.awayToSection (grading W) f ≫
      (Proj.awayι (grading W) f hf Nat.zero_lt_one).appLE
        (Proj.basicOpen (grading W) f) ⊤
        (fun x _ => ((Proj.basicOpenIsoSpec (grading W) f hf Nat.zero_lt_one).inv x).2) =
      (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away (grading W) f))).inv := by
  let Wf := Proj.basicOpen (grading W) f
  let iso := Proj.basicOpenIsoSpec (grading W) f hf Nat.zero_lt_one
  have hι : Wf.ι.appLE Wf ⊤ (fun p _ => p.2) = Wf.topIso.inv := by
    rw [Scheme.Opens.ι_appLE]; rfl
  have happ : iso.inv.appLE ⊤ ⊤ (fun _ _ => trivial) = iso.inv.appTop := by
    rw [Scheme.Hom.appLE, Scheme.Hom.appTop]
    exact (congrArg (iso.inv.app ⊤ ≫ ·)
      ((Spec (CommRingCat.of (HomogeneousLocalization.Away (grading W) f))).presheaf.map_id _)).trans
      (Category.comp_id _)
  have hcomp := Scheme.Hom.appLE_comp_appLE iso.inv Wf.ι Wf ⊤ ⊤
    (fun p _ => p.2) (fun _ _ => trivial)
  rw [hι, happ] at hcomp
  have hmul : (Scheme.ΓSpecIso _).hom ≫
      Proj.awayToSection (grading W) f ≫
      (Proj.awayι (grading W) f hf Nat.zero_lt_one).appLE Wf ⊤
        (fun x _ => (iso.inv x).2) = 𝟙 _ := by
    rw [show (Proj.awayι (grading W) f hf Nat.zero_lt_one).appLE Wf ⊤
          (fun x _ => (iso.inv x).2) = Wf.topIso.inv ≫ iso.inv.appTop from hcomp.symm,
      ← Category.assoc (Proj.awayToSection _ _),
      ← Category.assoc (Scheme.ΓSpecIso _).hom,
      ← Proj.basicOpenToSpec_app_top (grading W) f]
    change iso.hom.appTop ≫ iso.inv.appTop = _
    rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
  rw [← Iso.eq_inv_comp] at hmul
  simpa only [Category.comp_id] using hmul

private lemma smoothAffCover_le_projZ (W : WeierstrassCurve R) (i : Fin 2) :
    smoothLocusCover W ⟨match i with | 0 => .affineZero | 1 => .affineOne⟩ ≤
      (smoothLocusOpen W).ι ⁻¹ᵁ Proj.basicOpen (grading W) (coordinate W 2) := by
  intro p hp
  have hmem : (smoothLocusOpen W).ι p ∈ (affineChart W).opensRange := by
    fin_cases i <;>
    · rcases hp with ⟨q, hq⟩
      exact ⟨Spec.map (CommRingCat.ofHom (algebraMap (affineRing W) (affineSmoothRing W _))) q, hq⟩
  rw [affineChart_range] at hmem
  exact hmem

private lemma smoothInfCover_le_projY (W : WeierstrassCurve R) :
    smoothLocusCover W ⟨.infinity⟩ ≤
      (smoothLocusOpen W).ι ⁻¹ᵁ Proj.basicOpen (grading W) (coordinate W 1) := by
  intro p hp
  have hmem : (smoothLocusOpen W).ι p ∈ (infinityAffineChart W).opensRange := by
    rcases hp with ⟨q, hq⟩
    refine ⟨(Scheme.Spec.mapIso
      (infinityEquationEquiv W).symm.toRingEquiv.toCommRingCatIso.op).hom
        (Spec.map (CommRingCat.ofHom (algebraMap (infinityEquationRing W) (infinitySmoothRing W))) q),
      ?_⟩
    exact hq
  rw [infinityAffineChart_range] at hmem
  exact hmem

/-- Global sections from `Proj.awayToSection` at `coordinate W 2` pulled back to `X^sm`. -/
private def projSecZ (W : WeierstrassCurve R) :
    CommRingCat.of (chartRing W 2) ⟶
      Γ(smoothLocusScheme W,
        (smoothLocusOpen W).ι ⁻¹ᵁ Proj.basicOpen (grading W) (coordinate W 2)) :=
  Proj.awayToSection (grading W) (coordinate W 2) ≫
    (smoothLocusOpen W).ι.app (Proj.basicOpen (grading W) (coordinate W 2))

/-- Global sections from `Proj.awayToSection` at `coordinate W 1` pulled back to `X^sm`. -/
private def projSecY (W : WeierstrassCurve R) :
    CommRingCat.of (chartRing W 1) ⟶
      Γ(smoothLocusScheme W,
        (smoothLocusOpen W).ι ⁻¹ᵁ Proj.basicOpen (grading W) (coordinate W 1)) :=
  Proj.awayToSection (grading W) (coordinate W 1) ≫
    (smoothLocusOpen W).ι.app (Proj.basicOpen (grading W) (coordinate W 1))

/-- On each smooth affine chart, `smoothAffSecIso` agrees with `projSecZ ∘ toProjectiveChart`. -/
private lemma smoothAffSecIso_eq_projSec (W : WeierstrassCurve R) (i : Fin 2) (a : affineRing W) :
    sectionRestrict (smoothLocusScheme W) (smoothAffCover_le_projZ W i)
        (projSecZ W (toProjectiveChart W a)) =
      (smoothAffSecIso W i).hom (algebraMap (affineRing W) (affineSmoothRing W i) a) := by
  let U := smoothLocusCover W ⟨match i with | 0 => .affineZero | 1 => .affineOne⟩
  let W2 := Proj.basicOpen (grading W) (coordinate W 2)
  let V2 := (smoothLocusOpen W).ι ⁻¹ᵁ W2
  let isoU := smoothAffChartIso W i
  apply (ConcreteCategory.bijective_of_isIso (smoothAffSecIso W i).inv).1
  have hR : (smoothAffSecIso W i).inv
      ((smoothAffSecIso W i).hom (algebraMap (affineRing W) (affineSmoothRing W i) a)) =
      algebraMap (affineRing W) (affineSmoothRing W i) a :=
    Iso.hom_inv_id_apply _ _
  rw [hR]
  have hcomp_mor : isoU.hom ≫ U.ι ≫ (smoothLocusOpen W).ι = affineSmoothChart W i := by
    fin_cases i
    · change (IsOpenImmersion.isoOfRangeEq (smoothLocusChartHom W .affineZero)
        (smoothLocusCover W ⟨.affineZero⟩).ι (smoothLocusChartHom_range_aff0 W)).hom ≫ _ ≫ _ = _
      rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]
      simp [smoothLocusChartHom]
    · change (IsOpenImmersion.isoOfRangeEq (smoothLocusChartHom W .affineOne)
        (smoothLocusCover W ⟨.affineOne⟩).ι (smoothLocusChartHom_range_aff1 W)).hom ≫ _ ≫ _ = _
      rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]
      simp [smoothLocusChartHom]
  have htop : (⊤ : (affineSmoothChartW W i).Opens) ≤ (affineSmoothChart W i) ⁻¹ᵁ W2 := by
    intro q _
    change (affineSmoothChart W i) q ∈ Proj.basicOpen (grading W) (coordinate W 2)
    rw [← affineChart_range W]
    exact ⟨Spec.map (CommRingCat.ofHom (algebraMap (affineRing W) (affineSmoothRing W i))) q, rfl⟩
  have hchain : (smoothLocusOpen W).ι.app W2 ≫
      (smoothLocusScheme W).presheaf.map (homOfLE (smoothAffCover_le_projZ W i)).op ≫
      U.topIso.inv ≫ isoU.hom.appTop =
      (affineSmoothChart W i).appLE W2 ⊤ htop := by
    have h1 : (smoothLocusOpen W).ι.app W2 ≫
        (smoothLocusScheme W).presheaf.map (homOfLE (smoothAffCover_le_projZ W i)).op =
        (smoothLocusOpen W).ι.appLE W2 U (smoothAffCover_le_projZ W i) := rfl
    have h2 : U.topIso.inv = U.ι.appLE U ⊤ (fun p _ => p.2) := by
      rw [Scheme.Opens.ι_appLE]; rfl
    have h3 : isoU.hom.appTop = isoU.hom.appLE ⊤ ⊤ (fun _ _ => trivial) := by
      simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    rw [← Category.assoc, h1, h2, h3,
      ← Category.assoc ((smoothLocusOpen W).ι.appLE W2 U _),
      Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    have hcongr : ∀ {f g : affineSmoothChartW W i ⟶ scheme W} (hfg : f = g)
        (hf : ⊤ ≤ f ⁻¹ᵁ W2), f.appLE W2 ⊤ hf = g.appLE W2 ⊤ (hfg ▸ hf) := by
      rintro f _ rfl _; rfl
    exact hcongr hcomp_mor _
  have hmid : (affineSmoothChart W i).appLE W2 ⊤ htop =
      (Proj.awayι (grading W) (coordinate W 2) (coordinate_mem W 2) Nat.zero_lt_one).appLE
        W2 ⊤ (fun x _ => ((Proj.basicOpenIsoSpec (grading W) (coordinate W 2)
          (coordinate_mem W 2) Nat.zero_lt_one).inv x).2) ≫
      (Spec.map (CommRingCat.ofHom (fromProjectiveChart W))).appTop ≫
      (Spec.map (CommRingCat.ofHom (algebraMap (affineRing W) (affineSmoothRing W i)))).appTop := by
    have happTop : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
        f.appTop = f.appLE ⊤ ⊤ (fun _ _ => trivial) := fun f => by
      simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    symm
    rw [happTop, happTop, ← Category.assoc, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_comp_appLE]
    rfl
  have htotal : projSecZ W ≫
      (smoothLocusScheme W).presheaf.map (homOfLE (smoothAffCover_le_projZ W i)).op ≫
      (smoothAffSecIso W i).inv =
      CommRingCat.ofHom (fromProjectiveChart W) ≫
        CommRingCat.ofHom (algebraMap (affineRing W) (affineSmoothRing W i)) := by
    unfold projSecZ smoothAffSecIso topIsoOfSchemeIso
    simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc]
    have hch_ext : (smoothLocusOpen W).ι.app W2 ≫
        (smoothLocusScheme W).presheaf.map (homOfLE (smoothAffCover_le_projZ W i)).op ≫
        U.topIso.inv ≫ isoU.hom.appTop ≫ (Scheme.ΓSpecIso _).hom =
        (affineSmoothChart W i).appLE W2 ⊤ htop ≫ (Scheme.ΓSpecIso _).hom := by
      rw [← Category.assoc (U.topIso.inv),
        ← Category.assoc ((smoothLocusScheme W).presheaf.map _),
        ← Category.assoc ((smoothLocusOpen W).ι.app W2), hchain]
    rw [show (smoothLocusOpen W).ι.app W2 ≫
          (smoothLocusScheme W).presheaf.map (homOfLE (smoothAffCover_le_projZ W i)).op ≫
          U.topIso.inv ≫ isoU.hom.appTop ≫ (Scheme.ΓSpecIso _).hom =
        (affineSmoothChart W i).appLE W2 ⊤ htop ≫ (Scheme.ΓSpecIso _).hom from hch_ext]
    rw [hmid, Category.assoc, Category.assoc,
      ← Category.assoc (Proj.awayToSection _ _),
      awayToSection_comp_awayι_appLE W (coordinate W 2) (coordinate_mem W 2)]
    rw [Scheme.ΓSpecIso_naturality, Scheme.ΓSpecIso_naturality_assoc, Iso.inv_hom_id_assoc]
  have := ConcreteCategory.congr_hom htotal (toProjectiveChart W a)
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    from_toProjectiveChart] using this

/-- On the smooth infinity chart, `smoothInfSecIso` agrees with
`projSecY ∘ toInfinityProjectiveChart ∘ infinityEquationToRing`. -/
private lemma smoothInfSecIso_eq_projSec (W : WeierstrassCurve R) (a : infinityEquationRing W) :
    sectionRestrict (smoothLocusScheme W) (smoothInfCover_le_projY W)
        (projSecY W (toInfinityProjectiveChart W (infinityEquationToRing W a))) =
      (smoothInfSecIso W).hom (algebraMap (infinityEquationRing W) (infinitySmoothRing W) a) := by
  let U := smoothLocusCover W ⟨.infinity⟩
  let W1 := Proj.basicOpen (grading W) (coordinate W 1)
  let isoU := smoothInfChartIso W
  apply (ConcreteCategory.bijective_of_isIso (smoothInfSecIso W).inv).1
  have hR : (smoothInfSecIso W).inv
      ((smoothInfSecIso W).hom (algebraMap (infinityEquationRing W) (infinitySmoothRing W) a)) =
      algebraMap (infinityEquationRing W) (infinitySmoothRing W) a :=
    Iso.hom_inv_id_apply _ _
  rw [hR]
  have hcomp_mor : isoU.hom ≫ U.ι ≫ (smoothLocusOpen W).ι = infinitySmoothChart W := by
    change (IsOpenImmersion.isoOfRangeEq (smoothLocusChartHom W .infinity)
      (smoothLocusCover W ⟨.infinity⟩).ι (smoothLocusChartHom_range_inf W)).hom ≫ _ ≫ _ = _
    rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]
    simp [smoothLocusChartHom]
  have htop : (⊤ : (weierstrassSmoothChartW W).Opens) ≤ (infinitySmoothChart W) ⁻¹ᵁ W1 := by
    intro q _
    change (infinitySmoothChart W) q ∈ Proj.basicOpen (grading W) (coordinate W 1)
    rw [← infinityAffineChart_range W]
    refine ⟨(Scheme.Spec.mapIso
      (infinityEquationEquiv W).symm.toRingEquiv.toCommRingCatIso.op).hom
        (Spec.map (CommRingCat.ofHom (algebraMap (infinityEquationRing W) (infinitySmoothRing W))) q),
      rfl⟩
  have hchain : (smoothLocusOpen W).ι.app W1 ≫
      (smoothLocusScheme W).presheaf.map (homOfLE (smoothInfCover_le_projY W)).op ≫
      U.topIso.inv ≫ isoU.hom.appTop =
      (infinitySmoothChart W).appLE W1 ⊤ htop := by
    have h1 : (smoothLocusOpen W).ι.app W1 ≫
        (smoothLocusScheme W).presheaf.map (homOfLE (smoothInfCover_le_projY W)).op =
        (smoothLocusOpen W).ι.appLE W1 U (smoothInfCover_le_projY W) := rfl
    have h2 : U.topIso.inv = U.ι.appLE U ⊤ (fun p _ => p.2) := by
      rw [Scheme.Opens.ι_appLE]; rfl
    have h3 : isoU.hom.appTop = isoU.hom.appLE ⊤ ⊤ (fun _ _ => trivial) := by
      simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    rw [← Category.assoc, h1, h2, h3,
      ← Category.assoc ((smoothLocusOpen W).ι.appLE W1 U _),
      Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    have hcongr : ∀ {f g : weierstrassSmoothChartW W ⟶ scheme W} (hfg : f = g)
        (hf : ⊤ ≤ f ⁻¹ᵁ W1), f.appLE W1 ⊤ hf = g.appLE W1 ⊤ (hfg ▸ hf) := by
      rintro f _ rfl _; rfl
    exact hcongr hcomp_mor _
  let fEq : CommRingCat.of (infinityRing W) ⟶ CommRingCat.of (infinityEquationRing W) :=
    CommRingCat.ofHom (infinityEquationEquiv W).symm.toRingEquiv.toRingHom
  have hmid : (infinitySmoothChart W).appLE W1 ⊤ htop =
      (Proj.awayι (grading W) (coordinate W 1) (coordinate_mem W 1) Nat.zero_lt_one).appLE
        W1 ⊤ (fun x _ => ((Proj.basicOpenIsoSpec (grading W) (coordinate W 1)
          (coordinate_mem W 1) Nat.zero_lt_one).inv x).2) ≫
      (Spec.map (CommRingCat.ofHom (fromInfinityProjectiveChart W))).appTop ≫
      (Spec.map fEq).appTop ≫
      (Spec.map (CommRingCat.ofHom
        (algebraMap (infinityEquationRing W) (infinitySmoothRing W)))).appTop := by
    have happTop : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
        f.appTop = f.appLE ⊤ ⊤ (fun _ _ => trivial) := fun f => by
      simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    symm
    rw [happTop, happTop, happTop,
      ← Category.assoc (Proj.awayι _ _ _ _ |>.appLE _ _ _),
      Scheme.Hom.appLE_comp_appLE,
      ← Category.assoc _ ((Spec.map fEq).appLE _ _ _),
      Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_comp_appLE]
    rfl
  have htotal : projSecY W ≫
      (smoothLocusScheme W).presheaf.map (homOfLE (smoothInfCover_le_projY W)).op ≫
      (smoothInfSecIso W).inv =
      CommRingCat.ofHom (fromInfinityProjectiveChart W) ≫ fEq ≫
        CommRingCat.ofHom (algebraMap (infinityEquationRing W) (infinitySmoothRing W)) := by
    unfold projSecY smoothInfSecIso topIsoOfSchemeIso
    simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc]
    have hch_ext : (smoothLocusOpen W).ι.app W1 ≫
        (smoothLocusScheme W).presheaf.map (homOfLE (smoothInfCover_le_projY W)).op ≫
        U.topIso.inv ≫ isoU.hom.appTop ≫ (Scheme.ΓSpecIso _).hom =
        (infinitySmoothChart W).appLE W1 ⊤ htop ≫ (Scheme.ΓSpecIso _).hom := by
      rw [← Category.assoc (U.topIso.inv),
        ← Category.assoc ((smoothLocusScheme W).presheaf.map _),
        ← Category.assoc ((smoothLocusOpen W).ι.app W1), hchain]
    rw [show (smoothLocusOpen W).ι.app W1 ≫
          (smoothLocusScheme W).presheaf.map (homOfLE (smoothInfCover_le_projY W)).op ≫
          U.topIso.inv ≫ isoU.hom.appTop ≫ (Scheme.ΓSpecIso _).hom =
        (infinitySmoothChart W).appLE W1 ⊤ htop ≫ (Scheme.ΓSpecIso _).hom from hch_ext]
    rw [hmid, Category.assoc, Category.assoc, Category.assoc,
      ← Category.assoc (Proj.awayToSection _ _),
      awayToSection_comp_awayι_appLE W (coordinate W 1) (coordinate_mem W 1)]
    rw [Scheme.ΓSpecIso_naturality, Scheme.ΓSpecIso_naturality_assoc,
      Scheme.ΓSpecIso_naturality_assoc, Iso.inv_hom_id_assoc]
  have := ConcreteCategory.congr_hom htotal (toInfinityProjectiveChart W (infinityEquationToRing W a))
  have hring : fEq (fromInfinityProjectiveChart W
      (toInfinityProjectiveChart W (infinityEquationToRing W a))) = a := by
    rw [from_toInfinityProjectiveChart]
    exact (infinityEquationEquiv W).symm_apply_apply a
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom, hring] using this

/-- Constants pulled back along `smoothAffSecIso` equal base sections of `smoothLocusStructureMap`. -/
private lemma smoothAffSecIso_const (W : WeierstrassCurve R) (i : Fin 2) (r : R) :
    (smoothAffSecIso W i).hom (algebraMap R (affineSmoothRing W i) r) =
      (smoothLocusStructureMap W).appLE ⊤
        (smoothLocusCover W ⟨match i with | 0 => .affineZero | 1 => .affineOne⟩)
        (fun _ _ => trivial) ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) := by
  let U := smoothLocusCover W ⟨match i with | 0 => .affineZero | 1 => .affineOne⟩
  let isoU := smoothAffChartIso W i
  apply (ConcreteCategory.bijective_of_isIso (smoothAffSecIso W i).inv).1
  have hL : (smoothAffSecIso W i).inv
      ((smoothAffSecIso W i).hom (algebraMap R (affineSmoothRing W i) r)) =
      algebraMap R (affineSmoothRing W i) r := Iso.hom_inv_id_apply _ _
  rw [hL]
  have hcomp_mor : isoU.hom ≫ U.ι ≫ smoothLocusStructureMap W =
      Spec.map (CommRingCat.ofHom (algebraMap R (affineSmoothRing W i))) := by
    fin_cases i
    · change (IsOpenImmersion.isoOfRangeEq (smoothLocusChartHom W .affineZero)
        (smoothLocusCover W ⟨.affineZero⟩).ι (smoothLocusChartHom_range_aff0 W)).hom ≫ _ ≫ _ ≫ _ = _
      rw [← Category.assoc, ← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]
      simp [smoothLocusChartHom, affineSmoothChart_structure]
    · change (IsOpenImmersion.isoOfRangeEq (smoothLocusChartHom W .affineOne)
        (smoothLocusCover W ⟨.affineOne⟩).ι (smoothLocusChartHom_range_aff1 W)).hom ≫ _ ≫ _ ≫ _ = _
      rw [← Category.assoc, ← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]
      simp [smoothLocusChartHom, affineSmoothChart_structure]
  have hchain : (smoothLocusStructureMap W).appLE ⊤ U (fun _ _ => trivial) ≫
      (smoothAffSecIso W i).inv =
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫
        CommRingCat.ofHom (algebraMap R (affineSmoothRing W i)) := by
    unfold smoothAffSecIso topIsoOfSchemeIso
    simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc]
    have h2 : U.topIso.inv = U.ι.appLE U ⊤ (fun p _ => p.2) := by
      rw [Scheme.Opens.ι_appLE]; rfl
    have h3 : isoU.hom.appTop = isoU.hom.appLE ⊤ ⊤ (fun _ _ => trivial) := by
      simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    have hcomp1 := Scheme.Hom.appLE_comp_appLE U.ι (smoothLocusStructureMap W)
      ⊤ U ⊤ (fun _ _ => trivial) (fun p _ => p.2)
    have hcomp2 := Scheme.Hom.appLE_comp_appLE isoU.hom (U.ι ≫ smoothLocusStructureMap W)
      ⊤ ⊤ ⊤ (fun _ _ => trivial) (fun _ _ => trivial)
    rw [h2, h3, ← Category.assoc ((smoothLocusStructureMap W).appLE ⊤ U _), hcomp1,
      ← Category.assoc, hcomp2]
    have hcongr : ∀ {f g : affineSmoothChartW W i ⟶ Spec (CommRingCat.of R)} (hfg : f = g),
        f.appLE ⊤ ⊤ (fun _ _ => trivial) = g.appLE ⊤ ⊤ (fun _ _ => trivial) := by
      rintro f _ rfl; rfl
    rw [hcongr hcomp_mor]
    exact Scheme.ΓSpecIso_naturality _
  have := ConcreteCategory.congr_hom hchain ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    Iso.inv_hom_id_apply] using this.symm

/-- Constants pulled back along `smoothInfSecIso` equal base sections of `smoothLocusStructureMap`. -/
private lemma smoothInfSecIso_const (W : WeierstrassCurve R) (r : R) :
    (smoothInfSecIso W).hom (algebraMap R (infinitySmoothRing W) r) =
      (smoothLocusStructureMap W).appLE ⊤ (smoothLocusCover W ⟨.infinity⟩)
        (fun _ _ => trivial) ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) := by
  let U := smoothLocusCover W ⟨.infinity⟩
  let isoU := smoothInfChartIso W
  apply (ConcreteCategory.bijective_of_isIso (smoothInfSecIso W).inv).1
  have hL : (smoothInfSecIso W).inv
      ((smoothInfSecIso W).hom (algebraMap R (infinitySmoothRing W) r)) =
      algebraMap R (infinitySmoothRing W) r := Iso.hom_inv_id_apply _ _
  rw [hL]
  have hcomp_mor : isoU.hom ≫ U.ι ≫ smoothLocusStructureMap W =
      Spec.map (CommRingCat.ofHom (algebraMap R (infinitySmoothRing W))) := by
    change (IsOpenImmersion.isoOfRangeEq (smoothLocusChartHom W .infinity)
      (smoothLocusCover W ⟨.infinity⟩).ι (smoothLocusChartHom_range_inf W)).hom ≫ _ ≫ _ ≫ _ = _
    rw [← Category.assoc, ← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]
    simp [smoothLocusChartHom, infinitySmoothChart_structure]
  have hchain : (smoothLocusStructureMap W).appLE ⊤ U (fun _ _ => trivial) ≫
      (smoothInfSecIso W).inv =
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫
        CommRingCat.ofHom (algebraMap R (infinitySmoothRing W)) := by
    unfold smoothInfSecIso topIsoOfSchemeIso
    simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc]
    have h2 : U.topIso.inv = U.ι.appLE U ⊤ (fun p _ => p.2) := by
      rw [Scheme.Opens.ι_appLE]; rfl
    have h3 : isoU.hom.appTop = isoU.hom.appLE ⊤ ⊤ (fun _ _ => trivial) := by
      simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    have hcomp1 := Scheme.Hom.appLE_comp_appLE U.ι (smoothLocusStructureMap W)
      ⊤ U ⊤ (fun _ _ => trivial) (fun p _ => p.2)
    have hcomp2 := Scheme.Hom.appLE_comp_appLE isoU.hom (U.ι ≫ smoothLocusStructureMap W)
      ⊤ ⊤ ⊤ (fun _ _ => trivial) (fun _ _ => trivial)
    rw [h2, h3, ← Category.assoc ((smoothLocusStructureMap W).appLE ⊤ U _), hcomp1,
      ← Category.assoc, hcomp2]
    have hcongr : ∀ {f g : weierstrassSmoothChartW W ⟶ Spec (CommRingCat.of R)} (hfg : f = g),
        f.appLE ⊤ ⊤ (fun _ _ => trivial) = g.appLE ⊤ ⊤ (fun _ _ => trivial) := by
      rintro f _ rfl; rfl
    rw [hcongr hcomp_mor]
    exact Scheme.ΓSpecIso_naturality _
  have := ConcreteCategory.congr_hom hchain ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    Iso.inv_hom_id_apply] using this.symm

/-- Exact coordinate overlap identities on `U_i ⊓ U_inf`: `x * v = u` and `y * v = 1`. -/
private lemma smooth_overlap_xyuv (W : WeierstrassCurve R) (i : Fin 2)
    {V : (smoothLocusScheme W).Opens}
    (hVi : V ≤ smoothLocusCover W ⟨match i with | 0 => .affineZero | 1 => .affineOne⟩)
    (hVinf : V ≤ smoothLocusCover W ⟨.infinity⟩) :
    let x := sectionRestrict (smoothLocusScheme W) hVi
      ((smoothAffSecIso W i).hom (algebraMap _ _ (affX W)))
    let y := sectionRestrict (smoothLocusScheme W) hVi
      ((smoothAffSecIso W i).hom (algebraMap _ _ (affY W)))
    let u := sectionRestrict (smoothLocusScheme W) hVinf
      ((smoothInfSecIso W).hom (algebraMap _ _ (infinityEquationU W)))
    let v := sectionRestrict (smoothLocusScheme W) hVinf
      ((smoothInfSecIso W).hom (algebraMap _ _ (infinityEquationV W)))
    x * v = u ∧ y * v = 1 := by
  dsimp only
  let X := smoothLocusScheme W
  let hVZ : V ≤ (smoothLocusOpen W).ι ⁻¹ᵁ Proj.basicOpen (grading W) (coordinate W 2) :=
    hVi.trans (smoothAffCover_le_projZ W i)
  let hVY : V ≤ (smoothLocusOpen W).ι ⁻¹ᵁ Proj.basicOpen (grading W) (coordinate W 1) :=
    hVinf.trans (smoothInfCover_le_projY W)
  let WYZ := Proj.basicOpen (grading W) (coordinate W 1 * coordinate W 2)
  have hVYZ : V ≤ (smoothLocusOpen W).ι ⁻¹ᵁ WYZ := by
    intro p hp
    have h1 : (smoothLocusOpen W).ι p ∈ Proj.basicOpen (grading W) (coordinate W 1) := hVY hp
    have h2 : (smoothLocusOpen W).ι p ∈ Proj.basicOpen (grading W) (coordinate W 2) := hVZ hp
    have hmem : (smoothLocusOpen W).ι p ∈ Proj.basicOpen (grading W) (coordinate W 1) ⊓
        Proj.basicOpen (grading W) (coordinate W 2) := ⟨h1, h2⟩
    rwa [← Proj.basicOpen_mul (grading W) (coordinate W 1) (coordinate W 2)] at hmem
  have hZ_eq : ∀ a : affineRing W,
      sectionRestrict X hVi ((smoothAffSecIso W i).hom (algebraMap _ _ a)) =
      sectionRestrict X hVYZ
        ((smoothLocusOpen W).ι.app WYZ
          (Proj.awayToSection (grading W) (coordinate W 1 * coordinate W 2)
            (HomogeneousLocalization.awayMap (grading W) (coordinate_mem W 1)
              (mul_comm _ _) (toProjectiveChart W a)))) := by
    intro a
    rw [← smoothAffSecIso_eq_projSec W i a]
    have hm := ConcreteCategory.congr_hom
      (Proj.awayMap_awayToSection (grading W) (f := coordinate W 2)
        (x := coordinate W 1 * coordinate W 2) (coordinate_mem W 1) (mul_comm _ _))
      (toProjectiveChart W a)
    have hpull := congrArg (fun s => sectionRestrict X hVYZ ((smoothLocusOpen W).ι.app WYZ s)) hm
    have hnat : sectionRestrict X hVYZ
        ((smoothLocusOpen W).ι.app WYZ
          ((scheme W).presheaf.map
            (homOfLE ((Proj.basicOpen_mul (grading W) (coordinate W 1) (coordinate W 2)).le.trans
              inf_le_right)).op
            (Proj.awayToSection (grading W) (coordinate W 2) (toProjectiveChart W a)))) =
        sectionRestrict X hVZ (projSecZ W (toProjectiveChart W a)) := by
      unfold projSecZ sectionRestrict
      simp only [← CategoryTheory.Functor.map_comp_apply]
      have hcomm := ConcreteCategory.congr_hom
        ((smoothLocusOpen W).ι.naturality
          (homOfLE (show WYZ ≤ Proj.basicOpen (grading W) (coordinate W 2) from
            (Proj.basicOpen_mul _ _ _).le.trans inf_le_right)).op)
        (Proj.awayToSection (grading W) (coordinate W 2) (toProjectiveChart W a))
      exact (congrArg (X.presheaf.map (homOfLE hVYZ).op) hcomm).trans
        (by rw [← ConcreteCategory.comp_apply, Category.assoc, ← Functor.map_comp]; rfl)
    exact (sectionRestrict_comp X hVi (smoothAffCover_le_projZ W i) _).trans
      (hnat.symm.trans hpull.symm)
  have hY_eq : ∀ a : infinityEquationRing W,
      sectionRestrict X hVinf ((smoothInfSecIso W).hom (algebraMap _ _ a)) =
      sectionRestrict X hVYZ
        ((smoothLocusOpen W).ι.app WYZ
          (Proj.awayToSection (grading W) (coordinate W 1 * coordinate W 2)
            (HomogeneousLocalization.awayMap (grading W) (coordinate_mem W 2)
              rfl (toInfinityProjectiveChart W (infinityEquationToRing W a))))) := by
    intro a
    rw [← smoothInfSecIso_eq_projSec W a]
    have hm := ConcreteCategory.congr_hom
      (Proj.awayMap_awayToSection (grading W) (f := coordinate W 1)
        (x := coordinate W 1 * coordinate W 2) (coordinate_mem W 2) rfl)
      (toInfinityProjectiveChart W (infinityEquationToRing W a))
    have hpull := congrArg (fun s => sectionRestrict X hVYZ ((smoothLocusOpen W).ι.app WYZ s)) hm
    have hnat : sectionRestrict X hVYZ
        ((smoothLocusOpen W).ι.app WYZ
          ((scheme W).presheaf.map
            (homOfLE ((Proj.basicOpen_mul (grading W) (coordinate W 1) (coordinate W 2)).le.trans
              inf_le_left)).op
            (Proj.awayToSection (grading W) (coordinate W 1)
              (toInfinityProjectiveChart W (infinityEquationToRing W a))))) =
        sectionRestrict X hVY
          (projSecY W (toInfinityProjectiveChart W (infinityEquationToRing W a))) := by
      unfold projSecY sectionRestrict
      have hcomm := ConcreteCategory.congr_hom
        ((smoothLocusOpen W).ι.naturality
          (homOfLE (show WYZ ≤ Proj.basicOpen (grading W) (coordinate W 1) from
            (Proj.basicOpen_mul _ _ _).le.trans inf_le_left)).op)
        (Proj.awayToSection (grading W) (coordinate W 1)
          (toInfinityProjectiveChart W (infinityEquationToRing W a)))
      exact (congrArg (X.presheaf.map (homOfLE hVYZ).op) hcomm).trans
        (by rw [← ConcreteCategory.comp_apply, Category.assoc, ← Functor.map_comp]; rfl)
    exact (sectionRestrict_comp X hVinf (smoothInfCover_le_projY W) _).trans
      (hnat.symm.trans hpull.symm)
  rw [hZ_eq (affX W), hZ_eq (affY W), hY_eq (infinityEquationU W),
    hY_eq (infinityEquationV W)]
  constructor
  · rw [← map_mul, ← map_mul, ← map_mul]
    congr 3
    simp only [affX, affineEquationToRing_u, toProjectiveChart_affineX,
      infinityEquationToRing_u, infinityEquationToRing_v,
      toInfinityProjectiveChart_infinityU, toInfinityProjectiveChart_infinityV,
      normalizedCoordinate, HomogeneousLocalization.awayMap_mk]
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [Submonoid.coe_one, Submonoid.coe_mul]; ring⟩
  · rw [← map_mul, ← map_mul, ← map_mul]
    have h1 : HomogeneousLocalization.awayMap (grading W) (coordinate_mem W 1)
          (mul_comm _ _) (toProjectiveChart W (affY W)) *
        HomogeneousLocalization.awayMap (grading W) (coordinate_mem W 2)
          rfl (toInfinityProjectiveChart W (infinityEquationToRing W (infinityEquationV W))) = 1 := by
      simp only [affY, affineEquationToRing_v, toProjectiveChart_affineY,
        infinityEquationToRing_v,
        toInfinityProjectiveChart_infinityV, normalizedCoordinate,
        HomogeneousLocalization.awayMap_mk]
      apply HomogeneousLocalization.val_injective
      simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one,
        HomogeneousLocalization.Away.val_mk, Localization.mk_mul, ← Localization.mk_one,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp only [Submonoid.coe_one, Submonoid.coe_mul]; ring⟩
    rw [h1, map_one, map_one, map_one]

private abbrev smoothChart_cR (W : WeierstrassCurve R) {V : (smoothLocusScheme W).Opens} (r : R) :
    Γ(smoothLocusScheme W, V) :=
  (smoothLocusStructureMap W).appLE ⊤ V (fun _ _ => trivial)
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)

private lemma smoothChart_cR_res (W : WeierstrassCurve R)
    {V U : (smoothLocusScheme W).Opens} (hVU : V ≤ U) (r : R) :
    sectionRestrict (smoothLocusScheme W) hVU (smoothChart_cR W r) = smoothChart_cR W r := by
  change ((smoothLocusScheme W).presheaf.map (homOfLE hVU).op)
    ((smoothLocusStructureMap W).appLE ⊤ U _ _) = _
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map]

private lemma smoothChart_d_const (W : WeierstrassCurve R) {V : (smoothLocusScheme W).Opens} (r : R) :
    (relativeDifferentialDerivation (smoothLocusStructureMap W)).d (X := op V)
      (smoothChart_cR W r) = 0 := by
  have h := relativeDifferentialDerivation_base (smoothLocusStructureMap W) ⊤
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)
  have hmap := relativeDifferentialDerivation_restrict (smoothLocusStructureMap W)
    (homOfLE (le_top : V ≤ ⊤)).op
    ((smoothLocusStructureMap W).app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r))
  exact hmap.trans ((congrArg
    ((relativeDifferentialSheaf (smoothLocusStructureMap W)).val.map
      (homOfLE (le_top : V ≤ ⊤)).op) h).trans (map_zero _))

private lemma smoothChart_d_cmul (W : WeierstrassCurve R) {V : (smoothLocusScheme W).Opens}
    (r : R) (a : Γ(smoothLocusScheme W, V)) :
    (relativeDifferentialDerivation (smoothLocusStructureMap W)).d (X := op V)
      (smoothChart_cR W (V := V) r * a) =
      smoothChart_cR W (V := V) r •
        (relativeDifferentialDerivation (smoothLocusStructureMap W)).d (X := op V) a := by
  rw [(relativeDifferentialDerivation (smoothLocusStructureMap W)).d_mul,
    smoothChart_d_const, smul_zero, add_zero]

private lemma smoothChart_d_pow2 (W : WeierstrassCurve R) {V : (smoothLocusScheme W).Opens}
    (a : Γ(smoothLocusScheme W, V)) :
    (relativeDifferentialDerivation (smoothLocusStructureMap W)).d (X := op V) (a ^ 2) =
      (2 * a) • (relativeDifferentialDerivation (smoothLocusStructureMap W)).d (X := op V) a := by
  rw [sq, (relativeDifferentialDerivation (smoothLocusStructureMap W)).d_mul, two_mul, add_smul]

private lemma smoothChart_d_pow3 (W : WeierstrassCurve R) {V : (smoothLocusScheme W).Opens}
    (a : Γ(smoothLocusScheme W, V)) :
    (relativeDifferentialDerivation (smoothLocusStructureMap W)).d (X := op V) (a ^ 3) =
      (3 * a ^ 2) •
        (relativeDifferentialDerivation (smoothLocusStructureMap W)).d (X := op V) a := by
  rw [show a ^ 3 = a ^ 2 * a by ring,
    (relativeDifferentialDerivation (smoothLocusStructureMap W)).d_mul,
    smoothChart_d_pow2, smul_smul]
  calc a ^ 2 • (relativeDifferentialDerivation (smoothLocusStructureMap W)).d (X := op V) a +
          (a * (2 * a)) • (relativeDifferentialDerivation (smoothLocusStructureMap W)).d (X := op V) a
      = (a ^ 2 + a * (2 * a)) •
          (relativeDifferentialDerivation (smoothLocusStructureMap W)).d (X := op V) a :=
        (add_smul _ _ _).symm
    _ = (3 * a ^ 2) •
          (relativeDifferentialDerivation (smoothLocusStructureMap W)).d (X := op V) a := by
        congr 1; ring

private lemma smoothChart_haff_rel_alg {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    {gX gY uX uY : A} {dx dy : M}
    (huX : gX * uX = 1) (huY : gY * uY = 1)
    (hrel_d : gY • dy + gX • dx = 0) :
    -(uX • dy) = uY • dx := by
  have hmul : (uX * uY) • (gY • dy + gX • dx) = 0 := by rw [hrel_d, smul_zero]
  rw [smul_add, smul_smul, smul_smul] at hmul
  have h1 : uX * uY * gY = uX := by
    calc uX * uY * gY = uX * (gY * uY) := by ring
      _ = uX := by rw [huY, mul_one]
  have h2 : uX * uY * gX = uY := by
    calc uX * uY * gX = uY * (gX * uX) := by ring
      _ = uY := by rw [huX, mul_one]
  rw [h1, h2] at hmul
  exact (eq_neg_of_add_eq_zero_right hmul).symm

private lemma smoothChart_haff_rel_d_alg {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    {a1 a2 a3 a4 x y : A} {dx dy : M}
    (hd0 : (2 * y) • dy + a1 • (x • dy + y • dx) + a3 • dy -
      ((3 * x ^ 2) • dx + a2 • ((2 * x) • dx) + a4 • dx + 0) = 0) :
    (2 * y + a1 * x + a3) • dy + (a1 * y - (3 * x ^ 2 + 2 * a2 * x + a4)) • dx = 0 := by
  calc (2 * y + a1 * x + a3) • dy + (a1 * y - (3 * x ^ 2 + 2 * a2 * x + a4)) • dx
      = (2 * y) • dy + a1 • (x • dy + y • dx) + a3 • dy -
          ((3 * x ^ 2) • dx + a2 • ((2 * x) • dx) + a4 • dx + 0) := by
            simp only [add_smul, sub_smul, smul_add, smul_smul]
            rw [show 2 * a2 * x = a2 * (2 * x) by ring]
            abel
    _ = 0 := hd0

private lemma smoothAff_projSec_agree (W : WeierstrassCurve R) {V : (smoothLocusScheme W).Opens}
    (hV0 : V ≤ smoothLocusCover W ⟨.affineZero⟩)
    (hV1 : V ≤ smoothLocusCover W ⟨.affineOne⟩)
    (a : affineRing W) :
    sectionRestrict (smoothLocusScheme W) hV0
        ((smoothAffSecIso W 0).hom (algebraMap (affineRing W) (affineSmoothRing W 0) a)) =
      sectionRestrict (smoothLocusScheme W) hV1
        ((smoothAffSecIso W 1).hom (algebraMap (affineRing W) (affineSmoothRing W 1) a)) := by
  have h0 : sectionRestrict (smoothLocusScheme W) hV0
      ((smoothAffSecIso W 0).hom (algebraMap (affineRing W) (affineSmoothRing W 0) a)) =
      sectionRestrict (smoothLocusScheme W) (hV0.trans (smoothAffCover_le_projZ W 0))
        (projSecZ W (toProjectiveChart W a)) :=
    (congrArg (sectionRestrict (smoothLocusScheme W) hV0)
      (smoothAffSecIso_eq_projSec W 0 a).symm).trans
      (sectionRestrict_comp (smoothLocusScheme W) hV0 (smoothAffCover_le_projZ W 0) _)
  have h1 : sectionRestrict (smoothLocusScheme W) hV1
      ((smoothAffSecIso W 1).hom (algebraMap (affineRing W) (affineSmoothRing W 1) a)) =
      sectionRestrict (smoothLocusScheme W) (hV1.trans (smoothAffCover_le_projZ W 1))
        (projSecZ W (toProjectiveChart W a)) :=
    (congrArg (sectionRestrict (smoothLocusScheme W) hV1)
      (smoothAffSecIso_eq_projSec W 1 a).symm).trans
      (sectionRestrict_comp (smoothLocusScheme W) hV1 (smoothAffCover_le_projZ W 1) _)
  exact h0.trans h1.symm

set_option maxHeartbeats 1600000 in
private lemma smoothChart_haff_diff (W : WeierstrassCurve R) {V : (smoothLocusScheme W).Opens}
    (hV1 : V ≤ smoothLocusCover W ⟨.affineOne⟩) :
    let X := smoothLocusScheme W
    let r1 := sectionRestrict X hV1
    let e1 := (smoothAffSecIso W 1).hom
    let φ1 : affineRing W →+* Γ(X, V) :=
      (r1.comp e1.hom).comp (algebraMap (affineRing W) (affineSmoothRing W 1))
    let x : Γ(X, V) := φ1 (affX W)
    let y : Γ(X, V) := φ1 (affY W)
    let gX : Γ(X, V) := φ1 (affineJacobian W 0)
    let gY : Γ(X, V) := φ1 (affineJacobian W 1)
    let d : Γ(X, V) → Γ(relativeDifferentialSheaf (smoothLocusStructureMap W), V) :=
      (relativeDifferentialDerivation (smoothLocusStructureMap W)).d (X := op V)
    gY • d y + gX • d x = 0 := by
  dsimp only
  let X := smoothLocusScheme W
  let r1 := sectionRestrict X hV1
  let e1 := (smoothAffSecIso W 1).hom
  let φ1 : affineRing W →+* Γ(X, V) :=
    (r1.comp e1.hom).comp (algebraMap (affineRing W) (affineSmoothRing W 1))
  let x : Γ(X, V) := φ1 (affX W)
  let y : Γ(X, V) := φ1 (affY W)
  let gX : Γ(X, V) := φ1 (affineJacobian W 0)
  let gY : Γ(X, V) := φ1 (affineJacobian W 1)
  let cR : R → Γ(X, V) := smoothChart_cR W (V := V)
  let d : Γ(X, V) → Γ(relativeDifferentialSheaf (smoothLocusStructureMap W), V) :=
    (relativeDifferentialDerivation (smoothLocusStructureMap W)).d (X := op V)
  have hconst1 : ∀ r : R, φ1 (algebraMap R (affineRing W) r) = cR r := by
    intro r
    change r1 (e1 (algebraMap (affineRing W) (affineSmoothRing W 1)
      (algebraMap R (affineRing W) r))) = cR r
    rw [← IsScalarTower.algebraMap_apply R (affineRing W), smoothAffSecIso_const W 1 r]
    exact smoothChart_cR_res W hV1 r
  have h0 : y ^ 2 + cR W.a₁ * (x * y) + cR W.a₃ * y -
      (x ^ 3 + cR W.a₂ * x ^ 2 + cR W.a₄ * x + cR W.a₆) = 0 := by
    have h := congrArg φ1 (WeierstrassCurve.affine_relation W)
    simp only [map_sub, map_add, map_mul, map_pow, map_zero, hconst1] at h
    simpa only [mul_assoc, x, y, affX, affY, affineEquationToRing_u, affineEquationToRing_v] using h
  have hd0 := congrArg d h0
  dsimp only [d] at hd0
  rw [map_zero, map_sub, map_add, map_add, map_add, map_add, map_add,
    smoothChart_d_pow2, smoothChart_d_pow3,
    smoothChart_d_cmul, smoothChart_d_cmul, smoothChart_d_cmul, smoothChart_d_cmul,
    smoothChart_d_pow2, smoothChart_d_const,
    (relativeDifferentialDerivation (smoothLocusStructureMap W)).d_mul] at hd0
  have hd0' : (2 * y) • d y + cR W.a₁ • (x • d y + y • d x) + cR W.a₃ • d y -
      ((3 * x ^ 2) • d x + cR W.a₂ • ((2 * x) • d x) + cR W.a₄ • d x + 0) = 0 := hd0
  have hgY_def : gY = 2 * y + cR W.a₁ * x + cR W.a₃ := by
    have h := congrArg φ1 (affineJacobian_one W)
    simp only [map_add, map_mul, map_ofNat, hconst1] at h
    simpa only [x, y, gY, affX, affY, affineEquationToRing_u, affineEquationToRing_v] using h
  have hgX_def : gX = cR W.a₁ * y - (3 * x ^ 2 + 2 * cR W.a₂ * x + cR W.a₄) := by
    have h := congrArg φ1 (affineJacobian_zero W)
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, hconst1] at h
    simpa only [x, y, gX, affX, affY, affineEquationToRing_u, affineEquationToRing_v] using h
  change gY • d y + gX • d x = 0
  rw [hgY_def, hgX_def]
  exact smoothChart_haff_rel_d_alg hd0'

private lemma smoothChartInvariantSection_aff0 (W : WeierstrassCurve R) :
    smoothChartInvariantSection W ⟨.affineZero⟩ = smoothChartInvariantSection0 W := rfl

private lemma smoothChartInvariantSection_aff1 (W : WeierstrassCurve R) :
    smoothChartInvariantSection W ⟨.affineOne⟩ = smoothChartInvariantSection1 W := rfl

private lemma smoothChartInvariantSection_inf (W : WeierstrassCurve R) :
    smoothChartInvariantSection W ⟨.infinity⟩ = smoothChartInvariantSectionInf W := rfl

private lemma smoothChart_haff_uX (W : WeierstrassCurve R) {V : (smoothLocusScheme W).Opens}
    (hV0 : V ≤ smoothLocusCover W ⟨.affineZero⟩)
    (hV1 : V ≤ smoothLocusCover W ⟨.affineOne⟩) :
    sectionRestrict (smoothLocusScheme W) hV1
        ((smoothAffSecIso W 1).hom (algebraMap (affineRing W) (affineSmoothRing W 1)
          (affineJacobian W 0))) *
      sectionRestrict (smoothLocusScheme W) hV0
        ((smoothAffSecIso W 0).hom (IsLocalization.Away.invSelf (S := affineSmoothRing W 0)
          (affineJacobian W 0))) = 1 := by
  have hag := smoothAff_projSec_agree W hV0 hV1 (affineJacobian W 0)
  calc sectionRestrict (smoothLocusScheme W) hV1
          ((smoothAffSecIso W 1).hom (algebraMap (affineRing W) (affineSmoothRing W 1)
            (affineJacobian W 0))) *
        sectionRestrict (smoothLocusScheme W) hV0
          ((smoothAffSecIso W 0).hom (IsLocalization.Away.invSelf (S := affineSmoothRing W 0)
            (affineJacobian W 0)))
      = sectionRestrict (smoothLocusScheme W) hV0
          ((smoothAffSecIso W 0).hom (algebraMap (affineRing W) (affineSmoothRing W 0)
            (affineJacobian W 0))) *
        sectionRestrict (smoothLocusScheme W) hV0
          ((smoothAffSecIso W 0).hom (IsLocalization.Away.invSelf (S := affineSmoothRing W 0)
            (affineJacobian W 0))) := congrArg (· * _) hag.symm
    _ = sectionRestrict (smoothLocusScheme W) hV0
          ((smoothAffSecIso W 0).hom
            (algebraMap (affineRing W) (affineSmoothRing W 0) (affineJacobian W 0) *
              IsLocalization.Away.invSelf (S := affineSmoothRing W 0) (affineJacobian W 0))) := by
        rw [← map_mul, ← map_mul]
    _ = 1 := by rw [IsLocalization.Away.mul_invSelf, map_one, map_one]

private lemma smoothChart_haff_uY (W : WeierstrassCurve R) {V : (smoothLocusScheme W).Opens}
    (hV1 : V ≤ smoothLocusCover W ⟨.affineOne⟩) :
    sectionRestrict (smoothLocusScheme W) hV1
        ((smoothAffSecIso W 1).hom (algebraMap (affineRing W) (affineSmoothRing W 1)
          (affineJacobian W 1))) *
      sectionRestrict (smoothLocusScheme W) hV1
        ((smoothAffSecIso W 1).hom (IsLocalization.Away.invSelf (S := affineSmoothRing W 1)
          (affineJacobian W 1))) = 1 := by
  rw [← map_mul, ← map_mul, IsLocalization.Away.mul_invSelf, map_one, map_one]

set_option maxHeartbeats 1600000 in
private lemma smoothChart_haff_rel_lhs (W : WeierstrassCurve R) {V : (smoothLocusScheme W).Opens}
    (hV0 : V ≤ smoothLocusCover W ⟨.affineZero⟩) :
    (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.map (homOfLE hV0).op
        (smoothChartInvariantSection0 W) =
      -(sectionRestrict (smoothLocusScheme W) hV0
          ((smoothAffSecIso W 0).hom
            (IsLocalization.Away.invSelf (S := affineSmoothRing W 0) (affineJacobian W 0))) •
        (relativeDifferentialDerivation (smoothLocusStructureMap W)).d
          (sectionRestrict (smoothLocusScheme W) hV0
            ((smoothAffSecIso W 0).hom
              (algebraMap (affineRing W) (affineSmoothRing W 0) (affY W))))) := by
  change (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.map (homOfLE hV0).op
      (-((smoothAffSecIso W 0).hom
          (IsLocalization.Away.invSelf (S := affineSmoothRing W 0) (affineJacobian W 0)) •
        (relativeDifferentialDerivation (smoothLocusStructureMap W)).d
          ((smoothAffSecIso W 0).hom
            (algebraMap (affineRing W) (affineSmoothRing W 0) (affY W))))) = _
  rw [map_neg, PresheafOfModules.map_smul, ← relativeDifferentialDerivation_restrict]
  rfl

set_option maxHeartbeats 1600000 in
/-- `smoothChart_haff_rel_lhs` restated in the `val.presheaf.map` spelling that
`TopCat.Presheaf.IsCompatible` uses. The two spellings agree by
`PresheafOfModules.presheaf_map_apply_coe` (a `rfl` lemma), and in this spelling both sides are
elements of the single `Ab`-object `(relativeDifferentialSheaf _).val.presheaf.obj (op V)`. -/
private lemma smoothChart_haff_rel_lhs_presheaf (W : WeierstrassCurve R)
    {V : (smoothLocusScheme W).Opens}
    (hV0 : V ≤ smoothLocusCover W ⟨.affineZero⟩) :
    (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.presheaf.map (homOfLE hV0).op
        (smoothChartInvariantSection0 W) =
      -(sectionRestrict (smoothLocusScheme W) hV0
          ((smoothAffSecIso W 0).hom
            (IsLocalization.Away.invSelf (S := affineSmoothRing W 0) (affineJacobian W 0))) •
        (relativeDifferentialDerivation (smoothLocusStructureMap W)).d
          (sectionRestrict (smoothLocusScheme W) hV0
            ((smoothAffSecIso W 0).hom
              (algebraMap (affineRing W) (affineSmoothRing W 0) (affY W))))) :=
  smoothChart_haff_rel_lhs W hV0

set_option maxHeartbeats 1600000 in
private lemma smoothChart_haff_rel_rhs (W : WeierstrassCurve R) {V : (smoothLocusScheme W).Opens}
    (hV1 : V ≤ smoothLocusCover W ⟨.affineOne⟩) :
    (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.map (homOfLE hV1).op
        (smoothChartInvariantSection1 W) =
      sectionRestrict (smoothLocusScheme W) hV1
          ((smoothAffSecIso W 1).hom
            (IsLocalization.Away.invSelf (S := affineSmoothRing W 1) (affineJacobian W 1))) •
        (relativeDifferentialDerivation (smoothLocusStructureMap W)).d
          (sectionRestrict (smoothLocusScheme W) hV1
            ((smoothAffSecIso W 1).hom
              (algebraMap (affineRing W) (affineSmoothRing W 1) (affX W)))) := by
  change (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.map (homOfLE hV1).op
      ((smoothAffSecIso W 1).hom
          (IsLocalization.Away.invSelf (S := affineSmoothRing W 1) (affineJacobian W 1)) •
        (relativeDifferentialDerivation (smoothLocusStructureMap W)).d
          ((smoothAffSecIso W 1).hom
            (algebraMap (affineRing W) (affineSmoothRing W 1) (affX W)))) = _
  rw [PresheafOfModules.map_smul, ← relativeDifferentialDerivation_restrict]
  rfl

set_option maxHeartbeats 1600000 in
/-- `smoothChart_haff_rel_rhs` in the `val.presheaf.map` spelling. -/
private lemma smoothChart_haff_rel_rhs_presheaf (W : WeierstrassCurve R)
    {V : (smoothLocusScheme W).Opens}
    (hV1 : V ≤ smoothLocusCover W ⟨.affineOne⟩) :
    (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.presheaf.map (homOfLE hV1).op
        (smoothChartInvariantSection1 W) =
      sectionRestrict (smoothLocusScheme W) hV1
          ((smoothAffSecIso W 1).hom
            (IsLocalization.Away.invSelf (S := affineSmoothRing W 1) (affineJacobian W 1))) •
        (relativeDifferentialDerivation (smoothLocusStructureMap W)).d
          (sectionRestrict (smoothLocusScheme W) hV1
            ((smoothAffSecIso W 1).hom
              (algebraMap (affineRing W) (affineSmoothRing W 1) (affX W)))) :=
  smoothChart_haff_rel_rhs W hV1

set_option maxHeartbeats 1600000 in
private lemma smoothChart_haff_rel_eq (W : WeierstrassCurve R) {V : (smoothLocusScheme W).Opens}
    (hV0 : V ≤ smoothLocusCover W ⟨.affineZero⟩)
    (hV1 : V ≤ smoothLocusCover W ⟨.affineOne⟩) :
    -(sectionRestrict (smoothLocusScheme W) hV0
        ((smoothAffSecIso W 0).hom
          (IsLocalization.Away.invSelf (S := affineSmoothRing W 0) (affineJacobian W 0))) •
      (relativeDifferentialDerivation (smoothLocusStructureMap W)).d
        (sectionRestrict (smoothLocusScheme W) hV0
          ((smoothAffSecIso W 0).hom
            (algebraMap (affineRing W) (affineSmoothRing W 0) (affY W))))) =
      sectionRestrict (smoothLocusScheme W) hV1
          ((smoothAffSecIso W 1).hom
            (IsLocalization.Away.invSelf (S := affineSmoothRing W 1) (affineJacobian W 1))) •
        (relativeDifferentialDerivation (smoothLocusStructureMap W)).d
          (sectionRestrict (smoothLocusScheme W) hV1
            ((smoothAffSecIso W 1).hom
              (algebraMap (affineRing W) (affineSmoothRing W 1) (affX W)))) := by
  let X := smoothLocusScheme W
  let Ω := relativeDifferentialSheaf (smoothLocusStructureMap W)
  let d : Γ(X, V) → Γ(Ω, V) :=
    (relativeDifferentialDerivation (smoothLocusStructureMap W)).d (X := op V)
  let r0 := sectionRestrict X hV0
  let r1 := sectionRestrict X hV1
  let e0 := (smoothAffSecIso W 0).hom
  let e1 := (smoothAffSecIso W 1).hom
  let φ1 : affineRing W →+* Γ(X, V) :=
    (r1.comp e1.hom).comp (algebraMap (affineRing W) (affineSmoothRing W 1))
  let uX : Γ(X, V) := r0 (e0 (IsLocalization.Away.invSelf (S := affineSmoothRing W 0) (affineJacobian W 0)))
  let uY : Γ(X, V) := r1 (e1 (IsLocalization.Away.invSelf (S := affineSmoothRing W 1) (affineJacobian W 1)))
  have huX : φ1 (affineJacobian W 0) * uX = 1 := smoothChart_haff_uX W hV0 hV1
  have huY : φ1 (affineJacobian W 1) * uY = 1 := smoothChart_haff_uY W hV1
  have hdiff : φ1 (affineJacobian W 1) • d (φ1 (affY W)) +
      φ1 (affineJacobian W 0) • d (φ1 (affX W)) = 0 := smoothChart_haff_diff W hV1
  have hres : -(uX • d (φ1 (affY W))) = uY • d (φ1 (affX W)) :=
    smoothChart_haff_rel_alg huX huY hdiff
  have hy_eq : r0 (e0 (algebraMap (affineRing W) (affineSmoothRing W 0) (affY W))) = φ1 (affY W) :=
    smoothAff_projSec_agree W hV0 hV1 (affY W)
  exact (congrArg (fun z => -(uX • d z)) hy_eq).trans hres

set_option maxHeartbeats 1600000 in
private lemma smoothChart_hinf_diff (W : WeierstrassCurve R) {V : (smoothLocusScheme W).Opens}
    (hVinf : V ≤ smoothLocusCover W ⟨.infinity⟩) :
    let X := smoothLocusScheme W
    let r2 := sectionRestrict X hVinf
    let e2 := (smoothInfSecIso W).hom
    let φ2 : infinityEquationRing W →+* Γ(X, V) :=
      (r2.comp e2.hom).comp (algebraMap (infinityEquationRing W) (infinitySmoothRing W))
    let u : Γ(X, V) := φ2 (infinityEquationU W)
    let v : Γ(X, V) := φ2 (infinityEquationV W)
    let cR : R → Γ(X, V) := smoothChart_cR W (V := V)
    let fu : Γ(X, V) := 3 * u ^ 2 + 2 * cR W.a₂ * u * v + cR W.a₄ * v ^ 2 - cR W.a₁ * v
    let fv : Γ(X, V) := φ2 (infinityJacobian W)
    let d : Γ(X, V) → Γ(relativeDifferentialSheaf (smoothLocusStructureMap W), V) :=
      (relativeDifferentialDerivation (smoothLocusStructureMap W)).d (X := op V)
    fu • d u + fv • d v = 0 := by
  dsimp only
  let X := smoothLocusScheme W
  let d : Γ(X, V) → Γ(relativeDifferentialSheaf (smoothLocusStructureMap W), V) :=
    (relativeDifferentialDerivation (smoothLocusStructureMap W)).d (X := op V)
  let cR : R → Γ(X, V) := smoothChart_cR W (V := V)
  let r2 := sectionRestrict X hVinf
  let e2 := (smoothInfSecIso W).hom
  let φ2 : infinityEquationRing W →+* Γ(X, V) :=
    (r2.comp e2.hom).comp (algebraMap (infinityEquationRing W) (infinitySmoothRing W))
  let u : Γ(X, V) := φ2 (infinityEquationU W)
  let v : Γ(X, V) := φ2 (infinityEquationV W)
  let fv : Γ(X, V) := φ2 (infinityJacobian W)
  have hconst2 : ∀ r : R, φ2 (algebraMap R (infinityEquationRing W) r) = cR r := by
    intro r
    change r2 (e2 (algebraMap (infinityEquationRing W) (infinitySmoothRing W)
      (algebraMap R (infinityEquationRing W) r))) = cR r
    rw [← IsScalarTower.algebraMap_apply R (infinityEquationRing W), smoothInfSecIso_const W r]
    exact smoothChart_cR_res W hVinf r
  have h0 : u ^ 3 + cR W.a₂ * u ^ 2 * v + cR W.a₄ * u * v ^ 2 + cR W.a₆ * v ^ 3 -
      cR W.a₁ * u * v - cR W.a₃ * v ^ 2 - v = 0 := by
    have h := congrArg φ2 (infinityEquation_relation W)
    simp only [map_sub, map_add, map_mul, map_pow, map_zero, hconst2] at h
    exact h
  have hd0 := congrArg d h0
  dsimp only [d] at hd0
  rw [map_zero, map_sub, map_sub, map_sub, map_add, map_add, map_add,
    smoothChart_d_pow3,
    show cR W.a₂ * u ^ 2 * v = cR W.a₂ * (u ^ 2 * v) by ring,
    smoothChart_d_cmul, (relativeDifferentialDerivation (smoothLocusStructureMap W)).d_mul,
    smoothChart_d_pow2,
    show cR W.a₄ * u * v ^ 2 = cR W.a₄ * (u * v ^ 2) by ring,
    smoothChart_d_cmul, (relativeDifferentialDerivation (smoothLocusStructureMap W)).d_mul,
    smoothChart_d_pow2,
    smoothChart_d_cmul, smoothChart_d_pow3,
    show cR W.a₁ * u * v = cR W.a₁ * (u * v) by ring,
    smoothChart_d_cmul, (relativeDifferentialDerivation (smoothLocusStructureMap W)).d_mul,
    smoothChart_d_cmul, smoothChart_d_pow2] at hd0
  have hfv_def : fv = cR W.a₂ * u ^ 2 + 2 * cR W.a₄ * u * v + 3 * cR W.a₆ * v ^ 2 -
      cR W.a₁ * u - 2 * cR W.a₃ * v - 1 := by
    have h := congrArg φ2 (infinityJacobian_formula W)
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, hconst2] at h
    exact h
  change (3 * u ^ 2 + 2 * cR W.a₂ * u * v + cR W.a₄ * v ^ 2 - cR W.a₁ * v) • d u +
      fv • d v = 0
  rw [hfv_def]
  have hlhs : (3 * u ^ 2 + 2 * cR W.a₂ * u * v + cR W.a₄ * v ^ 2 - cR W.a₁ * v) • d u +
      (cR W.a₂ * u ^ 2 + 2 * cR W.a₄ * u * v + 3 * cR W.a₆ * v ^ 2 -
        cR W.a₁ * u - 2 * cR W.a₃ * v - 1) • d v =
      (3 * u ^ 2) • d u + cR W.a₂ • (u ^ 2 • d v + v • ((2 * u) • d u)) +
      cR W.a₄ • (u • ((2 * v) • d v) + v ^ 2 • d u) + cR W.a₆ • ((3 * v ^ 2) • d v) -
      cR W.a₁ • (u • d v + v • d u) - cR W.a₃ • ((2 * v) • d v) - d v := by
    have hcoeff_u : (3 * u ^ 2 + 2 * cR W.a₂ * u * v + cR W.a₄ * v ^ 2 - cR W.a₁ * v) • d u =
        (3 * u ^ 2) • d u + (cR W.a₂ * (v * (2 * u))) • d u + (cR W.a₄ * v ^ 2) • d u -
        (cR W.a₁ * v) • d u := by
      rw [← add_smul, ← add_smul, ← sub_smul]; congr 1; ring
    have hcoeff_v : (cR W.a₂ * u ^ 2 + 2 * cR W.a₄ * u * v + 3 * cR W.a₆ * v ^ 2 -
        cR W.a₁ * u - 2 * cR W.a₃ * v - 1) • d v =
        (cR W.a₂ * u ^ 2) • d v + (cR W.a₄ * (u * (2 * v))) • d v +
        (cR W.a₆ * (3 * v ^ 2)) • d v - (cR W.a₁ * u) • d v -
        (cR W.a₃ * (2 * v)) • d v - (1 : Γ(X, V)) • d v := by
      rw [← add_smul, ← add_smul, ← sub_smul, ← sub_smul, ← sub_smul]; congr 1; ring
    rw [hcoeff_u, hcoeff_v, show (1 : Γ(X, V)) • d v = d v from one_smul _ _]
    simp only [smul_add, smul_smul]
    abel
  rw [hlhs]
  exact hd0

set_option maxHeartbeats 3200000 in
private lemma smoothChart_hinf_zero (W : WeierstrassCurve R) {V : (smoothLocusScheme W).Opens}
    (hV0 : V ≤ smoothLocusCover W ⟨.affineZero⟩)
    (hVinf : V ≤ smoothLocusCover W ⟨.infinity⟩) :
    (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.map (homOfLE hV0).op
        (smoothChartInvariantSection0 W) =
      (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.map (homOfLE hVinf).op
        (smoothChartInvariantSectionInf W) := by
  let X := smoothLocusScheme W
  let Ω := relativeDifferentialSheaf (smoothLocusStructureMap W)
  let d : Γ(X, V) → Γ(Ω, V) :=
    (relativeDifferentialDerivation (smoothLocusStructureMap W)).d (X := op V)
  let cR : R → Γ(X, V) := smoothChart_cR W (V := V)
  let r0 := sectionRestrict X hV0
  let r2 := sectionRestrict X hVinf
  let e0 := (smoothAffSecIso W 0).hom
  let e2 := (smoothInfSecIso W).hom
  let φ0 : affineRing W →+* Γ(X, V) :=
    (r0.comp e0.hom).comp (algebraMap (affineRing W) (affineSmoothRing W 0))
  let φ2 : infinityEquationRing W →+* Γ(X, V) :=
    (r2.comp e2.hom).comp (algebraMap (infinityEquationRing W) (infinitySmoothRing W))
  let x : Γ(X, V) := φ0 (affX W)
  let y : Γ(X, V) := φ0 (affY W)
  let u : Γ(X, V) := φ2 (infinityEquationU W)
  let v : Γ(X, V) := φ2 (infinityEquationV W)
  let gX : Γ(X, V) := φ0 (affineJacobian W 0)
  let fv : Γ(X, V) := φ2 (infinityJacobian W)
  let uX : Γ(X, V) := r0 (e0 (IsLocalization.Away.invSelf (affineJacobian W 0)))
  let uV : Γ(X, V) := r2 (e2 (IsLocalization.Away.invSelf (infinityJacobian W)))
  obtain ⟨hxv, hyv⟩ := smooth_overlap_xyuv W 0 hV0 hVinf
  change x * v = u at hxv
  change y * v = 1 at hyv
  have hconst0 : ∀ r : R, φ0 (algebraMap R (affineRing W) r) = cR r := by
    intro r
    change r0 (e0 (algebraMap (affineRing W) (affineSmoothRing W 0)
      (algebraMap R (affineRing W) r))) = cR r
    rw [← IsScalarTower.algebraMap_apply R (affineRing W), smoothAffSecIso_const W 0 r]
    exact smoothChart_cR_res W hV0 r
  have hgX_def : gX = cR W.a₁ * y - (3 * x ^ 2 + 2 * cR W.a₂ * x + cR W.a₄) := by
    have h := congrArg φ0 (affineJacobian_zero W)
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, hconst0] at h
    simpa only [x, y, gX, affX, affY, affineEquationToRing_u, affineEquationToRing_v] using h
  have hfu_id : (3 * u ^ 2 + 2 * cR W.a₂ * u * v + cR W.a₄ * v ^ 2 - cR W.a₁ * v) =
      -(v ^ 2 * gX) := by
    rw [hgX_def]
    linear_combination
      -(3 * (x * v + u) + 2 * cR W.a₂ * v) * hxv + cR W.a₁ * v * hyv
  have hdv : d v = -(v ^ 2 • d y) := by
    have hd1 : d (y * v) = d 1 := congrArg d hyv
    dsimp only [d] at hd1
    rw [(relativeDifferentialDerivation (smoothLocusStructureMap W)).d_mul,
      (relativeDifferentialDerivation (smoothLocusStructureMap W)).d_one] at hd1
    have hmul := congrArg (v • ·) hd1
    rw [smul_zero, smul_add, smul_smul, smul_smul] at hmul
    have hvy : v * y = 1 := by rw [mul_comm, hyv]
    rw [hvy, one_smul, ← sq] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  have hinf_eq : (3 * u ^ 2 + 2 * cR W.a₂ * u * v + cR W.a₄ * v ^ 2 - cR W.a₁ * v) • d u +
      fv • d v = 0 := smoothChart_hinf_diff W hVinf
  rw [hfu_id, hdv, smul_neg, smul_smul, neg_smul] at hinf_eq
  have hdiv := congrArg (y ^ 2 • ·) hinf_eq
  rw [smul_zero, smul_add, smul_neg, smul_neg, smul_smul, smul_smul] at hdiv
  have hy2v2 : y ^ 2 * v ^ 2 = 1 := by rw [← mul_pow, hyv, one_pow]
  have h1 : y ^ 2 * (v ^ 2 * gX) = gX := by
    calc y ^ 2 * (v ^ 2 * gX) = (y ^ 2 * v ^ 2) * gX := by ring
      _ = gX := by rw [hy2v2, one_mul]
  have h2 : y ^ 2 * (fv * v ^ 2) = fv := by
    calc y ^ 2 * (fv * v ^ 2) = (y ^ 2 * v ^ 2) * fv := by ring
      _ = fv := by rw [hy2v2, one_mul]
  rw [h1, h2] at hdiv
  have huX : gX * uX = 1 := by
    change r0 (e0 (algebraMap (affineRing W) (affineSmoothRing W 0) (affineJacobian W 0))) *
      r0 (e0 (IsLocalization.Away.invSelf (affineJacobian W 0))) = 1
    rw [← map_mul, ← map_mul, IsLocalization.Away.mul_invSelf, map_one, map_one]
  have huV : fv * uV = 1 := by
    change r2 (e2 (algebraMap (infinityEquationRing W) (infinitySmoothRing W) (infinityJacobian W))) *
      r2 (e2 (IsLocalization.Away.invSelf (infinityJacobian W))) = 1
    rw [← map_mul, ← map_mul, IsLocalization.Away.mul_invSelf, map_one, map_one]
  have hmul := congrArg ((uX * uV) • ·) hdiv
  rw [smul_zero, smul_add, smul_neg, smul_neg, smul_smul, smul_smul] at hmul
  have h3 : uX * uV * gX = uV := by
    calc uX * uV * gX = uV * (gX * uX) := by ring
      _ = uV := by rw [huX, mul_one]
  have h4 : uX * uV * fv = uX := by
    calc uX * uV * fv = uX * (fv * uV) := by ring
      _ = uX := by rw [huV, mul_one]
  rw [h3, h4] at hmul
  have hres : (-uX) • d y = uV • d u := by
    rw [neg_smul]
    have h1 : -(uX • d y) = -(-(uV • d u)) := eq_neg_of_add_eq_zero_right hmul
    rw [neg_neg] at h1
    exact h1
  change Ω.val.map (homOfLE hV0).op (-((e0 (IsLocalization.Away.invSelf (affineJacobian W 0))) •
    (relativeDifferentialDerivation (smoothLocusStructureMap W)).d
      (e0 (algebraMap (affineRing W) (affineSmoothRing W 0) (affY W))))) =
    Ω.val.map (homOfLE hVinf).op ((e2 (IsLocalization.Away.invSelf (infinityJacobian W))) •
    (relativeDifferentialDerivation (smoothLocusStructureMap W)).d
      (e2 (algebraMap (infinityEquationRing W) (infinitySmoothRing W) (infinityEquationU W))))
  rw [map_neg, PresheafOfModules.map_smul, PresheafOfModules.map_smul]
  rw [← relativeDifferentialDerivation_restrict,
    ← relativeDifferentialDerivation_restrict]
  change -(uX • d y) = uV • d u
  rw [← neg_smul]
  exact hres

set_option maxHeartbeats 3200000 in
/-- `smoothChart_hinf_zero` in the `val.presheaf.map` spelling. -/
private lemma smoothChart_hinf_zero_presheaf (W : WeierstrassCurve R)
    {V : (smoothLocusScheme W).Opens}
    (hV0 : V ≤ smoothLocusCover W ⟨.affineZero⟩)
    (hVinf : V ≤ smoothLocusCover W ⟨.infinity⟩) :
    (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.presheaf.map (homOfLE hV0).op
        (smoothChartInvariantSection0 W) =
      (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.presheaf.map (homOfLE hVinf).op
        (smoothChartInvariantSectionInf W) :=
  smoothChart_hinf_zero W hV0 hVinf

set_option maxHeartbeats 1600000 in
private lemma smoothChart_hinf_one (W : WeierstrassCurve R) {V : (smoothLocusScheme W).Opens}
    (hV1 : V ≤ smoothLocusCover W ⟨.affineOne⟩)
    (hVinf : V ≤ smoothLocusCover W ⟨.infinity⟩) :
    (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.map (homOfLE hV1).op
        (smoothChartInvariantSection1 W) =
      (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.map (homOfLE hVinf).op
        (smoothChartInvariantSectionInf W) := by
  let X := smoothLocusScheme W
  let Ω := relativeDifferentialSheaf (smoothLocusStructureMap W)
  let d : Γ(X, V) → Γ(Ω, V) :=
    (relativeDifferentialDerivation (smoothLocusStructureMap W)).d (X := op V)
  let cR : R → Γ(X, V) := smoothChart_cR W (V := V)
  let r1 := sectionRestrict X hV1
  let r2 := sectionRestrict X hVinf
  let e1 := (smoothAffSecIso W 1).hom
  let e2 := (smoothInfSecIso W).hom
  let φ1 : affineRing W →+* Γ(X, V) :=
    (r1.comp e1.hom).comp (algebraMap (affineRing W) (affineSmoothRing W 1))
  let φ2 : infinityEquationRing W →+* Γ(X, V) :=
    (r2.comp e2.hom).comp (algebraMap (infinityEquationRing W) (infinitySmoothRing W))
  let x : Γ(X, V) := φ1 (affX W)
  let y : Γ(X, V) := φ1 (affY W)
  let u : Γ(X, V) := φ2 (infinityEquationU W)
  let v : Γ(X, V) := φ2 (infinityEquationV W)
  let fu : Γ(X, V) := 3 * u ^ 2 + 2 * cR W.a₂ * u * v + cR W.a₄ * v ^ 2 - cR W.a₁ * v
  let gY : Γ(X, V) := φ1 (affineJacobian W 1)
  let fv : Γ(X, V) := φ2 (infinityJacobian W)
  let uY : Γ(X, V) := r1 (e1 (IsLocalization.Away.invSelf (affineJacobian W 1)))
  let uV : Γ(X, V) := r2 (e2 (IsLocalization.Away.invSelf (infinityJacobian W)))
  obtain ⟨hxv, hyv⟩ := smooth_overlap_xyuv W 1 hV1 hVinf
  change x * v = u at hxv
  change y * v = 1 at hyv
  have hconst1 : ∀ r : R, φ1 (algebraMap R (affineRing W) r) = cR r := by
    intro r
    change r1 (e1 (algebraMap (affineRing W) (affineSmoothRing W 1)
      (algebraMap R (affineRing W) r))) = cR r
    rw [← IsScalarTower.algebraMap_apply R (affineRing W), smoothAffSecIso_const W 1 r]
    exact smoothChart_cR_res W hV1 r
  have hconst2 : ∀ r : R, φ2 (algebraMap R (infinityEquationRing W) r) = cR r := by
    intro r
    change r2 (e2 (algebraMap (infinityEquationRing W) (infinitySmoothRing W)
      (algebraMap R (infinityEquationRing W) r))) = cR r
    rw [← IsScalarTower.algebraMap_apply R (infinityEquationRing W), smoothInfSecIso_const W r]
    exact smoothChart_cR_res W hVinf r
  have hinf_eq : fu • d u + fv • d v = 0 := smoothChart_hinf_diff W hVinf
  have hdu : d u = x • d v + v • d x := by
    have h : d (x * v) = d u := congrArg d hxv
    dsimp only [d] at h
    rw [(relativeDifferentialDerivation (smoothLocusStructureMap W)).d_mul] at h
    exact h.symm
  have hfv_dv : fv • d v = -(fu • d u) := eq_neg_of_add_eq_zero_right hinf_eq
  have hstep : (v * fv + u * fu) • d u = (v ^ 2 * fv) • d x := by
    have h1 := congrArg ((v * fv) • ·) hdu
    rw [smul_add, smul_smul, smul_smul,
      show v * fv * x = u * fv by linear_combination fv * hxv,
      show v * fv * v = v ^ 2 * fv by ring,
      ← smul_smul u fv, hfv_dv, smul_neg, smul_smul] at h1
    rw [add_smul]
    exact eq_of_sub_eq_zero <| by
      calc (v * fv) • d u + (u * fu) • d u - (v ^ 2 * fv) • d x
          = (v * fv) • d u - (-(u * fu) • d u + (v ^ 2 * fv) • d x) := by
              simp only [neg_smul]; abel
        _ = 0 := sub_eq_zero.mpr (by simpa only [neg_smul] using h1)
  have heuler : v * fv + u * fu = v ^ 2 * gY := by
    have hrel2 : u ^ 3 + cR W.a₂ * u ^ 2 * v + cR W.a₄ * u * v ^ 2 + cR W.a₆ * v ^ 3 -
        cR W.a₁ * u * v - cR W.a₃ * v ^ 2 - v = 0 := by
      have h := congrArg φ2 (infinityEquation_relation W)
      simp only [map_sub, map_add, map_mul, map_pow, map_zero, hconst2] at h
      exact h
    have hfv_def : fv = cR W.a₂ * u ^ 2 + 2 * cR W.a₄ * u * v + 3 * cR W.a₆ * v ^ 2 -
        cR W.a₁ * u - 2 * cR W.a₃ * v - 1 := by
      have h := congrArg φ2 (infinityJacobian_formula W)
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, hconst2] at h
      exact h
    have hgY_def : gY = 2 * y + cR W.a₁ * x + cR W.a₃ := by
      have h := congrArg φ1 (affineJacobian_one W)
      simp only [map_add, map_mul, map_ofNat, hconst1] at h
      simpa only [x, y, gY, affX, affY, affineEquationToRing_u, affineEquationToRing_v] using h
    rw [hfv_def, hgY_def]
    linear_combination 3 * hrel2 - 2 * v * hyv - cR W.a₁ * v * hxv
  rw [heuler] at hstep
  have hdiv := congrArg (y ^ 2 • ·) hstep
  rw [smul_smul, smul_smul] at hdiv
  have hy2v2 : y ^ 2 * v ^ 2 = 1 := by rw [← mul_pow, hyv, one_pow]
  have h1 : y ^ 2 * (v ^ 2 * gY) = gY := by
    calc y ^ 2 * (v ^ 2 * gY) = (y ^ 2 * v ^ 2) * gY := by ring
      _ = gY := by rw [hy2v2, one_mul]
  have h2 : y ^ 2 * (v ^ 2 * fv) = fv := by
    calc y ^ 2 * (v ^ 2 * fv) = (y ^ 2 * v ^ 2) * fv := by ring
      _ = fv := by rw [hy2v2, one_mul]
  rw [h1, h2] at hdiv
  have huY : gY * uY = 1 := by
    change r1 (e1 (algebraMap (affineRing W) (affineSmoothRing W 1) (affineJacobian W 1))) *
      r1 (e1 (IsLocalization.Away.invSelf (affineJacobian W 1))) = 1
    rw [← map_mul, ← map_mul, IsLocalization.Away.mul_invSelf, map_one, map_one]
  have huV : fv * uV = 1 := by
    change r2 (e2 (algebraMap (infinityEquationRing W) (infinitySmoothRing W) (infinityJacobian W))) *
      r2 (e2 (IsLocalization.Away.invSelf (infinityJacobian W))) = 1
    rw [← map_mul, ← map_mul, IsLocalization.Away.mul_invSelf, map_one, map_one]
  have hmul := congrArg ((uY * uV) • ·) hdiv
  rw [smul_smul, smul_smul] at hmul
  have h3 : uY * uV * gY = uV := by
    calc uY * uV * gY = uV * (gY * uY) := by ring
      _ = uV := by rw [huY, mul_one]
  have h4 : uY * uV * fv = uY := by
    calc uY * uV * fv = uY * (fv * uV) := by ring
      _ = uY := by rw [huV, mul_one]
  rw [h3, h4] at hmul
  change Ω.val.map (homOfLE hV1).op ((e1 (IsLocalization.Away.invSelf (affineJacobian W 1))) •
    (relativeDifferentialDerivation (smoothLocusStructureMap W)).d
      (e1 (algebraMap (affineRing W) (affineSmoothRing W 1) (affX W)))) =
    Ω.val.map (homOfLE hVinf).op ((e2 (IsLocalization.Away.invSelf (infinityJacobian W))) •
    (relativeDifferentialDerivation (smoothLocusStructureMap W)).d
      (e2 (algebraMap (infinityEquationRing W) (infinitySmoothRing W) (infinityEquationU W))))
  rw [PresheafOfModules.map_smul, PresheafOfModules.map_smul]
  rw [← relativeDifferentialDerivation_restrict,
    ← relativeDifferentialDerivation_restrict]
  exact hmul.symm

set_option maxHeartbeats 1600000 in
/-- `smoothChart_hinf_one` in the `val.presheaf.map` spelling. -/
private lemma smoothChart_hinf_one_presheaf (W : WeierstrassCurve R)
    {V : (smoothLocusScheme W).Opens}
    (hV1 : V ≤ smoothLocusCover W ⟨.affineOne⟩)
    (hVinf : V ≤ smoothLocusCover W ⟨.infinity⟩) :
    (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.presheaf.map (homOfLE hV1).op
        (smoothChartInvariantSection1 W) =
      (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.presheaf.map (homOfLE hVinf).op
        (smoothChartInvariantSectionInf W) :=
  smoothChart_hinf_one W hV1 hVinf

set_option maxHeartbeats 1600000 in
/-- Pairwise compatibility of the invariant differential, stated on the underlying presheaf
`(…).val.presheaf` in the `val.presheaf.map (homOfLE _)` spelling, so that both sides are elements
of the *same* `Ab`-object `(…).val.presheaf.obj (op V)`.

The spelling matters here for more than bookkeeping: in the `PresheafOfModules.map` spelling the
two sides have types `(ModuleCat.restrictScalars (R.map f₀).hom).obj M` and
`(ModuleCat.restrictScalars (R.map f₁).hom).obj M`, with `f₀ = homOfLE hV0` and
`f₁ = homOfLE hV1` different ring maps into `Γ(X, V)`; deciding whether those two `restrictScalars`
objects have the same type is what made `isDefEq` diverge in this theorem, not the `map` bridge
(`PresheafOfModules.presheaf_map_apply_coe` holds by `rfl`). -/
private theorem smoothChartInvariantSection_pair (W : WeierstrassCurve R)
    (c₁ c₂ : RelativeCanonicalChartIdx.{u}) {V : (smoothLocusScheme W).Opens}
    (hV0 : V ≤ smoothLocusCover W c₁) (hV1 : V ≤ smoothLocusCover W c₂) :
    (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.presheaf.map (homOfLE hV0).op
        (smoothChartInvariantSection W c₁) =
      (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.presheaf.map (homOfLE hV1).op
        (smoothChartInvariantSection W c₂) := by
  match h1 : c₁.down, h2 : c₂.down with
  | .affineZero, .affineZero =>
    have hc : c₁ = c₂ := ULift.ext _ _ (h1.trans h2.symm)
    subst hc; rfl
  | .affineOne, .affineOne =>
    have hc : c₁ = c₂ := ULift.ext _ _ (h1.trans h2.symm)
    subst hc; rfl
  | .infinity, .infinity =>
    have hc : c₁ = c₂ := ULift.ext _ _ (h1.trans h2.symm)
    subst hc; rfl
  | .affineZero, .affineOne =>
    have hc1 : c₁ = ⟨.affineZero⟩ := ULift.ext _ _ h1
    have hc2 : c₂ = ⟨.affineOne⟩ := ULift.ext _ _ h2
    subst hc1 hc2
    exact (smoothChart_haff_rel_lhs_presheaf W hV0).trans
      ((smoothChart_haff_rel_eq W hV0 hV1).trans (smoothChart_haff_rel_rhs_presheaf W hV1).symm)
  | .affineOne, .affineZero =>
    have hc1 : c₁ = ⟨.affineOne⟩ := ULift.ext _ _ h1
    have hc2 : c₂ = ⟨.affineZero⟩ := ULift.ext _ _ h2
    subst hc1 hc2
    exact (smoothChart_haff_rel_rhs_presheaf W hV0).trans
      ((smoothChart_haff_rel_eq W hV1 hV0).symm.trans
        (smoothChart_haff_rel_lhs_presheaf W hV1).symm)
  | .affineZero, .infinity =>
    have hc1 : c₁ = ⟨.affineZero⟩ := ULift.ext _ _ h1
    have hc2 : c₂ = ⟨.infinity⟩ := ULift.ext _ _ h2
    subst hc1 hc2
    exact smoothChart_hinf_zero_presheaf W hV0 hV1
  | .infinity, .affineZero =>
    have hc1 : c₁ = ⟨.infinity⟩ := ULift.ext _ _ h1
    have hc2 : c₂ = ⟨.affineZero⟩ := ULift.ext _ _ h2
    subst hc1 hc2
    exact (smoothChart_hinf_zero_presheaf W hV1 hV0).symm
  | .affineOne, .infinity =>
    have hc1 : c₁ = ⟨.affineOne⟩ := ULift.ext _ _ h1
    have hc2 : c₂ = ⟨.infinity⟩ := ULift.ext _ _ h2
    subst hc1 hc2
    exact smoothChart_hinf_one_presheaf W hV0 hV1
  | .infinity, .affineOne =>
    have hc1 : c₁ = ⟨.infinity⟩ := ULift.ext _ _ h1
    have hc2 : c₂ = ⟨.affineOne⟩ := ULift.ext _ _ h2
    subst hc1 hc2
    exact (smoothChart_hinf_one_presheaf W hV1 hV0).symm

/-- **Compatibility of the invariant differential on all three pairwise overlaps**, proved
uniformly over every `CommRing R` (including characteristics `2` and `3`).

This is `smoothChartInvariantSection_pair` applied to `V := smoothLocusCover W c₁ ⊓
smoothLocusCover W c₂`; `TopCat.Presheaf.IsCompatible` spells the restriction morphisms
`Opens.infLELeft`/`Opens.infLERight` on the underlying presheaf
`(relativeDifferentialSheaf _).val.presheaf`, which are definitionally
`homOfLE (inf_le_left : _ ⊓ _ ≤ _)` / `homOfLE (inf_le_right : _ ⊓ _ ≤ _)`, and the two
`map` spellings agree by `PresheafOfModules.presheaf_map_apply_coe`. -/
theorem smoothChartInvariantSection_compatible (W : WeierstrassCurve R) :
    TopCat.Presheaf.IsCompatible (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.presheaf
      (smoothLocusCover W) (smoothChartInvariantSection W) :=
  fun c₁ c₂ => smoothChartInvariantSection_pair W c₁ c₂ inf_le_left inf_le_right

/-- **Global invariant differential** `ω ∈ Γ(X^sm, Ω_{X^sm / Spec R})`, glued from the three
smooth charts. -/
def weierstrassInvariantDiff (W : WeierstrassCurve R) :
    (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.obj (op ⊤) :=
  let Ω := relativeDifferentialSheaf (smoothLocusStructureMap W)
  Classical.choose
    ((TopCat.Sheaf.existsUnique_gluing' ⟨Ω.val.presheaf, Ω.isSheaf⟩
      (smoothLocusCover W) ⊤ (fun _ => homOfLE le_top) (smoothLocusCover_iSup W).ge
      (smoothChartInvariantSection W) (smoothChartInvariantSection_compatible W)).exists)

/-- Restricting `weierstrassInvariantDiff W` to each smooth chart recovers
`smoothChartInvariantSection W c`. -/
theorem weierstrassInvariantDiff_restrict (W : WeierstrassCurve R)
    (c : RelativeCanonicalChartIdx.{u}) :
    (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.map
        (homOfLE (le_top : smoothLocusCover W c ≤ ⊤)).op (weierstrassInvariantDiff W) =
      smoothChartInvariantSection W c := by
  let Ω := relativeDifferentialSheaf (smoothLocusStructureMap W)
  exact Classical.choose_spec
    ((TopCat.Sheaf.existsUnique_gluing' ⟨Ω.val.presheaf, Ω.isSheaf⟩
      (smoothLocusCover W) ⊤ (fun _ => homOfLE le_top) (smoothLocusCover_iSup W).ge
      (smoothChartInvariantSection W) (smoothChartInvariantSection_compatible W)).exists) c

/-- Global morphism `𝒪_{X^sm} ⟶ Ω_{X^sm / Spec R}` sending `1 ↦ ω`. -/
def weierstrassInvariantDiffHom (W : WeierstrassCurve R) :
    SheafOfModules.unit (smoothLocusScheme W).ringCatSheaf ⟶
      relativeDifferentialSheaf (smoothLocusStructureMap W) :=
  let X := smoothLocusScheme W
  let Ω := relativeDifferentialSheaf (smoothLocusStructureMap W)
  let ω := weierstrassInvariantDiff W
  let app (U : X.Opensᵒᵖ) :
      (SheafOfModules.unit X.ringCatSheaf).val.obj U ⟶ Ω.val.obj U :=
    let R_U := X.ringCatSheaf.obj.obj U
    let f : ((SheafOfModules.unit X.ringCatSheaf).val.obj U : Type u) →ₗ[R_U]
        (Ω.val.obj U : Type u) :=
      LinearMap.toSpanSingleton R_U (Ω.val.obj U : Type u)
        (Ω.val.map (homOfLE (le_top : U.unop ≤ ⊤)).op ω)
    ModuleCat.ofHom (X := (SheafOfModules.unit X.ringCatSheaf).val.obj U) (Y := Ω.val.obj U) f
  ⟨{ app := app
     naturality := fun {_ _} f => by
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       intro r
       change (X.ringCatSheaf.obj.map f r) • Ω.val.map (homOfLE le_top).op ω =
         (Ω.val.map f) (r • Ω.val.map (homOfLE le_top).op ω)
       rw [PresheafOfModules.map_smul]
       refine congrArg ((X.ringCatSheaf.obj.map f r) • ·) ?_
       rw [← PresheafOfModules.map_comp_apply]
       congr 1 }⟩

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private def kaehlerMapOfAlgEquiv {R S₀ S : Type u} [CommRing R] [CommRing S₀] [CommRing S]
    [Algebra R S₀] [Algebra R S] (e : S₀ ≃ₐ[R] S) :
    KaehlerDifferential R S₀ →ₛₗ[e.toRingHom] KaehlerDifferential R S :=
  letI : Algebra S₀ S := e.toRingHom.toAlgebra
  have : IsScalarTower R S₀ S := IsScalarTower.of_algebraMap_eq (fun r => (e.commutes r).symm)
  { toFun := KaehlerDifferential.map R R S₀ S
    map_add' := map_add _
    map_smul' := fun r x => _root_.map_smul (KaehlerDifferential.map R R S₀ S) r x }

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private lemma kaehlerMapOfAlgEquiv_D {R S₀ S : Type u} [CommRing R] [CommRing S₀] [CommRing S]
    [Algebra R S₀] [Algebra R S] (e : S₀ ≃ₐ[R] S) (a : S₀) :
    kaehlerMapOfAlgEquiv e (KaehlerDifferential.D R S₀ a) =
      KaehlerDifferential.D R S (e a) := by
  letI : Algebra S₀ S := e.toRingHom.toAlgebra
  have : IsScalarTower R S₀ S := IsScalarTower.of_algebraMap_eq (fun r => (e.commutes r).symm)
  exact KaehlerDifferential.map_D R R S₀ S a

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 1600000 in
/-- Transport `planeCurveSmooth_kaehlerEquiv` across an `R`-algebra equivalence
`A_eq ≃ₐ[R] A_chart` sending `mk (pderiv k P) ↦ f`, returning both the equivalence
`S ≃ₗ[S] KaehlerDifferential R S` and the exact image of `1`. -/
private theorem planeCurveSmooth_kaehlerEquiv_transport {A_chart : Type u} [CommRing A_chart]
    [Algebra R A_chart] (P : MvPolynomial (Fin 2) R) (k : Fin 2)
    (eA : (MvPolynomial (Fin 2) R ⧸ Ideal.span ({P} : Set (MvPolynomial (Fin 2) R))) ≃ₐ[R] A_chart)
    (f : A_chart)
    (hf : eA (Ideal.Quotient.mk _ (MvPolynomial.pderiv k P)) = f) :
    let S := Localization.Away f
    let coord : A_chart := eA (Ideal.Quotient.mk _ (MvPolynomial.X (if k = 1 then 0 else 1)))
    let u : S := if k = 1 then IsLocalization.Away.invSelf f else -IsLocalization.Away.invSelf f
    ∃ b : S ≃ₗ[S] KaehlerDifferential R S,
      b 1 = u • KaehlerDifferential.D R S (algebraMap A_chart S coord) := by
  let I : Ideal (MvPolynomial (Fin 2) R) := Ideal.span {P}
  let A_eq := MvPolynomial (Fin 2) R ⧸ I
  let f₀ : A_eq := Ideal.Quotient.mk I (MvPolynomial.pderiv k P)
  let S₀ := Localization.Away f₀
  let S := Localization.Away f
  have hunit_to : IsUnit (((IsScalarTower.toAlgHom R A_chart S).comp eA.toAlgHom) f₀) := by
    change IsUnit (algebraMap A_chart S (eA (Ideal.Quotient.mk _ (MvPolynomial.pderiv k P))))
    rw [hf]
    exact IsLocalization.Away.algebraMap_isUnit f
  have hunit_inv : IsUnit (((IsScalarTower.toAlgHom R A_eq S₀).comp eA.symm.toAlgHom) f) := by
    change IsUnit (algebraMap A_eq S₀ (eA.symm f))
    rw [show eA.symm f = f₀ from eA.symm_apply_eq.mpr hf.symm]
    exact IsLocalization.Away.algebraMap_isUnit f₀
  let toS : S₀ →ₐ[R] S :=
    IsLocalization.Away.liftAlgHom f₀
      (f := (IsScalarTower.toAlgHom R A_chart S).comp eA.toAlgHom) hunit_to
  let invS : S →ₐ[R] S₀ :=
    IsLocalization.Away.liftAlgHom f
      (f := (IsScalarTower.toAlgHom R A_eq S₀).comp eA.symm.toAlgHom) hunit_inv
  let eS : S₀ ≃ₐ[R] S := AlgEquiv.ofAlgHom toS invS
    (by
      apply IsLocalization.algHom_ext (Submonoid.powers f)
      ext a
      change toS (invS (algebraMap A_chart S a)) = algebraMap A_chart S a
      rw [show invS (algebraMap A_chart S a) = algebraMap A_eq S₀ (eA.symm a) from
        IsLocalization.Away.lift_eq f hunit_inv a]
      rw [show toS (algebraMap A_eq S₀ (eA.symm a)) = algebraMap A_chart S (eA (eA.symm a)) from
        IsLocalization.Away.lift_eq f₀ hunit_to (eA.symm a)]
      simp only [AlgEquiv.apply_symm_apply])
    (by
      apply IsLocalization.algHom_ext (Submonoid.powers f₀)
      ext a
      change invS (toS (algebraMap A_eq S₀ a)) = algebraMap A_eq S₀ a
      rw [show toS (algebraMap A_eq S₀ a) = algebraMap A_chart S (eA a) from
        IsLocalization.Away.lift_eq f₀ hunit_to a]
      rw [show invS (algebraMap A_chart S (eA a)) = algebraMap A_eq S₀ (eA.symm (eA a)) from
        IsLocalization.Away.lift_eq f hunit_inv (eA a)]
      simp only [AlgEquiv.symm_apply_apply])
  let e₀ : S₀ ≃ₗ[S₀] KaehlerDifferential R S₀ := planeCurveSmooth_kaehlerEquiv P k
  let eK : KaehlerDifferential R S₀ →ₛₗ[eS.toRingHom] KaehlerDifferential R S :=
    kaehlerMapOfAlgEquiv eS
  let eKinv : KaehlerDifferential R S →ₛₗ[eS.symm.toRingHom] KaehlerDifferential R S₀ :=
    kaehlerMapOfAlgEquiv eS.symm
  have hcompL : ∀ x : KaehlerDifferential R S₀, eKinv (eK x) = x := by
    let g : KaehlerDifferential R S₀ →ₗ[S₀] KaehlerDifferential R S₀ :=
      { toFun := fun x => eKinv (eK x)
        map_add' := fun x y => by simp only [map_add]
        map_smul' := fun r x => by
          dsimp only [RingHom.id_apply]
          rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]
          change eS.symm (eS r) • eKinv (eK x) = r • eKinv (eK x)
          rw [AlgEquiv.symm_apply_apply] }
    have heq : g = LinearMap.id := by
      apply (KaehlerDifferential.linearMapEquivDerivation R S₀).injective
      ext a
      change eKinv (eK (KaehlerDifferential.D R S₀ a)) = KaehlerDifferential.D R S₀ a
      rw [kaehlerMapOfAlgEquiv_D, kaehlerMapOfAlgEquiv_D, AlgEquiv.symm_apply_apply]
    exact fun x => LinearMap.congr_fun heq x
  have hcompR : ∀ x : KaehlerDifferential R S, eK (eKinv x) = x := by
    let g : KaehlerDifferential R S →ₗ[S] KaehlerDifferential R S :=
      { toFun := fun x => eK (eKinv x)
        map_add' := fun x y => by simp only [map_add]
        map_smul' := fun r x => by
          dsimp only [RingHom.id_apply]
          rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]
          change eS (eS.symm r) • eK (eKinv x) = r • eK (eKinv x)
          rw [AlgEquiv.apply_symm_apply] }
    have heq : g = LinearMap.id := by
      apply (KaehlerDifferential.linearMapEquivDerivation R S).injective
      ext a
      change eK (eKinv (KaehlerDifferential.D R S a)) = KaehlerDifferential.D R S a
      rw [kaehlerMapOfAlgEquiv_D, kaehlerMapOfAlgEquiv_D, AlgEquiv.apply_symm_apply]
    exact fun x => LinearMap.congr_fun heq x
  let b : S ≃ₗ[S] KaehlerDifferential R S :=
    { toFun := fun s => eK (e₀ (eS.symm s))
      map_add' := fun s t => by simp only [map_add]
      map_smul' := fun r s => by
        dsimp only [RingHom.id_apply, smul_eq_mul]
        rw [map_mul, ← smul_eq_mul, _root_.map_smul, LinearMap.map_smulₛₗ]
        change eS (eS.symm r) • eK (e₀ (eS.symm s)) = r • eK (e₀ (eS.symm s))
        rw [AlgEquiv.apply_symm_apply]
      invFun := fun α => eS (e₀.symm (eKinv α))
      left_inv := fun s => by
        dsimp only
        rw [hcompL, e₀.symm_apply_apply, eS.apply_symm_apply]
      right_inv := fun α => by
        dsimp only
        rw [eS.symm_apply_apply, e₀.apply_symm_apply, hcompR] }
  refine ⟨b, ?_⟩
  have hinv_map : eS (IsLocalization.Away.invSelf f₀) = IsLocalization.Away.invSelf f := by
    have hmul : algebraMap A_chart S f * eS (IsLocalization.Away.invSelf f₀) = 1 := by
      have hf' : eS (algebraMap A_eq S₀ f₀) = algebraMap A_chart S f := by
        change toS (algebraMap A_eq S₀ f₀) = _
        rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
        change algebraMap A_chart S (eA f₀) = _
        rw [hf]
      rw [← hf', ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    calc eS (IsLocalization.Away.invSelf f₀)
        = eS (IsLocalization.Away.invSelf f₀) * (algebraMap A_chart S f * IsLocalization.Away.invSelf f) := by
            rw [IsLocalization.Away.mul_invSelf, mul_one]
      _ = (algebraMap A_chart S f * eS (IsLocalization.Away.invSelf f₀)) * IsLocalization.Away.invSelf f := by
            ring
      _ = IsLocalization.Away.invSelf f := by rw [hmul, one_mul]
  have hcoord_map : ∀ j : Fin 2,
      eS (algebraMap A_eq S₀ (Ideal.Quotient.mk I (MvPolynomial.X j))) =
        algebraMap A_chart S (eA (Ideal.Quotient.mk I (MvPolynomial.X j))) := by
    intro j
    change toS (algebraMap A_eq S₀ (Ideal.Quotient.mk I (MvPolynomial.X j))) = _
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    rfl
  change eK (e₀ (eS.symm 1)) = _
  rw [map_one, planeCurveSmooth_kaehlerEquiv_one P k]
  split_ifs with hk
  · rw [LinearMap.map_smulₛₗ, kaehlerMapOfAlgEquiv_D]
    change eS (IsLocalization.Away.invSelf f₀) • KaehlerDifferential.D R S
      (eS (algebraMap A_eq S₀ (Ideal.Quotient.mk I (MvPolynomial.X (0 : Fin 2))))) = _
    rw [hinv_map, hcoord_map]
  · rw [map_neg, LinearMap.map_smulₛₗ, kaehlerMapOfAlgEquiv_D, neg_smul]
    change -(eS (IsLocalization.Away.invSelf f₀) • KaehlerDifferential.D R S
      (eS (algebraMap A_eq S₀ (Ideal.Quotient.mk I (MvPolynomial.X (1 : Fin 2)))))) = _
    rw [hinv_map, hcoord_map]

/-- Helper: given a chart `j : Spec S ⟶ smoothLocusScheme W` over `Spec R` with
`j ≫ smoothLocusStructureMap W = Spec.map σ` and an `S`-linear equivalence
`b : S ≃ₗ[S] KaehlerDifferential R S` sending `1` to the chart's invariant differential
section, the restriction of `weierstrassInvariantDiffHom W` along `j` is an isomorphism. -/
private theorem isIso_restrict_of_kaehlerEquiv {S : Type u} [CommRing S] [Algebra R S]
    {W : WeierstrassCurve R} (j : Spec (CommRingCat.of S) ⟶ smoothLocusScheme W)
    [IsOpenImmersion j]
    (hsq : j ≫ smoothLocusStructureMap W =
      Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ 𝟙 (Spec (CommRingCat.of R)))
    (b : S ≃ₗ[S] CommRingCat.KaehlerDifferential (CommRingCat.ofHom (algebraMap R S)))
    (hgen :
      ((Scheme.Modules.restrictUnitIso j).inv ≫
        (Scheme.Modules.restrictFunctor j).map (weierstrassInvariantDiffHom W) ≫
        (relativeDifferentialOpenSquareIso (smoothLocusStructureMap W) j
          (Spec.map (CommRingCat.ofHom (algebraMap R S))) (𝟙 _) hsq).hom ≫
        (relativeDifferentialAffineIso (CommRingCat.ofHom (algebraMap R S))).hom).val.app (op ⊤)
          (1 : Γ(Spec (CommRingCat.of S), ⊤)) =
      tilde.toOpen (CommRingCat.KaehlerDifferential (CommRingCat.ofHom (algebraMap R S))) ⊤ (b 1)) :
    IsIso ((Scheme.Modules.restrictFunctor j).map (weierstrassInvariantDiffHom W)) := by
  let σ : CommRingCat.of R ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap R S)
  let θ := (Scheme.Modules.restrictUnitIso j).inv ≫
    (Scheme.Modules.restrictFunctor j).map (weierstrassInvariantDiffHom W) ≫
    (relativeDifferentialOpenSquareIso (smoothLocusStructureMap W) j (Spec.map σ) (𝟙 _) hsq).hom ≫
    (relativeDifferentialAffineIso σ).hom
  let η : SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf ≅
      tilde (CommRingCat.KaehlerDifferential σ) :=
    (tildeSelf (R := CommRingCat.of S)).symm ≪≫
      (tilde.functor (CommRingCat.of S)).mapIso b.toModuleIso
  have hθ_eq : θ = η.hom := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    let RU := (Spec (CommRingCat.of S)).ringCatSheaf.obj.obj U
    let Rtop := (Spec (CommRingCat.of S)).ringCatSheaf.obj.obj (op ⊤)
    let r0 : RU := r
    let oneU : (SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf).val.obj U := (1 : RU)
    let oneTop : (SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf).val.obj (op ⊤) :=
      (1 : Rtop)
    have h1 : ∀ (φ : SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf ⟶
          tilde (CommRingCat.KaehlerDifferential σ)),
        φ.val.app U r =
          r0 • (tilde (CommRingCat.KaehlerDifferential σ)).val.map (homOfLE le_top).op
            (φ.val.app (op ⊤) oneTop) := by
      intro φ
      have hsm : r = r0 • oneU := (mul_one r0).symm
      have hnat := PresheafOfModules.naturality_apply φ.val (homOfLE (le_top : U.unop ≤ ⊤)).op oneTop
      have hone : (Spec (CommRingCat.of S)).ringCatSheaf.obj.map
          (homOfLE (le_top : U.unop ≤ ⊤)).op (1 : Rtop) = (1 : RU) :=
        map_one _
      calc φ.val.app U r
          = φ.val.app U (r0 • oneU) := congrArg _ hsm
        _ = r0 • φ.val.app U oneU := _root_.map_smul (φ.val.app U).hom r0 oneU
        _ = r0 • (tilde (CommRingCat.KaehlerDifferential σ)).val.map
              (homOfLE (le_top : U.unop ≤ ⊤)).op (φ.val.app (op ⊤) oneTop) := by
            rw [← hnat]
            exact congrArg (fun x => r0 • φ.val.app U x) hone.symm
    rw [h1 θ, h1 η.hom, hgen]
    have hη := ConcreteCategory.congr_hom
      (tilde.toOpen_map_app (R := CommRingCat.of S) b.toModuleIso.hom ⊤) (1 : S)
    have hη' : tilde.toOpen (CommRingCat.KaehlerDifferential σ) ⊤ (b 1) =
        η.hom.val.app (op ⊤) oneTop := by
      have h1top : tilde.toOpen (ModuleCat.of (CommRingCat.of S) S) ⊤ (1 : S) =
          (1 : Γ(Spec (CommRingCat.of S), ⊤)) := by
        change StructureSheaf.toOpenₗ (CommRingCat.of S) S ⊤ 1 = 1
        rw [StructureSheaf.toOpenₗ_eq_const]
        exact StructureSheaf.const_one ⊤
      rw [show oneTop = tilde.toOpen (ModuleCat.of (CommRingCat.of S) S) ⊤ (1 : S) from h1top.symm]
      exact hη.symm
    exact congrArg (fun x => r0 • (tilde (CommRingCat.KaehlerDifferential σ)).val.map (homOfLE le_top).op x)
      hη'
  haveI : IsIso θ := hθ_eq ▸ inferInstance
  haveI : IsIso ((Scheme.Modules.restrictFunctor j).map (weierstrassInvariantDiffHom W) ≫
      (relativeDifferentialOpenSquareIso (smoothLocusStructureMap W) j (Spec.map σ) (𝟙 _) hsq).hom ≫
      (relativeDifferentialAffineIso σ).hom) := by
    have heq : (Scheme.Modules.restrictUnitIso j).hom ≫ θ =
        (Scheme.Modules.restrictFunctor j).map (weierstrassInvariantDiffHom W) ≫
          (relativeDifferentialOpenSquareIso (smoothLocusStructureMap W) j (Spec.map σ) (𝟙 _) hsq).hom ≫
          (relativeDifferentialAffineIso σ).hom := by
      simp [θ, Category.assoc]
    exact heq ▸ inferInstance
  haveI : IsIso ((relativeDifferentialOpenSquareIso (smoothLocusStructureMap W) j
      (Spec.map σ) (𝟙 _) hsq).hom ≫ (relativeDifferentialAffineIso σ).hom) := inferInstance
  exact IsIso.of_isIso_comp_right _
    ((relativeDifferentialOpenSquareIso (smoothLocusStructureMap W) j
      (Spec.map σ) (𝟙 _) hsq).hom ≫ (relativeDifferentialAffineIso σ).hom)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Helper computing the image of `1` under the chart-restricted morphism on a chart `j`
whose invariant differential is `u • d(coord)`. -/
private theorem chart_gen_eq {S : Type u} [CommRing S] [Algebra R S]
    {W : WeierstrassCurve R} (c : RelativeCanonicalChartIdx.{u})
    (j : Spec (CommRingCat.of S) ⟶ smoothLocusScheme W) [IsOpenImmersion j]
    (hsq : j ≫ smoothLocusStructureMap W =
      Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ 𝟙 (Spec (CommRingCat.of R)))
    (eS : CommRingCat.of S ≅ Γ(smoothLocusScheme W, smoothLocusCover W c))
    (hrange : Set.range j = Set.range (smoothLocusCover W c).ι)
    (heS : eS = (Scheme.ΓSpecIso (CommRingCat.of S)).symm ≪≫
      topIsoOfSchemeIso (IsOpenImmersion.isoOfRangeEq j (smoothLocusCover W c).ι hrange).symm ≪≫
      (smoothLocusCover W c).topIso)
    (u coord : S)
    (hsec : smoothChartInvariantSection W c =
      (eS.hom u) • (relativeDifferentialDerivation (smoothLocusStructureMap W)).d (eS.hom coord)) :
    let σ := CommRingCat.ofHom (algebraMap R S)
    ((Scheme.Modules.restrictUnitIso j).inv ≫
      (Scheme.Modules.restrictFunctor j).map (weierstrassInvariantDiffHom W) ≫
      (relativeDifferentialOpenSquareIso (smoothLocusStructureMap W) j (Spec.map σ) (𝟙 _) hsq).hom ≫
      (relativeDifferentialAffineIso σ).hom).val.app (op ⊤)
        (1 : Γ(Spec (CommRingCat.of S), ⊤)) =
    tilde.toOpen (CommRingCat.KaehlerDifferential σ) ⊤
      (u • CommRingCat.KaehlerDifferential.d coord) := by
  let σ := CommRingCat.ofHom (algebraMap R S)
  let U := smoothLocusCover W c
  let isoJ := IsOpenImmersion.isoOfRangeEq j U.ι hrange
  have htop_eq : j ''ᵁ ⊤ = U := by
    ext p
    constructor
    · rintro ⟨x, _, rfl⟩
      have hx : j x ∈ Set.range (smoothLocusCover W c).ι := hrange ▸ ⟨x, rfl⟩
      rcases hx with ⟨q, hq⟩
      exact hq ▸ q.2
    · intro hp
      have hx : p ∈ Set.range j := hrange.symm ▸ ⟨⟨p, hp⟩, rfl⟩
      rcases hx with ⟨x, rfl⟩
      exact ⟨x, trivial, rfl⟩
  have happIso : ∀ s : S, (j.appIso ⊤).hom ((smoothLocusScheme W).presheaf.map
      (eqToHom htop_eq).op (eS.hom s)) =
      (Scheme.ΓSpecIso (CommRingCat.of S)).inv s := by
    intro s
    rw [heS]
    simp only [Iso.trans_hom, Iso.symm_hom, topIsoOfSchemeIso, CommRingCat.hom_comp, RingHom.comp_apply]
    have hcomp : U.topIso.hom ≫
        (smoothLocusScheme W).presheaf.map (eqToHom htop_eq).op ≫
        (j.appIso ⊤).hom = isoJ.hom.appTop := by
      have h1 : isoJ.hom ≫ U.ι = j := IsOpenImmersion.isoOfRangeEq_hom_fac j U.ι hrange
      have htop_le : (⊤ : (Spec (CommRingCat.of S)).Opens) ≤ j ⁻¹ᵁ U := fun x _ => by
        rw [← htop_eq]; exact ⟨x, trivial, rfl⟩
      have hj_hom : (smoothLocusScheme W).presheaf.map (eqToHom htop_eq).op ≫
          (j.appIso ⊤).hom = j.appLE U ⊤ htop_le := by
        rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
      rw [hj_hom]
      have hU_inv : U.topIso.inv = U.ι.appLE U ⊤ (fun p _ => p.2) := by
        rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]; rfl
      have hpair := Scheme.Hom.appLE_comp_appLE isoJ.hom U.ι U ⊤ ⊤
        (fun p _ => p.2) (fun _ _ => trivial)
      rw [show isoJ.hom.appLE ⊤ ⊤ (fun _ _ => trivial) = isoJ.hom.appTop by
            rw [Scheme.Hom.appLE, Scheme.Hom.appTop]
            exact (congrArg (isoJ.hom.app ⊤ ≫ ·)
              ((Spec (CommRingCat.of S)).presheaf.map_id _)).trans (Category.comp_id _)] at hpair
      have hcongr : ∀ {f g : Spec (CommRingCat.of S) ⟶ smoothLocusScheme W}
          (hfg : f = g) (hf : (⊤ : (Spec (CommRingCat.of S)).Opens) ≤ f ⁻¹ᵁ U),
          f.appLE U ⊤ hf = g.appLE U ⊤ (hfg ▸ hf) := by
        rintro f _ rfl _; rfl
      have hjeq : j.appLE U ⊤ htop_le = U.topIso.inv ≫ isoJ.hom.appTop :=
        (hcongr h1.symm htop_le).trans (hpair.symm.trans (by rw [← hU_inv]))
      rw [hjeq, Iso.hom_inv_id_assoc]
    have hstep := ConcreteCategory.congr_hom hcomp
      (isoJ.inv.appTop ((Scheme.ΓSpecIso (CommRingCat.of S)).inv s))
    have hinv : isoJ.hom.appTop (isoJ.inv.appTop ((Scheme.ΓSpecIso (CommRingCat.of S)).inv s)) =
        (Scheme.ΓSpecIso (CommRingCat.of S)).inv s := by
      change (isoJ.inv.appTop ≫ isoJ.hom.appTop) _ = _
      rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]; rfl
    exact hstep.trans hinv
  have h1 := weierstrassInvariantDiff_restrict W c
  rw [hsec] at h1
  have hω_top : (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.map
      (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op (weierstrassInvariantDiff W) =
      (smoothLocusScheme W).presheaf.map (eqToHom htop_eq).op (eS.hom u) •
        (relativeDifferentialDerivation (smoothLocusStructureMap W)).d
          ((smoothLocusScheme W).presheaf.map (eqToHom htop_eq).op (eS.hom coord)) := by
    have hres := congrArg ((relativeDifferentialSheaf (smoothLocusStructureMap W)).val.map
      (eqToHom htop_eq).op) h1
    rw [PresheafOfModules.map_smul] at hres
    change _ = (smoothLocusScheme W).presheaf.map (eqToHom htop_eq).op (eS.hom u) •
        (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.map (eqToHom htop_eq).op
          ((relativeDifferentialDerivation (smoothLocusStructureMap W)).d (eS.hom coord)) at hres
    rw [← relativeDifferentialDerivation_restrict] at hres
    have hcomp_ω : (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.map
        (eqToHom htop_eq).op
        ((relativeDifferentialSheaf (smoothLocusStructureMap W)).val.map
          (homOfLE (le_top : smoothLocusCover W c ≤ ⊤)).op (weierstrassInvariantDiff W)) =
        (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.map
          (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op (weierstrassInvariantDiff W) := by
      rw [← PresheafOfModules.map_comp_apply]
      congr 1
    exact hcomp_ω.symm.trans hres
  dsimp only
  let f1 := (relativeDifferentialOpenSquareIso (smoothLocusStructureMap W) j
    (Spec.map σ) (𝟙 _) hsq).hom.val.app (op ⊤)
  let f2 := (relativeDifferentialAffineIso σ).hom.val.app (op ⊤)
  have hlhs_eq : (((Scheme.Modules.restrictUnitIso j).inv ≫
        (Scheme.Modules.restrictFunctor j).map (weierstrassInvariantDiffHom W) ≫
        (relativeDifferentialOpenSquareIso (smoothLocusStructureMap W) j (Spec.map σ) (𝟙 _) hsq).hom ≫
        (relativeDifferentialAffineIso σ).hom).val.app (op ⊤))
        (1 : Γ(Spec (CommRingCat.of S), ⊤)) =
      f2 (f1 ((relativeDifferentialSheaf (smoothLocusStructureMap W)).val.map
        (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op (weierstrassInvariantDiff W))) := by
    have hunit1 : ((Scheme.Modules.restrictUnitIso j).inv.val.app (op ⊤))
        (1 : Γ(Spec (CommRingCat.of S), ⊤)) =
        (1 : Γ(smoothLocusScheme W, j ''ᵁ ⊤)) := by
      change (j.appIso ⊤).inv.hom (1 : Γ(Spec (CommRingCat.of S), ⊤)) = 1
      exact map_one _
    have hdiff1 : ((Scheme.Modules.restrictFunctor j).map (weierstrassInvariantDiffHom W)).val.app
        (op ⊤) (1 : Γ(smoothLocusScheme W, j ''ᵁ ⊤)) =
        (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.map
          (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op (weierstrassInvariantDiff W) := by
      change (1 : Γ(smoothLocusScheme W, j ''ᵁ ⊤)) •
        (relativeDifferentialSheaf (smoothLocusStructureMap W)).val.map
          (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op (weierstrassInvariantDiff W) = _
      exact one_smul _ _
    simp only [PresheafOfModules.comp_app, ModuleCat.comp_apply]
    exact congrArg f2 (congrArg f1 ((congrArg
      (((Scheme.Modules.restrictFunctor j).map (weierstrassInvariantDiffHom W)).val.app (op ⊤))
      hunit1).trans hdiff1))
  rw [hlhs_eq, hω_top]
  let a_u : Γ(smoothLocusScheme W, j ''ᵁ ⊤) :=
    (smoothLocusScheme W).presheaf.map (eqToHom htop_eq).op (eS.hom u)
  have hau : a_u = (j.appIso ⊤).inv ((Scheme.ΓSpecIso (CommRingCat.of S)).inv u) := by
    rw [← happIso u]
    exact (Iso.hom_inv_id_apply (j.appIso ⊤) a_u).symm
  have hsmul_f : f2 (f1 (a_u • (relativeDifferentialDerivation (smoothLocusStructureMap W)).d
      ((smoothLocusScheme W).presheaf.map (eqToHom htop_eq).op (eS.hom coord)))) =
      (Scheme.ΓSpecIso (CommRingCat.of S)).inv u •
        f2 (f1 ((relativeDifferentialDerivation (smoothLocusStructureMap W)).d
          ((smoothLocusScheme W).presheaf.map (eqToHom htop_eq).op (eS.hom coord)))) := by
    rw [hau]
    exact (congrArg f2 (f1.hom.map_smul ((Scheme.ΓSpecIso (CommRingCat.of S)).inv u) _)).trans
      (f2.hom.map_smul ((Scheme.ΓSpecIso (CommRingCat.of S)).inv u) _)
  rw [hsmul_f]
  change (Scheme.ΓSpecIso (CommRingCat.of S)).inv u •
      f2 ((relativeDifferentialOpenSquareIso (smoothLocusStructureMap W) j
        (Spec.map σ) (𝟙 _) hsq).hom.val.app (op ⊤)
        ((relativeDifferentialDerivation (smoothLocusStructureMap W)).d
          ((smoothLocusScheme W).presheaf.map (eqToHom htop_eq).op (eS.hom coord)))) = _
  rw [relativeDifferentialOpenSquareIso_hom_d, happIso coord]
  have hchart_d_top : ∀ {A B : CommRingCat.{u}} (τ : A ⟶ B) (c : B),
      (relativeDifferentialAffineIso τ).hom.val.app (op ⊤)
        ((relativeDifferentialDerivation (Spec.map τ)).d ((Scheme.ΓSpecIso B).inv c)) =
      tilde.toOpen (CommRingCat.KaehlerDifferential τ) ⊤
        (CommRingCat.KaehlerDifferential.d c) := by
    intro A B τ c
    have htop_basic : PrimeSpectrum.basicOpen (1 : B) = (⊤ : (Spec B).Opens) :=
      PrimeSpectrum.basicOpen_one
    have haff := relativeDifferentialAffineIso_hom_d τ (1 : B) c
    have hres_d := congrArg
      ((tilde (CommRingCat.KaehlerDifferential τ)).val.map (eqToHom htop_basic.symm).op) haff
    have hnat_l := PresheafOfModules.naturality_apply
      (relativeDifferentialAffineIso τ).hom.val (eqToHom htop_basic.symm).op
      ((relativeDifferentialDerivation (Spec.map τ)).d
        (algebraMap B Γ(Spec B, PrimeSpectrum.basicOpen (1 : B)) c))
    have hres_d := hnat_l.trans hres_d
    change (relativeDifferentialAffineIso τ).hom.val.app (op ⊤)
        ((relativeDifferentialSheaf (Spec.map τ)).val.map (eqToHom htop_basic.symm).op
          ((relativeDifferentialDerivation (Spec.map τ)).d
            (algebraMap B Γ(Spec B, PrimeSpectrum.basicOpen (1 : B)) c))) = _ at hres_d
    rw [← relativeDifferentialDerivation_restrict] at hres_d
    have hRHS : (tilde (CommRingCat.KaehlerDifferential τ)).val.map (eqToHom htop_basic.symm).op
        (tilde.toOpen (CommRingCat.KaehlerDifferential τ) (PrimeSpectrum.basicOpen (1 : B))
          (CommRingCat.KaehlerDifferential.d c)) =
        tilde.toOpen (CommRingCat.KaehlerDifferential τ) ⊤
          (CommRingCat.KaehlerDifferential.d c) :=
      ConcreteCategory.congr_hom
        (tilde.toOpen_res (CommRingCat.KaehlerDifferential τ) (PrimeSpectrum.basicOpen (1 : B)) ⊤
          (eqToHom htop_basic.symm)) _
    rw [hRHS] at hres_d
    have halg_eq : (Spec B).presheaf.map (eqToHom htop_basic.symm).op
        (algebraMap B Γ(Spec B, PrimeSpectrum.basicOpen (1 : B)) c) =
        (Scheme.ΓSpecIso B).inv c := rfl
    rw [halg_eq] at hres_d
    exact hres_d
  rw [hchart_d_top σ coord]
  have hsm := (tilde.toOpen (CommRingCat.KaehlerDifferential σ) ⊤).hom.map_smul u
    (CommRingCat.KaehlerDifferential.d (f := σ) coord)
  exact hsm.symm

/-- Helper `R`-algebra equivalence between the explicit two-variable quotient and `affineRing W`. -/
private def eAffEq (W : WeierstrassCurve R) :
    (MvPolynomial (Fin 2) R ⧸ Ideal.span ({affineEquation W} : Set (MvPolynomial (Fin 2) R))) ≃ₐ[R]
      affineRing W :=
  (Ideal.quotientEquivAlgOfEq R
    (show Ideal.span ({affineEquation W} : Set (MvPolynomial (Fin 2) R)) =
        Ideal.span (Set.range fun _ : Unit => affineEquation W) by simp [Set.range_const])).trans
    (affineEquationEquiv W)

private lemma eAffEq_pderiv (W : WeierstrassCurve R) (i : Fin 2) :
    eAffEq W (Ideal.Quotient.mk _ (MvPolynomial.pderiv i (affineEquation W))) =
      affineJacobian W i := by
  rw [affineJacobian_eq]
  have hcomp : (eAffEq W).toAlgHom.comp (Ideal.Quotient.mkₐ R _) =
      MvPolynomial.aeval ![W.affineX, W.affineY] := by
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j <;>
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.Quotient.mkₐ_eq_mk,
        eAffEq, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
        MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    · exact affineEquationToRing_u W
    · exact affineEquationToRing_v W
  exact AlgHom.congr_fun hcomp (MvPolynomial.pderiv i (affineEquation W))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private lemma isIso_restrict_of_rangeEq {X Y : Scheme.{u}} {M N : Scheme.Modules X}
    (φ : M ⟶ N) (j : Y ⟶ X) [IsOpenImmersion j] (U : X.Opens)
    (hrange : Set.range j = Set.range U.ι)
    (hiso : IsIso ((Scheme.Modules.restrictFunctor j).map φ)) :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map φ) := by
  let isoJ := IsOpenImmersion.isoOfRangeEq j U.ι hrange
  have hfac : isoJ.hom ≫ U.ι = j := IsOpenImmersion.isoOfRangeEq_hom_fac j U.ι hrange
  let e : Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.restrictFunctor isoJ.hom ≅
      Scheme.Modules.restrictFunctor j :=
    (Scheme.Modules.restrictFunctorComp isoJ.hom U.ι).symm ≪≫
      Scheme.Modules.restrictFunctorCongr hfac
  have hiso_hom : IsIso ((Scheme.Modules.restrictFunctor isoJ.hom).map
      ((Scheme.Modules.restrictFunctor U.ι).map φ)) :=
    (NatIso.isIso_map_iff e φ).mpr hiso
  let eId : Scheme.Modules.restrictFunctor U.ι ⋙
      (Scheme.Modules.restrictFunctor isoJ.hom ⋙ Scheme.Modules.restrictFunctor isoJ.inv) ≅
      Scheme.Modules.restrictFunctor U.ι :=
    Functor.isoWhiskerLeft _
        ((Scheme.Modules.restrictFunctorComp isoJ.inv isoJ.hom).symm ≪≫
          Scheme.Modules.restrictFunctorCongr isoJ.inv_hom_id ≪≫
          Scheme.Modules.restrictFunctorId) ≪≫
      Functor.rightUnitor _
  have hiso_inv : IsIso ((Scheme.Modules.restrictFunctor isoJ.inv).map
      ((Scheme.Modules.restrictFunctor isoJ.hom).map
        ((Scheme.Modules.restrictFunctor U.ι).map φ))) :=
    (Scheme.Modules.restrictFunctor isoJ.inv).map_isIso _
  exact (NatIso.isIso_map_iff eId φ).mp hiso_inv

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private lemma smoothLocusChartHom_sq_aff0 (W : WeierstrassCurve R) :
    (smoothLocusChartHom W .affineZero :
        Spec (CommRingCat.of (affineSmoothRing W 0)) ⟶ smoothLocusScheme W) ≫
      smoothLocusStructureMap W =
      Spec.map (CommRingCat.ofHom (algebraMap R (affineSmoothRing W 0))) ≫ 𝟙 _ := by
  dsimp only [smoothLocusChartHom, smoothLocusStructureMap]
  rw [Category.comp_id, ← Category.assoc, IsOpenImmersion.lift_fac,
    affineSmoothChart_structure]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private lemma smoothLocusChartHom_sq_aff1 (W : WeierstrassCurve R) :
    (smoothLocusChartHom W .affineOne :
        Spec (CommRingCat.of (affineSmoothRing W 1)) ⟶ smoothLocusScheme W) ≫
      smoothLocusStructureMap W =
      Spec.map (CommRingCat.ofHom (algebraMap R (affineSmoothRing W 1))) ≫ 𝟙 _ := by
  dsimp only [smoothLocusChartHom, smoothLocusStructureMap]
  rw [Category.comp_id, ← Category.assoc, IsOpenImmersion.lift_fac,
    affineSmoothChart_structure]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private lemma smoothLocusChartHom_sq_inf (W : WeierstrassCurve R) :
    (smoothLocusChartHom W .infinity :
        Spec (CommRingCat.of (infinitySmoothRing W)) ⟶ smoothLocusScheme W) ≫
      smoothLocusStructureMap W =
      Spec.map (CommRingCat.ofHom (algebraMap R (infinitySmoothRing W))) ≫ 𝟙 _ := by
  dsimp only [smoothLocusChartHom, smoothLocusStructureMap]
  rw [Category.comp_id, ← Category.assoc, IsOpenImmersion.lift_fac,
    infinitySmoothChart_structure]

private lemma kaehlerEquiv_cast {R S : Type u} [CommRing R] [CommRing S]
    (u x : S) (inst₁ inst₂ : Algebra R S)
    (h : ∀ r : R, (letI := inst₁; algebraMap R S r) = (letI := inst₂; algebraMap R S r))
    (b₀ : letI := inst₁; S ≃ₗ[S] KaehlerDifferential R S)
    (hb₀ : letI := inst₁; b₀ 1 = u • KaehlerDifferential.D R S x) :
    letI := inst₂
    ∃ b' : S ≃ₗ[S] KaehlerDifferential R S,
      b' 1 = u • KaehlerDifferential.D R S x := by
  have heq : inst₁ = inst₂ := Algebra.algebra_ext inst₁ inst₂ h
  subst heq
  exact ⟨b₀, hb₀⟩

private lemma kaehlerEquiv_toCommRingCat {R S : Type u} [CommRing R] [CommRing S]
    [inst : Algebra R S] (u x : S)
    (b : S ≃ₗ[S] KaehlerDifferential R S)
    (hb : b 1 = u • KaehlerDifferential.D R S x) :
    let σ := CommRingCat.ofHom (algebraMap R S)
    ∃ b' : S ≃ₗ[S] CommRingCat.KaehlerDifferential σ,
      b' 1 = u • CommRingCat.KaehlerDifferential.d (f := σ) x :=
  kaehlerEquiv_cast u x inst (CommRingCat.ofHom (algebraMap R S)).hom.toAlgebra
    (fun _ => rfl) b hb

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private lemma smoothChart_kaehler_aff0 (W : WeierstrassCurve R) :
    let S := affineSmoothRing W 0
    let j : Spec (CommRingCat.of S) ⟶ smoothLocusScheme W := smoothLocusChartHom W .affineZero
    letI : IsOpenImmersion j := smoothLocusChartHom_isOpenImmersion_aff0 W
    let σ := CommRingCat.ofHom (algebraMap R S)
    ∃ b : S ≃ₗ[S] CommRingCat.KaehlerDifferential σ,
      ((Scheme.Modules.restrictUnitIso j).inv ≫
        (Scheme.Modules.restrictFunctor j).map (weierstrassInvariantDiffHom W) ≫
        (relativeDifferentialOpenSquareIso (smoothLocusStructureMap W) j
          (Spec.map σ) (𝟙 _) (smoothLocusChartHom_sq_aff0 W)).hom ≫
        (relativeDifferentialAffineIso σ).hom).val.app (op ⊤)
          (1 : Γ(Spec (CommRingCat.of S), ⊤)) =
      tilde.toOpen (CommRingCat.KaehlerDifferential σ) ⊤ (b 1) := by
  let S := affineSmoothRing W 0
  let j : Spec (CommRingCat.of S) ⟶ smoothLocusScheme W := smoothLocusChartHom W .affineZero
  letI : IsOpenImmersion j := smoothLocusChartHom_isOpenImmersion_aff0 W
  have hsq : j ≫ smoothLocusStructureMap W =
      Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ 𝟙 _ :=
    smoothLocusChartHom_sq_aff0 W
  obtain ⟨b, hb⟩ := planeCurveSmooth_kaehlerEquiv_transport (affineEquation W) 0
    (eAffEq W) (affineJacobian W 0) (eAffEq_pderiv W 0)
  have hcoord0 : eAffEq W (Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2))) = affY W := by
    simp only [eAffEq, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk]
    rfl
  let u0 : Localization.Away (affineJacobian W 0) :=
    -IsLocalization.Away.invSelf (S := Localization.Away (affineJacobian W 0)) (affineJacobian W 0)
  have hb' : b 1 = u0 •
      KaehlerDifferential.D R (Localization.Away (affineJacobian W 0))
        (algebraMap (affineRing W) (Localization.Away (affineJacobian W 0)) (affY W)) := by
    rw [hb]
    simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, hcoord0, u0]
  obtain ⟨b', hb''⟩ := kaehlerEquiv_toCommRingCat (R := R)
    (S := Localization.Away (affineJacobian W 0)) u0
    (algebraMap (affineRing W) (Localization.Away (affineJacobian W 0)) (affY W)) b hb'
  have heS : smoothAffSecIso W 0 =
      (Scheme.ΓSpecIso (CommRingCat.of S)).symm ≪≫
        topIsoOfSchemeIso
          (IsOpenImmersion.isoOfRangeEq j (smoothLocusCover W ⟨.affineZero⟩).ι
            (smoothLocusChartHom_range_aff0 W)).symm ≪≫
        (smoothLocusCover W ⟨.affineZero⟩).topIso := by
    unfold smoothAffSecIso smoothAffChartIso; rfl
  have hsec : smoothChartInvariantSection W ⟨.affineZero⟩ =
      ((smoothAffSecIso W 0).hom u0) •
        (relativeDifferentialDerivation (smoothLocusStructureMap W)).d
          ((smoothAffSecIso W 0).hom (algebraMap (affineRing W) S (affY W))) := by
    change Neg.neg (((smoothAffSecIso W 0).hom
      (IsLocalization.Away.invSelf (affineJacobian W 0))) •
      (relativeDifferentialDerivation (smoothLocusStructureMap W)).d
        ((smoothAffSecIso W 0).hom (algebraMap (affineRing W) S (affY W)))) = _
    dsimp only [u0]
    rw [map_neg, neg_smul]
  refine ⟨b', (chart_gen_eq ⟨.affineZero⟩ j hsq (smoothAffSecIso W 0)
    (smoothLocusChartHom_range_aff0 W) heS u0
    (algebraMap (affineRing W) S (affY W)) hsec).trans ?_⟩
  exact congrArg (tilde.toOpen (CommRingCat.KaehlerDifferential
    (CommRingCat.ofHom (algebraMap R S))) ⊤) hb''.symm

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private lemma smoothChart_kaehler_aff1 (W : WeierstrassCurve R) :
    let S := affineSmoothRing W 1
    let j : Spec (CommRingCat.of S) ⟶ smoothLocusScheme W := smoothLocusChartHom W .affineOne
    letI : IsOpenImmersion j := smoothLocusChartHom_isOpenImmersion_aff1 W
    let σ := CommRingCat.ofHom (algebraMap R S)
    ∃ b : S ≃ₗ[S] CommRingCat.KaehlerDifferential σ,
      ((Scheme.Modules.restrictUnitIso j).inv ≫
        (Scheme.Modules.restrictFunctor j).map (weierstrassInvariantDiffHom W) ≫
        (relativeDifferentialOpenSquareIso (smoothLocusStructureMap W) j
          (Spec.map σ) (𝟙 _) (smoothLocusChartHom_sq_aff1 W)).hom ≫
        (relativeDifferentialAffineIso σ).hom).val.app (op ⊤)
          (1 : Γ(Spec (CommRingCat.of S), ⊤)) =
      tilde.toOpen (CommRingCat.KaehlerDifferential σ) ⊤ (b 1) := by
  let S := affineSmoothRing W 1
  let j : Spec (CommRingCat.of S) ⟶ smoothLocusScheme W := smoothLocusChartHom W .affineOne
  letI : IsOpenImmersion j := smoothLocusChartHom_isOpenImmersion_aff1 W
  have hsq : j ≫ smoothLocusStructureMap W =
      Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ 𝟙 _ :=
    smoothLocusChartHom_sq_aff1 W
  obtain ⟨b, hb⟩ := planeCurveSmooth_kaehlerEquiv_transport (affineEquation W) 1
    (eAffEq W) (affineJacobian W 1) (eAffEq_pderiv W 1)
  have hcoord1 : eAffEq W (Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2))) = affX W := by
    simp only [eAffEq, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk]
    rfl
  let u1 : Localization.Away (affineJacobian W 1) :=
    IsLocalization.Away.invSelf (S := Localization.Away (affineJacobian W 1)) (affineJacobian W 1)
  have hb' : b 1 = u1 •
      KaehlerDifferential.D R (Localization.Away (affineJacobian W 1))
        (algebraMap (affineRing W) (Localization.Away (affineJacobian W 1)) (affX W)) := by
    rw [hb]
    simp only [↓reduceIte, hcoord1, u1]
  obtain ⟨b', hb''⟩ := kaehlerEquiv_toCommRingCat (R := R)
    (S := Localization.Away (affineJacobian W 1)) u1
    (algebraMap (affineRing W) (Localization.Away (affineJacobian W 1)) (affX W)) b hb'
  have heS : smoothAffSecIso W 1 =
      (Scheme.ΓSpecIso (CommRingCat.of S)).symm ≪≫
        topIsoOfSchemeIso
          (IsOpenImmersion.isoOfRangeEq j (smoothLocusCover W ⟨.affineOne⟩).ι
            (smoothLocusChartHom_range_aff1 W)).symm ≪≫
        (smoothLocusCover W ⟨.affineOne⟩).topIso := by
    unfold smoothAffSecIso smoothAffChartIso; rfl
  have hsec : smoothChartInvariantSection W ⟨.affineOne⟩ =
      ((smoothAffSecIso W 1).hom u1) •
        (relativeDifferentialDerivation (smoothLocusStructureMap W)).d
          ((smoothAffSecIso W 1).hom (algebraMap (affineRing W) S (affX W))) := rfl
  refine ⟨b', (chart_gen_eq ⟨.affineOne⟩ j hsq (smoothAffSecIso W 1)
    (smoothLocusChartHom_range_aff1 W) heS u1
    (algebraMap (affineRing W) S (affX W)) hsec).trans ?_⟩
  exact congrArg (tilde.toOpen (CommRingCat.KaehlerDifferential
    (CommRingCat.ofHom (algebraMap R S))) ⊤) hb''.symm

private def smoothInfU (W : WeierstrassCurve R) : infinitySmoothRing W :=
  IsLocalization.Away.invSelf (S := Localization.Away (infinityJacobian W)) (infinityJacobian W)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private lemma smoothChart_kaehler_inf_data (W : WeierstrassCurve R) :
    let S := Localization.Away (infinityJacobian W)
    ∃ b : S ≃ₗ[S] KaehlerDifferential R S,
      b 1 = IsLocalization.Away.invSelf (S := S) (infinityJacobian W) •
        KaehlerDifferential.D R S
          (algebraMap (infinityEquationRing W) S (infinityEquationU W)) := by
  let S := Localization.Away (infinityJacobian W)
  let eInfEq : (MvPolynomial (Fin 2) R ⧸
        Ideal.span ({infinityEquation W} : Set (MvPolynomial (Fin 2) R))) ≃ₐ[R]
      infinityEquationRing W :=
    Ideal.quotientEquivAlgOfEq R
      (show Ideal.span ({infinityEquation W} : Set (MvPolynomial (Fin 2) R)) =
          Ideal.span (Set.range fun _ : Unit => infinityEquation W) by simp [Set.range_const])
  obtain ⟨b, hb⟩ := planeCurveSmooth_kaehlerEquiv_transport (infinityEquation W) 1
    eInfEq (infinityJacobian W) (by rw [infinityJacobian_eq]; simp [eInfEq])
  have hcoordInf : eInfEq (Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2))) =
      infinityEquationU W := by
    simp only [eInfEq, Ideal.quotientEquivAlgOfEq_mk, infinityEquationU]
  refine ⟨b, ?_⟩
  rw [hb]
  simp only [↓reduceIte, hcoordInf]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private lemma smoothChart_heS_inf (W : WeierstrassCurve R) :
    let S := infinitySmoothRing W
    let j : Spec (CommRingCat.of S) ⟶ smoothLocusScheme W := smoothLocusChartHom W .infinity
    letI : IsOpenImmersion j := smoothLocusChartHom_isOpenImmersion_inf W
    smoothInfSecIso W =
      (Scheme.ΓSpecIso (CommRingCat.of S)).symm ≪≫
        topIsoOfSchemeIso
          (IsOpenImmersion.isoOfRangeEq j (smoothLocusCover W ⟨.infinity⟩).ι
            (smoothLocusChartHom_range_inf W)).symm ≪≫
        (smoothLocusCover W ⟨.infinity⟩).topIso := by
  unfold smoothInfSecIso smoothInfChartIso; rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private lemma smoothChart_hsec_inf (W : WeierstrassCurve R) :
    let S := infinitySmoothRing W
    smoothChartInvariantSection W ⟨.infinity⟩ =
      ((smoothInfSecIso W).hom (smoothInfU W)) •
        (relativeDifferentialDerivation (smoothLocusStructureMap W)).d
          ((smoothInfSecIso W).hom (algebraMap (infinityEquationRing W) S
            (infinityEquationU W))) := rfl

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private lemma smoothChart_kaehler_inf_gen (W : WeierstrassCurve R) :
    let S := infinitySmoothRing W
    let j : Spec (CommRingCat.of S) ⟶ smoothLocusScheme W := smoothLocusChartHom W .infinity
    letI : IsOpenImmersion j := smoothLocusChartHom_isOpenImmersion_inf W
    let σ := CommRingCat.ofHom (algebraMap R S)
    ∃ b : S ≃ₗ[S] CommRingCat.KaehlerDifferential σ,
      ((Scheme.Modules.restrictUnitIso j).inv ≫
        (Scheme.Modules.restrictFunctor j).map (weierstrassInvariantDiffHom W) ≫
        (relativeDifferentialOpenSquareIso (smoothLocusStructureMap W) j
          (Spec.map σ) (𝟙 _) (smoothLocusChartHom_sq_inf W)).hom ≫
        (relativeDifferentialAffineIso σ).hom).val.app (op ⊤)
          (1 : Γ(Spec (CommRingCat.of S), ⊤)) =
      tilde.toOpen (CommRingCat.KaehlerDifferential σ) ⊤ (b 1) := by
  let S := infinitySmoothRing W
  let j : Spec (CommRingCat.of S) ⟶ smoothLocusScheme W := smoothLocusChartHom W .infinity
  letI : IsOpenImmersion j := smoothLocusChartHom_isOpenImmersion_inf W
  let σ := CommRingCat.ofHom (algebraMap R S)
  obtain ⟨b0, hb0⟩ := smoothChart_kaehler_inf_data W
  obtain ⟨b, hb⟩ := kaehlerEquiv_toCommRingCat (R := R)
    (S := Localization.Away (infinityJacobian W)) (smoothInfU W)
    (algebraMap (infinityEquationRing W) (Localization.Away (infinityJacobian W))
      (infinityEquationU W)) b0 hb0
  refine ⟨b, (chart_gen_eq ⟨.infinity⟩ j (smoothLocusChartHom_sq_inf W) (smoothInfSecIso W)
    (smoothLocusChartHom_range_inf W) (smoothChart_heS_inf W) (smoothInfU W)
    (algebraMap (infinityEquationRing W) S (infinityEquationU W))
    (smoothChart_hsec_inf W)).trans ?_⟩
  exact congrArg (tilde.toOpen (CommRingCat.KaehlerDifferential σ) ⊤) hb.symm

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private lemma smoothChart_isIso_aff0 (W : WeierstrassCurve R) :
    IsIso ((Scheme.Modules.restrictFunctor (smoothLocusCover W ⟨.affineZero⟩).ι).map
      (weierstrassInvariantDiffHom W)) := by
  letI : IsOpenImmersion (smoothLocusChartHom W .affineZero) :=
    smoothLocusChartHom_isOpenImmersion_aff0 W
  obtain ⟨b, hgen⟩ := smoothChart_kaehler_aff0 W
  exact isIso_restrict_of_rangeEq (weierstrassInvariantDiffHom W)
    (smoothLocusChartHom W .affineZero) (smoothLocusCover W ⟨.affineZero⟩)
    (smoothLocusChartHom_range_aff0 W)
    (isIso_restrict_of_kaehlerEquiv (smoothLocusChartHom W .affineZero)
      (smoothLocusChartHom_sq_aff0 W) b hgen)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private lemma smoothChart_isIso_aff1 (W : WeierstrassCurve R) :
    IsIso ((Scheme.Modules.restrictFunctor (smoothLocusCover W ⟨.affineOne⟩).ι).map
      (weierstrassInvariantDiffHom W)) := by
  letI : IsOpenImmersion (smoothLocusChartHom W .affineOne) :=
    smoothLocusChartHom_isOpenImmersion_aff1 W
  obtain ⟨b, hgen⟩ := smoothChart_kaehler_aff1 W
  exact isIso_restrict_of_rangeEq (weierstrassInvariantDiffHom W)
    (smoothLocusChartHom W .affineOne) (smoothLocusCover W ⟨.affineOne⟩)
    (smoothLocusChartHom_range_aff1 W)
    (isIso_restrict_of_kaehlerEquiv (smoothLocusChartHom W .affineOne)
      (smoothLocusChartHom_sq_aff1 W) b hgen)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private lemma smoothChart_isIso_inf (W : WeierstrassCurve R) :
    IsIso ((Scheme.Modules.restrictFunctor (smoothLocusCover W ⟨.infinity⟩).ι).map
      (weierstrassInvariantDiffHom W)) := by
  letI : IsOpenImmersion (smoothLocusChartHom W .infinity) :=
    smoothLocusChartHom_isOpenImmersion_inf W
  obtain ⟨b, hgen⟩ := smoothChart_kaehler_inf_gen W
  exact isIso_restrict_of_rangeEq (weierstrassInvariantDiffHom W)
    (smoothLocusChartHom W .infinity) (smoothLocusCover W ⟨.infinity⟩)
    (smoothLocusChartHom_range_inf W)
    (isIso_restrict_of_kaehlerEquiv (smoothLocusChartHom W .infinity)
      (smoothLocusChartHom_sq_inf W) b hgen)

/-- **Unconditional triviality of `Ω_{X^sm / Spec R}` on the smooth locus** over every
commutative ring `R` (including char 2, char 3, non-reduced bases, and singular fibers). -/
theorem weierstrass_smoothLocus_Omega_iso_unit (W : WeierstrassCurve R) :
    Nonempty (relativeDifferentialSheaf (smoothLocusStructureMap W) ≅
      SheafOfModules.unit (smoothLocusScheme W).ringCatSheaf) := by
  let φ := weierstrassInvariantDiffHom W
  have hU_iso : ∀ (c : RelativeCanonicalChartIdx.{u}),
      IsIso ((Scheme.Modules.restrictFunctor (smoothLocusCover W c).ι).map φ) := by
    intro c
    match h : c.down with
    | .affineZero =>
      have hc : c = ⟨.affineZero⟩ := ULift.ext _ _ h
      subst hc; exact smoothChart_isIso_aff0 W
    | .affineOne =>
      have hc : c = ⟨.affineOne⟩ := ULift.ext _ _ h
      subst hc; exact smoothChart_isIso_aff1 W
    | .infinity =>
      have hc : c = ⟨.infinity⟩ := ULift.ext _ _ h
      subst hc; exact smoothChart_isIso_inf W
  haveI : IsIso φ := Scheme.Modules.Pullback.OpenRestriction.isIso_of_local_restrict φ fun x => by
    have hx : x ∈ iSup (smoothLocusCover W) := by rw [smoothLocusCover_iSup W]; trivial
    obtain ⟨c, hxc⟩ := Opens.mem_iSup.mp hx
    exact ⟨smoothLocusCover W c, hxc, hU_iso c⟩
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
  have hfree : SheafOfModules.free (R := (smoothLocusScheme W).ringCatSheaf) PUnit.{u + 1} ≅
      SheafOfModules.unit (smoothLocusScheme W).ringCatSheaf :=
    CategoryTheory.Limits.coproductUniqueIso
      (fun _ : PUnit.{u + 1} => SheafOfModules.unit (smoothLocusScheme W).ringCatSheaf)
  exact isLocallyRankOne_of_iso (smoothLocusScheme W) (hfree ≪≫ e.symm)
    (trivialLineBundle (smoothLocusScheme W)).property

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
