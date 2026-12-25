import Mathlib
import BirkarProblem6.Core.DivisorRule
import BirkarProblem6.Core.FunctorialDivisorRulePoly
import BirkarProblem6.Rules.CartierDivisorRuleInstance
import BirkarProblem6.Rules.WeierstrassUnconditional
import BirkarProblem6.StringTheory.Weierstrass7Brane

/-!
# §8.7: Open Subfunctor A3 Closure, `(4, 6)` Non-Minimality, Upgraded Target Functor, and `𝔾_m` Scaling

Formalizes the tractable algebraic, topological, scheme-theoretic, and categorical core of
Section 8.7 (`subsec:open-a3-subfunctor`, lines 2145–2162) of the paper:

## What is proved unconditionally
1. **Open discriminant-nonvanishing subscheme `S_{Δ≠0} = D(Δ) ⊆ Spec ℤ[f, g]` & literal A3 closure:**
   - `weierstrassSmoothParamOpens` / `weierstrassSmoothParamSchemeA3` is an open subscheme of
     `weierstrassParamScheme = Spec ℤ[f, g]`, isomorphic to `Spec ℤ[f, g][1/Δ]`
     (`weierstrassSmoothParamIsoSpecAway`), nonempty (`weierstrassSmoothParamScheme_nonempty`),
     with closed complement `zeroLocus {Δ}` (`weierstrassDiscriminantZeroLocus_isClosed`).
   - A morphism `x : S ⟶ Spec ℤ[f, g]` factors through `weierstrassSmoothParamι` if and only if
     the pulled-back discriminant `Δ(f_S, g_S) ∈ Γ(S, ⊤)` is a unit
     (`factors_through_weierstrassSmoothParam_iff`), and this is automatically closed under
     **arbitrary** base change `g : T ⟶ S` (restoring the literal A3 quantifier on
     `yoneda.obj U` for any open `U ≤ weierstrassSmoothParamOpens`).
   - General open-subfunctor stability (`openSubfunctor_mem_iff`, `openSubfunctor_baseChange_closed`,
     `openSubfunctor_isReduced`, `openSubfunctor_isLocallyNoetherian`), plus unconditional
     `IsReduced` and `IsLocallyNoetherian` instances for `weierstrassParamScheme`,
     `weierstrassSmoothParamSchemeA3`, and every open subscheme `U ⊆ weierstrassParamScheme`.
   - The discriminant ideal sheaf `weierstrassDiscriminantIdealSheaf` pulls back to `⊤` on
     `weierstrassSmoothParamSchemeA3` (`weierstrassDiscriminantIdealSheaf_comap_smooth`).
2. **Zariski closedness of `(4, 6)` non-minimality loci (characteristic-free):**
   - For any commutative ring `R`, polynomials `f, g : Polynomial R`, and monic `h : Polynomial R`,
     `h ^ m ∣ f ∧ h ^ n ∣ g` is equivalent to the vanishing of the finitely many remainder
     coefficients of `f %ₘ h ^ m` and `g %ₘ h ^ n` (`dvd_pow_iff_modByMonic_coeff_lt`),
     defining a finitely generated ideal `nonMinimalMonicIdeal` compatible with arbitrary ring
     homomorphisms (`nonMinimalMonicIdeal_le_ker_iff`, `nonMinimalMonicIdeal_map`).
   - Its vanishing set `PrimeSpectrum.zeroLocus (nonMinimalIdeal46 f g c)` is Zariski-closed
     (and its complement is Zariski-open) for any fixed `c`, any finite family of monic factors
     (`isClosed_finite_nonMinimalLocus46`, `isOpen_finite_minimalLocus46`), and universally on the
     incidence space `Spec R[c]` (`nonMinimalIncidenceIdeal46`,
     `isClosed_nonMinimalIncidenceLocus46`, `nonMinimalIncidenceIdeal46_eval_map`).
   - If `h ^ 4 ∣ f` and `h ^ 6 ∣ g`, then `h ^ 12 ∣ weierstrassDiscriminant f g`
     (`pow_twelve_dvd_weierstrassDiscriminant_of_dvd_46`).
   - Under an explicit proper/closed projection map (`IsClosedMap π`), the projected non-minimal
     locus is closed and its complement is open (`isClosed_image_of_proper_projection`,
     `isOpen_minimal_complement_of_proper_projection`).
3. **`DivIso` / ideal-sheaf kernel equality, upgraded target functor `(X_S, D_S)` & groupoid A2:**
   - Any `CartierZeroDivisorIso` transports the kernel ideal sheaf `(zeroInclusion D.φ).ker`
     compatibly (`CartierZeroDivisorIso_ker_map`, `CartierZeroDivisorIso_ker_comap`), and on a
     fixed ambient family `p : X ⟶ S`, equality of kernel ideal sheaves is equivalent to the
     existence of a divisor isomorphism fixing `X` (`kerIdeal_eq_iff_iso_refl`).
   - Pullback of `CartierZeroDivisorObj` satisfies `(zeroInclusion (D.pullback g).φ).ker =
     (zeroInclusion D.φ).ker.comap (Limits.pullback.fst D.p g)` (`CartierZeroDivisorObj_ker_pullback`).
   - `strictIdealSheafRule` is a strict `Core.FunctorialDivisorRule` on `Scheme.{u}` with
     `Div S := S.IdealSheafData` (in `Type u`), instantiating `Core.moduli_morphism_exists_unique`
     directly (`strictIdealSheafRule_moduli_morphism`).
   - `targetSMMFunctorOfRule` and `upgradedPseudoRuleOfRule` upgrade any pseudofunctorial rule
     to a target functor keeping both the family `x` and the Mumford/isomorphism class `[D_S]`
     (rather than collapsing to scalar `discriminantParamScheme`), instantiated on
     `weierstrassSectionDiscriminantRuleFullNoInput` restricted to any open
     `U : weierstrassParamScheme.Opens` (`weierstrassOpenUpgradedRuleNoInput`).
   - `groupoidCoreNatTrans` yields the natural transformation on `(Core Base)ᵒᵖ`, and
     `FamilyDivisorGrpdRule` packages groupoid-level A2 isomorphism invariance and A3 base change,
     inducing a groupoid functor `toTargetFunctor S` and a natural transformation on isomorphism
     classes (`toTargetNatTrans_isoClasses`).
4. **`𝔾_m`-weighted scaling `(f, g) ↦ (u^4 f, u^6 g)` & `CoarseModuliSpace` instantiation:**
   - Re-exports `Δ(u^4 f, u^6 g) = u^12 Δ(f, g)` and ideal invariance for `IsUnit u`, and proves
     invariance of `PrimeSpectrum.zeroLocus {Δ}` and `PrimeSpectrum.basicOpen Δ`.
   - Constructs the scheme automorphism `gmScaleSpecAut u` of `Spec R[f, g]` for every unit
     `u : Rˣ`, proves it preserves `weierstrassSmoothOpensOver R`, and restricts it to an
     automorphism `gmScaleSmoothAut u` of the smooth open subscheme `D(Δ)`.
   - Instantiates `Core.pseudo_moduli_morphism_exists_unique` on the scalar-target open rule
     (`weierstrassOpenRuleNoInput_moduli_morphism`) and `Core.pseudo_moduli_morphism_exists_unique_ulift`
     on the upgraded `(x, [D_S])`-target open rule with explicit `CoarseModuliSpaceULift` inputs
     (`weierstrassOpenUpgradedRuleNoInput_moduli_morphism`, `OpenKltMinLocus.moduli_morphism`).

## Explicit remaining gaps (honestly represented as `structure`/`Prop` inputs, NOT proved here)
- **Openness of the klt / locally stable locus** (MMP openness) and **global Weierstrass minimality
  over a projective base `B`** are recorded as explicit open sets `kltOpens` and `minOpens` inside
  `OpenKltMinLocus`.
- **Properness (`IsClosedMap`) of `ℙ¹_S → S` / higher-dimensional base projections** needed to
  project out `c` from the closed incidence locus `Spec R[c]` is an explicit hypothesis of
  `isClosed_image_of_proper_projection`.
- **Reduced induced structure** is automatic here because `weierstrassParamScheme = Spec ℤ[f, g]`
  is already integral (hence reduced) and Noetherian; passing to `S_red` for an arbitrary
  non-reduced base is not needed or formalized here.
- **Existence of coarse moduli spaces** for `𝔉_ell^b` (weighted `𝔾_m`-quotient) and for
  `𝔖_{Ξ'}` (Birkar Moduli Theorem 1.14, finite type / separatedness) are explicit
  `CoarseModuliSpaceULift` inputs to `weierstrassOpenUpgradedRuleNoInput_moduli_morphism`.
- **Exact relation between `weierstrassDiscriminantUniv` and the non-scalar `π^* Δ` divisor**
  in `SecDiscPair`: on `U ≤ S_{Δ≠0}`, the base discriminant section `Δ_S` is a unit, so
  `I_Δ.comap (x ≫ U.ι) = ⊤` (empty zero locus over `U`), while `weierstrassOpenUpgradedRuleNoInput`
  still carries the full `SecDiscPair` object `(k, p, σ_S, Δ_S)` from
  `weierstrassSectionDiscriminantRuleFullNoInput` for compatibility with the family-level rule.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Rules

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Modules.Hom
open BirkarProblem6.Core
open BirkarProblem6.StringTheory
open WeierstrassCurve.Projective

universe u v w d e e'

/-! ## 1. Open Subscheme `S_{Δ≠0} = D(Δ) ⊆ Spec ℤ[f, g]` & Literal A3 Base-Change Closure -/

/-- The non-vanishing open subset `D(Δ) ⊆ Spec ℤ[f, g]` where `Δ(f, g) = 4 f³ + 27 g²`
does not vanish. -/
def weierstrassSmoothParamOpens : (weierstrassParamScheme.{u}).Opens :=
  PrimeSpectrum.basicOpen (R := weierstrassCoeffRing.{u}) weierstrassDiscriminantUniv.{u}

/-- The open subscheme `S_{Δ≠0} = D(Δ) ⊆ Spec ℤ[f, g]`. -/
abbrev weierstrassSmoothParamSchemeA3 : Scheme.{u} :=
  (weierstrassSmoothParamOpens.{u}).toScheme

/-- The canonical open immersion `ι : S_{Δ≠0} ↪ Spec ℤ[f, g]`. -/
abbrev weierstrassSmoothParamι :
    weierstrassSmoothParamSchemeA3.{u} ⟶ weierstrassParamScheme.{u} :=
  (weierstrassSmoothParamOpens.{u}).ι

/-- `weierstrassSmoothParamι` is an open immersion. -/
theorem weierstrassSmoothParam_isOpenImmersion :
    IsOpenImmersion weierstrassSmoothParamι.{u} :=
  inferInstance

/-- `S_{Δ≠0}` is Zariski-open in `Spec ℤ[f, g]`. -/
theorem weierstrassSmoothParamOpens_isOpen :
    IsOpen (weierstrassSmoothParamOpens.{u} : Set weierstrassParamScheme.{u}) :=
  (weierstrassSmoothParamOpens.{u}).isOpen

/-- The complement of `S_{Δ≠0}` in `Spec ℤ[f, g]` is the vanishing locus `V(Δ)`. -/
theorem weierstrassSmoothParamOpens_eq_zeroLocus_compl :
    (weierstrassSmoothParamOpens.{u} : Set weierstrassParamScheme.{u}) =
      (PrimeSpectrum.zeroLocus ({weierstrassDiscriminantUniv.{u}} :
        Set weierstrassCoeffRing.{u}))ᶜ :=
  PrimeSpectrum.basicOpen_eq_zeroLocus_compl weierstrassDiscriminantUniv.{u}

/-- The vanishing locus `V(Δ) ⊆ Spec ℤ[f, g]` is Zariski-closed. -/
theorem weierstrassDiscriminantZeroLocus_isClosed :
    IsClosed (PrimeSpectrum.zeroLocus ({weierstrassDiscriminantUniv.{u}} :
      Set weierstrassCoeffRing.{u})) :=
  PrimeSpectrum.isClosed_zeroLocus _

/-- The canonical isomorphism `S_{Δ≠0} ≅ Spec ℤ[f, g][1/Δ]`. -/
def weierstrassSmoothParamIsoSpecAway :
    weierstrassSmoothParamSchemeA3.{u} ≅
      Spec (CommRingCat.of (Localization.Away weierstrassDiscriminantUniv.{u})) :=
  basicOpenIsoSpecAway (R := CommRingCat.of weierstrassCoeffRing.{u})
    weierstrassDiscriminantUniv.{u}

/-- Compatibility of `weierstrassSmoothParamIsoSpecAway` with `weierstrassSmoothParamι`
and `Spec.map (algebraMap ℤ[f, g] ℤ[f, g][1/Δ])`. -/
@[reassoc (attr := simp)]
theorem weierstrassSmoothParamIsoSpecAway_hom_SpecMap :
    (weierstrassSmoothParamIsoSpecAway.{u}).hom ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap weierstrassCoeffRing.{u}
          (Localization.Away weierstrassDiscriminantUniv.{u}))) =
    weierstrassSmoothParamι.{u} :=
  basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of weierstrassCoeffRing.{u})
    weierstrassDiscriminantUniv.{u}

/-- `S_{Δ≠0}` is a nonempty open subset (since `ℤ[f, g]` is a domain and `Δ(1, 1) = 31 ≠ 0`). -/
theorem weierstrassSmoothParamOpens_ne_bot :
    weierstrassSmoothParamOpens.{u} ≠ ⊥ := by
  intro h
  have hnil : IsNilpotent weierstrassDiscriminantUniv.{u} :=
    (PrimeSpectrum.basicOpen_eq_bot_iff weierstrassDiscriminantUniv.{u}).mp h
  have : IsDomain ZUniv.{u} := (ULift.ringEquiv (R := ℤ)).toMulEquiv.isDomain ℤ
  have : IsDomain weierstrassCoeffRing.{u} := inferInstance
  exact weierstrassDiscriminantUniv_isSMulRegular.{u}.2.2.1 hnil.eq_zero

/-- `S_{Δ≠0}` is a nonempty scheme. -/
theorem weierstrassSmoothParamScheme_nonempty :
    Nonempty weierstrassSmoothParamSchemeA3.{u} := by
  rw [Scheme.Opens.nonempty_iff]
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  exact weierstrassSmoothParamOpens_ne_bot.{u} (TopologicalSpace.Opens.ext h)

/-- The universal discriminant global section `Δ ∈ Γ(Spec ℤ[f, g], ⊤)`. -/
def weierstrassDiscriminantGlobalSection : Γ(weierstrassParamScheme.{u}, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of weierstrassCoeffRing.{u})).inv
    weierstrassDiscriminantUniv.{u}

/-- The pulled-back discriminant section `Δ(f_S, g_S) ∈ Γ(S, ⊤)` associated to any
`S`-point `x : S ⟶ Spec ℤ[f, g]`. -/
def pulledBackDiscriminant {S : Scheme.{u}} (x : S ⟶ weierstrassParamScheme.{u}) :
    Γ(S, ⊤) :=
  x.appTop weierstrassDiscriminantGlobalSection.{u}

/-- `pulledBackDiscriminant` is natural under arbitrary base change `g : T ⟶ S`. -/
theorem pulledBackDiscriminant_comp {S T : Scheme.{u}}
    (g : T ⟶ S) (x : S ⟶ weierstrassParamScheme.{u}) :
    pulledBackDiscriminant (g ≫ x) = g.appTop (pulledBackDiscriminant x) := by
  simp only [pulledBackDiscriminant, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- The pulled-back discriminant section on `S_{Δ≠0}` itself is a unit (via
`weierstrassSmoothParamIsoSpecAway` and `IsLocalization.Away.algebraMap_isUnit`). -/
theorem weierstrassDiscriminant_isUnit_on_smoothParam :
    IsUnit (pulledBackDiscriminant weierstrassSmoothParamι.{u}) := by
  rw [← weierstrassSmoothParamIsoSpecAway_hom_SpecMap.{u}, pulledBackDiscriminant_comp]
  let R : CommRingCat.{u} := CommRingCat.of weierstrassCoeffRing.{u}
  let A : CommRingCat.{u} :=
    CommRingCat.of (Localization.Away weierstrassDiscriminantUniv.{u})
  let α : R ⟶ A :=
    CommRingCat.ofHom (algebraMap weierstrassCoeffRing.{u}
      (Localization.Away weierstrassDiscriminantUniv.{u}))
  have hnat :
      (Spec.map α).appTop ((Scheme.ΓSpecIso R).inv weierstrassDiscriminantUniv.{u}) =
        (Scheme.ΓSpecIso A).inv (α weierstrassDiscriminantUniv.{u}) := by
    have h := congrArg (fun φ : R ⟶ Γ(Spec A, ⊤) => φ weierstrassDiscriminantUniv.{u})
      (Scheme.ΓSpecIso_inv_naturality α).symm
    simpa only [CommRingCat.comp_apply] using h
  have hunitA : IsUnit (α weierstrassDiscriminantUniv.{u}) :=
    IsLocalization.Away.algebraMap_isUnit weierstrassDiscriminantUniv.{u}
  have hunitSpec : IsUnit ((Spec.map α).appTop weierstrassDiscriminantGlobalSection.{u}) := by
    change IsUnit ((Spec.map α).appTop ((Scheme.ΓSpecIso R).inv weierstrassDiscriminantUniv.{u}))
    rw [hnat]
    exact IsUnit.map (Scheme.ΓSpecIso A).inv.hom hunitA
  exact IsUnit.map (weierstrassSmoothParamIsoSpecAway.{u}).hom.appTop.hom hunitSpec

/-- For any scheme `S` and any `S`-point `x : S ⟶ S_{Δ≠0}`, the pulled-back discriminant
`Δ(f_S, g_S) ∈ Γ(S, ⊤)` is a unit. -/
theorem isUnit_pulledBackDiscriminant_of_smooth {S : Scheme.{u}}
    (x : S ⟶ weierstrassSmoothParamSchemeA3.{u}) :
    IsUnit (pulledBackDiscriminant (x ≫ weierstrassSmoothParamι.{u})) := by
  rw [pulledBackDiscriminant_comp]
  exact IsUnit.map x.appTop.hom weierstrassDiscriminant_isUnit_on_smoothParam.{u}

/-- **Exact characterization of `S_{Δ≠0}`**: a morphism `x : S ⟶ Spec ℤ[f, g]` factors
through `weierstrassSmoothParamι : S_{Δ≠0} ↪ Spec ℤ[f, g]` if and only if the pulled-back
discriminant `Δ(f_S, g_S) ∈ Γ(S, ⊤)` is a unit. -/
theorem factors_through_weierstrassSmoothParam_iff {S : Scheme.{u}}
    (x : S ⟶ weierstrassParamScheme.{u}) :
    (∃ y : S ⟶ weierstrassSmoothParamSchemeA3.{u}, y ≫ weierstrassSmoothParamι.{u} = x) ↔
      IsUnit (pulledBackDiscriminant x) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact isUnit_pulledBackDiscriminant_of_smooth y
  · intro hunit
    have hpre : x ⁻¹ᵁ weierstrassSmoothParamOpens.{u} = ⊤ := by
      have haff : (weierstrassParamScheme.{u}).basicOpen weierstrassDiscriminantGlobalSection.{u} =
          weierstrassSmoothParamOpens.{u} :=
        basicOpen_eq_of_affine (R := CommRingCat.of weierstrassCoeffRing.{u})
          weierstrassDiscriminantUniv.{u}
      rw [← haff, Scheme.preimage_basicOpen_top]
      exact S.basicOpen_of_isUnit hunit
    have hrange : Set.range x ⊆ Set.range weierstrassSmoothParamι.{u} := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨s, rfl⟩
      have hs : s ∈ x ⁻¹ᵁ weierstrassSmoothParamOpens.{u} := by
        rw [hpre]
        trivial
      exact hs
    exact ⟨IsOpenImmersion.lift weierstrassSmoothParamι.{u} x hrange,
      IsOpenImmersion.lift_fac weierstrassSmoothParamι.{u} x hrange⟩

/-- The inclusion of the open subfunctor `yoneda.obj U.toScheme ⟶ yoneda.obj X`. -/
def openSubfunctorInclusion {X : Scheme.{u}} (U : X.Opens) :
    yoneda.obj U.toScheme ⟶ yoneda.obj X :=
  yoneda.map U.ι

/-- On every test scheme `S`, `openSubfunctorInclusion U` is injective (since `U.ι` is a
monomorphism). -/
theorem openSubfunctorInclusion_app_injective {X : Scheme.{u}} (U : X.Opens) (S : Scheme.{u}) :
    Function.Injective ((openSubfunctorInclusion U).app (op S)) := by
  intro y₁ y₂ h
  have h' : y₁ ≫ U.ι = y₂ ≫ U.ι := h
  exact (cancel_mono U.ι).mp h'

/-- A morphism `x : S ⟶ X` lies in the image of the open subfunctor `yoneda.obj U.toScheme`
if and only if its set-theoretic range is contained in `U`. -/
theorem openSubfunctor_mem_iff {X S : Scheme.{u}} (U : X.Opens) (x : S ⟶ X) :
    (∃ y : S ⟶ U.toScheme, y ≫ U.ι = x) ↔ Set.range x ⊆ (U : Set X) := by
  constructor
  · rintro ⟨y, rfl⟩
    rintro _ ⟨s, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact (Scheme.Opens.range_ι U).subset ⟨y s, rfl⟩
  · intro hrange
    have hrange' : Set.range x ⊆ Set.range U.ι := by
      rwa [Scheme.Opens.range_ι]
    exact ⟨IsOpenImmersion.lift U.ι x hrange', IsOpenImmersion.lift_fac U.ι x hrange'⟩

/-- **Literal A3 base-change closure for open subfunctors**: membership in
`yoneda.obj U.toScheme` is preserved under arbitrary base change `g : T ⟶ S`. -/
theorem openSubfunctor_baseChange_closed {X S T : Scheme.{u}} (U : X.Opens)
    (g : T ⟶ S) (x : S ⟶ X)
    (hx : ∃ y : S ⟶ U.toScheme, y ≫ U.ι = x) :
    ∃ y : T ⟶ U.toScheme, y ≫ U.ι = g ≫ x := by
  rw [openSubfunctor_mem_iff] at hx ⊢
  rintro _ ⟨t, rfl⟩
  exact hx ⟨g t, rfl⟩

/-- Every open subscheme of a reduced scheme is reduced. -/
theorem openSubfunctor_isReduced {X : Scheme.{u}} (U : X.Opens) [IsReduced X] :
    IsReduced U.toScheme :=
  inferInstance

/-- Every open subscheme of a locally Noetherian scheme is locally Noetherian. -/
theorem openSubfunctor_isLocallyNoetherian {X : Scheme.{u}} (U : X.Opens) [IsLocallyNoetherian X] :
    IsLocallyNoetherian U.toScheme :=
  inferInstance

/-- `weierstrassParamScheme = Spec ℤ[f, g]` is reduced (since `ℤ[f, g]` is an integral domain). -/
theorem weierstrassParamScheme_isReduced :
    IsReduced weierstrassParamScheme.{u} := by
  have : IsDomain ZUniv.{u} := (ULift.ringEquiv (R := ℤ)).toMulEquiv.isDomain ℤ
  have : IsDomain weierstrassCoeffRing.{u} := inferInstance
  have : _root_.IsReduced (CommRingCat.of weierstrassCoeffRing.{u}) :=
    show _root_.IsReduced weierstrassCoeffRing.{u} from inferInstance
  infer_instance

/-- `weierstrassParamScheme = Spec ℤ[f, g]` is locally Noetherian (since `ℤ[f, g]` is Noetherian
by Hilbert's basis theorem). -/
theorem weierstrassParamScheme_isLocallyNoetherian :
    IsLocallyNoetherian weierstrassParamScheme.{u} := by
  have : IsNoetherianRing ZUniv.{u} :=
    isNoetherianRing_of_ringEquiv ℤ (ULift.ringEquiv (R := ℤ)).symm
  have : IsNoetherianRing (CommRingCat.of weierstrassCoeffRing.{u}) :=
    show IsNoetherianRing (MvPolynomial (Fin 2) ZUniv.{u}) from inferInstance
  infer_instance

/-- Every open subscheme `U ⊆ Spec ℤ[f, g]` is reduced. -/
theorem weierstrassOpenSubscheme_isReduced (U : (weierstrassParamScheme.{u}).Opens) :
    IsReduced U.toScheme := by
  have : IsReduced weierstrassParamScheme.{u} := weierstrassParamScheme_isReduced.{u}
  infer_instance

/-- Every open subscheme `U ⊆ Spec ℤ[f, g]` is locally Noetherian. -/
theorem weierstrassOpenSubscheme_isLocallyNoetherian (U : (weierstrassParamScheme.{u}).Opens) :
    IsLocallyNoetherian U.toScheme := by
  have : IsLocallyNoetherian weierstrassParamScheme.{u} :=
    weierstrassParamScheme_isLocallyNoetherian.{u}
  infer_instance

/-- `S_{Δ≠0}` is reduced. -/
theorem weierstrassSmoothParamScheme_isReduced :
    IsReduced weierstrassSmoothParamSchemeA3.{u} :=
  weierstrassOpenSubscheme_isReduced weierstrassSmoothParamOpens.{u}

/-- `S_{Δ≠0}` is locally Noetherian. -/
theorem weierstrassSmoothParamScheme_isLocallyNoetherian :
    IsLocallyNoetherian weierstrassSmoothParamSchemeA3.{u} :=
  weierstrassOpenSubscheme_isLocallyNoetherian weierstrassSmoothParamOpens.{u}

/-- Explicit open-locus interface modeling `S_klt ∩ S_min ∩ S_{Δ≠0} ⊆ Spec ℤ[f, g]`.
The openness of the klt / locally stable locus (MMP openness) and global minimality over a
projective base `B` are supplied explicitly as fields `kltOpens` and `minOpens`; Section 2 below
proves unconditionally the Zariski closedness of `(4, 6)` divisibility loci in the affine setting. -/
structure OpenKltMinLocus : Type u where
  /-- Explicit open locus representing klt / locally stable families. -/
  kltOpens : (weierstrassParamScheme.{u}).Opens
  /-- Explicit open locus representing globally minimal Weierstrass models. -/
  minOpens : (weierstrassParamScheme.{u}).Opens

namespace OpenKltMinLocus

/-- The combined open subscheme `U = S_klt ∩ S_min ∩ S_{Δ≠0} ⊆ Spec ℤ[f, g]`. -/
def totalOpens (L : OpenKltMinLocus.{u}) : (weierstrassParamScheme.{u}).Opens :=
  L.kltOpens ⊓ L.minOpens ⊓ weierstrassSmoothParamOpens.{u}

/-- `L.totalOpens` is contained in `S_{Δ≠0}`. -/
theorem totalOpens_le_smooth (L : OpenKltMinLocus.{u}) :
    L.totalOpens ≤ weierstrassSmoothParamOpens.{u} :=
  inf_le_right

/-- `L.totalOpens` is reduced. -/
theorem totalOpens_isReduced (L : OpenKltMinLocus.{u}) :
    IsReduced L.totalOpens.toScheme :=
  weierstrassOpenSubscheme_isReduced L.totalOpens

/-- `L.totalOpens` is locally Noetherian. -/
theorem totalOpens_isLocallyNoetherian (L : OpenKltMinLocus.{u}) :
    IsLocallyNoetherian L.totalOpens.toScheme :=
  weierstrassOpenSubscheme_isLocallyNoetherian L.totalOpens

/-- **Literal A3 base-change closure on `U = S_klt ∩ S_min ∩ S_{Δ≠0}`**: for any `S`-point
`x : S ⟶ U` and ANY morphism `g : T ⟶ S`, the base-changed point `g ≫ x : T ⟶ U` lies in
`U` (hence in `S_klt`, `S_min`, and `S_{Δ≠0}`) and has unit pulled-back discriminant
`Δ(f_T, g_T) ∈ Γ(T, ⊤)`. -/
theorem baseChange_isUnit_discriminant (L : OpenKltMinLocus.{u})
    {S T : Scheme.{u}} (g : T ⟶ S) (x : S ⟶ L.totalOpens.toScheme) :
    Set.range ((g ≫ x) ≫ L.totalOpens.ι) ⊆ (L.totalOpens : Set weierstrassParamScheme.{u}) ∧
      IsUnit (pulledBackDiscriminant ((g ≫ x) ≫ L.totalOpens.ι)) := by
  have hmem : ∃ y : T ⟶ L.totalOpens.toScheme, y ≫ L.totalOpens.ι = (g ≫ x) ≫ L.totalOpens.ι :=
    ⟨g ≫ x, rfl⟩
  have hrange : Set.range ((g ≫ x) ≫ L.totalOpens.ι) ⊆
      (L.totalOpens : Set weierstrassParamScheme.{u}) :=
    (openSubfunctor_mem_iff L.totalOpens ((g ≫ x) ≫ L.totalOpens.ι)).mp hmem
  have hrangeSmooth : Set.range ((g ≫ x) ≫ L.totalOpens.ι) ⊆
      (weierstrassSmoothParamOpens.{u} : Set weierstrassParamScheme.{u}) :=
    hrange.trans (SetLike.coe_subset_coe.mpr L.totalOpens_le_smooth)
  have hfac := (openSubfunctor_mem_iff weierstrassSmoothParamOpens.{u}
    ((g ≫ x) ≫ L.totalOpens.ι)).mpr hrangeSmooth
  exact ⟨hrange, (factors_through_weierstrassSmoothParam_iff _).mp hfac⟩

end OpenKltMinLocus

/-- The closed immersion `Spec (ℤ[f, g] ⧸ ⟨Δ⟩) ↪ Spec ℤ[f, g]`. -/
def weierstrassDiscriminantQuotMap :
    Spec (CommRingCat.of (weierstrassCoeffRing.{u} ⧸
      Ideal.span ({weierstrassDiscriminantUniv.{u}} : Set weierstrassCoeffRing.{u}))) ⟶
    weierstrassParamScheme.{u} :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
    (Ideal.span ({weierstrassDiscriminantUniv.{u}} : Set weierstrassCoeffRing.{u}))))

instance : IsClosedImmersion weierstrassDiscriminantQuotMap.{u} :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- The discriminant ideal sheaf on `Spec ℤ[f, g]`, defined as the kernel ideal sheaf of
`weierstrassDiscriminantQuotMap`. -/
def weierstrassDiscriminantIdealSheaf : (weierstrassParamScheme.{u}).IdealSheafData :=
  (weierstrassDiscriminantQuotMap.{u}).ker

/-- Pulling back the discriminant ideal sheaf to the smooth open locus `S_{Δ≠0}` yields the
unit ideal sheaf `⊤` (empty zero locus). -/
theorem weierstrassDiscriminantIdealSheaf_comap_smooth :
    weierstrassDiscriminantIdealSheaf.{u}.comap weierstrassSmoothParamι.{u} = ⊤ := by
  rw [weierstrassDiscriminantIdealSheaf, ← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    Scheme.Hom.ker_eq_top_iff_isEmpty]
  refine ⟨fun z => ?_⟩
  have hcond :
      weierstrassSmoothParamι.{u}
        ((Limits.pullback.fst weierstrassSmoothParamι.{u} weierstrassDiscriminantQuotMap.{u}) z) =
      weierstrassDiscriminantQuotMap.{u}
        ((Limits.pullback.snd weierstrassSmoothParamι.{u} weierstrassDiscriminantQuotMap.{u}) z) := by
    have h := congrArg (fun f => f z)
      (Limits.pullback.condition
        (f := weierstrassSmoothParamι.{u}) (g := weierstrassDiscriminantQuotMap.{u}))
    simpa only [Scheme.Hom.comp_apply] using h
  have hnotmem : weierstrassDiscriminantUniv.{u} ∉
      (weierstrassSmoothParamι.{u}
        ((Limits.pullback.fst weierstrassSmoothParamι.{u}
          weierstrassDiscriminantQuotMap.{u}) z)).asIdeal :=
    ((Limits.pullback.fst weierstrassSmoothParamι.{u} weierstrassDiscriminantQuotMap.{u}) z).2
  have hmem : weierstrassDiscriminantUniv.{u} ∈
      (weierstrassDiscriminantQuotMap.{u}
        ((Limits.pullback.snd weierstrassSmoothParamι.{u}
          weierstrassDiscriminantQuotMap.{u}) z)).asIdeal := by
    change Ideal.Quotient.mk
        (Ideal.span ({weierstrassDiscriminantUniv.{u}} : Set weierstrassCoeffRing.{u}))
        weierstrassDiscriminantUniv.{u} ∈
      ((Limits.pullback.snd weierstrassSmoothParamι.{u}
        weierstrassDiscriminantQuotMap.{u}) z).asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))]
    exact Ideal.zero_mem _
  rw [hcond] at hnotmem
  exact hnotmem hmem

/-! ## 2. Zariski Closedness of `(4, 6)` Non-Minimality Loci (Characteristic-Free) -/

/-- Over any commutative ring `R`, the remainder `f %ₘ q` by a monic polynomial `q` vanishes
if and only if its coefficients in degrees `< q.natDegree` vanish. -/
theorem modByMonic_eq_zero_iff_coeff_lt {R : Type u} [CommRing R]
    (f q : Polynomial R) (hq : q.Monic) :
    f %ₘ q = 0 ↔ ∀ i : Fin q.natDegree, (f %ₘ q).coeff i.val = 0 := by
  constructor
  · intro h i
    rw [h, Polynomial.coeff_zero]
  · intro h
    by_contra hne
    have hq1 : q ≠ 1 := by
      intro h1
      rw [h1, Polynomial.modByMonic_one] at hne
      exact hne rfl
    have hlt : (f %ₘ q).natDegree < q.natDegree :=
      Polynomial.natDegree_modByMonic_lt f hq hq1
    apply hne
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < q.natDegree
    · exact h ⟨k, hk⟩
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt (Nat.le_of_not_lt hk))

/-- Over any commutative ring `R` and any monic `h : R[X]`, `h ^ m ∣ f` holds if and only if
all coefficients of `f %ₘ h ^ m` of index `< m * h.natDegree` vanish (characteristic-free). -/
theorem dvd_pow_iff_modByMonic_coeff_lt {R : Type u} [CommRing R]
    (f h : Polynomial R) (hh : h.Monic) (m : ℕ) :
    h ^ m ∣ f ↔ ∀ i : Fin (m * h.natDegree), (f %ₘ h ^ m).coeff i.val = 0 := by
  have hdeg : (h ^ m).natDegree = m * h.natDegree := hh.natDegree_pow m
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd (hh.pow m),
    modByMonic_eq_zero_iff_coeff_lt f (h ^ m) (hh.pow m)]
  exact ⟨fun H i => H ⟨i.val, hdeg.symm ▸ i.isLt⟩,
    fun H i => H ⟨i.val, hdeg ▸ i.isLt⟩⟩

/-- The finite set of remainder coefficients encoding `h ^ m ∣ f ∧ h ^ n ∣ g` for a monic
polynomial `h : R[X]`. -/
def nonMinimalMonicCoeffSet {R : Type u} [CommRing R]
    (f g h : Polynomial R) (m n : ℕ) : Set R :=
  (Set.range fun i : Fin (m * h.natDegree) => (f %ₘ h ^ m).coeff i.val) ∪
  (Set.range fun j : Fin (n * h.natDegree) => (g %ₘ h ^ n).coeff j.val)

/-- The ideal generated by the remainder coefficients encoding `h ^ m ∣ f ∧ h ^ n ∣ g`. -/
def nonMinimalMonicIdeal {R : Type u} [CommRing R]
    (f g h : Polynomial R) (m n : ℕ) : Ideal R :=
  Ideal.span (nonMinimalMonicCoeffSet f g h m n)

/-- `nonMinimalMonicIdeal` is finitely generated. -/
theorem nonMinimalMonicIdeal_fg {R : Type u} [CommRing R]
    (f g h : Polynomial R) (m n : ℕ) :
    (nonMinimalMonicIdeal f g h m n).FG := by
  have hfin : (nonMinimalMonicCoeffSet f g h m n).Finite :=
    (Set.finite_range _).union (Set.finite_range _)
  refine ⟨hfin.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  rfl

/-- **Exact universal property of `nonMinimalMonicIdeal`** (valid over EVERY commutative ring `S`,
including the zero ring and positive characteristic): a ring hom `φ : R →+* S` kills
`nonMinimalMonicIdeal f g h m n` if and only if `(h.map φ) ^ m ∣ f.map φ` and
`(h.map φ) ^ n ∣ g.map φ`. -/
theorem nonMinimalMonicIdeal_le_ker_iff {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (f g h : Polynomial R) (hh : h.Monic) (m n : ℕ) :
    nonMinimalMonicIdeal f g h m n ≤ RingHom.ker φ ↔
      h.map φ ^ m ∣ f.map φ ∧ h.map φ ^ n ∣ g.map φ := by
  have haux : ∀ (p : Polynomial R) (k : ℕ),
      Set.range (fun i : Fin (k * h.natDegree) => (p %ₘ h ^ k).coeff i.val) ⊆ RingHom.ker φ ↔
        h.map φ ^ k ∣ p.map φ := by
    intro p k
    rw [← Polynomial.map_pow φ k,
      ← Polynomial.modByMonic_eq_zero_iff_dvd ((hh.pow k).map φ),
      ← Polynomial.map_modByMonic φ (hh.pow k)]
    have hdeg : (h ^ k).natDegree = k * h.natDegree := hh.natDegree_pow k
    constructor
    · intro H
      ext j
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      by_cases hj : j < k * h.natDegree
      · exact H ⟨⟨j, hj⟩, rfl⟩
      · have h0 : (p %ₘ h ^ k).coeff j = 0 := by
          by_cases hrem : p %ₘ h ^ k = 0
          · rw [hrem, Polynomial.coeff_zero]
          · have hq1 : h ^ k ≠ 1 := by
              intro h1
              rw [h1, Polynomial.modByMonic_one] at hrem
              exact hrem rfl
            have hlt := Polynomial.natDegree_modByMonic_lt p (hh.pow k) hq1
            rw [hdeg] at hlt
            exact Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_lt_of_le hlt (Nat.le_of_not_lt hj))
        rw [h0, map_zero]
    · intro H
      rintro _ ⟨i, rfl⟩
      change φ ((p %ₘ h ^ k).coeff i.val) = 0
      rw [← Polynomial.coeff_map, H, Polynomial.coeff_zero]
  rw [nonMinimalMonicIdeal, Ideal.span_le, nonMinimalMonicCoeffSet, Set.union_subset_iff]
  exact and_congr (haux f m) (haux g n)

/-- Base-change compatibility of `nonMinimalMonicIdeal` under any ring homomorphism preserving
`h.natDegree` (automatic for all ring homs into nontrivial rings, and for `h = X - C c`). -/
theorem nonMinimalMonicIdeal_map {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (f g h : Polynomial R) (hh : h.Monic) (m n : ℕ)
    (hdeg : (h.map φ).natDegree = h.natDegree) :
    (nonMinimalMonicIdeal f g h m n).map φ =
      nonMinimalMonicIdeal (f.map φ) (g.map φ) (h.map φ) m n := by
  rw [nonMinimalMonicIdeal, Ideal.map_span, nonMinimalMonicIdeal]
  congr 1
  ext y
  simp only [nonMinimalMonicCoeffSet, Set.image_union, Set.mem_union, Set.mem_image,
    Set.mem_range, exists_exists_eq_and]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · left
      refine ⟨⟨i.val, by rw [hdeg]; exact i.isLt⟩, ?_⟩
      change ((f.map φ) %ₘ (h.map φ) ^ m).coeff i.val = φ ((f %ₘ h ^ m).coeff i.val)
      rw [← Polynomial.map_pow φ m, ← Polynomial.map_modByMonic φ (hh.pow m),
        Polynomial.coeff_map]
    · right
      refine ⟨⟨j.val, by rw [hdeg]; exact j.isLt⟩, ?_⟩
      change ((g.map φ) %ₘ (h.map φ) ^ n).coeff j.val = φ ((g %ₘ h ^ n).coeff j.val)
      rw [← Polynomial.map_pow φ n, ← Polynomial.map_modByMonic φ (hh.pow n),
        Polynomial.coeff_map]
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · left
      refine ⟨⟨i.val, by rw [← hdeg]; exact i.isLt⟩, ?_⟩
      change φ ((f %ₘ h ^ m).coeff i.val) = ((f.map φ) %ₘ (h.map φ) ^ m).coeff i.val
      rw [← Polynomial.coeff_map, Polynomial.map_modByMonic φ (hh.pow m), Polynomial.map_pow]
    · right
      refine ⟨⟨j.val, by rw [← hdeg]; exact j.isLt⟩, ?_⟩
      change φ ((g %ₘ h ^ n).coeff j.val) = ((g.map φ) %ₘ (h.map φ) ^ n).coeff j.val
      rw [← Polynomial.coeff_map, Polynomial.map_modByMonic φ (hh.pow n), Polynomial.map_pow]

/-- Exact point-membership characterization of the Zariski-closed `(m, n)` non-minimality locus
for a monic factor `h : R[X]`. -/
theorem mem_zeroLocus_nonMinimalMonicIdeal_iff {R : Type u} [CommRing R]
    (f g h : Polynomial R) (hh : h.Monic) (m n : ℕ) (p : PrimeSpectrum R) :
    p ∈ PrimeSpectrum.zeroLocus (nonMinimalMonicIdeal f g h m n : Set R) ↔
      h.map (Ideal.Quotient.mk p.asIdeal) ^ m ∣ f.map (Ideal.Quotient.mk p.asIdeal) ∧
      h.map (Ideal.Quotient.mk p.asIdeal) ^ n ∣ g.map (Ideal.Quotient.mk p.asIdeal) := by
  rw [PrimeSpectrum.mem_zeroLocus]
  exact (show nonMinimalMonicIdeal f g h m n ≤ p.asIdeal ↔
      nonMinimalMonicIdeal f g h m n ≤ RingHom.ker (Ideal.Quotient.mk p.asIdeal) by
        rw [Ideal.mk_ker]).trans
    (nonMinimalMonicIdeal_le_ker_iff (Ideal.Quotient.mk p.asIdeal) f g h hh m n)

/-- The `(m, n)` non-minimality locus for any monic factor `h` is Zariski-closed. -/
theorem isClosed_zeroLocus_nonMinimalMonicIdeal {R : Type u} [CommRing R]
    (f g h : Polynomial R) (m n : ℕ) :
    IsClosed (PrimeSpectrum.zeroLocus (nonMinimalMonicIdeal f g h m n : Set R)) :=
  PrimeSpectrum.isClosed_zeroLocus _

/-- The complement (minimality at `h`) is Zariski-open. -/
theorem isOpen_compl_zeroLocus_nonMinimalMonicIdeal {R : Type u} [CommRing R]
    (f g h : Polynomial R) (m n : ℕ) :
    IsOpen (PrimeSpectrum.zeroLocus (nonMinimalMonicIdeal f g h m n : Set R))ᶜ :=
  (isClosed_zeroLocus_nonMinimalMonicIdeal f g h m n).isOpen_compl

/-- The `(4, 6)` Weierstrass non-minimality ideal at a linear factor `X - C c` over any
commutative ring `R` (generated by `4 + 6 = 10` remainder coefficients, characteristic-free). -/
def nonMinimalIdeal46 {R : Type u} [CommRing R]
    (f g : Polynomial R) (c : R) : Ideal R :=
  nonMinimalMonicIdeal f g (Polynomial.X - Polynomial.C c) 4 6

/-- Base-change compatibility of `nonMinimalIdeal46` into any nontrivial commutative ring `S`. -/
theorem nonMinimalIdeal46_map {R S : Type u} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) (f g : Polynomial R) (c : R) :
    (nonMinimalIdeal46 f g c).map φ =
      nonMinimalIdeal46 (f.map φ) (g.map φ) (φ c) := by
  have hmap : (Polynomial.X - Polynomial.C c).map φ = Polynomial.X - Polynomial.C (φ c) := by
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have : Nontrivial R := ⟨⟨0, 1, fun h => zero_ne_one (by rw [← map_zero φ, h, map_one])⟩⟩
  have hdeg : ((Polynomial.X - Polynomial.C c).map φ).natDegree =
      (Polynomial.X - Polynomial.C c).natDegree := by
    rw [hmap, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have h := nonMinimalMonicIdeal_map φ f g (Polynomial.X - Polynomial.C c)
    (Polynomial.monic_X_sub_C c) 4 6 hdeg
  simpa only [nonMinimalIdeal46, hmap] using h

/-- Pointwise characterization of `V(nonMinimalIdeal46 f g c)` in `Spec R`:
`p` lies in it iff `(X - C c)^4 ∣ f` and `(X - C c)^6 ∣ g` modulo `p`. -/
theorem mem_zeroLocus_nonMinimalIdeal46_iff {R : Type u} [CommRing R]
    (f g : Polynomial R) (c : R) (p : PrimeSpectrum R) :
    p ∈ PrimeSpectrum.zeroLocus (nonMinimalIdeal46 f g c : Set R) ↔
      (Polynomial.X - Polynomial.C (Ideal.Quotient.mk p.asIdeal c)) ^ 4 ∣
        f.map (Ideal.Quotient.mk p.asIdeal) ∧
      (Polynomial.X - Polynomial.C (Ideal.Quotient.mk p.asIdeal c)) ^ 6 ∣
        g.map (Ideal.Quotient.mk p.asIdeal) := by
  have h := mem_zeroLocus_nonMinimalMonicIdeal_iff f g (Polynomial.X - Polynomial.C c)
    (Polynomial.monic_X_sub_C c) 4 6 p
  have hmap : (Polynomial.X - Polynomial.C c).map (Ideal.Quotient.mk p.asIdeal) =
      Polynomial.X - Polynomial.C (Ideal.Quotient.mk p.asIdeal c) := by
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  simpa only [nonMinimalIdeal46, hmap] using h

/-- The `(4, 6)` non-minimality locus at `c` is Zariski-closed in `Spec R`. -/
theorem isClosed_zeroLocus_nonMinimalIdeal46 {R : Type u} [CommRing R]
    (f g : Polynomial R) (c : R) :
    IsClosed (PrimeSpectrum.zeroLocus (nonMinimalIdeal46 f g c : Set R)) :=
  isClosed_zeroLocus_nonMinimalMonicIdeal f g (Polynomial.X - Polynomial.C c) 4 6

/-- The `(4, 6)` minimality locus at `c` is Zariski-open in `Spec R`. -/
theorem isOpen_compl_zeroLocus_nonMinimalIdeal46 {R : Type u} [CommRing R]
    (f g : Polynomial R) (c : R) :
    IsOpen (PrimeSpectrum.zeroLocus (nonMinimalIdeal46 f g c : Set R))ᶜ :=
  (isClosed_zeroLocus_nonMinimalIdeal46 f g c).isOpen_compl

/-- For any finite family of monic factors `h : ι → R[X]`, the union of their `(4, 6)`
non-minimality loci is Zariski-closed in `Spec R`. -/
theorem isClosed_finite_nonMinimalLocus46 {R : Type u} [CommRing R]
    {ι : Type*} [Finite ι] (f g : Polynomial R) (h : ι → Polynomial R) :
    IsClosed (⋃ i : ι, PrimeSpectrum.zeroLocus (nonMinimalMonicIdeal f g (h i) 4 6 : Set R)) :=
  isClosed_iUnion_of_finite fun i => isClosed_zeroLocus_nonMinimalMonicIdeal f g (h i) 4 6

/-- For any finite family of monic factors `h : ι → R[X]`, the locus simultaneously
`(4, 6)`-minimal at all `h i` is Zariski-open in `Spec R`. -/
theorem isOpen_finite_minimalLocus46 {R : Type u} [CommRing R]
    {ι : Type*} [Finite ι] (f g : Polynomial R) (h : ι → Polynomial R) :
    IsOpen (⋃ i : ι, PrimeSpectrum.zeroLocus (nonMinimalMonicIdeal f g (h i) 4 6 : Set R))ᶜ :=
  (isClosed_finite_nonMinimalLocus46 f g h).isOpen_compl

/-- The universal `(4, 6)` incidence ideal in `R[c]`, encoding
`(t - c)^4 ∣ f(t) ∧ (t - c)^6 ∣ g(t)` in `(R[c])[t]` with `c = Polynomial.X`. -/
def nonMinimalIncidenceIdeal46 {R : Type u} [CommRing R]
    (f g : Polynomial R) : Ideal (Polynomial R) :=
  nonMinimalIdeal46 (f.map Polynomial.C) (g.map Polynomial.C) Polynomial.X

/-- The universal `(4, 6)` incidence locus is Zariski-closed in `Spec R[c]`. -/
theorem isClosed_nonMinimalIncidenceLocus46 {R : Type u} [CommRing R]
    (f g : Polynomial R) :
    IsClosed (PrimeSpectrum.zeroLocus (nonMinimalIncidenceIdeal46 f g : Set (Polynomial R))) :=
  isClosed_zeroLocus_nonMinimalIdeal46 _ _ _

/-- Specializing the universal incidence ideal `nonMinimalIncidenceIdeal46 f g ⊆ R[c]` at any
`r : R` (via `Polynomial.evalRingHom r`) recovers `nonMinimalIdeal46 f g r` identically. -/
theorem nonMinimalIncidenceIdeal46_eval_map {R : Type u} [CommRing R] [Nontrivial R]
    (f g : Polynomial R) (r : R) :
    (nonMinimalIncidenceIdeal46 f g).map (Polynomial.evalRingHom r) =
      nonMinimalIdeal46 f g r := by
  have hcomp : (Polynomial.evalRingHom r).comp Polynomial.C = RingHom.id R := by
    ext a
    exact Polynomial.eval_C
  have hf : (f.map Polynomial.C).map (Polynomial.evalRingHom r) = f := by
    rw [Polynomial.map_map, hcomp, Polynomial.map_id]
  have hg : (g.map Polynomial.C).map (Polynomial.evalRingHom r) = g := by
    rw [Polynomial.map_map, hcomp, Polynomial.map_id]
  have hr : (Polynomial.evalRingHom r) Polynomial.X = r := Polynomial.eval_X
  rw [nonMinimalIncidenceIdeal46, nonMinimalIdeal46_map, hf, hg, hr]

/-- If `h ^ 4 ∣ f` and `h ^ 6 ∣ g` in any commutative ring, then `h ^ 12 ∣ Δ(f, g)`. -/
theorem pow_twelve_dvd_weierstrassDiscriminant_of_dvd_46 {R : Type*} [CommRing R]
    {f g h : R} (hf : h ^ 4 ∣ f) (hg : h ^ 6 ∣ g) :
    h ^ 12 ∣ weierstrassDiscriminant f g := by
  obtain ⟨f₀, rfl⟩ := hf
  obtain ⟨g₀, rfl⟩ := hg
  refine ⟨weierstrassDiscriminant f₀ g₀, ?_⟩
  unfold weierstrassDiscriminant
  ring

/-- **Properness projection interface**: if `π : Z → X` is a closed map (modeling the proper
projection `ℙ¹_S → S` or a higher-dimensional projective base bundle) and `V ⊆ Z` is a closed
incidence locus, then `π '' V` is closed in `X`. -/
theorem isClosed_image_of_proper_projection {Z X : Type*}
    [TopologicalSpace Z] [TopologicalSpace X]
    {π : Z → X} (hπ : IsClosedMap π) {V : Set Z} (hV : IsClosed V) :
    IsClosed (π '' V) :=
  hπ V hV

/-- Complement form of `isClosed_image_of_proper_projection`: the minimality locus `(π '' V)ᶜ`
is open in `X`. -/
theorem isOpen_minimal_complement_of_proper_projection {Z X : Type*}
    [TopologicalSpace Z] [TopologicalSpace X]
    {π : Z → X} (hπ : IsClosedMap π) {V : Set Z} (hV : IsClosed V) :
    IsOpen (π '' V)ᶜ :=
  (isClosed_image_of_proper_projection hπ hV).isOpen_compl

/-! ## 3. `DivIso` / Ideal-Sheaf Equality, Upgraded Target `(X_S, D_S)` & Groupoid A2 -/

/-- For any scheme isomorphism `e : X ≅ Y` and ideal sheaf `I` on `X`, pulling back the
pushforward `I.map e.hom` along `e.hom` recovers `I` strictly. -/
theorem idealSheafData_comap_map_of_isIso {X Y : Scheme.{u}}
    (I : X.IdealSheafData) (e : X ≅ Y) :
    (I.map e.hom).comap e.hom = I := by
  apply le_antisymm (I.comap_map_le e.hom)
  have h1 : I.comap e.inv ≤ I.map e.hom := by
    rw [Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.IdealSheafData.comap_comp,
      e.hom_inv_id, Scheme.IdealSheafData.comap_id]
  calc
    I = I.comap (𝟙 X) := (I.comap_id).symm
    _ = I.comap (e.hom ≫ e.inv) := by rw [e.hom_inv_id]
    _ = (I.comap e.inv).comap e.hom := I.comap_comp e.hom e.inv
    _ ≤ (I.map e.hom).comap e.hom := Scheme.IdealSheafData.comap_mono e.hom h1

/-- A `CartierZeroDivisorIso` transports the kernel ideal sheaf `(zeroInclusion D.φ).ker`
compatibly via `IdealSheafData.map`. -/
theorem CartierZeroDivisorIso_ker_map {S : Scheme.{u}}
    {D₁ D₂ : CartierZeroDivisorObj S} (α : CartierZeroDivisorIso D₁ D₂) :
    (zeroInclusion D₁.φ).ker.map α.eX.hom = (zeroInclusion D₂.φ).ker := by
  rw [← Scheme.Hom.ker_comp, ← α.hi, Scheme.Hom.ker_comp_of_isIso]

/-- Pullback form of `CartierZeroDivisorIso_ker_map`:
`(zeroInclusion D₂.φ).ker.comap α.eX.hom = (zeroInclusion D₁.φ).ker`. -/
theorem CartierZeroDivisorIso_ker_comap {S : Scheme.{u}}
    {D₁ D₂ : CartierZeroDivisorObj S} (α : CartierZeroDivisorIso D₁ D₂) :
    (zeroInclusion D₂.φ).ker.comap α.eX.hom = (zeroInclusion D₁.φ).ker := by
  rw [← CartierZeroDivisorIso_ker_map α]
  exact idealSheafData_comap_map_of_isIso (zeroInclusion D₁.φ).ker α.eX

/-- Pulling back a `CartierZeroDivisorObj` commutes strictly with taking the kernel ideal sheaf:
`(zeroInclusion (D.pullback g).φ).ker = (zeroInclusion D.φ).ker.comap fst`. -/
theorem CartierZeroDivisorObj_ker_pullback {S T : Scheme.{u}}
    (g : T ⟶ S) (D : CartierZeroDivisorObj S) :
    (zeroInclusion (D.pullback g).φ).ker =
      (zeroInclusion D.φ).ker.comap (Limits.pullback.fst D.p g) := by
  dsimp only [CartierZeroDivisorObj.pullback]
  have h1 : (zeroInclusion (pullbackToUnit (Limits.pullback.fst D.p g) D.φ)).ker =
      ((imageIdealData D.φ).comap (Limits.pullback.fst D.p g)).subschemeι.ker := by
    rw [← zeroSchemePullbackIso_inclusion (Limits.pullback.fst D.p g) D.φ,
      Scheme.Hom.ker_comp_of_isIso]
  rw [h1, Scheme.IdealSheafData.ker_subschemeι]
  change (imageIdealData D.φ).comap _ = ((imageIdealData D.φ).subschemeι).ker.comap _
  rw [Scheme.IdealSheafData.ker_subschemeι]

/-- Relative effective Cartier zero-locus divisors supported on a fixed ambient family
`p : X ⟶ S`. -/
structure CartierZeroDivisorOn {X S : Scheme.{u}} (p : X ⟶ S) : Type (u + 1) where
  /-- Quasi-coherent coefficient module sheaf on `X`. -/
  M : X.Modules
  /-- Quasi-coherence of `M`. -/
  [isQuasicoherent : M.IsQuasicoherent]
  /-- Module-to-unit morphism `φ : M ⟶ O_X`. -/
  φ : M ⟶ (show X.Modules from SheafOfModules.unit X.ringCatSheaf)
  /-- Relative effective Cartier divisor property over `p`. -/
  isCartier : IsCartierZeroDivisor p φ

attribute [instance] CartierZeroDivisorOn.isQuasicoherent

/-- Forget the fixed ambient name to obtain a `CartierZeroDivisorObj S`. -/
def CartierZeroDivisorOn.toObj {X S : Scheme.{u}} {p : X ⟶ S}
    (D : CartierZeroDivisorOn p) : CartierZeroDivisorObj S where
  X := X
  p := p
  M := D.M
  φ := D.φ
  isCartier := D.isCartier

/-- The closed-subscheme ideal sheaf `ker (zeroInclusion D.φ)` on `X`. -/
def CartierZeroDivisorOn.kerIdeal {X S : Scheme.{u}} {p : X ⟶ S}
    (D : CartierZeroDivisorOn p) : X.IdealSheafData :=
  (zeroInclusion D.φ).ker

/-- **Ideal-sheaf / `DivIso` equivalence on a fixed ambient family**: two relative effective
Cartier zero-locus divisors on `p : X ⟶ S` have identical closed-subscheme ideal sheaves if and
only if they are isomorphic by a `CartierZeroDivisorIso` fixing `X`. -/
theorem kerIdeal_eq_iff_iso_refl {X S : Scheme.{u}} {p : X ⟶ S}
    (D₁ D₂ : CartierZeroDivisorOn p) :
    D₁.kerIdeal = D₂.kerIdeal ↔
      ∃ α : CartierZeroDivisorIso D₁.toObj D₂.toObj, α.eX = Iso.refl X := by
  constructor
  · intro hker
    have hker' : (zeroInclusion D₂.φ).ker = (zeroInclusion D₁.φ).ker := hker.symm
    let f : zeroScheme D₁.φ ⟶ zeroScheme D₂.φ :=
      IsClosedImmersion.lift (zeroInclusion D₂.φ) (zeroInclusion D₁.φ) hker'.le
    have hf : IsIso f :=
      IsClosedImmersion.isIso_lift (zeroInclusion D₂.φ) (zeroInclusion D₁.φ) hker'
    refine ⟨{
      eX := Iso.refl X
      hp := Category.id_comp p
      eD := @asIso _ _ _ _ f hf
      hi := by
        dsimp only [CartierZeroDivisorOn.toObj]
        rw [asIso_hom, IsClosedImmersion.lift_fac, Iso.refl_hom, Category.comp_id]
    }, rfl⟩
  · rintro ⟨α, heX⟩
    have h := CartierZeroDivisorIso_ker_comap α
    dsimp only [CartierZeroDivisorOn.toObj, CartierZeroDivisorOn.kerIdeal] at h ⊢
    rw [heX, Iso.refl_hom, Scheme.IdealSheafData.comap_id] at h
    exact h.symm

/-- Contravariant functor `Scheme.{u}ᵒᵖ ⥤ Type u` sending `S` to `S.IdealSheafData` and
`g : T ⟶ S` to strict pullback `I.comap g` (strict `map_id` and `map_comp`!). -/
def idealSheafPullbackFunctor : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj S := S.unop.IdealSheafData
  map g := TypeCat.ofHom fun I => I.comap g.unop
  map_id S := by
    apply ConcreteCategory.hom_ext
    intro I
    exact I.comap_id
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro I
    exact I.comap_comp g.unop f.unop

/-- **Strict ideal-sheaf functorial divisor rule** in `Core.FunctorialDivisorRule`
(zero universe lifting needed because `S.IdealSheafData : Type u` matches `Category.{u} Scheme.{u}`):
pulling back a fixed ideal sheaf `I₀ : S₀.IdealSheafData` satisfies literal base-change equality
`assign T (g ≫ x) = (assign S x).comap g` by `IdealSheafData.comap_comp`. -/
def strictIdealSheafRule {S₀ : Scheme.{u}} (I₀ : S₀.IdealSheafData) :
    FunctorialDivisorRule.{u + 1, u} (yoneda.obj S₀) (yoneda.obj S₀)
      (fun S => S.IdealSheafData) where
  divPullback g I := I.comap g
  smmObj x I := I = I₀.comap x
  toSMM x _ _ := x
  toSMM_map _ _ _ _ _ := rfl
  assign _ x := I₀.comap x
  assign_smm _ _ := rfl
  assign_baseChange g x := I₀.comap_comp g x

/-- Direct instantiation of `Core.moduli_morphism_exists_unique` on `strictIdealSheafRule`. -/
theorem strictIdealSheafRule_moduli_morphism {S₀ : Scheme.{u}} (I₀ : S₀.IdealSheafData) :
    ∃! ρ : S₀ ⟶ S₀,
      (coarseModuliSpaceYoneda S₀).classify ≫ yoneda.map ρ =
        (strictIdealSheafRule I₀).toNatTrans ≫ (coarseModuliSpaceYoneda S₀).classify :=
  moduli_morphism_exists_unique
    (strictIdealSheafRule I₀)
    (coarseModuliSpaceYoneda S₀)
    (coarseModuliSpaceYoneda S₀)

/-- Restrict a `PseudoFunctorialDivisorRule` along a natural transformation `τ : F' ⟶ F`
(for example `openSubfunctorInclusion U : yoneda.obj U.toScheme ⟶ yoneda.obj X`). -/
def comapPseudoRule {Base : Type u} [Category.{v} Base]
    {F F' S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, w, d, e} F S' Div)
    (τ : F' ⟶ F) :
    PseudoFunctorialDivisorRule.{u, v, w, d, e} F' S' Div where
  DivIso := R.DivIso
  divIsoRefl := R.divIsoRefl
  divIsoSymm := R.divIsoSymm
  divIsoTrans := R.divIsoTrans
  divPullback := R.divPullback
  divPullbackId := R.divPullbackId
  divPullbackComp := R.divPullbackComp
  divPullbackMapIso := R.divPullbackMapIso
  smmObj x D := R.smmObj (τ.app (op _) x) D
  smmObj_of_iso α h := R.smmObj_of_iso α h
  toSMM x D h := R.toSMM (τ.app (op _) x) D h
  toSMM_congr := by
    intro S x D₁ D₂ α h₁ h₂
    exact R.toSMM_congr (τ.app (op S) x) α h₁ h₂
  toSMM_map g x D h h' := by
    have hnat : τ.app (op _) (F'.map g.op x) = F.map g.op (τ.app (op _) x) :=
      congrArg (fun φ => φ x) (τ.naturality g.op)
    have h'₂ : R.smmObj (F.map g.op (τ.app (op _) x)) (R.divPullback g D) := hnat ▸ h'
    have hcongr : ∀ {y₁ y₂ : F.obj (op _)} (hy : y₁ = y₂)
        (h₁ : R.smmObj y₁ (R.divPullback g D)) (h₂ : R.smmObj y₂ (R.divPullback g D)),
        R.toSMM y₁ (R.divPullback g D) h₁ = R.toSMM y₂ (R.divPullback g D) h₂ := by
      rintro _ _ rfl _ _; rfl
    exact (R.toSMM_map g (τ.app (op _) x) D h h'₂).trans (hcongr hnat.symm h'₂ h')
  assign S x := R.assign S (τ.app (op S) x)
  assign_smm S x := R.assign_smm S (τ.app (op S) x)
  assign_baseChange g x := by
    have hnat : τ.app (op _) (F'.map g.op x) = F.map g.op (τ.app (op _) x) :=
      congrArg (fun φ => φ x) (τ.naturality g.op)
    rw [hnat]
    exact R.assign_baseChange g (τ.app (op _) x)

/-- `comapPseudoRule` precomposes the induced natural transformation with `τ`. -/
theorem comapPseudoRule_toNatTrans {Base : Type u} [Category.{v} Base]
    {F F' S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, w, d, e} F S' Div)
    (τ : F' ⟶ F) :
    (comapPseudoRule R τ).toNatTrans = τ ≫ R.toNatTrans :=
  rfl

/-- Helper proving stability of `smmObj` under pullback whenever `smmObj x D ↔ Nonempty (DivIso D (assign S x))`. -/
theorem smmObj_map_of_iso_assign {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, w, d, e} F S' Div)
    (hiff : ∀ {S : Base} (x : F.obj (op S)) (D : Div S),
      R.smmObj x D ↔ Nonempty (R.DivIso D (R.assign S x)))
    {S T : Base} (g : T ⟶ S) (x : F.obj (op S)) (D : Div S) (h : R.smmObj x D) :
    R.smmObj (F.map g.op x) (R.divPullback g D) := by
  obtain ⟨β⟩ := (hiff x D).mp h
  exact (hiff _ _).mpr
    ⟨R.divIsoTrans (R.divPullbackMapIso g β) (R.divIsoSymm (R.assign_baseChange g x))⟩

/-- **Upgraded target stable-minimal-model functor `𝔖_{Ξ'}`**: instead of discarding the family
and returning a scalar discriminant, each `S`-point is a pair `(x, [D_S])` consisting of the
family `x ∈ F(S)` together with the Mumford/isomorphism class `[D_S] ∈ R.DivQuot S` satisfying
`R.smmObj x D_S`. -/
def targetSMMFunctorOfRule {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, w, d, e} F S' Div)
    (hsmm_map : ∀ {S T : Base} (g : T ⟶ S) (x : F.obj (op S)) (D : Div S),
      R.smmObj x D → R.smmObj (F.map g.op x) (R.divPullback g D)) :
    Baseᵒᵖ ⥤ Type (max w d) where
  obj S := { p : F.obj S × R.DivQuot S.unop // R.toStrictQuotient.smmObj p.1 p.2 }
  map g := TypeCat.ofHom fun ⟨⟨x, q⟩, hq⟩ =>
    ⟨(F.map g x, R.divPullbackQuot g.unop q), by
      induction q using Quotient.ind with
      | _ D => exact hsmm_map g.unop x D hq⟩
  map_id S := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨x, q⟩, hq⟩
    refine Subtype.ext (Prod.ext ?_ ?_)
    · simp
    · induction q using Quotient.ind with
      | _ D => exact Quotient.sound ⟨R.divPullbackId D⟩
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨x, q⟩, hq⟩
    refine Subtype.ext (Prod.ext ?_ ?_)
    · simp
    · induction q using Quotient.ind with
      | _ D => exact Quotient.sound ⟨R.divPullbackComp g.unop f.unop D⟩

/-- The first projection `targetSMMFunctorOfRule R hsmm_map ⟶ F ⋙ uliftFunctor`, recovering the
underlying family `(X_S, B_S)`. -/
def targetSMMFst {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, w, d, e} F S' Div)
    (hsmm_map : ∀ {S T : Base} (g : T ⟶ S) (x : F.obj (op S)) (D : Div S),
      R.smmObj x D → R.smmObj (F.map g.op x) (R.divPullback g D)) :
    targetSMMFunctorOfRule R hsmm_map ⟶ F ⋙ uliftFunctor.{d, w} where
  app S := TypeCat.ofHom fun p => ULift.up p.1.1
  naturality _ _ _ := by
    ext p
    rfl

/-- The second projection `targetSMMFunctorOfRule R hsmm_map ⟶ R.divFunctor ⋙ uliftFunctor`,
recovering the divisor isomorphism class `[D_S]`. -/
def targetSMMSnd {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, w, d, e} F S' Div)
    (hsmm_map : ∀ {S T : Base} (g : T ⟶ S) (x : F.obj (op S)) (D : Div S),
      R.smmObj x D → R.smmObj (F.map g.op x) (R.divPullback g D)) :
    targetSMMFunctorOfRule R hsmm_map ⟶ R.divFunctor ⋙ uliftFunctor.{w, d} where
  app S := TypeCat.ofHom fun p => ULift.up p.1.2
  naturality _ _ _ := by
    ext ⟨⟨x, q⟩, hq⟩
    rfl

/-- The forgetful scalar projection `targetSMMFunctorOfRule R hsmm_map ⟶ S' ⋙ uliftFunctor`
sending `(x, [D_S]) ↦ R.toSMM x [D_S]`. -/
def targetSMMToScalar {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, w, d, e} F S' Div)
    (hsmm_map : ∀ {S T : Base} (g : T ⟶ S) (x : F.obj (op S)) (D : Div S),
      R.smmObj x D → R.smmObj (F.map g.op x) (R.divPullback g D)) :
    targetSMMFunctorOfRule R hsmm_map ⟶ S' ⋙ uliftFunctor.{d, w} where
  app S := TypeCat.ofHom fun p => ULift.up (R.toStrictQuotient.toSMM p.1.1 p.1.2 p.2)
  naturality S T g := by
    ext ⟨⟨x, q⟩, hq⟩
    apply ULift.ext
    induction q using Quotient.ind with
    | _ D => exact (R.toSMM_map g.unop x D hq (hsmm_map g.unop x D hq)).symm

/-- **Upgraded `PseudoFunctorialDivisorRule`** retaining the full pair `(x, [D_S])` in the
target functor `targetSMMFunctorOfRule R hsmm_map`. -/
def upgradedPseudoRuleOfRule {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, w, d, e} F S' Div)
    (hsmm_map : ∀ {S T : Base} (g : T ⟶ S) (x : F.obj (op S)) (D : Div S),
      R.smmObj x D → R.smmObj (F.map g.op x) (R.divPullback g D)) :
    PseudoFunctorialDivisorRule.{u, v, max w d, d, e}
      (F ⋙ uliftFunctor.{d, w})
      (targetSMMFunctorOfRule R hsmm_map)
      Div where
  DivIso := R.DivIso
  divIsoRefl := R.divIsoRefl
  divIsoSymm := R.divIsoSymm
  divIsoTrans := R.divIsoTrans
  divPullback := R.divPullback
  divPullbackId := R.divPullbackId
  divPullbackComp := R.divPullbackComp
  divPullbackMapIso := R.divPullbackMapIso
  smmObj x D := R.smmObj x.down D
  smmObj_of_iso α h := R.smmObj_of_iso α h
  toSMM x D h := ⟨(x.down, Quotient.mk (R.divSetoid _) D), h⟩
  toSMM_congr := by
    intro S x D₁ D₂ α h₁ h₂
    exact Subtype.ext (Prod.ext rfl (Quotient.sound ⟨α⟩))
  toSMM_map _ _ _ _ _ := rfl
  assign S x := R.assign S x.down
  assign_smm S x := R.assign_smm S x.down
  assign_baseChange g x := R.assign_baseChange g x.down

/-- The first projection of `upgradedPseudoRuleOfRule.toNatTrans` is the identity on families. -/
theorem upgradedPseudoRuleOfRule_toNatTrans_fst {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, w, d, e} F S' Div)
    (hsmm_map : ∀ {S T : Base} (g : T ⟶ S) (x : F.obj (op S)) (D : Div S),
      R.smmObj x D → R.smmObj (F.map g.op x) (R.divPullback g D)) :
    (upgradedPseudoRuleOfRule R hsmm_map).toNatTrans ≫ targetSMMFst R hsmm_map =
      𝟙 (F ⋙ uliftFunctor.{d, w}) := by
  apply NatTrans.ext
  funext S
  apply ConcreteCategory.hom_ext
  rintro ⟨x⟩
  rfl

/-- The second projection of `upgradedPseudoRuleOfRule.toNatTrans` assigns the strict divisor
isomorphism class `[assign S x]`. -/
theorem upgradedPseudoRuleOfRule_toNatTrans_snd {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, w, d, e} F S' Div)
    (hsmm_map : ∀ {S T : Base} (g : T ⟶ S) (x : F.obj (op S)) (D : Div S),
      R.smmObj x D → R.smmObj (F.map g.op x) (R.divPullback g D))
    (S : Base) (x : F.obj (op S)) :
    ((upgradedPseudoRuleOfRule R hsmm_map).toNatTrans ≫ targetSMMSnd R hsmm_map).app (op S)
        (ULift.up x) =
      ULift.up (Quotient.mk (R.divSetoid S) (R.assign S x)) :=
  rfl

/-- Composing the upgraded natural transformation with the scalar projection recovers
`R.toNatTrans` lifted to `max w d`. -/
theorem upgradedPseudoRuleOfRule_factors_scalar {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, w, d, e} F S' Div)
    (hsmm_map : ∀ {S T : Base} (g : T ⟶ S) (x : F.obj (op S)) (D : Div S),
      R.smmObj x D → R.smmObj (F.map g.op x) (R.divPullback g D)) :
    (upgradedPseudoRuleOfRule R hsmm_map).toNatTrans ≫ targetSMMToScalar R hsmm_map =
      Functor.whiskerRight R.toNatTrans uliftFunctor.{d, w} := by
  apply NatTrans.ext
  funext S
  apply ConcreteCategory.hom_ext
  rintro ⟨x⟩
  rfl

/-- The unconditional full scheme-level Weierstrass rule `k σ + p π^* Δ` restricted to any open
subscheme `U ⊆ Spec ℤ[f, g]` (in particular `S_{Δ≠0}` or `S_klt ∩ S_min ∩ S_{Δ≠0}`). -/
def weierstrassOpenRuleNoInput (U : (weierstrassParamScheme.{u}).Opens) (k p : ℤ)
    [(idealModule (infinitySmoothSection weierstrassUniversalCurve)).IsQuasicoherent] :
    PseudoFunctorialDivisorRule.{u + 1, u, u, u + 1, u}
      (yoneda.obj U.toScheme)
      (yoneda.obj discriminantParamScheme.{u})
      SecDiscPair :=
  comapPseudoRule (weierstrassSectionDiscriminantRuleFullNoInput k p) (openSubfunctorInclusion U)

/-- Its induced natural transformation is `yoneda.map (U.ι ≫ weierstrassDiscriminantHom)`. -/
theorem weierstrassOpenRuleNoInput_toNatTrans (U : (weierstrassParamScheme.{u}).Opens) (k p : ℤ)
    [(idealModule (infinitySmoothSection weierstrassUniversalCurve)).IsQuasicoherent] :
    (weierstrassOpenRuleNoInput U k p).toNatTrans =
      yoneda.map (U.ι ≫ weierstrassDiscriminantHom.{u}) := by
  ext S x
  exact (Category.assoc x U.ι weierstrassDiscriminantHom.{u}).symm

/-- Stability of `smmObj` under pullback for `weierstrassOpenRuleNoInput`. -/
theorem weierstrassOpenRuleNoInput_smm_map (U : (weierstrassParamScheme.{u}).Opens) (k p : ℤ)
    [(idealModule (infinitySmoothSection weierstrassUniversalCurve)).IsQuasicoherent]
    {S T : Scheme.{u}} (g : T ⟶ S) (x : (yoneda.obj U.toScheme).obj (op S)) (D : SecDiscPair S)
    (h : (weierstrassOpenRuleNoInput U k p).smmObj x D) :
    (weierstrassOpenRuleNoInput U k p).smmObj
      ((yoneda.obj U.toScheme).map g.op x)
      ((weierstrassOpenRuleNoInput U k p).divPullback g D) :=
  smmObj_map_of_iso_assign (weierstrassOpenRuleNoInput U k p) (fun _ _ => Iff.rfl) g x D h

/-- **Upgraded Weierstrass open-subfunctor rule**: sends every family `x : S ⟶ U` to the full
pair `(x, [k σ_S + p π^* Δ_S])` in `targetSMMFunctorOfRule` rather than only the scalar
discriminant `Δ(f_S, g_S)`. -/
def weierstrassOpenUpgradedRuleNoInput (U : (weierstrassParamScheme.{u}).Opens) (k p : ℤ)
    [(idealModule (infinitySmoothSection weierstrassUniversalCurve)).IsQuasicoherent] :
    PseudoFunctorialDivisorRule.{u + 1, u, u + 1, u + 1, u}
      (yoneda.obj U.toScheme ⋙ uliftFunctor.{u + 1, u})
      (targetSMMFunctorOfRule
        (weierstrassOpenRuleNoInput U k p)
        (weierstrassOpenRuleNoInput_smm_map U k p))
      SecDiscPair :=
  upgradedPseudoRuleOfRule
    (weierstrassOpenRuleNoInput U k p)
    (weierstrassOpenRuleNoInput_smm_map U k p)

/-- The upgraded open Weierstrass rule preserves families and recovers the lifted scalar rule. -/
theorem weierstrassOpenUpgradedRuleNoInput_factors_scalar
    (U : (weierstrassParamScheme.{u}).Opens) (k p : ℤ)
    [(idealModule (infinitySmoothSection weierstrassUniversalCurve)).IsQuasicoherent] :
    (weierstrassOpenUpgradedRuleNoInput U k p).toNatTrans ≫
      targetSMMToScalar
        (weierstrassOpenRuleNoInput U k p)
        (weierstrassOpenRuleNoInput_smm_map U k p) =
    Functor.whiskerRight (yoneda.map (U.ι ≫ weierstrassDiscriminantHom.{u}))
      uliftFunctor.{u + 1, u} := by
  rw [weierstrassOpenUpgradedRuleNoInput, upgradedPseudoRuleOfRule_factors_scalar,
    weierstrassOpenRuleNoInput_toNatTrans]

/-- **Groupoid-core natural transformation**: restricting any `PseudoFunctorialDivisorRule`
to the maximal subgroupoid `Core Base` yields a natural transformation on `(Core Base)ᵒᵖ`. -/
def groupoidCoreNatTrans {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, w, d, e} F S' Div) :
    (Core.inclusion Base).op ⋙ F ⟶ (Core.inclusion Base).op ⋙ S' :=
  Functor.whiskerLeft (Core.inclusion Base).op R.toNatTrans

/-- A groupoid-level divisor rule encoding **A2** (isomorphism invariance: every isomorphism
`α : x ⟶ y` in the groupoid `F S` induces a divisor isomorphism `assignMapIso α`) and **A3**
(pseudofunctorial base-change compatibility). -/
structure FamilyDivisorGrpdRule {Base : Type u} [Category.{v} Base]
    (F : Base → Type w) (Div : Base → Type d) [∀ S, Groupoid.{e} (F S)] where
  /-- Divisor isomorphisms over `S`. -/
  DivIso : ∀ {S : Base}, Div S → Div S → Type e'
  /-- Reflexivity of divisor isomorphisms. -/
  divIsoRefl : ∀ {S : Base} (D : Div S), DivIso D D
  /-- Symmetry of divisor isomorphisms. -/
  divIsoSymm : ∀ {S : Base} {D₁ D₂ : Div S}, DivIso D₁ D₂ → DivIso D₂ D₁
  /-- Transitivity of divisor isomorphisms. -/
  divIsoTrans : ∀ {S : Base} {D₁ D₂ D₃ : Div S}, DivIso D₁ D₂ → DivIso D₂ D₃ → DivIso D₁ D₃
  /-- Pullback of families along `g : T ⟶ S`. -/
  famPullback : ∀ {S T : Base}, (T ⟶ S) → F S ⥤ F T
  /-- Pullback of divisors along `g : T ⟶ S`. -/
  divPullback : ∀ {S T : Base}, (T ⟶ S) → Div S → Div T
  /-- Pullback preserves divisor isomorphisms. -/
  divPullbackMapIso : ∀ {S T : Base} (g : T ⟶ S) {D₁ D₂ : Div S},
    DivIso D₁ D₂ → DivIso (divPullback g D₁) (divPullback g D₂)
  /-- Assigned divisor for each family object `x : F S`. -/
  assign : ∀ (S : Base), F S → Div S
  /-- **Axiom A2 (isomorphism invariance)**: every isomorphism of families induces a divisor
  isomorphism. -/
  assignMapIso : ∀ {S : Base} {x y : F S}, (x ⟶ y) → DivIso (assign S x) (assign S y)
  /-- **Axiom A3 (base-change compatibility)**: `assign T (g^* x) ≅ g^* (assign S x)`. -/
  assignBaseChange : ∀ {S T : Base} (g : T ⟶ S) (x : F S),
    DivIso (assign T ((famPullback g).obj x)) (divPullback g (assign S x))

namespace FamilyDivisorGrpdRule

/-- Objects of the target groupoid over `S` for a rule `R`: pairs `(x, D)` of a family and an
assigned divisor. Indexing by `R` allows Lean to synthesize `targetGrpd` automatically. -/
structure TargetObj {Base : Type u} [Category.{v} Base]
    {F : Base → Type w} {Div : Base → Type d} [∀ S, Groupoid.{e} (F S)]
    (R : FamilyDivisorGrpdRule.{u, v, w, d, e, e'} F Div) (S : Base) : Type (max w d) where
  /-- The family object over `S`. -/
  fam : F S
  /-- The assigned divisor object over `S`. -/
  div : Div S

/-- Morphisms in `R.TargetObj S`: an isomorphism of families together with existence of a
canonical divisor isomorphism. (Using `Nonempty (R.DivIso ...)` ensures all groupoid coherence
laws follow from those of `F S` and proof irrelevance.) -/
@[ext]
structure TargetHom {Base : Type u} [Category.{v} Base]
    {F : Base → Type w} {Div : Base → Type d} [∀ S, Groupoid.{e} (F S)]
    {R : FamilyDivisorGrpdRule.{u, v, w, d, e, e'} F Div} {S : Base}
    (p q : R.TargetObj S) : Type e where
  /-- Isomorphism between the underlying families. -/
  homFam : p.fam ⟶ q.fam
  /-- Existence of a canonical isomorphism between the divisors. -/
  isoDiv : Nonempty (R.DivIso p.div q.div)

/-- The groupoid structure on `R.TargetObj S`. -/
instance targetGrpd {Base : Type u} [Category.{v} Base]
    {F : Base → Type w} {Div : Base → Type d} [∀ S, Groupoid.{e} (F S)]
    (R : FamilyDivisorGrpdRule.{u, v, w, d, e, e'} F Div) (S : Base) :
    Groupoid.{e} (R.TargetObj S) where
  Hom p q := TargetHom p q
  id p := ⟨𝟙 p.fam, ⟨R.divIsoRefl p.div⟩⟩
  comp f g :=
    ⟨f.homFam ≫ g.homFam,
      let ⟨α⟩ := f.isoDiv
      let ⟨β⟩ := g.isoDiv
      ⟨R.divIsoTrans α β⟩⟩
  id_comp f := by ext; exact Category.id_comp f.homFam
  comp_id f := by ext; exact Category.comp_id f.homFam
  assoc f g h := by ext; exact Category.assoc f.homFam g.homFam h.homFam
  inv f :=
    ⟨Groupoid.inv f.homFam,
      let ⟨α⟩ := f.isoDiv
      ⟨R.divIsoSymm α⟩⟩
  inv_comp f := by ext; exact Groupoid.inv_comp f.homFam
  comp_inv f := by ext; exact Groupoid.comp_inv f.homFam

/-- For every base `S`, a `FamilyDivisorGrpdRule` induces a genuine groupoid functor
`F S ⥤ R.TargetObj S` sending `x ↦ (x, assign S x)` and `α ↦ (α, ⟨assignMapIso α⟩)`. -/
def toTargetFunctor {Base : Type u} [Category.{v} Base]
    {F : Base → Type w} {Div : Base → Type d} [∀ S, Groupoid.{e} (F S)]
    (R : FamilyDivisorGrpdRule.{u, v, w, d, e, e'} F Div) (S : Base) :
    F S ⥤ R.TargetObj S where
  obj x := ⟨x, R.assign S x⟩
  map α := ⟨α, ⟨R.assignMapIso α⟩⟩
  map_id _ := TargetHom.ext rfl
  map_comp _ _ := TargetHom.ext rfl

/-- The setoid identifying isomorphic objects in a groupoid `F S`. -/
def famSetoid {Base : Type u} [Category.{v} Base]
    {F : Base → Type w} {Div : Base → Type d} [∀ S, Groupoid.{e} (F S)]
    (_R : FamilyDivisorGrpdRule.{u, v, w, d, e, e'} F Div) (S : Base) : Setoid (F S) where
  r x y := Nonempty (x ⟶ y)
  iseqv :=
    ⟨fun x => ⟨𝟙 x⟩,
     fun ⟨α⟩ => ⟨Groupoid.inv α⟩,
     fun ⟨α⟩ ⟨β⟩ => ⟨α ≫ β⟩⟩

/-- The setoid identifying isomorphic objects in `R.TargetObj S`. -/
def targetSetoid {Base : Type u} [Category.{v} Base]
    {F : Base → Type w} {Div : Base → Type d} [∀ S, Groupoid.{e} (F S)]
    (R : FamilyDivisorGrpdRule.{u, v, w, d, e, e'} F Div) (S : Base) :
    Setoid (R.TargetObj S) where
  r p q := Nonempty (p ⟶ q)
  iseqv :=
    ⟨fun p => ⟨𝟙 p⟩,
     fun ⟨α⟩ => ⟨Groupoid.inv α⟩,
     fun ⟨α⟩ ⟨β⟩ => ⟨α ≫ β⟩⟩

/-- **Birkar `prop-rule-natural-transformation` (Part 2)**: `toTargetFunctor` induces a natural
identity on isomorphism classes commuting with pullback along every `g : T ⟶ S`. -/
theorem toTarget_isoClasses_natural {Base : Type u} [Category.{v} Base]
    {F : Base → Type w} {Div : Base → Type d} [∀ S, Groupoid.{e} (F S)]
    (R : FamilyDivisorGrpdRule.{u, v, w, d, e, e'} F Div)
    {S T : Base} (g : T ⟶ S) (x : F S) :
    Quotient.mk (R.targetSetoid T) ((R.toTargetFunctor T).obj ((R.famPullback g).obj x)) =
      Quotient.mk (R.targetSetoid T)
        ⟨(R.famPullback g).obj x, R.divPullback g (R.assign S x)⟩ :=
  Quotient.sound ⟨⟨𝟙 ((R.famPullback g).obj x), ⟨R.assignBaseChange g x⟩⟩⟩

end FamilyDivisorGrpdRule

/-- Any `PseudoFunctorialDivisorRule` defines a `FamilyDivisorGrpdRule` on the discrete groupoids
`Discrete (F.obj (op S))`. -/
def pseudoRuleToDiscreteGroupoidRule {Base : Type u} [Category.{v} Base]
    {F S' : Baseᵒᵖ ⥤ Type w} {Div : Base → Type d}
    (R : PseudoFunctorialDivisorRule.{u, v, w, d, e} F S' Div) :
    FamilyDivisorGrpdRule.{u, v, w, d, w, e} (fun S => Discrete (F.obj (op S))) Div where
  DivIso := R.DivIso
  divIsoRefl := R.divIsoRefl
  divIsoSymm := R.divIsoSymm
  divIsoTrans := R.divIsoTrans
  famPullback g := Discrete.functor fun x => Discrete.mk (F.map g.op x)
  divPullback := R.divPullback
  divPullbackMapIso := R.divPullbackMapIso
  assign S x := R.assign S x.as
  assignMapIso := by
    intro S x y α
    have h : x = y := Discrete.ext (Discrete.eq_of_hom α)
    subst h
    exact R.divIsoRefl _
  assignBaseChange g x := R.assign_baseChange g x.as

/-! ## 4. `𝔾_m`-Weighted Scaling `(f, g) ↦ (u^4 f, u^6 g)` & `CoarseModuliSpace` Instantiation -/

/-- Re-export of `StringTheory.weierstrassDiscriminant_rescale`:
`Δ(u^4 f, u^6 g) = u^12 Δ(f, g)` over any commutative ring `R`. -/
theorem weierstrassDiscriminant_gm_rescale {R : Type*} [CommRing R] (u f g : R) :
    weierstrassDiscriminant (u ^ 4 * f) (u ^ 6 * g) = u ^ 12 * weierstrassDiscriminant f g :=
  weierstrassDiscriminant_rescale u f g

/-- Re-export of `StringTheory.span_weierstrassDiscriminant_rescale`: for any unit `u`,
`⟨Δ(u^4 f, u^6 g)⟩ = ⟨Δ(f, g)⟩`. -/
theorem span_weierstrassDiscriminant_gm_rescale {R : Type*} [CommRing R]
    {u : R} (hu : IsUnit u) (f g : R) :
    Ideal.span ({weierstrassDiscriminant (u ^ 4 * f) (u ^ 6 * g)} : Set R) =
      Ideal.span ({weierstrassDiscriminant f g} : Set R) :=
  span_weierstrassDiscriminant_rescale hu f g

/-- The vanishing locus `V(Δ) ⊆ Spec R` is strictly invariant under unit `𝔾_m`-rescaling
`(f, g) ↦ (u^4 f, u^6 g)`. -/
theorem zeroLocus_weierstrassDiscriminant_gm_rescale {R : Type*} [CommRing R]
    {u : R} (hu : IsUnit u) (f g : R) :
    PrimeSpectrum.zeroLocus ({weierstrassDiscriminant (u ^ 4 * f) (u ^ 6 * g)} : Set R) =
      PrimeSpectrum.zeroLocus ({weierstrassDiscriminant f g} : Set R) := by
  rw [← PrimeSpectrum.zeroLocus_span, span_weierstrassDiscriminant_gm_rescale hu f g,
    PrimeSpectrum.zeroLocus_span]

/-- The smooth open locus `D(Δ) ⊆ Spec R` is strictly invariant under unit `𝔾_m`-rescaling
`(f, g) ↦ (u^4 f, u^6 g)`. -/
theorem basicOpen_weierstrassDiscriminant_gm_rescale {R : Type*} [CommRing R]
    {u : R} (hu : IsUnit u) (f g : R) :
    PrimeSpectrum.basicOpen (weierstrassDiscriminant (u ^ 4 * f) (u ^ 6 * g)) =
      PrimeSpectrum.basicOpen (weierstrassDiscriminant f g) := by
  apply TopologicalSpace.Opens.ext
  rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, PrimeSpectrum.basicOpen_eq_zeroLocus_compl,
    zeroLocus_weierstrassDiscriminant_gm_rescale hu f g]

/-- Generator map `(f, g) ↦ (u^4 f, u^6 g)` for the `𝔾_m`-weighted scaling action on `R[f, g]`. -/
def gmScaleVec {R : Type u} [CommRing R] (u : Rˣ) : Fin 2 → MvPolynomial (Fin 2) R
  | ⟨0, _⟩ => MvPolynomial.C (u : R) ^ 4 * MvPolynomial.X 0
  | ⟨1, _⟩ => MvPolynomial.C (u : R) ^ 6 * MvPolynomial.X 1

/-- The `𝔾_m`-weighted scaling ring homomorphism `R[f, g] →+* R[f, g]` sending
`(f, g) ↦ (u^4 f, u^6 g)`. -/
def gmScaleRingHom {R : Type u} [CommRing R] (u : Rˣ) :
    MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 2) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (gmScaleVec u)

/-- `gmScaleRingHom 1 = id`. -/
theorem gmScaleRingHom_one {R : Type u} [CommRing R] :
    gmScaleRingHom (1 : Rˣ) = RingHom.id (MvPolynomial (Fin 2) R) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [gmScaleRingHom]
  · intro i
    fin_cases i <;> simp [gmScaleRingHom, gmScaleVec]

/-- Composition law for `gmScaleRingHom`: scaling by `v` then `u` equals scaling by `u * v`. -/
theorem gmScaleRingHom_comp {R : Type u} [CommRing R] (u v : Rˣ) :
    (gmScaleRingHom u).comp (gmScaleRingHom v) = gmScaleRingHom (u * v) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [gmScaleRingHom]
  · intro i
    fin_cases i <;>
      simp [gmScaleRingHom, gmScaleVec, map_mul, map_pow, Units.val_mul] <;>
      ring

/-- The `𝔾_m`-weighted scaling ring automorphism `R[f, g] ≃+* R[f, g]`. -/
def gmScaleRingEquiv {R : Type u} [CommRing R] (u : Rˣ) :
    MvPolynomial (Fin 2) R ≃+* MvPolynomial (Fin 2) R where
  toFun := gmScaleRingHom u
  invFun := gmScaleRingHom u⁻¹
  left_inv p := by
    have h := congrArg (fun φ => φ p) (gmScaleRingHom_comp u⁻¹ u)
    simpa [inv_mul_cancel, gmScaleRingHom_one] using h
  right_inv p := by
    have h := congrArg (fun φ => φ p) (gmScaleRingHom_comp u u⁻¹)
    simpa [mul_inv_cancel, gmScaleRingHom_one] using h
  map_mul' := (gmScaleRingHom u).map_mul
  map_add' := (gmScaleRingHom u).map_add

/-- Action of `gmScaleRingHom u` on the universal discriminant over `R`. -/
theorem gmScaleRingHom_discriminant {R : Type u} [CommRing R] (u : Rˣ) :
    gmScaleRingHom u (weierstrassDiscriminant
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) (MvPolynomial.X 1)) =
      MvPolynomial.C (u : R) ^ 12 *
        weierstrassDiscriminant
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) (MvPolynomial.X 1) := by
  unfold weierstrassDiscriminant
  simp only [map_add, map_mul, map_pow, map_ofNat]
  change 4 * (gmScaleRingHom u (MvPolynomial.X 0)) ^ 3 +
      27 * (gmScaleRingHom u (MvPolynomial.X 1)) ^ 2 = _
  simp only [gmScaleRingHom, MvPolynomial.eval₂Hom_X']
  change 4 * (MvPolynomial.C (u : R) ^ 4 * MvPolynomial.X 0) ^ 3 +
      27 * (MvPolynomial.C (u : R) ^ 6 * MvPolynomial.X 1) ^ 2 = _
  ring

/-- The `𝔾_m`-weighted scaling scheme automorphism of `Spec R[f, g]` induced by `u : Rˣ`. -/
def gmScaleSpecAut {R : Type u} [CommRing R] (u : Rˣ) :
    Spec (CommRingCat.of (MvPolynomial (Fin 2) R)) ≅
      Spec (CommRingCat.of (MvPolynomial (Fin 2) R)) where
  hom := Spec.map (CommRingCat.ofHom (gmScaleRingHom u))
  inv := Spec.map (CommRingCat.ofHom (gmScaleRingHom u⁻¹))
  hom_inv_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, gmScaleRingHom_comp,
      mul_inv_cancel, gmScaleRingHom_one, CommRingCat.ofHom_id, Spec.map_id]
  inv_hom_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, gmScaleRingHom_comp,
      inv_mul_cancel, gmScaleRingHom_one, CommRingCat.ofHom_id, Spec.map_id]

/-- The smooth open locus `D(Δ) ⊆ Spec R[f, g]` over any commutative ring `R`. -/
abbrev weierstrassSmoothOpensOver (R : Type u) [CommRing R] :
    (Spec (CommRingCat.of (MvPolynomial (Fin 2) R))).Opens :=
  PrimeSpectrum.basicOpen (weierstrassDiscriminant
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) (MvPolynomial.X 1))

/-- The `𝔾_m`-weighted scaling automorphism preserves `D(Δ) ⊆ Spec R[f, g]`. -/
theorem gmScaleSpecAut_preimage_basicOpen_discriminant {R : Type u} [CommRing R] (u : Rˣ) :
    (gmScaleSpecAut u).hom ⁻¹ᵁ weierstrassSmoothOpensOver R = weierstrassSmoothOpensOver R := by
  change Spec.map (CommRingCat.ofHom (gmScaleRingHom u)) ⁻¹ᵁ PrimeSpectrum.basicOpen _ = _
  rw [SpecMap_preimage_basicOpen]
  change PrimeSpectrum.basicOpen (gmScaleRingHom u _) = _
  rw [gmScaleRingHom_discriminant, ← weierstrassDiscriminant_rescale]
  exact basicOpen_weierstrassDiscriminant_gm_rescale
    (IsUnit.map (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R) u.isUnit) _ _

/-- The `𝔾_m`-weighted scaling action restricts to a scheme automorphism of `D(Δ) ⊆ Spec R[f, g]`
for every commutative ring `R` and every unit `u : Rˣ`. -/
def gmScaleSmoothAut {R : Type u} [CommRing R] (u : Rˣ) :
    (weierstrassSmoothOpensOver R).toScheme ≅ (weierstrassSmoothOpensOver R).toScheme :=
  let U := weierstrassSmoothOpensOver R
  have hrange : ∀ v : Rˣ, Set.range (U.ι ≫ (gmScaleSpecAut v).hom) ⊆ Set.range U.ι := by
    intro v
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change x.val ∈ (gmScaleSpecAut v).hom ⁻¹ᵁ U
    rw [gmScaleSpecAut_preimage_basicOpen_discriminant v]
    exact x.2
  { hom := IsOpenImmersion.lift U.ι (U.ι ≫ (gmScaleSpecAut u).hom) (hrange u)
    inv := IsOpenImmersion.lift U.ι (U.ι ≫ (gmScaleSpecAut u⁻¹).hom) (hrange u⁻¹)
    hom_inv_id := by
      rw [← cancel_mono U.ι, Category.assoc, IsOpenImmersion.lift_fac,
        ← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc]
      change U.ι ≫ (gmScaleSpecAut u).hom ≫ (gmScaleSpecAut u).inv = 𝟙 _ ≫ U.ι
      rw [(gmScaleSpecAut u).hom_inv_id, Category.comp_id, Category.id_comp]
    inv_hom_id := by
      rw [← cancel_mono U.ι, Category.assoc, IsOpenImmersion.lift_fac,
        ← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc]
      change U.ι ≫ (gmScaleSpecAut u).inv ≫ (gmScaleSpecAut u).hom = 𝟙 _ ≫ U.ι
      rw [(gmScaleSpecAut u).inv_hom_id, Category.comp_id, Category.id_comp] }

/-- Instantiation of `Core.pseudo_moduli_morphism_exists_unique` on the scalar-target open
Weierstrass rule `weierstrassOpenRuleNoInput U k p`. -/
theorem weierstrassOpenRuleNoInput_moduli_morphism
    (U : (weierstrassParamScheme.{u}).Opens) (k p : ℤ)
    [(idealModule (infinitySmoothSection weierstrassUniversalCurve)).IsQuasicoherent] :
    ∃! ρ : U.toScheme ⟶ discriminantParamScheme.{u},
      (coarseModuliSpaceYoneda U.toScheme).classify ≫ yoneda.map ρ =
        (weierstrassOpenRuleNoInput U k p).toNatTrans ≫
          (coarseModuliSpaceYoneda discriminantParamScheme.{u}).classify :=
  pseudo_moduli_morphism_exists_unique
    (weierstrassOpenRuleNoInput U k p)
    (coarseModuliSpaceYoneda U.toScheme)
    (coarseModuliSpaceYoneda discriminantParamScheme.{u})

/-- **Coarse moduli morphism for the upgraded `(X_S, [D_S])`-target open Weierstrass rule**:
instantiates `Core.pseudo_moduli_morphism_exists_unique_ulift` taking explicit
`CoarseModuliSpaceULift` structures for the source open subfunctor (e.g., weighted `𝔾_m`-quotient)
and for the upgraded target functor `𝔖_{Ξ'}` (Birkar Moduli Theorem 1.14). -/
theorem weierstrassOpenUpgradedRuleNoInput_moduli_morphism
    (U : (weierstrassParamScheme.{u}).Opens) (k p : ℤ)
    [(idealModule (infinitySmoothSection weierstrassUniversalCurve)).IsQuasicoherent]
    (MF : CoarseModuliSpaceULift.{u + 1, u, u + 1}
      (yoneda.obj U.toScheme ⋙ uliftFunctor.{u + 1, u}))
    (MS' : CoarseModuliSpaceULift.{u + 1, u, u + 1}
      (targetSMMFunctorOfRule
        (weierstrassOpenRuleNoInput U k p)
        (weierstrassOpenRuleNoInput_smm_map U k p))) :
    ∃! ρ : MF.space ⟶ MS'.space,
      MF.classify ≫ Functor.whiskerRight (yoneda.map ρ) uliftFunctor.{u + 1, u} =
        (weierstrassOpenUpgradedRuleNoInput U k p).toNatTrans ≫ MS'.classify :=
  pseudo_moduli_morphism_exists_unique_ulift
    (weierstrassOpenUpgradedRuleNoInput U k p)
    MF
    MS'

/-- Specialization of `weierstrassOpenUpgradedRuleNoInput_moduli_morphism` to
`L.totalOpens = S_klt ∩ S_min ∩ S_{Δ≠0}`. -/
theorem OpenKltMinLocus.moduli_morphism
    (L : OpenKltMinLocus.{u}) (k p : ℤ)
    [(idealModule (infinitySmoothSection weierstrassUniversalCurve)).IsQuasicoherent]
    (MF : CoarseModuliSpaceULift.{u + 1, u, u + 1}
      (yoneda.obj L.totalOpens.toScheme ⋙ uliftFunctor.{u + 1, u}))
    (MS' : CoarseModuliSpaceULift.{u + 1, u, u + 1}
      (targetSMMFunctorOfRule
        (weierstrassOpenRuleNoInput L.totalOpens k p)
        (weierstrassOpenRuleNoInput_smm_map L.totalOpens k p))) :
    ∃! ρ : MF.space ⟶ MS'.space,
      MF.classify ≫ Functor.whiskerRight (yoneda.map ρ) uliftFunctor.{u + 1, u} =
        (weierstrassOpenUpgradedRuleNoInput L.totalOpens k p).toNatTrans ≫ MS'.classify :=
  weierstrassOpenUpgradedRuleNoInput_moduli_morphism L.totalOpens k p MF MS'

end BirkarProblem6.Rules

end
