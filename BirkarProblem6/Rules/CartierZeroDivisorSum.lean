import Mathlib
import Aglib.AlgebraicGeometry.IdealSheaf.Cartier.Product
import Aglib.AlgebraicGeometry.Modules.Invertible.Tensor
import Aglib.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
import BirkarProblem6.Rules.CartierZeroRule

/-!
# Sums of relative effective Cartier divisors

Let `i₁ : D₁ ⟶ X`, `i₂ : D₂ ⟶ X` be two closed immersions whose ideal modules are locally
free of rank one (effective Cartier divisors of `X`).  Their **sum** `D₁ + D₂` is the closed
subscheme cut out by the product of the kernel ideal-sheaf data, `i₁.ker * i₂.ker`.  Its ideal
module is locally free of rank one as well: Aglib's `Cartier.cartierIdealTensorProduct`
identifies it with `tensorSheaf X (idealModule i₁) (idealModule i₂)`, and
`tensorSheaf_locallyRankOne` gives rank one of the tensor product.

Consequently, if the sum is flat over a base `p : X ⟶ S`, then it is a *relative* effective
Cartier divisor over `p` (`isRelativeEffectiveCartier_ker_mul`).  Moreover, flatness over the
base is automatic when the two summands are flat closed immersions with locally rank-one
ideal modules (`flat_ker_mul_subschemeι_comp`): locally the first ideal is principal with a
nonzerodivisor generator `a` whose quotient is flat over the base, and
`0 → A/J → A/(aJ) → A/(a) → 0` shows `A/(aJ)` is flat over the base.  Hence the sum of two
relative effective Cartier divisors over `p` is again relative effective Cartier without any
extra flatness hypothesis (`isRelativeEffectiveCartier_ker_mul'`).  This is the general
`CartierZeroDivisorObj`-level addition needed for the summands `σ` and `π^*Δ` of the
section–discriminant rule (`k σ + p π^* Δ`).
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.Rules

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.Invertible
open AlgebraicGeometry.Scheme.Hom.Cartier
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

/-- **Rank one for the sum.** The ideal module of the sum `i₁.ker * i₂.ker` of two effective
Cartier closed immersions is locally free of rank one. -/
theorem idealModule_ker_mul_subschemeι_isLocallyRankOne {X D₁ D₂ : Scheme.{u}}
    (i₁ : D₁ ⟶ X) (i₂ : D₂ ⟶ X) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (h₁ : IsLocallyRankOne X (idealModule i₁)) (h₂ : IsLocallyRankOne X (idealModule i₂)) :
    IsLocallyRankOne X (idealModule (i₁.ker * i₂.ker).subschemeι) := by
  obtain ⟨e, _⟩ := cartierIdealTensorProduct.{u} X D₁ D₂ i₁ i₂
    (inferInstance : IsClosedImmersion i₁) (inferInstance : IsClosedImmersion i₂) h₁ h₂
  exact isLocallyRankOne_of_iso X e (tensorSheaf_locallyRankOne X _ _ h₁ h₂)

/-- **The sum of two relative effective Cartier divisors** is relative effective Cartier, once
it is flat over the base. (When both summands are themselves relative effective Cartier over
`p`, flatness of the sum is automatic; see `isRelativeEffectiveCartier_ker_mul'`.) -/
theorem isRelativeEffectiveCartier_ker_mul {X S D₁ D₂ : Scheme.{u}} (p : X ⟶ S)
    (i₁ : D₁ ⟶ X) (i₂ : D₂ ⟶ X) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (h₁ : IsLocallyRankOne X (idealModule i₁)) (h₂ : IsLocallyRankOne X (idealModule i₂))
    (hflat : Flat ((i₁.ker * i₂.ker).subschemeι ≫ p)) :
    IsRelativeEffectiveCartier (i₁.ker * i₂.ker).subschemeι p where
  isClosedImmersion := inferInstance
  isLocallyRankOne := idealModule_ker_mul_subschemeι_isLocallyRankOne i₁ i₂ h₁ h₂
  flat := hflat

/-- The sum closed immersion of two effective Cartier divisors. -/
abbrev kerMulI (X : Scheme.{u}) {D₁ D₂ : Scheme.{u}} (i₁ : D₁ ⟶ X) (i₂ : D₂ ⟶ X) :
    (i₁.ker * i₂.ker).subscheme ⟶ X :=
  (i₁.ker * i₂.ker).subschemeι

/-- The ideal module of the sum is locally free of rank one (restated for `kerMulI`). -/
theorem kerMulI_isLocallyRankOne {X D₁ D₂ : Scheme.{u}}
    (i₁ : D₁ ⟶ X) (i₂ : D₂ ⟶ X) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (h₁ : IsLocallyRankOne X (idealModule i₁)) (h₂ : IsLocallyRankOne X (idealModule i₂)) :
    IsLocallyRankOne X (idealModule (kerMulI X i₁ i₂)) :=
  idealModule_ker_mul_subschemeι_isLocallyRankOne i₁ i₂ h₁ h₂

/-- **The sum of two effective Cartier divisors is an effective Cartier divisor** (absolute
statement, no flatness hypothesis): the closed immersion i₁.ker * i₂.ker is a closed
immersion whose ideal module is locally free of rank one. -/
theorem isEffectiveCartier_ker_mul {X D₁ D₂ : Scheme.{u}}
    (i₁ : D₁ ⟶ X) (i₂ : D₂ ⟶ X) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (h₁ : IsLocallyRankOne X (idealModule i₁)) (h₂ : IsLocallyRankOne X (idealModule i₂)) :
    IsEffectiveCartier (i₁.ker * i₂.ker).subschemeι where
  isClosedImmersion := inferInstance
  isLocallyRankOne := idealModule_ker_mul_subschemeι_isLocallyRankOne i₁ i₂ h₁ h₂

namespace CartierSumFlat

open scoped Pointwise TensorProduct

universe uR uM uN uP

/-- The middle term of a short exact sequence of modules with flat outer terms is flat.
Ported from TauCeti (Apache-2.0), file `TauCeti/RingTheory/Flat/Extensions.lean`, lemma
`Function.Exact.flat_of_injective_of_surjective`. -/
theorem flat_of_injective_of_surjective {R : Type uR} {M : Type uM} {N : Type uN} {P : Type uP}
    [CommRing R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    {f : M →ₗ[R] N} {g : N →ₗ[R] P} (h : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    [Module.Flat R M] [Module.Flat R P] : Module.Flat R N := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro A B _ _ _ _ i hi
  exact LinearMap.injective_of_surjective_of_injective_of_injective
    (0 : Unit →ₗ[R] A ⊗[R] M) (f.lTensor A) (g.lTensor A)
    (0 : Unit →ₗ[R] B ⊗[R] M) (f.lTensor B) (g.lTensor B)
    (0 : Unit →ₗ[R] Unit) (i.rTensor M) (i.rTensor N) (i.rTensor P)
    (by simp) (by simp) (by simp)
    ((LinearMap.exact_zero_iff_injective Unit _).mpr
      (LinearMap.lTensor_injective_of_exact_of_flat g hg f hf h A))
    (lTensor_exact A h hg)
    ((LinearMap.exact_zero_iff_injective Unit _).mpr
      (LinearMap.lTensor_injective_of_exact_of_flat g hg f hf h B))
    (Function.surjective_to_subsingleton _)
    (Module.Flat.rTensor_preserves_injective_linearMap i hi)
    (Module.Flat.rTensor_preserves_injective_linearMap i hi)

/-- Multiplying an ideal by a regular element preserves flatness of the quotient over a
coefficient ring when the quotients by the ideal and by the element are flat.
Ported from TauCeti (Apache-2.0), file `TauCeti/RingTheory/Flat/QuotientRegular.lean`, lemma
`Ideal.flat_quotient_smul`. -/
theorem flat_quotient_smul {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (J : Ideal B) {b : B} (hb : IsSMulRegular B b)
    [Module.Flat R (B ⧸ J)] [Module.Flat R (B ⧸ Ideal.span {b})] :
    Module.Flat R (B ⧸ (b • J)) := by
  have hb' : b ∈ nonZeroDivisors B :=
    (isLeftRegular_iff_isRegular.mp (isLeftRegular_iff.mpr hb)).mem_nonZeroDivisors
  exact flat_of_injective_of_surjective
    (show Function.Exact ((Ideal.mulQuot b J).restrictScalars R)
        ((Ideal.quotOfMul b J).restrictScalars R) from
      Ideal.exact_mulQuot_quotOfMul J)
    (Ideal.mulQuot_injective _ hb') (Ideal.quotOfMul_surjective _)

/-- Flatness of an affine section map followed by a quotient is module flatness for the
induced quotient algebra.
Ported from TauCeti (Apache-2.0), file `TauCeti/AlgebraicGeometry/IdealSheaf/BaseChange.lean`,
lemma `AlgebraicGeometry.Scheme.Hom.flat_appLE_comp_ofHom_quotient_mk_iff`. -/
theorem flat_appLE_comp_ofHom_quotient_mk_iff {X S : Scheme.{u}} (f : X ⟶ S)
    (W : S.Opens) (U : X.affineOpens) (hUW : U.val ≤ f ⁻¹ᵁ W)
    (J : Ideal Γ(X, U)) :
    (f.appLE W U hUW ≫ CommRingCat.ofHom (Ideal.Quotient.mk J)).hom.Flat ↔
      let _ : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
      Module.Flat Γ(S, W) (Γ(X, U) ⧸ J) := by
  let _ : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
  rw [← RingHom.flat_algebraMap_iff, IsScalarTower.algebraMap_eq Γ(S, W) Γ(X, U),
    Ideal.Quotient.algebraMap_eq, RingHom.algebraMap_toAlgebra,
    CommRingCat.hom_comp, CommRingCat.hom_ofHom]

/-- Flatness of a closed subscheme over the base gives flatness of its quotient algebra of
sections over an affine pair of opens.
Ported from TauCeti (Apache-2.0), file `TauCeti/AlgebraicGeometry/IdealSheaf/BaseChange.lean`,
lemma `AlgebraicGeometry.Scheme.IdealSheafData.flat_appLE_comp_ofHom_quotient_mk`. -/
theorem flat_appLE_comp_ofHom_quotient_mk {X S : Scheme.{u}} (I : X.IdealSheafData) (f : X ⟶ S)
    [Flat (I.subschemeι ≫ f)] {W : S.Opens} (hW : IsAffineOpen W) (U : X.affineOpens)
    (hUW : U.val ≤ f ⁻¹ᵁ W) :
    (f.appLE W U hUW ≫ CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))).hom.Flat := by
  have h := (I.subschemeι ≫ f).flat_appLE hW (U.property.preimage I.subschemeι)
    ((Scheme.Hom.preimage_mono _ hUW).trans_eq rfl)
  rw [← Scheme.Hom.appLE_comp_appLE I.subschemeι f W U.val _ hUW le_rfl,
    ← Scheme.Hom.app_eq_appLE,
    AlgebraicGeometry.Scheme.IdealSheafData.subschemeι_app, ← Category.assoc] at h
  exact (RingHom.Flat.respectsIso.cancel_right_isIso _ _).mp h

/-- Flatness of the closed subscheme cut out by `I` restricted to a pair of opens is equivalent
to flatness of its quotient algebra of sections over the base sections.
Ported from TauCeti (Apache-2.0), file `TauCeti/AlgebraicGeometry/IdealSheaf/BaseChange.lean`,
lemma `TauCeti.flat_resLE_subschemeι_iff`. -/
theorem flat_resLE_subschemeι_iff {X S : Scheme.{u}} {I : X.IdealSheafData} {f : X ⟶ S}
    {W : S.Opens} (hW : IsAffineOpen W) (U : X.affineOpens)
    (hUW : U.val ≤ f ⁻¹ᵁ W) :
    Flat ((I.subschemeι ≫ f).resLE W (I.subschemeι ⁻¹ᵁ U.val)
      ((Scheme.Hom.preimage_mono I.subschemeι hUW).trans_eq rfl)) ↔
      (f.appLE W U hUW ≫ CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))).hom.Flat := by
  have : IsAffine W.toScheme := hW
  have : IsAffine (I.subschemeι ⁻¹ᵁ U.val).toScheme := U.property.preimage I.subschemeι
  rw [HasRingHomProperty.iff_of_isAffine (P := @Flat),
    RingHom.Flat.respectsIso.arrow_mk_iso_iff (arrowResLEAppIso _ _ _ _),
    ← Scheme.Hom.appLE_comp_appLE I.subschemeι f W U.val _ hUW le_rfl,
    ← Scheme.Hom.app_eq_appLE,
    AlgebraicGeometry.Scheme.IdealSheafData.subschemeι_app, ← Category.assoc]
  exact RingHom.Flat.respectsIso.cancel_right_isIso _ _

/-- Flatness of a closed subscheme can be checked on affine quotient neighbourhoods of its
points over each affine base open.
Ported from TauCeti (Apache-2.0), file `TauCeti/AlgebraicGeometry/IdealSheaf/BaseChange.lean`,
lemma `AlgebraicGeometry.Scheme.IdealSheafData.flat_subschemeι_comp_of_forall_exists`. -/
theorem flat_subschemeι_comp_of_forall_exists {X S : Scheme.{u}} (I : X.IdealSheafData)
    (f : X ⟶ S)
    (hI : ∀ (W : S.affineOpens) (x : I.subscheme), f (I.subschemeι x) ∈ W.val →
      ∃ (U : X.affineOpens) (hUW : U.val ≤ f ⁻¹ᵁ W.val), I.subschemeι x ∈ U.val ∧
        let _ : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
        Module.Flat Γ(S, W) (Γ(X, U) ⧸ I.ideal U)) :
    Flat (I.subschemeι ≫ f) := by
  letI : IsZariskiLocalAtSource (@Flat.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  letI : IsZariskiLocalAtTarget (@Flat.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (@Flat.{u}) (Q := @RingHom.Flat)
  letI : MorphismProperty.RespectsRight (@Flat.{u}) (@IsOpenImmersion.{u}) :=
    (inferInstance : MorphismProperty.Respects (@Flat.{u}) (@IsOpenImmersion.{u})).toRespectsRight
  apply (IsZariskiLocalAtSource.iff_exists_resLE (P := @Flat.{u})).mpr
  intro x
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f (I.subschemeι x))) TopologicalSpace.isOpen_univ
  obtain ⟨U, hUW, hxU, hflat⟩ := hI ⟨W, hW⟩ x hxW
  refine ⟨W, I.subschemeι ⁻¹ᵁ U.val, hxU,
    (Scheme.Hom.preimage_mono _ hUW).trans_eq rfl, ?_⟩
  rw [flat_resLE_subschemeι_iff hW U hUW,
    flat_appLE_comp_ofHom_quotient_mk_iff f W U hUW]
  exact hflat

/-- For a closed immersion `i`, flatness of `i.ker.subschemeι ≫ p` over `p` is equivalent to
flatness of `i ≫ p` over `p` (they agree after the isomorphism `i.toImage`). -/
theorem flat_ker_subschemeι_comp_iff {X S D : Scheme.{u}} (p : X ⟶ S) (i : D ⟶ X)
    [IsClosedImmersion i] : Flat (i.ker.subschemeι ≫ p) ↔ Flat (i ≫ p) := by
  have hcomp_eq : i.toImage ≫ (i.ker.subschemeι ≫ p) = i ≫ p := by
    rw [← Category.assoc]
    exact congrArg (fun g => g ≫ p) (Scheme.Hom.toImage_imageι (f := i))
  constructor
  · intro h
    haveI := h
    have hc : Flat (i.toImage ≫ (i.ker.subschemeι ≫ p)) := inferInstance
    rw [hcomp_eq] at hc
    exact hc
  · intro h
    have h1 : Flat (i.toImage ≫ (i.ker.subschemeι ≫ p)) := by
      rw [hcomp_eq]
      exact h
    haveI := h1
    have h2 : Flat (inv i.toImage ≫ (i.toImage ≫ (i.ker.subschemeι ≫ p))) := inferInstance
    have heq : inv i.toImage ≫ (i.toImage ≫ (i.ker.subschemeι ≫ p)) =
        i.ker.subschemeι ≫ p := by
      rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
    rw [heq] at h2
    exact h2

/-- Restriction of a nonzerodivisor between affine opens is a nonzerodivisor, since the
restriction map of an affine open inclusion is flat. -/
theorem isSMulRegular_res_of_isAffineOpen {X : Scheme.{u}} {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U) {a : Γ(X, U)}
    (ha : IsSMulRegular Γ(X, U) a) :
    IsSMulRegular Γ(X, V) (X.presheaf.map (homOfLE hVU).op a) := by
  have hVU' : V ≤ (𝟙 X : X ⟶ X) ⁻¹ᵁ U := hVU
  have hm : ((𝟙 X : X ⟶ X).appLE U V hVU') = X.presheaf.map (homOfLE hVU).op := by
    rfl
  have h0 := (𝟙 X : X ⟶ X).flat_appLE hU hV hVU'
  rw [hm] at h0
  letI := (X.presheaf.map (homOfLE hVU).op).hom.toAlgebra
  haveI hmod : Module.Flat Γ(X, U) Γ(X, V) := h0
  have hreg := ha.of_flat (S := Γ(X, V))
  rw [RingHom.algebraMap_toAlgebra] at hreg
  exact hreg

/-- A principal equation of an ideal sheaf restricts to any smaller affine open.
Ported from TauCeti (Apache-2.0), file `TauCeti/AlgebraicGeometry/IdealSheaf/Affine.lean`,
lemma `AlgebraicGeometry.Scheme.IdealSheafData.ideal_eq_span_singleton_of_le`. -/
theorem ideal_eq_span_singleton_of_le {X : Scheme.{u}} (I : X.IdealSheafData)
    {U V : X.affineOpens} (hVU : V.val ≤ U.val) {a : Γ(X, U)}
    (hI : I.ideal U = Ideal.span {a}) :
    I.ideal V = Ideal.span {X.presheaf.map (homOfLE hVU).op a} := by
  rw [← I.map_ideal hVU, hI, Ideal.map_span, Set.image_singleton]
  rfl

/-- **Local regular generator of a Cartier kernel inside any open neighbourhood.**
If `idealModule i` is locally free of rank one, then near every point of any open `W` the
kernel ideal sheaf `i.ker` is generated by a nonzerodivisor on an affine open `U ≤ W`.
Combines Aglib's `exists_affine_regular_idealGenerator_of_isLocallyRankOne` with the shrinking
argument of TauCeti `IsEffectiveCartier.exists_eq_span_singleton_le` (Apache-2.0). -/
theorem ker_ideal_exists_span_singleton_le {X D : Scheme.{u}} (i : D ⟶ X)
    [IsClosedImmersion i] (hi : IsLocallyRankOne X (idealModule i))
    (W : X.Opens) {x : X} (hx : x ∈ W) :
    ∃ U : X.affineOpens, U.val ≤ W ∧ x ∈ U.val ∧
      ∃ a : Γ(X, U), IsSMulRegular Γ(X, U) a ∧ i.ker.ideal U = Ideal.span {a} := by
  obtain ⟨U₀, hU₀, hxU₀, a₀, ha₀, hker₀⟩ :=
    Scheme.Hom.exists_affine_regular_idealGenerator_of_isLocallyRankOne i hi x
  obtain ⟨V, hV, hxV, hVsub⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ W ⊓ U₀ from ⟨hx, hxU₀⟩)
  have hVU₀ : V ≤ U₀ := hVsub.trans inf_le_right
  refine ⟨⟨V, hV⟩, hVsub.trans inf_le_left, hxV,
    X.presheaf.map (homOfLE hVU₀).op a₀, ?_, ?_⟩
  · exact isSMulRegular_res_of_isAffineOpen hU₀ hV hVU₀ ha₀
  · have hIa₀ : i.ker.ideal (⟨U₀, hU₀⟩ : X.affineOpens) = Ideal.span {a₀} :=
      (Scheme.Hom.ker_apply i ⟨U₀, hU₀⟩).trans hker₀
    exact ideal_eq_span_singleton_of_le i.ker (U := ⟨U₀, hU₀⟩) (V := ⟨V, hV⟩) hVU₀ hIa₀

end CartierSumFlat

open CartierSumFlat

/-- **Flatness of the sum closed immersion over the base** (no `Flat` hypothesis on the sum
itself is assumed): if `i₁` and `i₂` are closed immersions with flat structure morphisms
`i₁ ≫ p`, `i₂ ≫ p` and locally rank-one ideal modules on `X`, then the closed subscheme of
`i₁.ker * i₂.ker` is flat over `p : X ⟶ S`.

The proof follows the standard exact-sequence argument (Stacks Project, Katz–Mazur §1.1) as
formalized in TauCeti's `IsRelativeEffectiveCartier.flat_mul_subschemeι_comp`
(`TauCeti/AlgebraicGeometry/EffectiveCartierDivisor/Sum.lean`, Apache-2.0), adapted to Aglib's
kernel-sheaf API: `D₂`'s flatness is transported to `i₂.ker.subschemeι`, and locally on affine
opens `i₁.ker.ideal U = (a)` and `i₂.ker.ideal U = J`, `A/(a)` and `A/J` are flat over `Γ(S, W)`,
so `A/(aJ)` is flat over `Γ(S, W)` via the exact sequence `0 → A/J → A/(aJ) → A/(a) → 0`
(`CartierSumFlat.flat_quotient_smul`).

Note on `_k₂`: the last argument (`_k₂`, local rank one of `idealModule i₂`) is kept
positionally in the signature for compatibility with existing callers, but is not
mathematically needed for this flatness conclusion — the exact-sequence argument
uses only flatness of `A ⧸ i₂.ker.ideal U` and the regular generator `a` of `i₁.ker.ideal U`. -/
theorem flat_ker_mul_subschemeι_comp {X S D₁ D₂ : Scheme.{u}} (p : X ⟶ S)
    (i₁ : D₁ ⟶ X) (i₂ : D₂ ⟶ X) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (h₁ : Flat (i₁ ≫ p)) (h₂ : Flat (i₂ ≫ p))
    (k₁ : IsLocallyRankOne X (idealModule i₁)) (_k₂ : IsLocallyRankOne X (idealModule i₂)) :
    Flat ((i₁.ker * i₂.ker).subschemeι ≫ p) := by
  haveI hflatI : Flat (i₁.ker.subschemeι ≫ p) :=
    (flat_ker_subschemeι_comp_iff p i₁).mpr h₁
  haveI hflatJ : Flat (i₂.ker.subschemeι ≫ p) :=
    (flat_ker_subschemeι_comp_iff p i₂).mpr h₂
  apply flat_subschemeι_comp_of_forall_exists (i₁.ker * i₂.ker) p
  intro W x hxW
  obtain ⟨U, hUW, hxU, a, ha, hIa⟩ :=
    ker_ideal_exists_span_singleton_le i₁ k₁ (p ⁻¹ᵁ W.val) hxW
  refine ⟨U, hUW, hxU, ?_⟩
  letI : Algebra Γ(S, W) Γ(X, U) := (p.appLE W U hUW).hom.toAlgebra
  have hflatI : Module.Flat Γ(S, W) (Γ(X, U) ⧸ i₁.ker.ideal U) :=
    (flat_appLE_comp_ofHom_quotient_mk_iff p W U hUW _).mp
      (flat_appLE_comp_ofHom_quotient_mk i₁.ker p W.property U hUW)
  rw [hIa] at hflatI
  haveI hmodI : Module.Flat Γ(S, W) (Γ(X, U) ⧸ Ideal.span {a}) := hflatI
  haveI hmodJ : Module.Flat Γ(S, W) (Γ(X, U) ⧸ i₂.ker.ideal U) :=
    (flat_appLE_comp_ofHom_quotient_mk_iff p W U hUW _).mp
      (flat_appLE_comp_ofHom_quotient_mk i₂.ker p W.property U hUW)
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, hIa,
    ← Ideal.smul_eq_mul, Submodule.ideal_span_singleton_smul]
  exact flat_quotient_smul (R := Γ(S, W)) (i₂.ker.ideal U) ha

/-- **The sum of two relative effective Cartier divisors is relative effective Cartier**
over any base `p : X ⟶ S`, without assuming flatness of `X` over `S` or of the sum over `S`. -/
theorem isRelativeEffectiveCartier_ker_mul' {X S D₁ D₂ : Scheme.{u}} (p : X ⟶ S)
    (i₁ : D₁ ⟶ X) (i₂ : D₂ ⟶ X) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (h₁ : IsRelativeEffectiveCartier i₁ p) (h₂ : IsRelativeEffectiveCartier i₂ p) :
    IsRelativeEffectiveCartier (i₁.ker * i₂.ker).subschemeι p where
  isClosedImmersion := inferInstance
  isLocallyRankOne := idealModule_ker_mul_subschemeι_isLocallyRankOne i₁ i₂
    h₁.isLocallyRankOne h₂.isLocallyRankOne
  flat := flat_ker_mul_subschemeι_comp p i₁ i₂ h₁.flat h₂.flat
    h₁.isLocallyRankOne h₂.isLocallyRankOne

end BirkarProblem6.Rules
