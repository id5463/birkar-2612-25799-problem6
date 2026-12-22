import Mathlib
import Aglib.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
import Aglib.AlgebraicGeometry.IdealSheaf.BaseChange.Isomorphism
import Aglib.AlgebraicGeometry.IdealSheaf.Invertible.Affine
import Aglib.AlgebraicGeometry.Modules.Invertible.Dual
import Aglib.AlgebraicGeometry.Modules.Invertible.ZeroLocus.Regular
import Aglib.AlgebraicGeometry.Properties.Normal.Basic
import BirkarProblem6.Vendor.LogPairs
import BirkarProblem6.Vendor.LogPairsWitness

/-!
# Aglib-backed Cartier divisors, normal stalks bridge, and higher-dimensional witnesses

This module resolves the two open items in `docs/LookupBeforeWrite.md` (lines 58 & 66–67)
and the note in `BirkarProblem6/Vendor/LogPairs.lean` (line 72), and constructs concrete
1-dimensional and 2-dimensional `NormalVariety` witnesses strictly beyond 0-dimensional
`Spec ℂ` (`BirkarProblem6.Vendor.LogPairsWitness.normalVarietyC`):

1. **Normal stalks bridge** (`Section 1`):
   * `isNormalIntegral_of_normalStalks`: `Scheme.NormalStalks X → IsNormalIntegral X`
     (using Aglib's `AlgebraicGeometry.Scheme.NormalStalks`);
   * `normalStalks_iff_isNormalIntegral`: under `[IsIntegral X]`, the two predicates coincide;
   * `normalStalks_Spec_of_isIntegrallyClosed`: every normal domain `B` yields
     `Scheme.NormalStalks (Spec (.of B))`.
     (Note: `Aglib.AlgebraicGeometry.Properties.Normal.Affine` also proves this as
     `Scheme.isIntegrallyClosed_and_isDomain_stalk_Spec`; it is not in the transitive
     import closure of `CartierZeroRule`, so the 4-line localization proof is given here
     using `StructureSheaf.IsLocalization.to_stalk`.)

2. **Aglib-backed Cartier divisors and line bundles** (`Section 2`):
   * `AglibCartierDivisor V`: wraps a closed immersion `i : D ⟶ V.X.left` satisfying
     Aglib's `Scheme.Hom.IsRelativeEffectiveCartier i V.X.hom`, exposing its ideal
     `LineBundle V.X.left` (`idealLineBundle`), its dual `O_X(D) = I_D^∨`
     (`structureLineBundle`, via Aglib's `dualLineBundle`), and its `PicardGroup` class;
   * `AglibCartierLine V`: pairs an Aglib `LineBundle V.X.left` with a `CartierLine V`
     (and `AglibCartierCombination V` for real linear combinations);
   * **Forgetful bridge** `AglibCartierDivisor.toCartierAtlas` and
     `AglibCartierDivisor.toCartierLine`: built directly from Aglib's
     `Scheme.Hom.exists_affine_regular_idealGenerator_of_isLocallyRankOne`, Noetherian
     compactness, separatedness (`diagonal_isAffine_iff_forall_isAffineOpen_inf`), and
     `Scheme.IdealSheafData.map_ideal`. We prove:
     - chart-independence (`toCartierAtlas_coefficient_eq_ord`);
     - effectiveness (`toCartierLine_divisor_nonneg`);
     - vanishing off the support (`toCartierLine_divisor_eq_zero_of_not_mem_range`);
     - finite support of `ord` on any Noetherian integral scheme (`finite_order_support_prime`);
   * **Principal Cartier divisors** `AglibCartierDivisor.principal` (via Aglib's
     `zeroInclusion`, `nonzero_lineBundleMap_mono`, `zeroIdealLineBundle`,
     `zeroIdealLineBundleIso`) with `principal_picardClass_eq_zero` and exact order formula
     `principal_toCartierLine_divisor`.
   * **Affine quotient divisors** `AglibCartierDivisor.ofSpecQuotient`: for any domain `B`
     over `k` and any nonzero `f : B`, `Spec (B ⧸ Ideal.span {f}) ⟶ Spec B` is an
     `AglibCartierDivisor` (transferred from `principal` via `IsClosedImmersion.isIso_lift`
     and Aglib's `IsRelativeEffectiveCartier.of_iso`).

3. **Concrete 1-dimensional witness `affineLineC : NormalVariety ℂ 1`** (`Section 3`):
   * `Spec ℂ[t]` over `Spec ℂ`, proved integral, Noetherian, separated, finite type,
     quasi-compact, normal (`UniqueFactorizationMonoid.instIsIntegrallyClosed`), and of
     Krull dimension `1` (`Polynomial.ringKrullDim_of_isNoetherianRing`);
   * Explicit prime point `originPrimePoint` (`⟨t⟩`) proving `Nonempty (PrimePoint affineLineC)`
     (in stark contrast to `LogPairsWitness.primePoint_specC_isEmpty`), and `pointOfComplex a`
     for every `a : ℂ` (hence `Infinite (PrimePoint affineLineC)`);
   * Non-trivial `originDivisor : AglibCartierDivisor affineLineC`
     (`Spec (ℂ[t] ⧸ ⟨t⟩) ↪ Spec ℂ[t]`), proving `ord = 1` at `originPrimePoint`, `ord = 0`
     at every other prime point, `originDivisor.toCartierLine.divisor = Finsupp.single originPrimePoint 1`,
     and `originDivisor.picardClass = 0`;
   * Full `canonicalDataAffineLineC : CanonicalData affineLineC` using the standard 1-form
     `dt` (`KaehlerDifferential.polynomialEquiv` + `Algebra.FormallyEtale.of_isLocalization` +
     `KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale` + `exteriorPower.oneEquiv`),
     proving `canonicalDivisor canonicalDataAffineLineC = 0`;
   * Full `affineLineLogPair c hc : LogPair ℂ 1` for every `c : ℝ` with `0 ≤ c` (boundary
     `c • [0]` and adjoint `c • originDivisor.toCartierLine`).

4. **Concrete 2-dimensional witness `affinePlaneC : NormalVariety ℂ 2`** (`Section 4`):
   * `Spec ℂ[x, y]` over `Spec ℂ`, proved normal of Krull dimension `2`
     (`MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite`);
   * Explicit codimension-one prime point `xAxisPrimePoint` (`⟨x⟩`), proving
     `Nonempty (PrimePoint affinePlaneC)`;
   * Non-trivial `xAxisDivisor : AglibCartierDivisor affinePlaneC`
     (`Spec (ℂ[x, y] ⧸ ⟨x⟩) ↪ Spec ℂ[x, y]`), proving `ord = 1` at `xAxisPrimePoint`,
     `ord = 0` at every other prime point, and
     `xAxisDivisor.toCartierLine.divisor = Finsupp.single xAxisPrimePoint 1`;
   * Full `canonicalDataAffinePlaneC : CanonicalData affinePlaneC` using the standard 2-form
     `dx ∧ dy` (`KaehlerDifferential.mvPolynomialBasis` + `exteriorPower.basis`), proving
     `canonicalDivisor canonicalDataAffinePlaneC = 0`;
   * Full `affinePlaneLogPair c hc : LogPair ℂ 2` for every `c : ℝ` with `0 ≤ c`.

(Note: `BirkarProblem6/Vendor/LogPairs.lean` is not modified here; `BirkarProblem6/Vendor/LogPairsAglib.lean`
lives alongside it and imports it directly.)
-/

namespace BirkarProblem6.Vendor.LogPairsAglib

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry _root_.TopologicalSpace Order
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.Hom
open AlgebraicGeometry.Scheme.Modules.Invertible
open BirkarProblem6.Vendor.LogPairs
open scoped BigOperators AlgebraicGeometry TensorProduct

universe u

noncomputable section

/-! ## 1. Bridge between Aglib's `Scheme.NormalStalks` and `LogPairs.IsNormalIntegral` -/

/-- Aglib's `Scheme.NormalStalks X` implies `LogPairs.IsNormalIntegral X`
(as noted in `BirkarProblem6/Vendor/LogPairs.lean`). -/
theorem isNormalIntegral_of_normalStalks (X : Scheme.{u}) [IsIntegral X]
    (h : Scheme.NormalStalks X) : IsNormalIntegral X :=
  fun x => (h x).2

/-- On an integral scheme, every stalk is already a domain, so Aglib's
`Scheme.NormalStalks X` is equivalent to `LogPairs.IsNormalIntegral X`. -/
theorem normalStalks_iff_isNormalIntegral (X : Scheme.{u}) [IsIntegral X] :
    Scheme.NormalStalks X ↔ IsNormalIntegral X :=
  ⟨isNormalIntegral_of_normalStalks X, fun h x => ⟨inferInstance, h x⟩⟩

/-- Every normal domain `B` defines a scheme `Spec B` satisfying Aglib's
`Scheme.NormalStalks`. -/
theorem normalStalks_Spec_of_isIntegrallyClosed (B : Type u) [CommRing B] [IsDomain B]
    [IsIntegrallyClosed B] : Scheme.NormalStalks (Spec (CommRingCat.of B)) := by
  intro x
  let : Algebra B ((Spec (CommRingCat.of B)).presheaf.stalk x) :=
    StructureSheaf.stalkAlgebra B x
  have : x.asIdeal.IsPrime := x.isPrime
  have : IsLocalization.AtPrime ((Spec (CommRingCat.of B)).presheaf.stalk x) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (CommRingCat.of B) x
  exact ⟨inferInstance,
    isIntegrallyClosed_of_isLocalization ((Spec (CommRingCat.of B)).presheaf.stalk x)
      x.asIdeal.primeCompl x.asIdeal.primeCompl_le_nonZeroDivisors⟩

/-! ## 2. Aglib-backed Cartier divisors, line bundles, and bridge to `LogPairs` -/

variable {k : Type u} [Field k] {n : ℕ}

/-- A genuine relative effective Cartier divisor on a `NormalVariety k n`, backed directly
by Aglib's `Scheme.Hom.IsRelativeEffectiveCartier` (a closed immersion whose actual kernel
ideal module is locally free of rank one, flat over `Spec k`). -/
structure AglibCartierDivisor (V : NormalVariety k n) where
  divisor : Scheme.{u}
  inclusion : divisor ⟶ V.X.left
  relativeEffectiveCartier : Scheme.Hom.IsRelativeEffectiveCartier inclusion V.X.hom

namespace AglibCartierDivisor

variable {V : NormalVariety k n} (D : AglibCartierDivisor V)

/-- The underlying closed immersion property. -/
theorem isClosedImmersion : IsClosedImmersion D.inclusion :=
  D.relativeEffectiveCartier.isClosedImmersion

/-- The underlying Aglib `Scheme.Hom.IsEffectiveCartier` property. -/
theorem isEffectiveCartier : Scheme.Hom.IsEffectiveCartier D.inclusion :=
  D.relativeEffectiveCartier.toIsEffectiveCartier

/-- Flatness of the divisor over the base `Spec k`. -/
theorem flat_over_base : Flat (D.inclusion ≫ V.X.hom) :=
  D.relativeEffectiveCartier.flat

/-- The actual ideal line bundle `I_D` (Aglib `LineBundle V.X.left`). -/
def idealLineBundle : LineBundle V.X.left :=
  ⟨Scheme.Hom.idealModule D.inclusion, D.relativeEffectiveCartier.isLocallyRankOne⟩

/-- The associated Cartier line bundle `O_X(D) = I_D^∨` (matching Aglib's
`Picard/LinearSystem/Basic.lean` convention). -/
def structureLineBundle : LineBundle V.X.left :=
  dualLineBundle V.X.left D.idealLineBundle

/-- The Picard class `[I_D]` in Aglib's `PicardGroup V.X.left`. -/
def idealPicardClass : PicardGroup V.X.left :=
  classOf V.X.left D.idealLineBundle

/-- The Picard class `[O_X(D)] = [I_D^∨]` in Aglib's `PicardGroup V.X.left`. -/
def picardClass : PicardGroup V.X.left :=
  classOf V.X.left D.structureLineBundle

theorem picardClass_eq_neg_idealPicardClass :
    D.picardClass = -D.idealPicardClass := by
  simp [picardClass, idealPicardClass, structureLineBundle]

/-- Around every point of `V`, `D` has an affine open chart on which its actual ring-kernel
ideal is generated by a single regular element (from Aglib's
`Scheme.Hom.exists_affine_regular_idealGenerator_of_isLocallyRankOne`). -/
theorem exists_local_regular_generator (x : V.X.left) :
    ∃ U : V.X.left.Opens, IsAffineOpen U ∧ x ∈ U ∧
      ∃ a : Γ(V.X.left, U), IsSMulRegular Γ(V.X.left, U) a ∧
        RingHom.ker (D.inclusion.app U).hom = Ideal.span {a} :=
  Scheme.Hom.exists_affine_regular_idealGenerator_of_isLocallyRankOne
    D.inclusion D.relativeEffectiveCartier.isLocallyRankOne x

end AglibCartierDivisor

/-! ### Helper lemmas for the forgetful bridge -/

private lemma generic_mem_open_of_nonempty (X : Scheme.{u}) [IsIntegral X]
    (U : X.Opens) [hU : Nonempty U] : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using hU)

private lemma nonempty_inf_of_isIntegral (X : Scheme.{u}) [IsIntegral X]
    (U W : X.Opens) [Nonempty U] [Nonempty W] : Nonempty (U ⊓ W : X.Opens) :=
  ⟨⟨genericPoint X, generic_mem_open_of_nonempty X U, generic_mem_open_of_nonempty X W⟩⟩

private lemma isAffineOpen_inf_of_normalVariety (V : NormalVariety k n)
    {U W : V.X.left.Opens} (hU : IsAffineOpen U) (hW : IsAffineOpen W) :
    IsAffineOpen (U ⊓ W) := by
  exact isAffineHom_diagonal_iff.mp (inferInstance : IsAffineHom (pullback.diagonal V.X.hom))
    ⊤ (isAffineOpen_top _) U le_top W le_top hU hW

private lemma ne_zero_of_isSMulRegular {R : Type*} [CommRing R] [Nontrivial R]
    {a : R} (ha : IsSMulRegular R a) : a ≠ 0 := by
  intro h
  have h10 : (1 : R) = 0 := ha (by simp [h])
  exact one_ne_zero h10

private lemma germToFunctionField_res {X : Scheme.{u}} [IsIntegral X]
    {U W : X.Opens} [Nonempty U] [Nonempty W] (h : W ≤ U) (a : Γ(X, U)) :
    X.germToFunctionField W (X.presheaf.map (homOfLE h).op a) =
      X.germToFunctionField U a :=
  X.presheaf.germ_res_apply (homOfLE h) (genericPoint X) (generic_mem_open_of_nonempty X W) a

/-- Finite codimension-one support of `ord f` on a Noetherian integral scheme
(cf. `Aglib.AlgebraicGeometry.Curves.Divisors.Basic.finite_order_support`). -/
theorem finite_order_support_prime (V : NormalVariety k n) (f : (FunctionField V)ˣ) :
    (Function.support fun p : PrimePoint V => V.X.left.ord (f : FunctionField V) p.val).Finite := by
  obtain ⟨U, _, s, hU, hs, hu⟩ :=
    exists_isUnit_germ_eq (X := V.X.left) (f : FunctionField V) f.ne_zero
  let : Nonempty U := hU
  have hc : IsClosed ((U : Set V.X.left)ᶜ) := U.isOpen.isClosed_compl
  let : QuasiSober ↥((U : Set V.X.left)ᶜ) := hc.isClosedEmbedding_subtypeVal.quasiSober
  have hp : closure ((U : Set V.X.left)ᶜ) ≠ Set.univ := by
    rw [hc.closure_eq]
    intro he
    have hm : hU.some.val ∈ (U : Set V.X.left)ᶜ := he ▸ Set.mem_univ _
    exact hm hU.some.property
  have hfin : ((U : Set V.X.left)ᶜ ∩ {x : V.X.left | coheight x = 1}).Finite :=
    NoetherianSpace.finite_coheight_one_of_closure_ne_univ hp
  refine (hfin.preimage (Subtype.val_injective.injOn)).subset ?_
  intro p hp'
  refine ⟨?_, p.property⟩
  intro hxU
  exact hp' (hs ▸ Scheme.ord_of_isUnit hu hxU)

/-- On an integral separated Noetherian scheme, any two local equations of a closed immersion
on an affine overlap differ by a unit of the overlap sections. -/
private lemma exists_unit_transition_of_ker_span
    (V : NormalVariety k n) (D : AglibCartierDivisor V)
    {U₁ U₂ : V.X.left.Opens} (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂)
    [Nonempty U₁] [Nonempty U₂]
    {a₁ : Γ(V.X.left, U₁)} {a₂ : Γ(V.X.left, U₂)}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hk₁ : RingHom.ker (D.inclusion.app U₁).hom = Ideal.span {a₁})
    (hk₂ : RingHom.ker (D.inclusion.app U₂).hom = Ideal.span {a₂}) :
    letI : Nonempty (U₁ ⊓ U₂ : V.X.left.Opens) := nonempty_inf_of_isIntegral V.X.left U₁ U₂
    ∃ u : Γ(V.X.left, U₁ ⊓ U₂)ˣ,
      V.X.left.germToFunctionField (U₁ ⊓ U₂) (u : Γ(V.X.left, U₁ ⊓ U₂)) =
        V.X.left.germToFunctionField U₁ a₁ / V.X.left.germToFunctionField U₂ a₂ := by
  let : IsClosedImmersion D.inclusion := D.isClosedImmersion
  let : Nonempty (U₁ ⊓ U₂ : V.X.left.Opens) := nonempty_inf_of_isIntegral V.X.left U₁ U₂
  have hW : (U₁ ⊓ U₂ : V.X.left.Opens) ∈ V.X.left.affineOpens :=
    isAffineOpen_inf_of_normalVariety V hU₁ hU₂
  have hU₁' : U₁ ∈ V.X.left.affineOpens := hU₁
  have hU₂' : U₂ ∈ V.X.left.affineOpens := hU₂
  let r₁ := (V.X.left.presheaf.map (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).op).hom
  let r₂ := (V.X.left.presheaf.map (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op).hom
  have hspan₁ : D.inclusion.ker.ideal ⟨U₁ ⊓ U₂, hW⟩ = Ideal.span {r₁ a₁} := by
    rw [← D.inclusion.ker.map_ideal (U := ⟨U₁ ⊓ U₂, hW⟩) (V := ⟨U₁, hU₁'⟩)
      (Subtype.mk_le_mk.mpr inf_le_left)]
    have heq₁ : D.inclusion.ker.ideal ⟨U₁, hU₁'⟩ = Ideal.span {a₁} := hk₁
    rw [heq₁, Ideal.map_span, Set.image_singleton]
  have hspan₂ : D.inclusion.ker.ideal ⟨U₁ ⊓ U₂, hW⟩ = Ideal.span {r₂ a₂} := by
    rw [← D.inclusion.ker.map_ideal (U := ⟨U₁ ⊓ U₂, hW⟩) (V := ⟨U₂, hU₂'⟩)
      (Subtype.mk_le_mk.mpr inf_le_right)]
    have heq₂ : D.inclusion.ker.ideal ⟨U₂, hU₂'⟩ = Ideal.span {a₂} := hk₂
    rw [heq₂, Ideal.map_span, Set.image_singleton]
  have hspan : Ideal.span {r₁ a₁} = Ideal.span {r₂ a₂} := hspan₁.symm.trans hspan₂
  have : IsDomain Γ(V.X.left, U₁ ⊓ U₂) :=
    Function.Injective.isDomain (V.X.left.germToFunctionField (U₁ ⊓ U₂)).hom
      (V.X.left.germToFunctionField_injective (U₁ ⊓ U₂))
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  refine ⟨u⁻¹, ?_⟩
  have hf₁ : V.X.left.germToFunctionField (U₁ ⊓ U₂) (r₁ a₁) =
      V.X.left.germToFunctionField U₁ a₁ :=
    germToFunctionField_res inf_le_left a₁
  have hf₂ : V.X.left.germToFunctionField (U₁ ⊓ U₂) (r₂ a₂) =
      V.X.left.germToFunctionField U₂ a₂ :=
    germToFunctionField_res inf_le_right a₂
  have hf₂ne : V.X.left.germToFunctionField U₂ a₂ ≠ 0 := by
    simpa only [map_zero] using (V.X.left.germToFunctionField_injective U₂).ne ha₂
  have hmul : V.X.left.germToFunctionField (U₁ ⊓ U₂) (r₁ a₁) *
      V.X.left.germToFunctionField (U₁ ⊓ U₂) (u : Γ(V.X.left, U₁ ⊓ U₂)) =
      V.X.left.germToFunctionField (U₁ ⊓ U₂) (r₂ a₂) := by
    rw [← map_mul, hu]
  have hu_ne : V.X.left.germToFunctionField (U₁ ⊓ U₂) (u : Γ(V.X.left, U₁ ⊓ U₂)) ≠ 0 := by
    simpa only [map_zero] using (V.X.left.germToFunctionField_injective (U₁ ⊓ U₂)).ne u.ne_zero
  rw [hf₁, hf₂] at hmul
  have hinv : V.X.left.germToFunctionField (U₁ ⊓ U₂) (↑u⁻¹ : Γ(V.X.left, U₁ ⊓ U₂)) =
      (V.X.left.germToFunctionField (U₁ ⊓ U₂) (u : Γ(V.X.left, U₁ ⊓ U₂)))⁻¹ := by
    have h1 : V.X.left.germToFunctionField (U₁ ⊓ U₂) (u : Γ(V.X.left, U₁ ⊓ U₂)) *
        V.X.left.germToFunctionField (U₁ ⊓ U₂) (↑u⁻¹ : Γ(V.X.left, U₁ ⊓ U₂)) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    exact eq_inv_of_mul_eq_one_right h1
  rw [hinv, eq_div_iff hf₂ne, inv_mul_eq_iff_eq_mul₀ hu_ne, mul_comm]
  exact hmul.symm

namespace AglibCartierDivisor

variable {V : NormalVariety k n} (D : AglibCartierDivisor V)

private structure LocalChart where
  size : ℕ
  opens : Fin size → V.X.left.Opens
  affine : ∀ i, IsAffineOpen (opens i)
  nonempty : ∀ i, Nonempty (opens i)
  covers : ∀ x : V.X.left, ∃ i, x ∈ opens i
  gen : ∀ i, Γ(V.X.left, opens i)
  gen_ne_zero : ∀ i, gen i ≠ 0
  ker_eq : ∀ i, RingHom.ker (D.inclusion.app (opens i)).hom = Ideal.span {gen i}

private def chooseLocalChart : D.LocalChart := by
  classical
  let hloc := fun x : V.X.left => D.exists_local_regular_generator x
  let U : V.X.left → V.X.left.Opens := fun x => (hloc x).choose
  have hU : ∀ x, IsAffineOpen (U x) := fun x => (hloc x).choose_spec.1
  have hxU : ∀ x, x ∈ U x := fun x => (hloc x).choose_spec.2.1
  let a : ∀ x, Γ(V.X.left, U x) := fun x => (hloc x).choose_spec.2.2.choose
  have ha : ∀ x, IsSMulRegular Γ(V.X.left, U x) (a x) :=
    fun x => (hloc x).choose_spec.2.2.choose_spec.1
  have hker : ∀ x, RingHom.ker (D.inclusion.app (U x)).hom = Ideal.span {a x} :=
    fun x => (hloc x).choose_spec.2.2.choose_spec.2
  haveI : CompactSpace V.X.left := NoetherianSpace.compactSpace V.X.left
  let hcov : ∃ s : Finset V.X.left, Set.univ ⊆ ⋃ x ∈ s, (U x : Set V.X.left) :=
    isCompact_univ.elim_finite_subcover (fun x => (U x : Set V.X.left))
      (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  let s : Finset V.X.left := hcov.choose
  have hs : Set.univ ⊆ ⋃ x ∈ s, (U x : Set V.X.left) := hcov.choose_spec
  let e : Fin s.card ≃ s := s.equivFin.symm
  refine
    { size := s.card
      opens := fun i => U (e i).val
      affine := fun i => hU (e i).val
      nonempty := fun i => ⟨⟨(e i).val, hxU (e i).val⟩⟩
      covers := fun x => by
        obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
        exact ⟨e.symm ⟨y, hy⟩, by simpa using hxy⟩
      gen := fun i => a (e i).val
      gen_ne_zero := fun i => by
        let : Nonempty (U (e i).val) := ⟨⟨(e i).val, hxU (e i).val⟩⟩
        have : IsDomain Γ(V.X.left, U (e i).val) :=
          Function.Injective.isDomain (V.X.left.germToFunctionField (U (e i).val)).hom
            (V.X.left.germToFunctionField_injective (U (e i).val))
        exact ne_zero_of_isSMulRegular (ha (e i).val)
      ker_eq := fun i => hker (e i).val }

/-- Forgetful bridge from a genuine Aglib `IsRelativeEffectiveCartier` divisor to the
coefficient-only `LogPairs.CartierAtlas`. -/
def toCartierAtlas : CartierAtlas V :=
  let C := D.chooseLocalChart
  let fn : Fin C.size → (FunctionField V)ˣ := fun i =>
    letI : Nonempty (C.opens i) := C.nonempty i
    Units.mk0 (V.X.left.germToFunctionField (C.opens i) (C.gen i))
      (by simpa only [map_zero] using
        (V.X.left.germToFunctionField_injective (C.opens i)).ne (C.gen_ne_zero i))
  let htr : ∀ i j,
      letI : Nonempty (C.opens i) := C.nonempty i
      letI : Nonempty (C.opens j) := C.nonempty j
      letI : Nonempty (C.opens i ⊓ C.opens j : V.X.left.Opens) :=
        nonempty_inf_of_isIntegral V.X.left (C.opens i) (C.opens j)
      ∃ u : Γ(V.X.left, C.opens i ⊓ C.opens j)ˣ,
        V.X.left.germToFunctionField (C.opens i ⊓ C.opens j) (u : Γ(V.X.left, C.opens i ⊓ C.opens j)) =
          (fn i : FunctionField V) / (fn j : FunctionField V) :=
    fun i j => by
      let : Nonempty (C.opens i) := C.nonempty i
      let : Nonempty (C.opens j) := C.nonempty j
      exact exists_unit_transition_of_ker_span V D (C.affine i) (C.affine j)
        (C.gen_ne_zero i) (C.gen_ne_zero j) (C.ker_eq i) (C.ker_eq j)
  { size := C.size
    opens := C.opens
    affine := C.affine
    nonempty := C.nonempty
    overlapNonempty := fun i j => by
      let := C.nonempty i
      let := C.nonempty j
      exact nonempty_inf_of_isIntegral V.X.left (C.opens i) (C.opens j)
    covers := C.covers
    functions := fn
    transitions := fun i j => (htr i j).choose
    transitionFunctions := fun i j => (htr i j).choose_spec }

/-- Chart-independence of `toCartierAtlas.coefficient`: on ANY affine open `U` containing
`p.val` where `ker (D.inclusion.app U) = span {a}` with `a ≠ 0`, the coefficient equals
`V.X.left.ord (germToFunctionField U a) p.val`. -/
theorem toCartierAtlas_coefficient_eq_ord (p : PrimePoint V)
    {U : V.X.left.Opens} (hU : IsAffineOpen U) (hpU : p.val ∈ U)
    {a : Γ(V.X.left, U)} (ha : a ≠ 0)
    (hker : RingHom.ker (D.inclusion.app U).hom = Ideal.span {a}) :
    letI : Nonempty U := ⟨⟨p.val, hpU⟩⟩
    D.toCartierAtlas.coefficient p =
      V.X.left.ord (V.X.left.germToFunctionField U a) p.val := by
  let : Nonempty U := ⟨⟨p.val, hpU⟩⟩
  let C := D.chooseLocalChart
  let i := Classical.choose (D.toCartierAtlas.covers p.val)
  have hpi : p.val ∈ C.opens i := Classical.choose_spec (D.toCartierAtlas.covers p.val)
  let : Nonempty (C.opens i) := C.nonempty i
  let : Nonempty (C.opens i ⊓ U : V.X.left.Opens) :=
    nonempty_inf_of_isIntegral V.X.left (C.opens i) U
  obtain ⟨u, hu⟩ := exists_unit_transition_of_ker_span V D (C.affine i) hU
    (C.gen_ne_zero i) ha (C.ker_eq i) hker
  have hfU_ne : V.X.left.germToFunctionField U a ≠ 0 := by
    simpa only [map_zero] using (V.X.left.germToFunctionField_injective U).ne ha
  have hu_ne : V.X.left.germToFunctionField (C.opens i ⊓ U) (u : Γ(V.X.left, C.opens i ⊓ U)) ≠ 0 := by
    simpa only [map_zero] using
      (V.X.left.germToFunctionField_injective (C.opens i ⊓ U)).ne u.ne_zero
  have hmul : V.X.left.germToFunctionField (C.opens i) (C.gen i) =
      V.X.left.germToFunctionField (C.opens i ⊓ U) (u : Γ(V.X.left, C.opens i ⊓ U)) *
        V.X.left.germToFunctionField U a := by
    rw [hu, div_mul_cancel₀ _ hfU_ne]
  change V.X.left.ord (V.X.left.germToFunctionField (C.opens i) (C.gen i)) p.val = _
  rw [hmul, Scheme.ord_mul hu_ne hfU_ne,
    Scheme.ord_of_isUnit u.isUnit (show p.val ∈ C.opens i ⊓ U from ⟨hpi, hpU⟩), zero_add]

private theorem cartierAtlas_support_finite (A : CartierAtlas V) :
    (Function.support A.coefficient).Finite := by
  have hsub : Function.support A.coefficient ⊆
      ⋃ i : Fin A.size,
        Function.support fun p : PrimePoint V =>
          V.X.left.ord (A.functions i : FunctionField V) p.val := by
    intro p hp
    exact Set.mem_iUnion.mpr ⟨Classical.choose (A.covers p.val), hp⟩
  exact (Set.finite_iUnion fun i =>
    finite_order_support_prime V (A.functions i)).subset hsub

/-- The coefficient function of `toCartierAtlas` has finite support on `PrimePoint V`. -/
theorem toCartierAtlas_support_finite :
    (Function.support D.toCartierAtlas.coefficient).Finite :=
  cartierAtlas_support_finite D.toCartierAtlas

/-- Forgetful bridge from a genuine Aglib `IsRelativeEffectiveCartier` divisor to
`LogPairs.CartierLine`. -/
def toCartierLine : CartierLine V where
  __ := D.toCartierAtlas
  finite := D.toCartierAtlas_support_finite

private lemma toCartierLine_divisor_apply (p : PrimePoint V) :
    D.toCartierLine.divisor p = D.toCartierAtlas.coefficient p := by
  simp [CartierLine.divisor, toCartierLine]

/-- Every effective Cartier divisor has nonnegative Weil divisor coefficients. -/
theorem toCartierLine_divisor_nonneg (p : PrimePoint V) :
    0 ≤ D.toCartierLine.divisor p := by
  obtain ⟨U, hU, hpU, a, ha, hker⟩ := D.exists_local_regular_generator p.val
  let : Nonempty U := ⟨⟨p.val, hpU⟩⟩
  have : IsDomain Γ(V.X.left, U) :=
    Function.Injective.isDomain (V.X.left.germToFunctionField U).hom
      (V.X.left.germToFunctionField_injective U)
  have ha0 : a ≠ 0 := ne_zero_of_isSMulRegular ha
  rw [D.toCartierLine_divisor_apply, D.toCartierAtlas_coefficient_eq_ord p hU hpU ha0 hker]
  have h1 : V.X.left.ord (1 : FunctionField V) p.val = 0 := by
    have := Scheme.ord_of_isUnit (U := U) (isUnit_one : IsUnit (1 : Γ(V.X.left, U))) hpU
    simpa only [map_one] using this
  have hsmul : a • (1 : FunctionField V) = V.X.left.germToFunctionField U a := by
    simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  rw [← h1, ← hsmul]
  exact Scheme.ord_le_smul hpU ha0 (1 : FunctionField V)

/-- Outside the scheme-theoretic range of `D.inclusion`, the Weil divisor coefficient is `0`. -/
theorem toCartierLine_divisor_eq_zero_of_not_mem_range (p : PrimePoint V)
    (hp : p.val ∉ Set.range D.inclusion) :
    D.toCartierLine.divisor p = 0 := by
  obtain ⟨U, hU, hpU, a, ha, hker⟩ := D.exists_local_regular_generator p.val
  let : Nonempty U := ⟨⟨p.val, hpU⟩⟩
  have : IsClosedImmersion D.inclusion := D.isClosedImmersion
  have : IsDomain Γ(V.X.left, U) :=
    Function.Injective.isDomain (V.X.left.germToFunctionField U).hom
      (V.X.left.germToFunctionField_injective U)
  have ha0 : a ≠ 0 := ne_zero_of_isSMulRegular ha
  rw [D.toCartierLine_divisor_apply, D.toCartierAtlas_coefficient_eq_ord p hU hpU ha0 hker]
  have hp_basic : p.val ∈ V.X.left.basicOpen a := by
    by_contra hnot
    apply hp
    rw [← D.inclusion.isClosedEmbedding.isClosed_range.closure_eq, ← Scheme.Hom.support_ker D.inclusion]
    have hU' : U ∈ V.X.left.affineOpens := hU
    have hsub := D.inclusion.ker.coe_support_inter ⟨U, hU'⟩
    have hloc : p.val ∈ hU.fromSpec ''
        PrimeSpectrum.zeroLocus (D.inclusion.ker.ideal ⟨U, hU'⟩ : Set Γ(V.X.left, U)) := by
      have hker' : D.inclusion.ker.ideal ⟨U, hU'⟩ = Ideal.span {a} := hker
      obtain ⟨q, hq⟩ : ∃ q : PrimeSpectrum Γ(V.X.left, U), hU.fromSpec q = p.val := by
        refine ⟨hU.isoSpec.hom ⟨p.val, hpU⟩, ?_⟩
        exact congrArg (fun φ => φ ⟨p.val, hpU⟩) hU.isoSpec_hom_fromSpec
      refine ⟨q, ?_, hq⟩
      rw [hker']
      change q ∈ PrimeSpectrum.zeroLocus (Ideal.span {a} : Set Γ(V.X.left, U))
      rw [PrimeSpectrum.mem_zeroLocus, Ideal.span_singleton_le_iff_mem]
      by_contra haq
      apply hnot
      have hqb : q ∈ PrimeSpectrum.basicOpen a := haq
      have hmem : hU.fromSpec q ∈ hU.fromSpec '' (PrimeSpectrum.basicOpen a : Set _) :=
        ⟨q, hqb, rfl⟩
      rw [hU.fromSpec_image_basicOpen a] at hmem
      exact hq ▸ hmem
    rw [hU.fromSpec_image_zeroLocus] at hloc
    exact (hsub.ge ⟨hloc, hpU⟩).1
  let : Nonempty (V.X.left.basicOpen a) := ⟨⟨p.val, hp_basic⟩⟩
  let : Nonempty (V.X.left.toRingedSpace.basicOpen a) := ⟨⟨p.val, hp_basic⟩⟩
  rw [← germToFunctionField_res (V.X.left.basicOpen_le a) a]
  exact Scheme.ord_of_isUnit (V.X.left.toRingedSpace.isUnit_res_basicOpen a) hp_basic

end AglibCartierDivisor

/-! ### Principal effective Cartier divisors via Aglib's `zeroInclusion` -/

/-- Multiplication by a global regular function `f : Γ(X, ⊤)` as a morphism from Aglib's
`trivialLineBundle X` to `O_X`. -/
private def principalUnitMap {X : Scheme.{u}} (f : Γ(X, ⊤)) :
    (show X.Modules from SheafOfModules.unit X.ringCatSheaf) ⟶
      (show X.Modules from SheafOfModules.unit X.ringCatSheaf) where
  val :=
    { app := fun U =>
        let fU : Γ(X, U.unop) := X.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op f
        ModuleCat.ofHom (LinearMap.mulLeft Γ(X, U.unop) fU)
      naturality := fun {U V} i => by
        apply ModuleCat.hom_ext
        ext r
        change X.presheaf.map (homOfLE (le_top : V.unop ≤ ⊤)).op f * X.presheaf.map i r =
          X.presheaf.map i (X.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op f * r)
        rw [map_mul]
        congr 1
        change X.presheaf.map (homOfLE (le_top : V.unop ≤ ⊤)).op f =
          (X.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op ≫ X.presheaf.map i) f
        rw [← X.presheaf.map_comp]
        rfl }

def principalLineMap {X : Scheme.{u}} (f : Γ(X, ⊤)) :
    (show X.Modules from (trivialLineBundle X).val) ⟶
      (show X.Modules from SheafOfModules.unit X.ringCatSheaf) :=
  (CategoryTheory.Limits.coproductUniqueIso
    (fun _ : PUnit.{u + 1} => SheafOfModules.unit X.ringCatSheaf)).hom ≫
  principalUnitMap f

theorem principalLineMap_ne_zero {X : Scheme.{u}} [IsIntegral X] {f : Γ(X, ⊤)} (hf : f ≠ 0) :
    principalLineMap f ≠ 0 := by
  intro h
  let e := CategoryTheory.Limits.coproductUniqueIso
    (fun _ : PUnit.{u + 1} => SheafOfModules.unit X.ringCatSheaf)
  have happ := congrArg
    (fun φ : (show X.Modules from (trivialLineBundle X).val) ⟶
        (show X.Modules from SheafOfModules.unit X.ringCatSheaf) =>
      φ.val.app (op ⊤) (e.inv.val.app (op ⊤) (1 : Γ(X, ⊤)))) h
  have h1 : (principalLineMap f).val.app (op ⊤) (e.inv.val.app (op ⊤) (1 : Γ(X, ⊤))) = f := by
    have hid : e.hom.val.app (op ⊤) (e.inv.val.app (op ⊤) (1 : Γ(X, ⊤))) = (1 : Γ(X, ⊤)) :=
      congrArg (fun g => g.val.app (op ⊤) (1 : Γ(X, ⊤))) e.inv_hom_id
    change (principalUnitMap f).val.app (op ⊤)
      (e.hom.val.app (op ⊤) (e.inv.val.app (op ⊤) (1 : Γ(X, ⊤)))) = f
    rw [hid]
    change X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op f * (1 : Γ(X, ⊤)) = f
    rw [mul_one]
    change (X.presheaf.map (𝟙 (op ⊤))) f = f
    simp
  rw [h1] at happ
  exact hf happ

theorem sectionImageIdeal_principalLineMap {X : Scheme.{u}} (f : Γ(X, ⊤)) (U : X.Opens) :
    Hom.sectionImageIdeal (principalLineMap f) U =
      Ideal.span {X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op f} := by
  let e := CategoryTheory.Limits.coproductUniqueIso
    (fun _ : PUnit.{u + 1} => SheafOfModules.unit X.ringCatSheaf)
  ext x
  constructor
  · rintro ⟨m, rfl⟩
    let r : Γ(X, U) := e.hom.val.app (op U) m
    refine Ideal.mem_span_singleton.mpr ⟨r, ?_⟩
    rfl
  · intro hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
    refine ⟨e.inv.val.app (op U) c, ?_⟩
    have hid : e.hom.val.app (op U) (e.inv.val.app (op U) c) = c :=
      congrArg (fun g => g.val.app (op U) c) e.inv_hom_id
    change (principalUnitMap f).val.app (op U) (e.hom.val.app (op U) (e.inv.val.app (op U) c)) =
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op f * c
    rw [hid]
    rfl

namespace AglibCartierDivisor

/-- The principal effective Cartier divisor `div(f)` of a nonzero global regular function
`f : Γ(V.X.left, ⊤)`, constructed via Aglib's `zeroInclusion`, `nonzero_lineBundleMap_mono`,
and `zeroIdealLineBundle`. -/
def principal {V : NormalVariety k n} (f : Γ(V.X.left, ⊤)) (hf : f ≠ 0) :
    AglibCartierDivisor V :=
  letI : Mono (principalLineMap f) :=
    nonzero_lineBundleMap_mono (trivialLineBundle V.X.left) (principalLineMap f)
      (principalLineMap_ne_zero hf)
  { divisor := Hom.zeroScheme (principalLineMap f)
    inclusion := Hom.zeroInclusion (principalLineMap f)
    relativeEffectiveCartier :=
      { isClosedImmersion := inferInstance
        isLocallyRankOne :=
          (zeroIdealLineBundle (trivialLineBundle V.X.left) (principalLineMap f)).property
        flat := inferInstance } }

/-- The ideal line bundle of a principal divisor is isomorphic to Aglib's `trivialLineBundle`
(via `zeroIdealLineBundleIso`). -/
theorem principal_idealLineBundle_iso {V : NormalVariety k n} (f : Γ(V.X.left, ⊤)) (hf : f ≠ 0) :
    Nonempty ((principal f hf).idealLineBundle.val ≅ (trivialLineBundle V.X.left).val) := by
  let : Mono (principalLineMap f) :=
    nonzero_lineBundleMap_mono (trivialLineBundle V.X.left) (principalLineMap f)
      (principalLineMap_ne_zero hf)
  exact ⟨(zeroIdealLineBundleIso (trivialLineBundle V.X.left) (principalLineMap f)).symm⟩

/-- Every principal divisor has trivial class in Aglib's `PicardGroup`. -/
theorem principal_picardClass_eq_zero {V : NormalVariety k n} (f : Γ(V.X.left, ⊤)) (hf : f ≠ 0) :
    (principal f hf).picardClass = 0 := by
  rw [picardClass_eq_neg_idealPicardClass]
  have h0 : (principal f hf).idealPicardClass = 0 := by
    rw [idealPicardClass, ← classOf_trivial V.X.left]
    exact Quotient.sound (principal_idealLineBundle_iso f hf)
  rw [h0, neg_zero]

/-- The Weil divisor coefficient of `principal f hf` at any prime point `p` is exactly
`V.X.left.ord (germToFunctionField ⊤ f) p.val`. -/
theorem principal_toCartierLine_divisor {V : NormalVariety k n} (f : Γ(V.X.left, ⊤)) (hf : f ≠ 0)
    (p : PrimePoint V) :
    letI : Nonempty (⊤ : V.X.left.Opens) := ⟨⟨genericPoint V.X.left, trivial⟩⟩
    (principal f hf).toCartierLine.divisor p =
      V.X.left.ord (V.X.left.germToFunctionField ⊤ f) p.val := by
  let : Nonempty (⊤ : V.X.left.Opens) := ⟨⟨genericPoint V.X.left, trivial⟩⟩
  let : Mono (principalLineMap f) :=
    nonzero_lineBundleMap_mono (trivialLineBundle V.X.left) (principalLineMap f)
      (principalLineMap_ne_zero hf)
  let : (trivialLineBundle V.X.left).val.IsQuasicoherent := by
    let := lineBundle_isLocallyFree V.X.left (trivialLineBundle V.X.left)
    infer_instance
  obtain ⟨_, ⟨U, hU, rfl⟩, hpU, _⟩ :=
    V.X.left.isBasis_affineOpens.exists_subset_of_mem_open (show p.val ∈ (⊤ : V.X.left.Opens) from
      trivial) isOpen_univ
  let : Nonempty U := ⟨⟨p.val, hpU⟩⟩
  let a : Γ(V.X.left, U) := V.X.left.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op f
  have hker : RingHom.ker ((principal f hf).inclusion.app U).hom = Ideal.span {a} := by
    have hloc := Hom.imageIdealLocalizes_of_isQuasicoherent (principalLineMap f)
    have h := Hom.zeroInclusion_kernel (principalLineMap f) hloc ⟨U, hU⟩
    rw [sectionImageIdeal_principalLineMap] at h
    exact h
  have ha_ne : a ≠ 0 := by
    intro h0
    apply hf
    apply V.X.left.germToFunctionField_injective ⊤
    rw [← germToFunctionField_res (le_top : U ≤ ⊤) f]
    change V.X.left.germToFunctionField U a = V.X.left.germToFunctionField ⊤ 0
    rw [h0, map_zero, map_zero]
  rw [(principal f hf).toCartierLine_divisor_apply,
    (principal f hf).toCartierAtlas_coefficient_eq_ord p hU hpU ha_ne hker,
    germToFunctionField_res (le_top : U ≤ ⊤) f]

private lemma appTop_hom_inv {X Y : Scheme.{u}} (e : X ≅ Y) (x : Γ(X, ⊤)) :
    e.hom.appTop (e.inv.appTop x) = x := by
  change (e.inv ≫ e.hom).appTop x = x
  simp

private lemma appTop_inv_hom {X Y : Scheme.{u}} (e : X ≅ Y) (y : Γ(Y, ⊤)) :
    e.inv.appTop (e.hom.appTop y) = y := by
  change (e.hom ≫ e.inv).appTop y = y
  simp

private lemma isAffineOpen_top_of_eq_Spec {B : Type u} [CommRing B]
    (V : NormalVariety k n) (hV : V.X.left = Spec (CommRingCat.of B)) :
    IsAffineOpen (⊤ : V.X.left.Opens) := by
  have h : (eqToIso hV).inv.opensRange = ⊤ := by
    ext x
    constructor
    · intro _; trivial
    · intro _; exact ⟨(eqToIso hV).hom.base x, by
        change ((eqToIso hV).hom ≫ (eqToIso hV).inv).base x = x
        simp⟩
  rw [← h]
  exact isAffineOpen_opensRange (eqToIso hV).inv

private lemma ker_specQuotient_top_eq_span {B : Type u} [CommRing B] [IsDomain B]
    (V : NormalVariety k n) (hV : V.X.left = Spec (CommRingCat.of B)) (f : B) :
    RingHom.ker ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) ≫
      (eqToIso hV).inv).appTop).hom =
      Ideal.span {(eqToIso hV).hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of B)).inv f)} := by
  let eB := eqToIso hV
  let q : B →+* B ⧸ Ideal.span {f} := Ideal.Quotient.mk (Ideal.span {f})
  ext x
  simp only [RingHom.mem_ker, Ideal.mem_span_singleton]
  let y : B := (Scheme.ΓSpecIso (CommRingCat.of B)).hom (eB.inv.appTop x)
  have hx : x = eB.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of B)).inv y) := by
    simp only [y, Iso.hom_inv_id_apply, appTop_hom_inv]
  rw [hx]
  have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom q)
  have hspec : (Spec.map (CommRingCat.ofHom q)).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv y) =
      (Scheme.ΓSpecIso (CommRingCat.of (B ⧸ Ideal.span {f}))).inv (q y) :=
    congrArg (fun φ => φ y) hnat.symm
  change (Spec.map (CommRingCat.ofHom q)).appTop
    (eB.inv.appTop (eB.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of B)).inv y))) = 0 ↔ _
  rw [appTop_inv_hom, hspec]
  constructor
  · intro h0
    have hqy : q y = 0 := by
      have := congrArg (Scheme.ΓSpecIso (CommRingCat.of (B ⧸ Ideal.span {f}))).hom h0
      simpa using this
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hqy)
    refine ⟨eB.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of B)).inv c), ?_⟩
    rw [hc, map_mul, map_mul]
  · rintro ⟨d, hd⟩
    have hd' : (Scheme.ΓSpecIso (CommRingCat.of B)).inv y =
        (Scheme.ΓSpecIso (CommRingCat.of B)).inv f * eB.inv.appTop d := by
      have := congrArg eB.inv.appTop hd
      rw [map_mul, appTop_inv_hom, appTop_inv_hom] at this
      exact this
    have hy_eq : y = f * (Scheme.ΓSpecIso (CommRingCat.of B)).hom (eB.inv.appTop d) := by
      have := congrArg (Scheme.ΓSpecIso (CommRingCat.of B)).hom hd'
      rw [map_mul] at this
      simpa using this
    have hqy : q y = 0 := by
      rw [hy_eq, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f), zero_mul]
    rw [hqy, map_zero]

private lemma globalSection_of_ne_zero {B : Type u} [CommRing B]
    (V : NormalVariety k n) (hV : V.X.left = Spec (CommRingCat.of B))
    {f : B} (hf : f ≠ 0) :
    (eqToIso hV).hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of B)).inv f) ≠ 0 := by
  intro hz
  apply hf
  have hg0 : (Scheme.ΓSpecIso (CommRingCat.of B)).inv f = 0 := by
    have := congrArg (eqToIso hV).inv.appTop hz
    rw [map_zero, appTop_inv_hom] at this
    exact this
  have := congrArg (Scheme.ΓSpecIso (CommRingCat.of B)).hom hg0
  simpa using this

private lemma ker_specQuotient_eq_principal_ker {B : Type u} [CommRing B] [IsDomain B]
    (V : NormalVariety k n) (hV : V.X.left = Spec (CommRingCat.of B))
    (f : B) (hf : f ≠ 0) :
    let gV : Γ(V.X.left, ⊤) :=
      (eqToIso hV).hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of B)).inv f)
    let i : Spec (CommRingCat.of (B ⧸ Ideal.span {f})) ⟶ V.X.left :=
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) ≫ (eqToIso hV).inv
    i.ker = (principal gV (globalSection_of_ne_zero V hV hf)).inclusion.ker := by
  let gV : Γ(V.X.left, ⊤) :=
    (eqToIso hV).hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of B)).inv f)
  have hgV_ne : gV ≠ 0 := globalSection_of_ne_zero V hV hf
  let P := principal gV hgV_ne
  let i : Spec (CommRingCat.of (B ⧸ Ideal.span {f})) ⟶ V.X.left :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) ≫ (eqToIso hV).inv
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f})))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : IsClosedImmersion i := inferInstance
  have : IsClosedImmersion P.inclusion := P.isClosedImmersion
  have hU : IsAffineOpen (⊤ : V.X.left.Opens) := isAffineOpen_top_of_eq_Spec V hV
  have hcov : ⨆ (_ : Unit), (⟨⊤, hU⟩ : V.X.left.affineOpens).1 = ⊤ := by simp
  have htop_eq : i.ker.ideal ⟨⊤, hU⟩ = P.inclusion.ker.ideal ⟨⊤, hU⟩ := by
    have : Mono (principalLineMap gV) :=
      nonzero_lineBundleMap_mono (trivialLineBundle V.X.left) (principalLineMap gV)
        (principalLineMap_ne_zero hgV_ne)
    let : (trivialLineBundle V.X.left).val.IsQuasicoherent := by
      let := lineBundle_isLocallyFree V.X.left (trivialLineBundle V.X.left)
      infer_instance
    have hP : P.inclusion.ker.ideal ⟨⊤, hU⟩ = Ideal.span {gV} := by
      have hloc := Hom.imageIdealLocalizes_of_isQuasicoherent (principalLineMap gV)
      have h := Hom.zeroInclusion_kernel (principalLineMap gV) hloc ⟨⊤, hU⟩
      rw [sectionImageIdeal_principalLineMap] at h
      change RingHom.ker (P.inclusion.app ⊤).hom = Ideal.span {gV}
      simpa using h
    have hi : i.ker.ideal ⟨⊤, hU⟩ = Ideal.span {gV} := ker_specQuotient_top_eq_span V hV f
    exact hi.trans hP.symm
  exact le_antisymm
    (Scheme.IdealSheafData.le_of_iSup_eq_top (fun _ : Unit => ⟨⊤, hU⟩) hcov (fun _ => htop_eq.le))
    (Scheme.IdealSheafData.le_of_iSup_eq_top (fun _ : Unit => ⟨⊤, hU⟩) hcov (fun _ => htop_eq.ge))

/-- Transfer a principal divisor to the explicit quotient closed immersion
`Spec (B ⧸ Ideal.span {f}) ⟶ Spec B` for any normal domain `B` over `k` and nonzero `f : B`. -/
def ofSpecQuotient {B : Type u} [CommRing B] [IsDomain B]
    (V : NormalVariety k n) (hV : V.X.left = Spec (CommRingCat.of B))
    (f : B) (hf : f ≠ 0) : AglibCartierDivisor V :=
  let gV : Γ(V.X.left, ⊤) :=
    (eqToIso hV).hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of B)).inv f)
  let hgV_ne : gV ≠ 0 := globalSection_of_ne_zero V hV hf
  let P := principal gV hgV_ne
  let i : Spec (CommRingCat.of (B ⧸ Ideal.span {f})) ⟶ V.X.left :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) ≫ (eqToIso hV).inv
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f})))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  haveI : IsClosedImmersion i := inferInstance
  haveI : IsClosedImmersion P.inclusion := P.isClosedImmersion
  have hker_eq : i.ker = P.inclusion.ker := ker_specQuotient_eq_principal_ker V hV f hf
  haveI : IsIso (IsClosedImmersion.lift P.inclusion i hker_eq.symm.le) :=
    IsClosedImmersion.isIso_lift P.inclusion i hker_eq.symm
  { divisor := Spec (CommRingCat.of (B ⧸ Ideal.span {f}))
    inclusion := i
    relativeEffectiveCartier :=
      P.relativeEffectiveCartier.of_iso
        (asIso (IsClosedImmersion.lift P.inclusion i hker_eq.symm.le))
        (Iso.refl V.X.left)
        (Iso.refl (Spec (CommRingCat.of k)))
        (by simp) (by simp) }

/-- Every principal affine quotient divisor `ofSpecQuotient V hV f hf` has trivial class
in Aglib's `PicardGroup V.X.left`. -/
theorem ofSpecQuotient_picardClass_eq_zero {B : Type u} [CommRing B] [IsDomain B]
    (V : NormalVariety k n) (hV : V.X.left = Spec (CommRingCat.of B))
    (f : B) (hf : f ≠ 0) :
    (ofSpecQuotient V hV f hf).picardClass = 0 := by
  let gV : Γ(V.X.left, ⊤) :=
    (eqToIso hV).hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of B)).inv f)
  have hgV_ne : gV ≠ 0 := globalSection_of_ne_zero V hV hf
  let P := principal gV hgV_ne
  let D := ofSpecQuotient V hV f hf
  have : IsClosedImmersion D.inclusion := D.isClosedImmersion
  have : IsClosedImmersion P.inclusion := P.isClosedImmersion
  have hker_eq : D.inclusion.ker = P.inclusion.ker :=
    ker_specQuotient_eq_principal_ker V hV f hf
  have : IsIso (IsClosedImmersion.lift P.inclusion D.inclusion hker_eq.symm.le) :=
    IsClosedImmersion.isIso_lift P.inclusion D.inclusion hker_eq.symm
  let e : D.divisor ≅ P.divisor :=
    asIso (IsClosedImmersion.lift P.inclusion D.inclusion hker_eq.symm.le)
  have hfac : e.hom ≫ P.inclusion = D.inclusion := by simp [e]
  have hsq : e.hom ≫ P.inclusion = D.inclusion ≫ 𝟙 V.X.left := by rw [hfac, Category.comp_id]
  have : IsIso (Scheme.Hom.idealPullbackMap P.inclusion D.inclusion
      (𝟙 V.X.left) e.hom hsq) :=
    Scheme.Hom.idealPullbackMap_isIso_of_iso_square P.inclusion D.inclusion
      (𝟙 V.X.left) e.hom hsq
  have hIiso : Nonempty (D.idealLineBundle.val ≅ P.idealLineBundle.val) :=
    ⟨(asIso (Scheme.Hom.idealPullbackMap P.inclusion D.inclusion
        (𝟙 V.X.left) e.hom hsq)).symm ≪≫
      (Scheme.Modules.pullbackId V.X.left).app P.idealLineBundle.val⟩
  have hclass : D.idealPicardClass = P.idealPicardClass := Quotient.sound hIiso
  rw [picardClass_eq_neg_idealPicardClass, hclass, ← picardClass_eq_neg_idealPicardClass]
  exact principal_picardClass_eq_zero gV hgV_ne

/-- The Weil divisor coefficient of `ofSpecQuotient` equals `ord` of `f`. -/
theorem ofSpecQuotient_toCartierLine_divisor {B : Type u} [CommRing B] [IsDomain B]
    (V : NormalVariety k n) (hV : V.X.left = Spec (CommRingCat.of B))
    (f : B) (hf : f ≠ 0) (p : PrimePoint V) :
    letI : Nonempty (⊤ : V.X.left.Opens) := ⟨⟨genericPoint V.X.left, trivial⟩⟩
    (ofSpecQuotient V hV f hf).toCartierLine.divisor p =
      V.X.left.ord (V.X.left.germToFunctionField ⊤
        ((eqToIso hV).hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of B)).inv f))) p.val := by
  let : Nonempty (⊤ : V.X.left.Opens) := ⟨⟨genericPoint V.X.left, trivial⟩⟩
  have hUtop : IsAffineOpen (⊤ : V.X.left.Opens) := isAffineOpen_top_of_eq_Spec V hV
  rw [(ofSpecQuotient V hV f hf).toCartierLine_divisor_apply]
  exact (ofSpecQuotient V hV f hf).toCartierAtlas_coefficient_eq_ord p hUtop trivial
    (globalSection_of_ne_zero V hV hf) (ker_specQuotient_top_eq_span V hV f)

end AglibCartierDivisor

/-- An Aglib-backed Cartier line: pairs an actual Aglib `LineBundle V.X.left` with its
`LogPairs.CartierLine` local rational equation data. -/
structure AglibCartierLine (V : NormalVariety k n) where
  line : LineBundle V.X.left
  atlas : CartierLine V

/-- Embed an `AglibCartierDivisor` as an `AglibCartierLine` carrying its genuine associated
line bundle `O_X(D) = I_D^∨` and its forgetful `CartierLine`. -/
def AglibCartierDivisor.toAglibCartierLine {V : NormalVariety k n} (D : AglibCartierDivisor V) :
    AglibCartierLine V where
  line := D.structureLineBundle
  atlas := D.toCartierLine

/-- A real linear combination of Aglib-backed Cartier lines. -/
structure AglibCartierCombination (V : NormalVariety k n) where
  size : ℕ
  components : Fin size → AglibCartierLine V
  coefficients : Fin size → ℝ

/-- Forgetful map to `LogPairs.CartierCombination`. -/
def AglibCartierCombination.toCartierCombination {V : NormalVariety k n}
    (D : AglibCartierCombination V) : CartierCombination V where
  size := D.size
  components := fun i => (D.components i).atlas
  coefficients := D.coefficients

/-! ### Helper: `ord` computation for a prime element on `Spec B` -/

private lemma ord_Spec_prime_eq_one {B : Type u} [CommRing B] [IsDomain B] [IsNoetherianRing B]
    (f : B) (hf_prime : Prime f) :
    letI : Nonempty (⊤ : (Spec (CommRingCat.of B)).Opens) :=
      ⟨⟨genericPoint (Spec (CommRingCat.of B)), trivial⟩⟩
    let p : Spec (CommRingCat.of B) :=
      ⟨Ideal.span {f}, (Ideal.span_singleton_prime hf_prime.ne_zero).mpr hf_prime⟩
    (Spec (CommRingCat.of B)).ord
      ((Spec (CommRingCat.of B)).germToFunctionField ⊤
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv f)) p = 1 := by
  letI : Nonempty (⊤ : (Spec (CommRingCat.of B)).Opens) :=
    ⟨⟨genericPoint (Spec (CommRingCat.of B)), trivial⟩⟩
  let P : Ideal B := Ideal.span {f}
  haveI : P.IsPrime := (Ideal.span_singleton_prime hf_prime.ne_zero).mpr hf_prime
  let p : Spec (CommRingCat.of B) := ⟨P, inferInstance⟩
  have hcoheight : coheight p = 1 := by
    rw [← Scheme.idealHeight_eq_coheight (CommRingCat.of B) p]
    exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hf_prime.ne_zero) hf_prime.not_unit
  let g : Γ(Spec (CommRingCat.of B), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of B)).inv f
  have hg_ne : g ≠ 0 := by
    intro hz
    have := congrArg (Scheme.ΓSpecIso (CommRingCat.of B)).hom hz
    exact hf_prime.ne_zero (by simpa [g] using this)
  have hfK_ne : (Spec (CommRingCat.of B)).germToFunctionField ⊤ g ≠ 0 := by
    simpa only [map_zero] using ((Spec (CommRingCat.of B)).germToFunctionField_injective ⊤).ne hg_ne
  letI : Algebra B ((Spec (CommRingCat.of B)).presheaf.stalk p) :=
    StructureSheaf.stalkAlgebra B p
  haveI : IsLocalization.AtPrime ((Spec (CommRingCat.of B)).presheaf.stalk p) P :=
    StructureSheaf.IsLocalization.to_stalk (CommRingCat.of B) p
  have hgerm_eq : (Spec (CommRingCat.of B)).presheaf.germ ⊤ p trivial g =
      algebraMap B ((Spec (CommRingCat.of B)).presheaf.stalk p) f := by
    rfl
  haveI : IsDiscreteValuationRing ((Spec (CommRingCat.of B)).presheaf.stalk p) := by
    haveI : IsNoetherianRing ((Spec (CommRingCat.of B)).presheaf.stalk p) :=
      IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
    have hmax_eq : IsLocalRing.maximalIdeal ((Spec (CommRingCat.of B)).presheaf.stalk p) =
        Ideal.span {algebraMap B ((Spec (CommRingCat.of B)).presheaf.stalk p) f} := by
      have hmap := IsLocalization.AtPrime.map_eq_maximalIdeal P
        ((Spec (CommRingCat.of B)).presheaf.stalk p)
      rw [← hmap, show P = Ideal.span {f} from rfl, Ideal.map_span, Set.image_singleton]
    have hnot_field : ¬ IsField ((Spec (CommRingCat.of B)).presheaf.stalk p) := by
      intro hf_field
      have hmax_bot : IsLocalRing.maximalIdeal ((Spec (CommRingCat.of B)).presheaf.stalk p) = ⊥ :=
        (IsLocalRing.isField_iff_maximalIdeal_eq).mp hf_field
      rw [hmax_eq, Ideal.span_singleton_eq_bot] at hmax_bot
      have hf0 : f = 0 :=
        IsLocalization.injective ((Spec (CommRingCat.of B)).presheaf.stalk p)
          P.primeCompl_le_nonZeroDivisors (by simpa only [map_zero] using hmax_bot)
      exact hf_prime.ne_zero hf0
    exact ((IsDiscreteValuationRing.TFAE ((Spec (CommRingCat.of B)).presheaf.stalk p)
      hnot_field).out 5 1).mp ⟨⟨_, hmax_eq⟩⟩
  have hmax_eq : IsLocalRing.maximalIdeal ((Spec (CommRingCat.of B)).presheaf.stalk p) =
      Ideal.span {algebraMap B ((Spec (CommRingCat.of B)).presheaf.stalk p) f} := by
    have hmap := IsLocalization.AtPrime.map_eq_maximalIdeal P
      ((Spec (CommRingCat.of B)).presheaf.stalk p)
    rw [← hmap, show P = Ideal.span {f} from rfl, Ideal.map_span, Set.image_singleton]
  have hf_stalk_ne : algebraMap B ((Spec (CommRingCat.of B)).presheaf.stalk p) f ≠ 0 := by
    intro h0
    exact hf_prime.ne_zero (IsLocalization.injective ((Spec (CommRingCat.of B)).presheaf.stalk p)
      P.primeCompl_le_nonZeroDivisors (by simpa only [map_zero] using h0))
  have hirr_stalk : Irreducible (algebraMap B ((Spec (CommRingCat.of B)).presheaf.stalk p) f) :=
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ hf_stalk_ne hmax_eq.symm
  have halg : (Spec (CommRingCat.of B)).germToFunctionField ⊤ g =
      algebraMap ((Spec (CommRingCat.of B)).presheaf.stalk p)
        (Spec (CommRingCat.of B)).functionField
        (algebraMap B ((Spec (CommRingCat.of B)).presheaf.stalk p) f) := by
    rw [← hgerm_eq]
    exact (Scheme.algebraMap_germ_eq_germToFunctionField (X := Spec (CommRingCat.of B))
      (x := p) (U := ⊤) trivial g).symm
  show (Spec (CommRingCat.of B)).ord ((Spec (CommRingCat.of B)).germToFunctionField ⊤ g) p = 1
  rw [Scheme.ord_eq_iff hcoheight hfK_ne, halg]
  exact Ring.ordFrac_irreducible hirr_stalk

private lemma ord_Spec_prime_eq_zero_of_ne {B : Type u} [CommRing B] [IsDomain B]
    [IsNoetherianRing B]
    (f : B) (hf_prime : Prime f) (p : Spec (CommRingCat.of B)) (hco : coheight p = 1)
    (hp : p ≠ ⟨Ideal.span {f}, (Ideal.span_singleton_prime hf_prime.ne_zero).mpr hf_prime⟩) :
    letI : Nonempty (⊤ : (Spec (CommRingCat.of B)).Opens) :=
      ⟨⟨genericPoint (Spec (CommRingCat.of B)), trivial⟩⟩
    (Spec (CommRingCat.of B)).ord
      ((Spec (CommRingCat.of B)).germToFunctionField ⊤
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv f)) p = 0 := by
  letI : Nonempty (⊤ : (Spec (CommRingCat.of B)).Opens) :=
    ⟨⟨genericPoint (Spec (CommRingCat.of B)), trivial⟩⟩
  let P : Ideal B := Ideal.span {f}
  haveI : P.IsPrime := (Ideal.span_singleton_prime hf_prime.ne_zero).mpr hf_prime
  have hf_not_mem : f ∉ p.asIdeal := by
    intro hmem
    apply hp
    apply PrimeSpectrum.ext
    have hle : P ≤ p.asIdeal := Ideal.span_singleton_le_iff_mem.mpr hmem
    have hhtP : P.height = 1 :=
      Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hf_prime.ne_zero) hf_prime.not_unit
    have hhtp : p.asIdeal.height = 1 := by
      rw [Scheme.idealHeight_eq_coheight (CommRingCat.of B) p, hco]
    by_contra hne
    have hlt : (⟨P, inferInstance⟩ : PrimeSpectrum B) < p := lt_of_le_of_ne hle (Ne.symm hne)
    have hheight_lt : P.height < p.asIdeal.height := by
      rw [PrimeSpectrum.height_eq_orderHeight (⟨P, inferInstance⟩ : PrimeSpectrum B),
        PrimeSpectrum.height_eq_orderHeight p]
      refine Order.height_strictMono hlt ?_
      rw [← PrimeSpectrum.height_eq_orderHeight (⟨P, inferInstance⟩ : PrimeSpectrum B), hhtP]
      exact ENat.one_lt_top
    rw [hhtP, hhtp] at hheight_lt
    exact lt_irrefl 1 hheight_lt
  have hmem_basic : p ∈ PrimeSpectrum.basicOpen f := hf_not_mem
  let U : (Spec (CommRingCat.of B)).Opens := PrimeSpectrum.basicOpen f
  let : Nonempty U := ⟨⟨p, hmem_basic⟩⟩
  let g : Γ(Spec (CommRingCat.of B), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of B)).inv f
  have hres_eq : (Spec (CommRingCat.of B)).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op g =
      (StructureSheaf.toOpen B U) f := rfl
  have hunit : IsUnit ((Spec (CommRingCat.of B)).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op g) := by
    rw [hres_eq]
    exact StructureSheaf.isUnit_basicOpen f
  show (Spec (CommRingCat.of B)).ord ((Spec (CommRingCat.of B)).germToFunctionField ⊤ g) p = 0
  rw [← germToFunctionField_res (le_top : U ≤ ⊤) g]
  exact Scheme.ord_of_isUnit hunit hmem_basic

/-! ### Helper: `CanonicalData` on `Spec B` from a global Kähler differential basis -/

private lemma localToField_eq_algebraMap {V : NormalVariety k n} (x : V.X.left) (r : LocalRing V x) :
    localToField V x r = algebraMap (LocalRing V x) (FunctionField V) r := rfl

private lemma globalScalarMap_Spec {B : Type u} [CommRing B] [Algebra k B] :
    globalScalarMap (Spec.map (CommRingCat.ofHom (algebraMap k B))) =
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom).comp (algebraMap k B) := by
  ext a
  change (Spec.map (CommRingCat.ofHom (algebraMap k B))).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a) =
    (Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap k B a)
  exact congrArg (fun φ => φ a)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k B))).symm

/-- Build a `CanonicalData` on an affine `NormalVariety k n` whose underlying `Over` object is
`Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B)))` from a `Fin n`-indexed `k`-Kähler basis
`b : Basis (Fin n) B Ω[B⁄k]`. -/
private def canonicalDataOfSpecBasis {B : Type u} [CommRing B] [IsDomain B] [IsNoetherianRing B]
    [Algebra k B] [Algebra.FiniteType k B] [PerfectField k]
    (V : NormalVariety k n)
    (hX : V.X = Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B))))
    (b : Module.Basis (Fin n) B (KaehlerDifferential k B)) : CanonicalData V := by
  let V₀ : NormalVariety k n :=
    { X := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B)))
      integral := inferInstance
      noetherian := inferInstance
      separated := inferInstance
      finiteType := by
        change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k B)))
        rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
        exact (inferInstance : (algebraMap k B).FiniteType)
      quasiCompact := inferInstance
      normal := by
        have := V.normal
        rw [congrArg Comma.left hX] at this
        exact this
      dimension := by
        have := V.dimension
        rw [congrArg Comma.left hX] at this
        exact this }
  suffices h : CanonicalData V₀ by
    exact hX ▸ h
  let V := V₀
  have hHom' : V.X.hom = Spec.map (CommRingCat.ofHom (algebraMap k B)) := rfl
  -- Algebraic scalar towers for the function field and every stalk.
  letI : Algebra k (FunctionField V) := fractionAlgebra V
  have hfrac_comp : fractionScalar V =
      (algebraMap B (FunctionField V)).comp (algebraMap k B) := by
    ext a
    simp only [fractionScalar, RingHom.comp_apply]
    rw [hHom', globalScalarMap_Spec]
    rfl
  letI : IsScalarTower k B (FunctionField V) :=
    IsScalarTower.of_algebraMap_eq' hfrac_comp
  letI : Algebra.FormallyEtale B (FunctionField V) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors B)
  -- Basis of `Ω[K/k]` indexed by `Fin n`.
  let bK : Module.Basis (Fin n) (FunctionField V) (KaehlerDifferential k (FunctionField V)) :=
    (b.baseChange (FunctionField V)).map
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k B (FunctionField V))
  -- Top-form basis indexed by `Unit` (since `powersetCard (Fin n) n` has unique element `univ`).
  have huniq : Unique (Finset.powersetCard n (Finset.univ : Finset (Fin n))) :=
    { default := ⟨Finset.univ, by simp⟩
      uniq := fun s => Subtype.ext <| by
        have := Finset.eq_of_subset_of_card_le (Finset.subset_univ s.val)
          (by simp [Finset.mem_powersetCard.mp s.property])
        exact this }
  let eIdx : Unit ≃ {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard n} :=
    Equiv.equivOfUnique _ _
  let topBasisK : Module.Basis Unit (FunctionField V) (RationalTopForms V) :=
    (bK.exteriorPower n).reindex eIdx.symm
  let eta : RationalTopForms V := topBasisK ()
  have heta_ne : eta ≠ 0 := topBasisK.ne_zero ()
  -- Construct `CanonicalFrame` at every prime point `p`.
  let mkFrame : ∀ p : PrimePoint V, CanonicalFrame V p := fun p => by
    letI : Algebra k (LocalRing V p.val) := localAlgebra V p.val
    letI : Algebra B (LocalRing V p.val) := StructureSheaf.stalkAlgebra B p.val
    haveI : IsLocalization.AtPrime (LocalRing V p.val) p.val.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk (CommRingCat.of B) p.val
    have hloc_comp : localScalar V p.val =
        (algebraMap B (LocalRing V p.val)).comp (algebraMap k B) := by
      ext a
      simp only [localScalar, RingHom.comp_apply]
      rw [hHom', globalScalarMap_Spec]
      rfl
    letI : IsScalarTower k B (LocalRing V p.val) :=
      IsScalarTower.of_algebraMap_eq' hloc_comp
    letI : Algebra.FormallyEtale B (LocalRing V p.val) :=
      Algebra.FormallyEtale.of_isLocalization p.val.asIdeal.primeCompl
    let bR : Module.Basis (Fin n) (LocalRing V p.val) (KaehlerDifferential k (LocalRing V p.val)) :=
      (b.baseChange (LocalRing V p.val)).map
        (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k B (LocalRing V p.val))
    let topBasisR : Module.Basis Unit (LocalRing V p.val) (LocalTopForms V p.val) :=
      (bR.exteriorPower n).reindex eIdx.symm
    have hnorm : topBasisK () = localTopMap V p.val (topBasisR ()) := by
      change (bK.exteriorPower n) (eIdx ()) =
        exteriorPower.mapSemilinear n (differentialMap (localToField V p.val))
          ((bR.exteriorPower n) (eIdx ()))
      -- Expand `exteriorPower.basis_apply` as `ιMulti` of the basis vectors.
      have hmap_basis : ∀ i : Fin n,
          differentialMap (localToField V p.val) (bR i) = bK i := by
        intro i
        have hR : bR i = KaehlerDifferential.map k k B (LocalRing V p.val) (b i) := by
          simp [bR, Module.Basis.baseChange_apply,
            KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply]
        have hK : bK i = KaehlerDifferential.map k k B (FunctionField V) (b i) := by
          simp [bK, Module.Basis.baseChange_apply,
            KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply]
        rw [hR, hK]
        -- Check compatibility on `D k B s` using `linearCombination_surjective`.
        obtain ⟨x, hx⟩ := KaehlerDifferential.linearCombination_surjective k B (b i)
        rw [← hx]
        induction x using Finsupp.induction_linear with
        | zero => simp
        | add u v hu hv => simp [map_add, hu, hv]
        | single s r =>
          simp only [Finsupp.linearCombination_single, map_smul, KaehlerDifferential.map_D]
          change localToField V p.val (algebraMap B (LocalRing V p.val) r) •
            KaehlerDifferential.D k (FunctionField V)
              (localToField V p.val (algebraMap B (LocalRing V p.val) s)) =
            algebraMap B (FunctionField V) r •
              KaehlerDifferential.D k (FunctionField V) (algebraMap B (FunctionField V) s)
          have hcompat : ∀ y : B,
              localToField V p.val (algebraMap B (LocalRing V p.val) y) =
                algebraMap B (FunctionField V) y := by
            intro y
            change algebraMap (LocalRing V p.val) (FunctionField V)
              ((Spec (CommRingCat.of B)).presheaf.germ ⊤ p.val trivial
                ((Scheme.ΓSpecIso (CommRingCat.of B)).inv y)) =
              (Spec (CommRingCat.of B)).germToFunctionField ⊤
                ((Scheme.ΓSpecIso (CommRingCat.of B)).inv y)
            exact Scheme.algebraMap_germ_eq_germToFunctionField (X := Spec (CommRingCat.of B))
              (x := p.val) (U := ⊤) trivial _
          rw [hcompat r, hcompat s]
      rw [exteriorPower.basis_apply, exteriorPower.basis_apply]
      simp only [exteriorPower.ιMulti_family]
      rw [exteriorPower.mapSemilinear_apply_ιMulti]
      congr 1
      ext j
      exact (hmap_basis _).symm
    exact
      { localBasis := topBasisR
        rationalBasis := topBasisK
        normalized := hnorm }
  have hcoeff : ∀ p : PrimePoint V, canonicalCoefficient V eta mkFrame p = 0 := by
    intro p
    change V.X.left.ord (topBasisK.repr (topBasisK ()) ()) p.val = 0
    rw [Module.Basis.repr_self, Finsupp.single_eq_same]
    letI : Nonempty (⊤ : V.X.left.Opens) := ⟨⟨genericPoint V.X.left, trivial⟩⟩
    have := Scheme.ord_of_isUnit (U := ⊤) (isUnit_one : IsUnit (1 : Γ(V.X.left, ⊤)))
      (show p.val ∈ (⊤ : V.X.left.Opens) from trivial)
    simpa only [map_one] using this
  exact
    { form := eta
      nonzero := heta_ne
      frames := mkFrame
      finite := Set.finite_empty.subset (fun p hp => hp (hcoeff p)) }

private def canonicalDataOfSpec {B : Type u} [CommRing B] [IsDomain B] [IsNoetherianRing B]
    [IsIntegrallyClosed B] [Algebra k B] [Algebra.FiniteType k B] [PerfectField k]
    (V : NormalVariety k n)
    (b : Module.Basis (Fin n) B (KaehlerDifferential k B)) :
    V.X = Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B))) → CanonicalData V :=
  fun hX => canonicalDataOfSpecBasis V hX b

/-! ## 3. Concrete 1-dimensional witness: `affineLineC : NormalVariety ℂ 1` -/

/-- The affine line `𝔸¹_ℂ = Spec ℂ[t]` over `Spec ℂ`. -/
abbrev affineLineOverC : Over (Spec (CommRingCat.of ℂ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ)))

/-- `𝔸¹_ℂ = Spec ℂ[t]` is a 1-dimensional `NormalVariety ℂ 1` (normal, integral, Noetherian,
separated, finite type, quasi-compact, Krull dimension `1`). -/
def affineLineC : NormalVariety ℂ 1 where
  X := affineLineOverC
  integral := by
    change IsIntegral (Spec (CommRingCat.of (Polynomial ℂ)))
    infer_instance
  noetherian := by
    change IsNoetherian (Spec (CommRingCat.of (Polynomial ℂ)))
    infer_instance
  separated := by
    change IsSeparated (Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ)))
    infer_instance
  finiteType := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    change (algebraMap ℂ (Polynomial ℂ)).FiniteType
    exact inferInstance
  quasiCompact := by
    change QuasiCompact (Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ)))
    infer_instance
  normal :=
    isNormalIntegral_of_normalStalks (Spec (CommRingCat.of (Polynomial ℂ)))
      (normalStalks_Spec_of_isIntegrallyClosed (Polynomial ℂ))
  dimension := by
    change topologicalKrullDim (PrimeSpectrum (Polynomial ℂ)) = (1 : ℕ)
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field ℂ]
    norm_num

/-- For any `a : ℂ`, the closed point `⟨t - a⟩` of `𝔸¹_ℂ`. -/
def pointOfComplex (a : ℂ) : PrimePoint affineLineC :=
  let f : Polynomial ℂ := Polynomial.X - Polynomial.C a
  have hf_prime : Prime f := Polynomial.prime_X_sub_C a
  let P : Ideal (Polynomial ℂ) := Ideal.span {f}
  haveI : P.IsPrime := (Ideal.span_singleton_prime hf_prime.ne_zero).mpr hf_prime
  ⟨⟨P, inferInstance⟩,
    (Scheme.idealHeight_eq_coheight (CommRingCat.of (Polynomial ℂ)) ⟨P, inferInstance⟩).symm.trans
      (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hf_prime.ne_zero) hf_prime.not_unit)⟩

/-- The origin `0 = ⟨t⟩ ∈ 𝔸¹_ℂ` as a codimension-one prime point. -/
def originPrimePoint : PrimePoint affineLineC := pointOfComplex 0

/-- `PrimePoint affineLineC` is nonempty — in stark contrast to
`BirkarProblem6.Vendor.LogPairsWitness.primePoint_specC_isEmpty`. -/
theorem nonempty_primePoint_affineLineC : Nonempty (PrimePoint affineLineC) :=
  ⟨originPrimePoint⟩

theorem pointOfComplex_injective : Function.Injective pointOfComplex := by
  intro a b h
  have hideal : Ideal.span {Polynomial.X - Polynomial.C a} =
      Ideal.span {Polynomial.X - Polynomial.C b} :=
    congrArg (fun p : PrimePoint affineLineC => p.val.asIdeal) h
  have hmem : Polynomial.X - Polynomial.C a ∈ Ideal.span {Polynomial.X - Polynomial.C b} :=
    hideal ▸ Ideal.mem_span_singleton_self _
  have heval : Polynomial.eval b (Polynomial.X - Polynomial.C a) = 0 := by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, zero_mul]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at heval
  exact heval.symm

/-- `PrimePoint affineLineC` is infinite (contains all `ℂ`-points `pointOfComplex a`). -/
theorem infinite_primePoint_affineLineC : Infinite (PrimePoint affineLineC) :=
  Infinite.of_injective pointOfComplex pointOfComplex_injective

/-- The non-trivial Aglib-backed effective Cartier divisor `[0] : Spec (ℂ[t]/⟨t⟩) ↪ Spec ℂ[t]`
on `affineLineC`. -/
def originDivisor : AglibCartierDivisor affineLineC :=
  AglibCartierDivisor.ofSpecQuotient affineLineC rfl Polynomial.X Polynomial.X_ne_zero

theorem originDivisor_divisor_at_origin :
    originDivisor.toCartierLine.divisor originPrimePoint = 1 := by
  have h := AglibCartierDivisor.ofSpecQuotient_toCartierLine_divisor
    affineLineC rfl Polynomial.X Polynomial.X_ne_zero originPrimePoint
  rw [show originDivisor = AglibCartierDivisor.ofSpecQuotient affineLineC rfl
    Polynomial.X Polynomial.X_ne_zero from rfl, h]
  have heq : originPrimePoint.val =
      (⟨Ideal.span {Polynomial.X},
          (Ideal.span_singleton_prime Polynomial.prime_X.ne_zero).mpr Polynomial.prime_X⟩ :
        Spec (CommRingCat.of (Polynomial ℂ))) := by
    apply PrimeSpectrum.ext
    simp [originPrimePoint, pointOfComplex]
  rw [show (eqToIso (rfl : affineLineC.X.left = Spec (CommRingCat.of (Polynomial ℂ)))).hom.appTop =
      𝟙 _ from by simp]
  change (Spec (CommRingCat.of (Polynomial ℂ))).ord _ originPrimePoint.val = 1
  rw [heq]
  exact ord_Spec_prime_eq_one Polynomial.X Polynomial.prime_X

theorem originDivisor_divisor_ne_origin (p : PrimePoint affineLineC) (hp : p ≠ originPrimePoint) :
    originDivisor.toCartierLine.divisor p = 0 := by
  have h := AglibCartierDivisor.ofSpecQuotient_toCartierLine_divisor
    affineLineC rfl Polynomial.X Polynomial.X_ne_zero p
  rw [show originDivisor = AglibCartierDivisor.ofSpecQuotient affineLineC rfl
    Polynomial.X Polynomial.X_ne_zero from rfl, h]
  rw [show (eqToIso (rfl : affineLineC.X.left = Spec (CommRingCat.of (Polynomial ℂ)))).hom.appTop =
      𝟙 _ from by simp]
  refine ord_Spec_prime_eq_zero_of_ne Polynomial.X Polynomial.prime_X p.val p.property ?_
  intro hval
  apply hp
  apply Subtype.ext
  rw [hval]
  apply PrimeSpectrum.ext
  simp [originPrimePoint, pointOfComplex]

/-- The Weil divisor of `originDivisor` is exactly `Finsupp.single originPrimePoint 1`. -/
theorem originDivisor_toCartierLine_divisor_eq_single :
    originDivisor.toCartierLine.divisor = Finsupp.single originPrimePoint 1 := by
  ext p
  by_cases hp : p = originPrimePoint
  · subst hp
    simp [originDivisor_divisor_at_origin]
  · simp [hp, originDivisor_divisor_ne_origin p hp]

/-- The origin divisor on `𝔸¹_ℂ` is principal, hence has trivial Picard class. -/
theorem originDivisor_picardClass_eq_zero : originDivisor.picardClass = 0 :=
  AglibCartierDivisor.ofSpecQuotient_picardClass_eq_zero
    affineLineC rfl Polynomial.X Polynomial.X_ne_zero

/-- Standard `Fin 1`-indexed basis `{dt}` of `Ω[ℂ[t]/ℂ]`. -/
def polyKaehlerBasis : Module.Basis (Fin 1) (Polynomial ℂ) (KaehlerDifferential ℂ (Polynomial ℂ)) :=
  Module.Basis.ofEquivFun
    ((KaehlerDifferential.polynomialEquiv ℂ).trans
      ((LinearEquiv.funUnique (Fin 1) (Polynomial ℂ) (Polynomial ℂ)).symm))

/-- Full `CanonicalData` on `affineLineC`, given by the standard regular 1-form `dt`. -/
def canonicalDataAffineLineC : CanonicalData affineLineC :=
  canonicalDataOfSpecBasis affineLineC rfl polyKaehlerBasis

/-- The canonical divisor of `affineLineC` (for the global frame `dt`) is `0`. -/
theorem canonicalDivisor_affineLineC_eq_zero :
    canonicalDivisor canonicalDataAffineLineC = 0 := by
  ext p
  change (canonicalDataAffineLineC.frames p).rationalBasis.repr canonicalDataAffineLineC.form ()
    |> fun f => affineLineC.X.left.ord f p.val = 0
  simp only [canonicalDataAffineLineC, canonicalDataOfSpecBasis, Module.Basis.repr_self,
    Finsupp.single_eq_same]
  let : Nonempty (⊤ : affineLineC.X.left.Opens) := ⟨⟨genericPoint affineLineC.X.left, trivial⟩⟩
  have := Scheme.ord_of_isUnit (U := ⊤) (isUnit_one : IsUnit (1 : Γ(affineLineC.X.left, ⊤)))
    (show p.val ∈ (⊤ : affineLineC.X.left.Opens) from trivial)
  simpa only [map_one] using this

/-- The 1-dimensional log pair `(𝔸¹_ℂ, c · [0])` for any `c : ℝ` with `0 ≤ c`, backed by the
Aglib Cartier divisor `originDivisor`. -/
def affineLineLogPair (c : ℝ) (hc : 0 ≤ c) : LogPair ℂ 1 where
  variety := affineLineC
  canonical := canonicalDataAffineLineC
  boundary := Finsupp.single originPrimePoint c
  effective := fun p => by
    by_cases hp : p = originPrimePoint
    · subst hp; simpa using hc
    · simp [hp]
  adjoint :=
    ({ size := 1
       components := fun _ => originDivisor.toAglibCartierLine
       coefficients := fun _ => c } : AglibCartierCombination affineLineC).toCartierCombination
  normalized := by
    rw [canonicalDivisor_affineLineC_eq_zero]
    simp only [CartierCombination.divisor, AglibCartierCombination.toCartierCombination,
      AglibCartierDivisor.toAglibCartierLine, Fin.sum_univ_one,
      originDivisor_toCartierLine_divisor_eq_single, realCast, Finsupp.mapRange_single,
      Int.cast_one, map_zero, zero_add, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem affineLineLogPair_boundary_at_origin (c : ℝ) (hc : 0 ≤ c) :
    (affineLineLogPair c hc).boundary originPrimePoint = c := by
  dsimp [affineLineLogPair]
  exact Finsupp.single_eq_same

theorem affineLineLogPair_adjoint_divisor (c : ℝ) (hc : 0 ≤ c) :
    (affineLineLogPair c hc).adjoint.divisor = Finsupp.single originPrimePoint c := by
  rw [(affineLineLogPair c hc).normalized]
  dsimp [affineLineLogPair]
  rw [canonicalDivisor_affineLineC_eq_zero]
  simp [realCast]

/-! ## 4. Concrete 2-dimensional witness: `affinePlaneC : NormalVariety ℂ 2` -/

/-- The affine plane `𝔸²_ℂ = Spec ℂ[x, y]` over `Spec ℂ`. -/
abbrev affinePlaneOverC : Over (Spec (CommRingCat.of ℂ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)))

/-- `𝔸²_ℂ = Spec ℂ[x, y]` is a 2-dimensional `NormalVariety ℂ 2`. -/
def affinePlaneC : NormalVariety ℂ 2 where
  X := affinePlaneOverC
  integral := by
    change IsIntegral (Spec (CommRingCat.of (MvPolynomial (Fin 2) ℂ)))
    infer_instance
  noetherian := by
    change IsNoetherian (Spec (CommRingCat.of (MvPolynomial (Fin 2) ℂ)))
    infer_instance
  separated := by
    change IsSeparated (Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)))
    infer_instance
  finiteType := by
    change LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    change (algebraMap ℂ (MvPolynomial (Fin 2) ℂ)).FiniteType
    exact inferInstance
  quasiCompact := by
    change QuasiCompact
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)))
    infer_instance
  normal :=
    isNormalIntegral_of_normalStalks (Spec (CommRingCat.of (MvPolynomial (Fin 2) ℂ)))
      (normalStalks_Spec_of_isIntegrallyClosed (MvPolynomial (Fin 2) ℂ))
  dimension := by
    change topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin 2) ℂ)) = (2 : ℕ)
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field ℂ]
    simp

/-- `MvPolynomial.X 0` is prime in `ℂ[x, y]`. -/
theorem mvPoly_prime_X0 : Prime (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) := by
  let e : MvPolynomial (Fin 2) ℂ ≃+* Polynomial (MvPolynomial (Fin 1) ℂ) :=
    (MvPolynomial.finSuccEquiv ℂ 1).toRingEquiv
  have hmap : e (MvPolynomial.X 0) = Polynomial.X := by
    simp [e, MvPolynomial.finSuccEquiv_X_zero]
  have hp : Prime (e (MvPolynomial.X 0)) := hmap ▸ Polynomial.prime_X
  exact (MulEquiv.prime_iff e.toMulEquiv).mpr hp

/-- The generic point of the `y`-axis `V(x) ⊆ 𝔸²_ℂ` as a codimension-one prime point. -/
def xAxisPrimePoint : PrimePoint affinePlaneC :=
  let f : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0
  let P : Ideal (MvPolynomial (Fin 2) ℂ) := Ideal.span {f}
  haveI : P.IsPrime := (Ideal.span_singleton_prime mvPoly_prime_X0.ne_zero).mpr mvPoly_prime_X0
  ⟨⟨P, inferInstance⟩,
    (Scheme.idealHeight_eq_coheight (CommRingCat.of (MvPolynomial (Fin 2) ℂ)) ⟨P, inferInstance⟩).symm.trans
      (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero mvPoly_prime_X0.ne_zero) mvPoly_prime_X0.not_unit)⟩

theorem nonempty_primePoint_affinePlaneC : Nonempty (PrimePoint affinePlaneC) :=
  ⟨xAxisPrimePoint⟩

/-- The coordinate-axis effective Cartier divisor `V(x) : Spec (ℂ[x, y]/⟨x⟩) ↪ Spec ℂ[x, y]`
on `affinePlaneC`, backed by Aglib's `Scheme.Hom.IsRelativeEffectiveCartier`. -/
def xAxisDivisor : AglibCartierDivisor affinePlaneC :=
  AglibCartierDivisor.ofSpecQuotient affinePlaneC rfl (MvPolynomial.X 0) mvPoly_prime_X0.ne_zero

theorem xAxisDivisor_divisor_at_xAxis :
    xAxisDivisor.toCartierLine.divisor xAxisPrimePoint = 1 := by
  have h := AglibCartierDivisor.ofSpecQuotient_toCartierLine_divisor
    affinePlaneC rfl (MvPolynomial.X 0) mvPoly_prime_X0.ne_zero xAxisPrimePoint
  rw [show xAxisDivisor = AglibCartierDivisor.ofSpecQuotient affinePlaneC rfl
    (MvPolynomial.X 0) mvPoly_prime_X0.ne_zero from rfl, h]
  have heq : xAxisPrimePoint.val =
      (⟨Ideal.span {MvPolynomial.X (0 : Fin 2)},
          (Ideal.span_singleton_prime mvPoly_prime_X0.ne_zero).mpr mvPoly_prime_X0⟩ :
        Spec (CommRingCat.of (MvPolynomial (Fin 2) ℂ))) := by
    apply PrimeSpectrum.ext
    simp [xAxisPrimePoint]
  rw [show (eqToIso (rfl : affinePlaneC.X.left =
      Spec (CommRingCat.of (MvPolynomial (Fin 2) ℂ)))).hom.appTop = 𝟙 _ from by simp]
  change (Spec (CommRingCat.of (MvPolynomial (Fin 2) ℂ))).ord _ xAxisPrimePoint.val = 1
  rw [heq]
  exact ord_Spec_prime_eq_one (MvPolynomial.X 0) mvPoly_prime_X0

theorem xAxisDivisor_divisor_ne_xAxis (p : PrimePoint affinePlaneC) (hp : p ≠ xAxisPrimePoint) :
    xAxisDivisor.toCartierLine.divisor p = 0 := by
  have h := AglibCartierDivisor.ofSpecQuotient_toCartierLine_divisor
    affinePlaneC rfl (MvPolynomial.X 0) mvPoly_prime_X0.ne_zero p
  rw [show xAxisDivisor = AglibCartierDivisor.ofSpecQuotient affinePlaneC rfl
    (MvPolynomial.X 0) mvPoly_prime_X0.ne_zero from rfl, h]
  rw [show (eqToIso (rfl : affinePlaneC.X.left =
      Spec (CommRingCat.of (MvPolynomial (Fin 2) ℂ)))).hom.appTop = 𝟙 _ from by simp]
  refine ord_Spec_prime_eq_zero_of_ne (MvPolynomial.X 0) mvPoly_prime_X0 p.val p.property ?_
  intro hval
  apply hp
  apply Subtype.ext
  rw [hval]
  apply PrimeSpectrum.ext
  simp [xAxisPrimePoint]

/-- The Weil divisor of `xAxisDivisor` is exactly `Finsupp.single xAxisPrimePoint 1`. -/
theorem xAxisDivisor_toCartierLine_divisor_eq_single :
    xAxisDivisor.toCartierLine.divisor = Finsupp.single xAxisPrimePoint 1 := by
  ext p
  by_cases hp : p = xAxisPrimePoint
  · subst hp
    simp [xAxisDivisor_divisor_at_xAxis]
  · simp [hp, xAxisDivisor_divisor_ne_xAxis p hp]

/-- Full `CanonicalData` on `affinePlaneC`, given by the standard regular 2-form `dx ∧ dy`. -/
def canonicalDataAffinePlaneC : CanonicalData affinePlaneC :=
  canonicalDataOfSpecBasis affinePlaneC rfl (KaehlerDifferential.mvPolynomialBasis ℂ (Fin 2))

theorem canonicalDivisor_affinePlaneC_eq_zero :
    canonicalDivisor canonicalDataAffinePlaneC = 0 := by
  ext p
  change (canonicalDataAffinePlaneC.frames p).rationalBasis.repr canonicalDataAffinePlaneC.form ()
    |> fun f => affinePlaneC.X.left.ord f p.val = 0
  simp only [canonicalDataAffinePlaneC, canonicalDataOfSpecBasis, Module.Basis.repr_self,
    Finsupp.single_eq_same]
  let : Nonempty (⊤ : affinePlaneC.X.left.Opens) := ⟨⟨genericPoint affinePlaneC.X.left, trivial⟩⟩
  have := Scheme.ord_of_isUnit (U := ⊤) (isUnit_one : IsUnit (1 : Γ(affinePlaneC.X.left, ⊤)))
    (show p.val ∈ (⊤ : affinePlaneC.X.left.Opens) from trivial)
  simpa only [map_one] using this

/-- The 2-dimensional log pair `(𝔸²_ℂ, c · [x = 0])` for any `c : ℝ` with `0 ≤ c`, backed by the
Aglib Cartier divisor `xAxisDivisor`. -/
def affinePlaneLogPair (c : ℝ) (hc : 0 ≤ c) : LogPair ℂ 2 where
  variety := affinePlaneC
  canonical := canonicalDataAffinePlaneC
  boundary := Finsupp.single xAxisPrimePoint c
  effective := fun p => by
    by_cases hp : p = xAxisPrimePoint
    · subst hp; simpa using hc
    · simp [hp]
  adjoint :=
    ({ size := 1
       components := fun _ => xAxisDivisor.toAglibCartierLine
       coefficients := fun _ => c } : AglibCartierCombination affinePlaneC).toCartierCombination
  normalized := by
    rw [canonicalDivisor_affinePlaneC_eq_zero]
    simp only [CartierCombination.divisor, AglibCartierCombination.toCartierCombination,
      AglibCartierDivisor.toAglibCartierLine, Fin.sum_univ_one,
      xAxisDivisor_toCartierLine_divisor_eq_single, realCast, Finsupp.mapRange_single,
      Int.cast_one, map_zero, zero_add, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The coordinate-axis divisor `V(x)` on `𝔸²_ℂ` is principal, hence has trivial Picard class. -/
theorem xAxisDivisor_picardClass_eq_zero : xAxisDivisor.picardClass = 0 :=
  AglibCartierDivisor.ofSpecQuotient_picardClass_eq_zero
    affinePlaneC rfl (MvPolynomial.X 0) mvPoly_prime_X0.ne_zero

theorem affinePlaneLogPair_boundary_at_xAxis (c : ℝ) (hc : 0 ≤ c) :
    (affinePlaneLogPair c hc).boundary xAxisPrimePoint = c := by
  dsimp [affinePlaneLogPair]
  exact Finsupp.single_eq_same

theorem affinePlaneLogPair_adjoint_divisor (c : ℝ) (hc : 0 ≤ c) :
    (affinePlaneLogPair c hc).adjoint.divisor = Finsupp.single xAxisPrimePoint c := by
  rw [(affinePlaneLogPair c hc).normalized]
  dsimp [affinePlaneLogPair]
  rw [canonicalDivisor_affinePlaneC_eq_zero]
  simp [realCast]

/-- Contrast with 0-dimensional `Spec ℂ`: `Spec ℂ` has no prime points, while `𝔸¹_ℂ` and `𝔸²_ℂ`
both have codimension-one prime points. -/
theorem primePoint_contrast_specC_affine :
    IsEmpty (PrimePoint LogPairsWitness.normalVarietyC) ∧
      Nonempty (PrimePoint affineLineC) ∧
      Nonempty (PrimePoint affinePlaneC) :=
  ⟨LogPairsWitness.primePoint_specC_isEmpty,
    nonempty_primePoint_affineLineC,
    nonempty_primePoint_affinePlaneC⟩

end

end BirkarProblem6.Vendor.LogPairsAglib
