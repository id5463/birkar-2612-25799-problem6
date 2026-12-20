import Mathlib
import BirkarProblem6.Vendor.LogPairs
import BirkarProblem6.Vendor.ExteriorPowerGrading

/-!
# A concrete `NormalVariety` witness: `Spec ℂ` (n = 0)

To show the ported `LogPairs` definitions (`NormalVariety`, `LogPair`, `IsKlt`,
...) are not vacuous, we build the 0-dimensional normal variety `Spec ℂ`.

We use the general principle that on a scheme over a field every point is
generic for its closure component (here: `Spec ℂ` is a one-point space).
-/

namespace BirkarProblem6.Vendor.LogPairsWitness

open BirkarProblem6.Vendor.LogPairs
open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Order _root_.TopologicalSpace

noncomputable section

/-- The base scheme `Spec ℂ` as an object of `Over (Spec ℂ)` via the identity. -/
abbrev specC : Over (Spec (CommRingCat.of (ℂ))) :=
  Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))

/-- `Spec ℂ` is integral. -/
instance isIntegral_specC : IsIntegral specC.left := by
  change IsIntegral (Spec (CommRingCat.of ℂ))
  infer_instance

/-- `Spec ℂ` is a one-point space. -/
instance subsingleton_specC : Subsingleton (specC.left : Type) := by
  change Subsingleton (PrimeSpectrum ℂ)
  haveI : Nontrivial ℂ := inferInstance
  haveI : IsDomain ℂ := inferInstance
  haveI : Ring.KrullDimLE 0 ℂ := ⟨le_of_eq (ringKrullDim_eq_zero_of_field ℂ)⟩
  haveI : IsLocalRing ℂ := inferInstance
  haveI : Unique (PrimeSpectrum ℂ) := PrimeSpectrum.unique_of_ringKrullDimLE_zero
  infer_instance

/-- On `Spec ℂ` (a one-point space), every point's closure is everything, so
its stalk is a field. -/
theorem isField_stalk_specC (x : specC.left) :
    IsField (specC.left.presheaf.stalk x) := by
  haveI : Subsingleton (specC.left : Type) := subsingleton_specC
  refine isField_stalk_of_closure_mem_irreducibleComponents (X := specC.left) x ?_
  have h : ({x} : Set (specC.left : Type)) = Set.univ :=
    Subsingleton.eq_univ_of_nonempty ⟨x, rfl⟩
  rw [h, closure_univ, irreducibleComponents_eq_singleton]
  exact Set.mem_singleton _

/-- `Spec ℂ` is a `NormalVariety ℂ 0`. -/
noncomputable def normalVarietyC : NormalVariety ℂ 0 where
  X := specC
  finiteType := by
    change LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of ℂ)))
    infer_instance
  normal := by
    intro x
    letI hx : Field (specC.left.presheaf.stalk x) := (isField_stalk_specC x).toField
    exact Field.instIsIntegrallyClosed _
  dimension := by
    change topologicalKrullDim (PrimeSpectrum ℂ) = (0 : ℕ)
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact ringKrullDim_eq_zero_of_field ℂ

section PrimePointsEmpty

/-- On the one-point space `Spec ℂ`, `coheight x ≤ krullDim = 0`, so no point
has `coheight = 1`. -/
theorem coheight_specC_le_zero (x : specC.left) : coheight x ≤ 0 := by
  have h1 := Order.coheight_le_krullDim (α := specC.left) x
  haveI : Subsingleton (specC.left : Type) := subsingleton_specC
  have h2 := Order.krullDim_nonpos_of_subsingleton (α := specC.left)
  have h3 : (↑(coheight x) : WithBot ℕ∞) ≤ (0 : WithBot ℕ∞) := le_trans h1 h2
  exact WithBot.coe_le_coe.mp (by simpa using h3)

theorem coheight_specC_ne_one (x : specC.left) : coheight x ≠ 1 := by
  have h := coheight_specC_le_zero x
  intro h1
  rw [h1] at h
  norm_num at h

/-- The codimension-one points of `Spec ℂ` are absent. -/
theorem primePoint_specC_isEmpty : IsEmpty (PrimePoint normalVarietyC) := by
  refine ⟨fun p => ?_⟩
  exact coheight_specC_ne_one p.val p.property

end PrimePointsEmpty

/-! ## A trivial log pair over `Spec ℂ`

With `n = 0`, `RationalTopForms V = ⋀[K]^0 Ω` (`Submodule.pow_zero` = `span {1}`),
so `1` is a nonzero element: the `form` field of `CanonicalData`.
The primes are empty (`primePoint_specC_isEmpty`), so the frames and boundary
are vacuous, and the adjoint combination is the empty combination. -/

section TrivialLogPair

/-- `1 ∈ ⋀[K]^0 Ω` as a rational top form on a 0-dimensional variety. -/
noncomputable def canonFormC : RationalTopForms normalVarietyC :=
  ⟨1, ExteriorAlgebra.one_mem_exteriorPower⟩

theorem canonFormC_ne_zero : canonFormC ≠ 0 := by
  letI : Algebra ℂ (FunctionField normalVarietyC) := fractionAlgebra normalVarietyC
  intro h
  have h1 : (1 : ExteriorAlgebra (FunctionField normalVarietyC)
      (KaehlerDifferential ℂ (FunctionField normalVarietyC))) = 0 :=
    congrArg Subtype.val h
  exact one_ne_zero h1

/-- Frames at the codimension-one points of `Spec ℂ`: there are none. -/
noncomputable def framesC : ∀ p : PrimePoint normalVarietyC, CanonicalFrame normalVarietyC p :=
  fun p => (primePoint_specC_isEmpty.false p).elim

theorem canonicalCoefficient_support_finite :
    (Function.support
      (canonicalCoefficient normalVarietyC canonFormC framesC)).Finite :=
  Set.finite_empty.subset (fun x _ => (primePoint_specC_isEmpty.false x).elim)

/-- The canonical data of `Spec ℂ`: the form `1` and vacuous frames. -/
noncomputable def canonicalDataC : CanonicalData normalVarietyC where
  form := canonFormC
  nonzero := canonFormC_ne_zero
  frames := framesC
  finite := canonicalCoefficient_support_finite

/-- The empty Cartier combination on a variety with no codimension-one points. -/
noncomputable def emptyCombinationC : CartierCombination normalVarietyC where
  size := 0
  components := Fin.elim0
  coefficients := Fin.elim0

/-- The trivial boundary (zero) on `Spec ℂ`. -/
noncomputable def zeroBoundaryC : RealWeil normalVarietyC := 0

theorem zeroBoundaryC_effective : ∀ p : PrimePoint normalVarietyC, 0 ≤ zeroBoundaryC p :=
  fun p => (primePoint_specC_isEmpty.false p).elim

/-- **The trivial log pair over `Spec ℂ`** (`n = 0`): all boundary data are
vacuous (no codimension-one points). -/
noncomputable def trivialLogPairC : LogPair ℂ 0 where
  variety := normalVarietyC
  canonical := canonicalDataC
  boundary := zeroBoundaryC
  effective := zeroBoundaryC_effective
  adjoint := emptyCombinationC
  normalized := by
    ext p
    exact (primePoint_specC_isEmpty.false p).elim

end TrivialLogPair

/-! ## Basic identities for the trivial log pair -/

section TrivialIdentities

/-- The canonical divisor of `Spec ℂ` is the zero Weil divisor (its support is empty). -/
theorem canonicalDivisor_C_eq_zero : canonicalDivisor canonicalDataC = 0 := by
  ext p
  exact (primePoint_specC_isEmpty.false p).elim

/-- The adjoint Cartier combination of the trivial log pair defines the zero divisor. -/
theorem emptyCombinationC_divisor_eq_zero : emptyCombinationC.divisor = 0 := by
  ext p
  exact (primePoint_specC_isEmpty.false p).elim

/-- The normalization identity of the trivial log pair reads `0 = 0 + 0`. -/
theorem trivialLogPairC_normalized_iff :
    (trivialLogPairC.adjoint.divisor = 0) := by
  have := emptyCombinationC_divisor_eq_zero
  simp only [trivialLogPairC]
  exact this

end TrivialIdentities

end

end BirkarProblem6.Vendor.LogPairsWitness
