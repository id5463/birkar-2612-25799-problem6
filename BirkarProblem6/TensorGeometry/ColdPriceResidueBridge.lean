import Mathlib
import BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Global
import BirkarProblem6.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Residue
import BirkarProblem6.TensorGeometry.ColdPriceWeierstrassBridge
import BirkarProblem6.TensorGeometry.GeneralHMTCBridge
import BirkarProblem6.StringTheory.Weierstrass7Brane

/-!
# Positive-Characteristic Reduction of `ColdPrice` for Weierstrass & Order-3 Tensors

Extends `ColdPriceWeierstrassBridge.lean` with the 3-file upstream `Price.Residue` closure
(`Price.Residue`, `Price.Scale`, `Price.Tangent` from `openai/math` commit
`25d68c071b4859f800ddbe07a3d51f37830104d2`, Apache-2.0):

1. `coldPrice_exists_reduction_general`: for every number field `K` and every surjective
   residue homomorphism `ρ : 𝓞 K →+* F`, `ColdPrice.exists_pf` produces `H : ColdPrice K`
   and a positive-characteristic `J : ColdPrice F` dominating `ρ ∘ T` by `H(L, T)`.
2. `coldPrice_reduction_mod_p`: specialization to `K = ℚ`, `F = ZMod p` (`p` prime) and
   every integral tensor `T : X → ℤ`.
3. `coldPrice_sylvester_reduction_mod_p`: direct application to `sylvesterCubic f g` mod `p`
   for every `(f, g) ∈ ℤ²` and every prime `p`.
4. `coldPrice_nondiagTensor3_reduction_mod_five`: direct application to `nondiagTensor3` mod `5`
   (where `cayleyHyperdet = 5 ≡ 0 (mod 5)` while all three `2 × 4` flattenings have
   `maxMinorIdeal = ⊤`).
-/

namespace BirkarProblem6.TensorGeometry

open NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open BirkarProblem6.StringTheory

/-- General residue reduction from vendored `ColdPrice.exists_pf` and `Price.Residue`. -/
theorem coldPrice_exists_reduction_general {K F : Type} [Field K] [NumberField K] [Field F]
    (ρ : 𝓞 K →+* F) (hρ : Function.Surjective ρ) :
    ∃ (H : ColdPrice K) (J : ColdPrice F),
      ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → 𝓞 K),
        J.val L (ρ ∘ T) ≤ H.val L (fun x => (T x : K)) := by
  obtain ⟨H, hH⟩ := ColdPrice.exists_pf K
  obtain ⟨J, hJ⟩ := ColdPrice.ProductFormulaAt.exists_reduction (hH (RingHom.id K)) ρ hρ
  exact ⟨H, J, hJ⟩

/-- The canonical surjective reduction map `𝓞 ℚ →+* ZMod p` for any prime `p`. -/
noncomputable def ratIntToZMod (p : ℕ) : 𝓞 ℚ →+* ZMod p :=
  (Int.castRingHom (ZMod p)).comp Rat.ringOfIntegersEquiv.toRingHom

theorem ratIntToZMod_surjective (p : ℕ) : Function.Surjective (ratIntToZMod p) :=
  (ZMod.ringHom_surjective (Int.castRingHom (ZMod p))).comp
    Rat.ringOfIntegersEquiv.surjective

/-- **Characteristic-`p` `ColdPrice` reduction monotonicity over `ℤ`**:
for every prime `p`, there exist `H : ColdPrice ℚ` and `J : ColdPrice (ZMod p)` such that
`J(L, T mod p) ≤ H(L, T)` for **every** finite planar layout `L` and **every** integral
tensor `T : X → ℤ`. -/
theorem coldPrice_reduction_mod_p (p : ℕ) [Fact p.Prime] :
    ∃ (H : ColdPrice ℚ) (J : ColdPrice (ZMod p)),
      ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → ℤ),
        J.val L (fun x => (T x : ZMod p)) ≤ H.val L (fun x => (T x : ℚ)) := by
  obtain ⟨H, J, hJ⟩ := coldPrice_exists_reduction_general (ratIntToZMod p) (ratIntToZMod_surjective p)
  refine ⟨H, J, fun {X} _ L T => ?_⟩
  let T' : X → 𝓞 ℚ := fun x => (T x : 𝓞 ℚ)
  have hspec := hJ L T'
  have hLHS : ratIntToZMod p ∘ T' = fun x => (T x : ZMod p) := by
    funext x
    simp [ratIntToZMod, T']
  have hRHS : (fun x => (T' x : ℚ)) = fun x => (T x : ℚ) := by
    funext x
    simp [T']
  simpa [hLHS, hRHS] using hspec

/-- Direct characteristic-`p` `ColdPrice` reduction bound for every Weierstrass cubic
Sylvester matrix `sylvesterCubic f g` (`f, g ∈ ℤ`) at every prime `p`. -/
theorem coldPrice_sylvester_reduction_mod_p (p : ℕ) [Fact p.Prime] (f g : ℤ) :
    ∃ (H : ColdPrice ℚ) (J : ColdPrice (ZMod p)),
      J.val (stdMatrixLayout 5 5)
          (fun ij => ((sylvesterCubic f g ij.1 ij.2 : ℤ) : ZMod p)) ≤
        H.val (stdMatrixLayout 5 5)
          (fun ij => ((sylvesterCubic f g ij.1 ij.2 : ℤ) : ℚ)) := by
  obtain ⟨H, J, hJ⟩ := coldPrice_reduction_mod_p p
  exact ⟨H, J, hJ (stdMatrixLayout 5 5) (fun ij => sylvesterCubic f g ij.1 ij.2)⟩

/-- Direct mod-`5` `ColdPrice` reduction bound on `nondiagTensor3` (placed on the unit
equilateral triangle): `cayleyHyperdet = 5 ≡ 0 (mod 5)` while all three `2 × 4` flattenings
have `maxMinorIdeal = ⊤` over `ℤ`. -/
private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem coldPrice_nondiagTensor3_reduction_mod_five :
    cayleyHyperdet nondiagTensor3 = 5 ∧
    ((cayleyHyperdet nondiagTensor3 : ℤ) : ZMod 5) = 0 ∧
    ∃ (H : ColdPrice ℚ) (J : ColdPrice (ZMod 5)),
      J.val equilateralTensorLayout
          (fun ijk => (nondiagTensor3 ijk.1 ijk.2.1 ijk.2.2 : ZMod 5)) ≤
        H.val equilateralTensorLayout
          (fun ijk => (nondiagTensor3 ijk.1 ijk.2.1 ijk.2.2 : ℚ)) := by
  obtain ⟨H, J, hJ⟩ := coldPrice_reduction_mod_p 5
  refine ⟨nondiagTensor3_beyond_flattenings.1, ?_, H, J,
    hJ equilateralTensorLayout (fun ijk => nondiagTensor3 ijk.1 ijk.2.1 ijk.2.2)⟩
  rw [nondiagTensor3_beyond_flattenings.1]
  decide

end BirkarProblem6.TensorGeometry
