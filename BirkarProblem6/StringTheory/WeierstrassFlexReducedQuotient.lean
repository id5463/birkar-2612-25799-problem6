import Mathlib
import BirkarProblem6.StringTheory.WeierstrassFlexSupportPoints
import BirkarProblem6.StringTheory.WeierstrassFlexProjective

/-!
# Reducedness of the affine flex quotient ring on smooth Weierstrass curves

We prove that on a smooth short Weierstrass curve over an algebraically closed field with
`12 ≠ 0` and `Δ ≠ 0`, the quotient of the curve coordinate ring by the Cartier flex section
is **reduced**:

`IsReduced (W.toAffine.CoordinateRing ⧸ Ideal.span {weierstrassFlexSection W})`.

The proof combines three previously verified results with a pure commutative-algebra lemma:

1. `affineFlexQuotient_finrank_eq_eight` (already on `main` in `WeierstrassFlexProjective.lean`):
   this quotient algebra has `finrank k = 8`.
2. `WeierstrassFlexSupportPoints.lean` (PR #13): the affine flex point set maps injectively
   to 8 distinct point ideals in the coordinate ring, each containing `weierstrassFlexSection`.
3. Passing to `Q = A ⧸ J`, the descended surjective evaluation ring homs to `k` have
   **8 pairwise distinct maximal kernels** `M_i` in `Q` (their `comap` under quotient map
   recovers the 8 distinct `pointIdeal`s).
4. Generic commutative-algebra lemma `isReduced_of_distinct_maximal_finrank`:
   for a finite-dimensional commutative `k`-algebra `Q`, if `Q` has `Fintype.card ι`
   pairwise distinct maximal ideals and `Module.finrank k Q = Fintype.card ι`, then
   `IsReduced Q`. Proof by Chinese remainder theorem surjectivity onto the product of
   residue fields + dimension count on `ker Φ`, showing the intersection of the maximal
   ideals (kernel of the product quotient map) is `⊥`; nilpotents lie in every maximal
   ideal, hence equal `0`.

Consequently, on a geometric smooth model the affine flex Cartier divisor is cut out by an
ideal whose quotient algebra is a reduced 8-dimensional commutative `k`-algebra, with 8
distinct maximal ideals. This rules out higher multiplicities / non-reduced thickening of
the affine flex closed subscheme.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

universe u

section GeneralAlgebra

variable {k : Type u} [Field k] {Q : Type u} [CommRing Q] [Algebra k Q] [Module.Finite k Q]

/-- Ideal quotient map as a `k`-linear map on a commutative `k`-algebra. -/
private noncomputable def quotLinearMap (I : Ideal Q) : Q →ₗ[k] (Q ⧸ I) :=
  { toFun := fun q => Ideal.Quotient.mk I q
    map_add' := by
      intro a b
      exact map_add (Ideal.Quotient.mk I) a b
    map_smul' := by
      intro c q
      have hs1 : c • q = algebraMap k Q c * q := Algebra.smul_def c q
      have hs2 : c • Ideal.Quotient.mk I q =
          algebraMap k (Q ⧸ I) c * Ideal.Quotient.mk I q := Algebra.smul_def c _
      change Ideal.Quotient.mk I (c • q) = c • Ideal.Quotient.mk I q
      rw [hs1, hs2, map_mul]
      congr 1 }

/-- A finite-dimensional commutative `k`-algebra with `n` pairwise distinct maximal ideals
and dimension `n` is reduced (Chinese remainder theorem + dimension count). -/
theorem isReduced_of_distinct_maximal_finrank {ι : Type*} [Fintype ι]
    (M : ι → Ideal Q) (hMmax : ∀ i, (M i).IsMaximal) (hMinj : Function.Injective M)
    (hfinQ : Module.finrank k Q = Fintype.card ι) : IsReduced Q := by
  classical
  have hCopr : Pairwise (fun i j => IsCoprime (M i) (M j)) := by
    intro i j hij
    apply Ideal.isCoprime_iff_sup_eq.mpr
    exact (hMmax i).coprime_of_ne (hMmax j) (fun h => hij (hMinj h))
  let Φ : Q →ₗ[k] ((i : ι) → (Q ⧸ M i)) := LinearMap.pi (fun i => quotLinearMap (M i))
  have hSurj : Function.Surjective Φ := by
    intro g
    obtain ⟨r, hr⟩ := Ideal.pi_quotient_surjective (I := M) hCopr g
    refine ⟨r, ?_⟩
    funext i
    exact hr i
  have hMF : Module.Finite k ((i : ι) → (Q ⧸ M i)) := Module.Finite.of_surjective Φ hSurj
  have hMFi : ∀ i : ι, Module.Finite k (Q ⧸ M i) :=
    fun i => Module.Finite.of_surjective (quotLinearMap (M i)) (fun z => by
      obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (I := M i) z
      exact ⟨q, hq⟩)
  have hMFinst : Module.Finite k ((i : ι) → (Q ⧸ M i)) := hMF
  have hMFiinst : ∀ i : ι, Module.Finite k (Q ⧸ M i) := hMFi
  have hpi : Module.finrank k ((i : ι) → (Q ⧸ M i)) = ∑ i : ι, Module.finrank k (Q ⧸ M i) :=
    Module.finrank_pi_fintype k
  have hlow : Fintype.card ι ≤ Module.finrank k ((i : ι) → (Q ⧸ M i)) := by
    have hpos : ∀ i : ι, 1 ≤ Module.finrank k (Q ⧸ M i) := by
      intro i
      have hi : (M i).IsMaximal := hMmax i
      haveI := Ideal.Quotient.field (M i)
      exact Module.finrank_pos
    have hsum : (∑ _i : ι, (1 : ℕ)) ≤ ∑ i : ι, Module.finrank k (Q ⧸ M i) :=
      Finset.sum_le_sum (fun i _ => hpos i)
    rw [hpi]
    simpa using hsum
  have hadd : Module.finrank k (Q ⧸ (LinearMap.ker Φ : Submodule k Q)) +
      Module.finrank k (LinearMap.ker Φ) = Module.finrank k Q :=
    Submodule.finrank_quotient_add_finrank (LinearMap.ker Φ)
  have heq : Module.finrank k (Q ⧸ (LinearMap.ker Φ : Submodule k Q)) =
      Module.finrank k ((i : ι) → (Q ⧸ M i)) := by
    exact (LinearMap.quotKerEquivOfSurjective Φ hSurj).finrank_eq
  rw [heq] at hadd
  have hkernat : Module.finrank k (LinearMap.ker Φ) = 0 := by omega
  have hker : LinearMap.ker Φ = ⊥ := Submodule.finrank_eq_zero.mp hkernat
  refine { eq_zero := ?_ }
  intro x hx
  rcases hx with ⟨n, hxn⟩
  have hxM : ∀ i : ι, x ∈ M i := by
    intro i
    have hi : (M i).IsMaximal := hMmax i
    have hField2 : Field (Q ⧸ M i) := Ideal.Quotient.field (M i)
    have hpow : (Ideal.Quotient.mk (M i) x) ^ n = 0 := by
      calc
        (Ideal.Quotient.mk (M i) x) ^ n = Ideal.Quotient.mk (M i) (x ^ n) := (map_pow _ _ _).symm
        _ = Ideal.Quotient.mk (M i) 0 := congrArg (Ideal.Quotient.mk (M i)) hxn
        _ = 0 := map_zero _
    have h0 : Ideal.Quotient.mk (M i) x = 0 := IsReduced.eq_zero _ ⟨n, hpow⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  have hxker : x ∈ LinearMap.ker Φ := by
    rw [LinearMap.mem_ker]
    funext i
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hxM i)
  rw [hker] at hxker
  simpa using hxker

end GeneralAlgebra

section CurveReduced

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **Affine flex quotient reducedness on smooth models** (`12 ≠ 0`, `Δ ≠ 0`). -/
theorem isReduced_affineFlexQuotient_smooth {f g : k} (h12 : (12 : k) ≠ 0)
    (hΔ : weierstrassDiscriminant f g ≠ 0) :
    IsReduced (curveCoordRing f g ⧸
      Ideal.span ({weierstrassFlexSection (shortWeierstrassCurve f g)} :
        Set (curveCoordRing f g))) := by
  classical
  have h3 : (3 : k) ≠ 0 := by
    intro h
    apply h12
    calc (12 : k) = 4 * (3 : k) := by norm_num
      _ = 0 := by rw [h, mul_zero]
  let W := shortWeierstrassCurve f g
  let J : Ideal (curveCoordRing f g) :=
    Ideal.span ({weierstrassFlexSection W} : Set (curveCoordRing f g))
  let Q := curveCoordRing f g ⧸ J
  let ι := ↥(affineFlexPoints f g)
  have hfinSet : (affineFlexPoints f g).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [ncard_affineFlexPoints h12 hΔ]; norm_num)
  let hFintype : Fintype ι := hfinSet.fintype
  have hcardι : Fintype.card ι = 8 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact ncard_affineFlexPoints h12 hΔ
  -- Descended evaluation homs to `k` on `Q`, one per affine flex point.
  let ψ (i : ι) : Q →+* k :=
    Ideal.Quotient.lift J
      (evalAtPoint f g i.1.1 i.1.2 i.2.1)
      (fun a ha => RingHom.mem_ker.mp (by
        have hJle : J ≤ RingHom.ker (evalAtPoint f g i.1.1 i.1.2 i.2.1) := by
          apply Ideal.span_le.mpr
          have hsK : weierstrassFlexSection W ∈
              RingHom.ker (evalAtPoint f g i.1.1 i.1.2 i.2.1) := by
            rw [← pointIdeal_eq_ker_evalAtPoint f g i.1.1 i.1.2 i.2.1]
            exact flexSection_mem_pointIdeal i.2
          simpa using hsK
        exact hJle ha))
  have hψsurj (i : ι) : Function.Surjective (ψ i) := by
    intro z
    obtain ⟨a, ha⟩ := evalAtPoint_surjective f g i.1.1 i.1.2 i.2.1 z
    refine ⟨Ideal.Quotient.mk J a, ?_⟩
    have hl : ψ i (Ideal.Quotient.mk J a) =
        evalAtPoint f g i.1.1 i.1.2 i.2.1 a := rfl
    rw [hl]
    exact ha
  let M (i : ι) : Ideal Q := RingHom.ker (ψ i)
  have hMmax : ∀ i, (M i).IsMaximal :=
    fun i => RingHom.ker_isMaximal_of_surjective (ψ i) (hψsurj i)
  -- Comparing kernels after pulling back along the quotient map recovers `pointIdeal`.
  have hcomap (i : ι) :
      (M i).comap (Ideal.Quotient.mk J) = pointIdeal f g i.1.1 i.1.2 := by
    apply Ideal.ext
    intro a
    have hker := pointIdeal_eq_ker_evalAtPoint f g i.1.1 i.1.2 i.2.1
    rw [hker, Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
    change ψ i (Ideal.Quotient.mk J a) = 0 ↔
      evalAtPoint f g i.1.1 i.1.2 i.2.1 a = 0
    have hl : ψ i (Ideal.Quotient.mk J a) =
        evalAtPoint f g i.1.1 i.1.2 i.2.1 a := rfl
    rw [hl]
  have hMinj : Function.Injective M := by
    intro i j hM
    have hI : pointIdeal f g i.1.1 i.1.2 = pointIdeal f g j.1.1 j.1.2 := by
      rw [← hcomap i, ← hcomap j, hM]
    have heq := pointIdeal_injOn_affineFlexPoints h12 hΔ i.2 j.2 hI
    exact Subtype.ext heq
  have hQ8 : Module.finrank k Q = 8 := by
    exact affineFlexQuotient_finrank_eq_eight (f := f) (g := g) h3
  have hMFQ : Module.Finite k Q := Module.finite_of_finrank_eq_succ hQ8
  have hfinQ : Module.finrank k Q = Fintype.card ι := by
    rw [hcardι]
    exact hQ8
  exact isReduced_of_distinct_maximal_finrank M hMmax hMinj hfinQ

/-- Concrete non-vacuous instance on `y² = x³ + 1` over `AlgebraicClosure ℚ`:
the affine flex quotient ring is a reduced commutative ring of dimension 8. -/
theorem isReduced_affineFlexQuotient_algebraicClosure_example :
    IsReduced (curveCoordRing (0 : AlgebraicClosure ℚ) 1 ⧸
      Ideal.span ({weierstrassFlexSection
        (shortWeierstrassCurve (0 : AlgebraicClosure ℚ) 1)} :
        Set (curveCoordRing (0 : AlgebraicClosure ℚ) 1))) := by
  have h12 : (12 : AlgebraicClosure ℚ) ≠ 0 := by norm_num
  have hΔ : weierstrassDiscriminant (0 : AlgebraicClosure ℚ) 1 ≠ 0 := by
    norm_num [weierstrassDiscriminant]
  exact isReduced_affineFlexQuotient_smooth h12 hΔ

end CurveReduced

end BirkarProblem6.StringTheory

end
