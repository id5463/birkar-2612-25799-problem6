import BirkarProblem6.StringTheory.WeierstrassCY3DemarkingResidual3
import BirkarProblem6.StringTheory.WeierstrassFibreIrreducible
import BirkarProblem6.StringTheory.WeierstrassSnapperNS

/-!
# T4: Full minimality of `WeierstrassCY3DemarkingResidual3` and `ℤ²` Snapper–Kleiman uniqueness

This module closes the two high-ROI non-diagonal items left open in
`WeierstrassCY3DemarkingResidual3.lean` (§4) and `docs/FutureWork.md` (Tier 4):

1. **All seven remaining `Prop` fields of `WeierstrassCY3DemarkingResidual3` are independent.**
   `WeierstrassCY3DemarkingResidual3.lean` certified the independence of the four numerical fields
   `hA'`, `hsigF`, `hkBF'`, `hnef`, leaving `hdeg` (under the pinned curve predicate
   `IsCurveB = Set.Nontrivial`), `hsec'`, and `hsecond` open. Here we construct:
   * two distinct `k`-rational base points `p₀ ≠ p₁` of `B = ProjectiveSpace k (Fin 3)`
     (`residual3_p0_ne_p1`);
   * a genuine scheme point `x₁ : ↥(weierstrassCY3 k hf hg)` lying over `p₁` in the affine
     `z ≠ 0` fibre chart `(0, 2)` — using `WeierstrassFibreIrreducible.weierstrassAffineCurveRing_isDomain`
     so it works over **every** field `k`, without algebraic closedness — and prove
     `x₁ ∉ Set.range (weierstrassSigmaP2 k 3 hf hg).base` (`residual3_nonSigmaPt_not_mem_sigma`).
   From these we certify:
   * `residual3_hdeg_independent` (inside `Residual3`, with `IsCurveB = Set.Nontrivial`!),
   * `residual3_hsec'_independent` (taking `σ' = ∅`, which makes `hsecond` trivially hold),
   * `residual3_hsecond_independent` (taking `B' = Option B`, `σ' = σ ∪ {x₁}`),
   * `residual3_all_seven_independent`: all **7** `Prop` fields of `Residual3` are strictly
     minimal — none can be removed.

2. **Forced numerical uniqueness on the Snapper–Kleiman `ℤ²` lattice** (`WeierstrassSnapperNS`):
   * `snapper_forced_fibre_eq`: for `b ≥ 2`, `Dnef · F' ≥ 0`, `H · F' ≥ 0`, and `A_b · F' = 1`
     force **`F' = (1, 0)`** uniquely.
   * `snapper_forced_kB_and_sig_eq`: adding `kB' · F' = 0`, `A_b = σ' + b • kB'`, and section
     adjunction `σ'² · H = -3` forces **`kB' = wKB`** and **`σ' = wSig`** uniquely.
   * `snapper_shiodaTate_forced_base_fibre`: on the rank-`2 + r` Shioda–Tate extension
     `ℤ² × (Fin r → ℤ)`, the same positivity conditions still force `F'.1 = (1, 0)`.
   * `snapper_non_one_b_polar_ne_one`: for non-`(1, b)` polarizations `A_{a,b} = a • wSig + b • wKB`
     with `a ≥ 2`, `A_{a,b} · F = a ≠ 1` (sharpness of the `(1, b)` hypothesis).

## Honest boundary

The independence certificates prove that `WeierstrassCY3DemarkingResidual3` cannot be trimmed
further as stated; they do **not** construct a geometric second fibration on `weierstrassCY3`
or replace the `Div = ℕ` linear-equivalence model with genuine `Pic(weierstrassCY3)` (which
requires T2-a).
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

namespace BirkarProblem6.StringTheory.WeierstrassScheme

/-! ## 1. Two distinct points of `ℙ²_k` and a genuine point of `X_{f,g}` outside `σ` -/

/-- Second chosen `k`-rational base point `p₁ = [1 : 0 : ...]` in chart `U_0` at `(1, 0)`. -/
def residual3AltBasePt (k : Type) [Field k] : ↥(ProjectiveSpace k (Fin 3)) :=
  (p2BaseIsoProjectiveSpace k).hom.base
    ((p2BasePt k (0 : Fin 3) (1 : k) (0 : k)).base (specFieldPt k))

/-- `residual3BasePt k ≠ residual3AltBasePt k` over every field `k`: on chart `U_0`, the
coordinate `X 0` vanishes at `(0, 0)` and evaluates to `1 ≠ 0` at `(1, 0)`. -/
theorem residual3_p0_ne_p1 (k : Type) [Field k] :
    residual3BasePt k ≠ residual3AltBasePt k := by
  intro heq
  have h1 : (p2BasePt k (0 : Fin 3) (0 : k) (0 : k)).base (specFieldPt k) =
      (p2BasePt k (0 : Fin 3) (1 : k) (0 : k)).base (specFieldPt k) := by
    have hinj : Function.Injective (p2BaseIsoProjectiveSpace k).hom.base := by
      intro x y hxy
      have := congrArg (p2BaseIsoProjectiveSpace k).inv.base hxy
      have hleft : ∀ z : ↥(p2Base k),
          (p2BaseIsoProjectiveSpace k).inv.base
            ((p2BaseIsoProjectiveSpace k).hom.base z) = z := fun z => by
        change ((p2BaseIsoProjectiveSpace k).hom ≫ (p2BaseIsoProjectiveSpace k).inv).base z = z
        rw [(p2BaseIsoProjectiveSpace k).hom_inv_id]; rfl
      simpa [hleft] using this
    exact hinj heq
  have h2 : (Spec.map (CommRingCat.ofHom (MvPolynomial.eval ![(0 : k), 0]))).base (specFieldPt k) =
      (Spec.map (CommRingCat.ofHom (MvPolynomial.eval ![(1 : k), 0]))).base (specFieldPt k) := by
    have hinj : Function.Injective ((p2Glue k).ι (0 : Fin 3)).base :=
      ((p2Glue k).ι (0 : Fin 3)).isOpenEmbedding.injective
    exact hinj h1
  have hideal : Ideal.comap (MvPolynomial.eval ![(0 : k), 0]) ⊥ =
      Ideal.comap (MvPolynomial.eval ![(1 : k), 0]) ⊥ := by
    exact congrArg PrimeSpectrum.asIdeal h2
  have hmem : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) ∈
      Ideal.comap (MvPolynomial.eval ![(0 : k), 0]) ⊥ := by
    simp [Ideal.mem_comap]
  rw [hideal] at hmem
  simp [Ideal.mem_comap] at hmem

/-- Ring hom from chart `(0, 2)` (`z ≠ 0`) to the affine Weierstrass fibre ring over `(1, 0)`. -/
def residual3NonSigmaHom (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} :
    let a₀ := MvPolynomial.eval ![(1 : k), 0] (dehomP2 k 0 f)
    let b₀ := MvPolynomial.eval ![(1 : k), 0] (dehomP2 k 0 g)
    (MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g (0, 2)) →+*
      weierstrassAffineCurveRing k a₀ b₀ :=
  let a₀ := MvPolynomial.eval ![(1 : k), 0] (dehomP2 k 0 f)
  let b₀ := MvPolynomial.eval ![(1 : k), 0] (dehomP2 k 0 g)
  let I : Ideal (MvPolynomial (Fin 2) k) :=
    Ideal.span ({weierstrassAffineCurvePoly k a₀ b₀} : Set (MvPolynomial (Fin 2) k))
  let ψ : MvPolynomial (Fin 4) k →+* MvPolynomial (Fin 2) k :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      ![MvPolynomial.C 1, MvPolynomial.C 0, MvPolynomial.X 1, MvPolynomial.X 0]
  Ideal.Quotient.lift (weierstrassIdeal k f g (0, 2)) ((Ideal.Quotient.mk I).comp ψ) (by
    intro r hr
    rw [weierstrassIdeal, Ideal.mem_span_singleton] at hr
    obtain ⟨c, rfl⟩ := hr
    rw [map_mul]
    have hbase : ψ.comp (baseIncl k) = MvPolynomial.C.comp (MvPolynomial.eval ![(1 : k), 0]) := by
      apply MvPolynomial.ringHom_ext
      · intro s; simp [ψ, RingHom.comp_apply]
      · intro idx; fin_cases idx <;> simp [ψ, RingHom.comp_apply]
    have hW : ψ (weierstrassChartPoly k f g (0, 2)) = weierstrassAffineCurvePoly k a₀ b₀ := by
      rw [weierstrassChartPoly_two]
      simp only [map_sub, map_mul, map_pow]
      have hf' : ψ (baseIncl k (dehomP2 k 0 f)) = MvPolynomial.C a₀ :=
        RingHom.congr_fun hbase (dehomP2 k 0 f)
      have hg' : ψ (baseIncl k (dehomP2 k 0 g)) = MvPolynomial.C b₀ :=
        RingHom.congr_fun hbase (dehomP2 k 0 g)
      rw [hf', hg']
      have hX2 : ψ (MvPolynomial.X 2) = MvPolynomial.X 1 := by simp [ψ]
      have hX3 : ψ (MvPolynomial.X 3) = MvPolynomial.X 0 := by simp [ψ]
      rw [hX2, hX3, weierstrassAffineCurvePoly]
      ring
    have hzero : (Ideal.Quotient.mk I) (ψ (weierstrassChartPoly k f g (0, 2))) = 0 := by
      rw [hW]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    change (Ideal.Quotient.mk I) (ψ (weierstrassChartPoly k f g (0, 2))) *
        (Ideal.Quotient.mk I) (ψ c) = 0
    rw [hzero, zero_mul])

/-- The prime point `q₁` on chart `(0, 2)` over `(1, 0)` (generic point of the affine fibre). -/
def residual3NonSigmaPrime (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} :
    PrimeSpectrum (MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g (0, 2)) :=
  let a₀ := MvPolynomial.eval ![(1 : k), 0] (dehomP2 k 0 f)
  let b₀ := MvPolynomial.eval ![(1 : k), 0] (dehomP2 k 0 g)
  haveI : IsDomain (weierstrassAffineCurveRing k a₀ b₀) :=
    weierstrassAffineCurveRing_isDomain k a₀ b₀
  ⟨RingHom.ker (residual3NonSigmaHom k (f := f) (g := g)),
    RingHom.ker_isPrime (residual3NonSigmaHom k (f := f) (g := g))⟩

/-- A genuine scheme point `x₁ : ↥(weierstrassCY3 k hf hg)` in chart `(0, 2)` lying over
`residual3AltBasePt k`. -/
def residual3NonSigmaPt (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    ↥(weierstrassCY3 k hf hg) :=
  ((weierstrassGlue k 3 hf hg).ι (0, 2)).base (residual3NonSigmaPrime k (f := f) (g := g))

/-- `π(x₁) = residual3AltBasePt k`. -/
theorem residual3NonSigmaPt_pi (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    (weierstrassPiP2 k 3 hf hg).base (residual3NonSigmaPt k hf hg) = residual3AltBasePt k := by
  dsimp only [weierstrassPiP2, residual3NonSigmaPt, residual3AltBasePt]
  change (p2BaseIsoProjectiveSpace k).hom.base
      (((weierstrassGlue k 3 hf hg).ι (0, 2) ≫ weierstrassPi k 3 hf hg).base
        (residual3NonSigmaPrime k (f := f) (g := g))) = _
  rw [weierstrassGlue_ι_pi]
  congr 1
  change ((p2Glue k).ι (0 : Fin 3)).base
      ((Spec.map (CommRingCat.ofHom
        ((Ideal.Quotient.mk (weierstrassIdeal k f g (0, 2))).comp (baseIncl k)))).base
        (residual3NonSigmaPrime k (f := f) (g := g))) =
    ((p2Glue k).ι (0 : Fin 3)).base
      ((Spec.map (CommRingCat.ofHom (MvPolynomial.eval ![(1 : k), 0]))).base (specFieldPt k))
  congr 1
  apply PrimeSpectrum.ext
  ext p
  change (Ideal.Quotient.mk (weierstrassIdeal k f g (0, 2))) (baseIncl k p) ∈
      RingHom.ker (residual3NonSigmaHom k (f := f) (g := g)) ↔
    MvPolynomial.eval ![(1 : k), 0] p ∈ (⊥ : Ideal k)
  rw [RingHom.mem_ker, Ideal.mem_bot]
  have hval : residual3NonSigmaHom k (f := f) (g := g)
      (Ideal.Quotient.mk (weierstrassIdeal k f g (0, 2)) (baseIncl k p)) =
      algebraMap k (weierstrassAffineCurveRing k
        (MvPolynomial.eval ![(1 : k), 0] (dehomP2 k 0 f))
        (MvPolynomial.eval ![(1 : k), 0] (dehomP2 k 0 g)))
        (MvPolynomial.eval ![(1 : k), 0] p) := by
    have hcomp : (residual3NonSigmaHom k (f := f) (g := g)).comp
        ((Ideal.Quotient.mk (weierstrassIdeal k f g (0, 2))).comp (baseIncl k)) =
      (algebraMap k (weierstrassAffineCurveRing k
        (MvPolynomial.eval ![(1 : k), 0] (dehomP2 k 0 f))
        (MvPolynomial.eval ![(1 : k), 0] (dehomP2 k 0 g)))).comp
        (MvPolynomial.eval ![(1 : k), 0]) := by
      apply MvPolynomial.ringHom_ext
      · intro s
        simp only [RingHom.comp_apply, residual3NonSigmaHom, Ideal.Quotient.lift_mk,
          baseIncl_C, MvPolynomial.eval₂Hom_C, MvPolynomial.eval_C]
        rw [← MvPolynomial.algebraMap_eq]
        exact (IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 2) k) _ s).symm
      · intro idx
        fin_cases idx <;> simp [residual3NonSigmaHom, RingHom.comp_apply]
    exact RingHom.congr_fun hcomp p
  rw [hval]
  let a₀ := MvPolynomial.eval ![(1 : k), 0] (dehomP2 k 0 f)
  let b₀ := MvPolynomial.eval ![(1 : k), 0] (dehomP2 k 0 g)
  have : IsDomain (weierstrassAffineCurveRing k a₀ b₀) :=
    weierstrassAffineCurveRing_isDomain k a₀ b₀
  exact map_eq_zero_iff _ (RingHom.injective (algebraMap k (weierstrassAffineCurveRing k a₀ b₀)))

set_option maxRecDepth 2000 in
/-- **`x₁ ∉ σ`**: the affine-chart point `residual3NonSigmaPt` does not lie in the zero section
`Set.range (weierstrassSigmaP2 k 3 hf hg).base`, because `σ(p₁)` lives in chart `(0, 1)` with
`z/y = X 3 = 0` and therefore lies outside the open chart `ι(0, 2)`. -/
theorem residual3NonSigmaPt_not_mem_sigma (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    residual3NonSigmaPt k hf hg ∉ Set.range (weierstrassSigmaP2 k 3 hf hg).base := by
  rintro ⟨p, hp⟩
  have hpi : p = residual3AltBasePt k := by
    have := congrArg (weierstrassPiP2 k 3 hf hg).base hp
    have hcomp : (weierstrassPiP2 k 3 hf hg).base ((weierstrassSigmaP2 k 3 hf hg).base p) = p := by
      change (weierstrassSigmaP2 k 3 hf hg ≫ weierstrassPiP2 k 3 hf hg).base p = p
      rw [weierstrassSigmaP2_comp_piP2]; rfl
    rw [hcomp, residual3NonSigmaPt_pi] at this
    exact this
  subst hpi
  have heq0 : eval4 k 1 0 0 0 (weierstrassChartPoly k f g (0, 1)) = 0 := by
    have h := congrArg (MvPolynomial.eval ![(1 : k), 0])
      (evalZeroFiber_weierstrassChartPoly_one k f g 0)
    have heq : (MvPolynomial.eval ![(1 : k), 0]).comp (evalZeroFiber k) =
        eval4 k 1 0 0 0 := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [RingHom.comp_apply, eval4]
      · intro idx; fin_cases idx <;> simp [RingHom.comp_apply, evalZeroFiber, eval4]
    simpa only [RingHom.comp_apply, map_zero, ← heq] using h
  let φ₁ : (MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g (0, 1)) →+* k :=
    Ideal.Quotient.lift (weierstrassIdeal k f g (0, 1)) (eval4 k 1 0 0 0) (by
      intro r hr
      rw [weierstrassIdeal, Ideal.mem_span_singleton] at hr
      obtain ⟨c, rfl⟩ := hr
      rw [map_mul, heq0, zero_mul])
  let y₁ : PrimeSpectrum (MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g (0, 1)) :=
    (Spec.map (CommRingCat.ofHom φ₁)).base (specFieldPt k)
  have hsig_eq : (weierstrassSigmaP2 k 3 hf hg).base (residual3AltBasePt k) =
      ((weierstrassGlue k 3 hf hg).ι (0, 1)).base y₁ := by
    have hinv : (p2BaseIsoProjectiveSpace k).inv.base
        ((p2BaseIsoProjectiveSpace k).hom.base
          ((p2BasePt k 0 1 0).base (specFieldPt k))) =
        (p2BasePt k 0 1 0).base (specFieldPt k) := by
      change ((p2BaseIsoProjectiveSpace k).hom ≫ (p2BaseIsoProjectiveSpace k).inv).base _ = _
      rw [(p2BaseIsoProjectiveSpace k).hom_inv_id]; rfl
    have hstep1 : (weierstrassSigmaP2 k 3 hf hg).base (residual3AltBasePt k) =
        (weierstrassSigma k 3 hf hg).base ((p2BasePt k 0 1 0).base (specFieldPt k)) :=
      congrArg (weierstrassSigma k 3 hf hg).base hinv
    have hfac : Spec.map (CommRingCat.ofHom φ₁) ≫ (weierstrassGlue k 3 hf hg).ι (0, 1) =
        p2BasePt k 0 1 0 ≫ weierstrassSigma k 3 hf hg := by
      dsimp only [p2BasePt]
      rw [Category.assoc, p2Glue_ι_sigma, ← Category.assoc, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      congr 2
      apply CommRingCat.hom_ext
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro c; simp [φ₁, RingHom.comp_apply, sigmaChartHom_mk, eval4]
      · intro idx; fin_cases idx <;> simp [φ₁, RingHom.comp_apply, sigmaChartHom_mk, evalZeroFiber, eval4]
    exact hstep1.trans (congrArg (fun φ => φ.base (specFieldPt k)) hfac).symm
  rw [hsig_eq] at hp
  have hin : ((weierstrassGlue k 3 hf hg).ι (0, 1)).base y₁ ∈
      ((weierstrassGlue k 3 hf hg).ι (0, 2)).opensRange := by
    rw [hp]; exact ⟨residual3NonSigmaPrime k (f := f) (g := g), rfl⟩
  have hmem_iff := ((bundleGlueSpec k 3).quotient (weierstrassIdeal k f g)
      (weierstrassIdeal_compat k 3 hf hg)).mem_opensRange_ι_iff
    ((bundleGlueSpec k 3).quotient_hcocycle (bundleGlueSpec_hcocycle k 3)
      (weierstrassIdeal k f g) (weierstrassIdeal_compat k 3 hf hg))
    (0, 2) (0, 1) y₁
  have hnot := hmem_iff.mp hin
  apply hnot
  have helem : bundleElem k (0, 1) (0, 2) = MvPolynomial.X 3 := by
    rw [bundleElem, baseElem_self, map_one, one_mul, fiberElem,
      show (2 : Fin 3) = (p2OtherIdx 1 1).1 from rfl, fiberDehom_X_other]
    rfl
  change Ideal.Quotient.mk (weierstrassIdeal k f g (0, 1)) (bundleElem k (0, 1) (0, 2)) ∈ y₁.asIdeal
  rw [helem]
  change φ₁ (Ideal.Quotient.mk (weierstrassIdeal k f g (0, 1)) (MvPolynomial.X 3)) = 0
  simp [φ₁, eval4]

/-! ## 2. Independence of `hdeg`, `hsec'`, and `hsecond` inside `Residual3` -/

/-- **Minimality at `hdeg` inside `Residual3` (`IsCurveB = Set.Nontrivial`)**:
set `B' = B`, `σ' = σ`, and modify `π'` solely at `x₁ ∉ σ` by sending `π' x₁ = p₀`
(while `π' x = π x` for all `x ≠ x₁`). All six non-`hdeg` fields hold (`hsec'` because
`x₁ ∉ σ` leaves `π' = π` on `σ`), yet `π '' (π' ⁻¹' {p₀})` contains both `p₀` and `p₁ ≠ p₀`,
so it is `Set.Nontrivial`, contradicting `3 ≤ I kB F = 0`. -/
theorem residual3_hdeg_independent (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    ∃ π' : ↥(weierstrassCY3 k hf hg) → ↥(ProjectiveSpace k (Fin 3)),
      (weierstrassAVec = weierstrassSigClsVec + weierstrassBNum • weierstrassKBVec) ∧
      (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
        weierstrassNSPairing weierstrassSigClsVec weierstrassFibreVec = 1) ∧
      (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
        weierstrassNSPairing weierstrassKBVec weierstrassFibreVec = 0) ∧
      (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
        0 ≤ weierstrassNSPairing weierstrassDnefVec weierstrassFibreVec) ∧
      (π' '' residual3SelfSigma k hf hg = Set.univ ∧
        Set.InjOn π' (residual3SelfSigma k hf hg)) ∧
      (∀ r : ℕ, 1 ≤ r → residual3SelfSigma k hf hg ≠ residual3SelfSigma k hf hg →
        ∃ E : ℕ, weierstrassLinearlyEquivalent E (r • weierstrassSigmaD) ∧
          residual3SelfSigma k hf hg ⊆ weierstrassSigmaSupp k hf hg E) ∧
      ¬ (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
          Set.Nontrivial (residual3SelfPi k hf hg '' (π' ⁻¹' {b'})) →
            3 ≤ weierstrassNSPairing weierstrassKBVec weierstrassFibreVec) := by
  classical
  let x₁ := residual3NonSigmaPt k hf hg
  let p₀ := residual3BasePt k
  let p₁ := residual3AltBasePt k
  let π' : ↥(weierstrassCY3 k hf hg) → ↥(ProjectiveSpace k (Fin 3)) :=
    fun x => if x = x₁ then p₀ else residual3SelfPi k hf hg x
  have hne_sig : ∀ x ∈ residual3SelfSigma k hf hg, x ≠ x₁ := fun x hx h =>
    residual3NonSigmaPt_not_mem_sigma k hf hg (by rwa [h] at hx)
  have heq_on_sig : ∀ x ∈ residual3SelfSigma k hf hg, π' x = residual3SelfPi k hf hg x :=
    fun x hx => if_neg (hne_sig x hx)
  have hsec_orig := weierstrass_hsecP2 k 3 hf hg
  refine ⟨π', rfl, fun _ => weierstrass_I_sigF, fun _ => weierstrass_I_kBF,
    fun _ => weierstrass_hnef_zero_le, ?_, weierstrass_hsecond_self k hf hg, ?_⟩
  · constructor
    · rw [Set.image_congr heq_on_sig]; exact hsec_orig.1
    · intro x hx y hy hxy
      rw [heq_on_sig x hx, heq_on_sig y hy] at hxy
      exact hsec_orig.2 hx hy hxy
  · intro hhdeg
    have hp0_mem : p₀ ∈ residual3SelfPi k hf hg '' (π' ⁻¹' {p₀}) := by
      let y₀ := (weierstrassSigmaP2 k 3 hf hg).base p₀
      have hy₀_sig : y₀ ∈ residual3SelfSigma k hf hg := ⟨p₀, rfl⟩
      have hpi_y0 : residual3SelfPi k hf hg y₀ = p₀ := by
        change (weierstrassSigmaP2 k 3 hf hg ≫ weierstrassPiP2 k 3 hf hg).base p₀ = p₀
        rw [weierstrassSigmaP2_comp_piP2]; rfl
      refine ⟨y₀, ?_, hpi_y0⟩
      change π' y₀ = p₀
      rw [heq_on_sig y₀ hy₀_sig, hpi_y0]
    have hp1_mem : p₁ ∈ residual3SelfPi k hf hg '' (π' ⁻¹' {p₀}) := by
      refine ⟨x₁, ?_, residual3NonSigmaPt_pi k hf hg⟩
      change π' x₁ = p₀
      exact if_pos rfl
    have hnt : Set.Nontrivial (residual3SelfPi k hf hg '' (π' ⁻¹' {p₀})) :=
      ⟨p₀, hp0_mem, p₁, hp1_mem, residual3_p0_ne_p1 k⟩
    have h3 := hhdeg p₀ hnt
    rw [weierstrass_I_kBF] at h3
    norm_num at h3

/-- **Minimality at `hsec'` inside `Residual3`**: take `σ' = ∅` and diagonal `π' = π` and
lattice data. All six non-`hsec'` fields hold (`hsecond` holds trivially via `E = r`), while
`π' '' ∅ = ∅ ≠ Set.univ`. -/
theorem residual3_hsec'_independent (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    (weierstrassAVec = weierstrassSigClsVec + weierstrassBNum • weierstrassKBVec) ∧
    (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
      weierstrassNSPairing weierstrassSigClsVec weierstrassFibreVec = 1) ∧
    (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
      weierstrassNSPairing weierstrassKBVec weierstrassFibreVec = 0) ∧
    (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
      0 ≤ weierstrassNSPairing weierstrassDnefVec weierstrassFibreVec) ∧
    residual3SelfHdeg k hf hg weierstrassFibreVec ∧
    (∀ r : ℕ, 1 ≤ r → (∅ : Set ↥(weierstrassCY3 k hf hg)) ≠ residual3SelfSigma k hf hg →
      ∃ E : ℕ, weierstrassLinearlyEquivalent E (r • weierstrassSigmaD) ∧
        (∅ : Set ↥(weierstrassCY3 k hf hg)) ⊆ weierstrassSigmaSupp k hf hg E) ∧
    ¬ (residual3SelfPi k hf hg '' (∅ : Set ↥(weierstrassCY3 k hf hg)) = Set.univ ∧
        Set.InjOn (residual3SelfPi k hf hg) (∅ : Set ↥(weierstrassCY3 k hf hg))) := by
  refine ⟨rfl, fun _ => weierstrass_I_sigF, fun _ => weierstrass_I_kBF,
    fun _ => weierstrass_hnef_zero_le, residual3Self_hdeg k hf hg weierstrassFibreVec,
    fun r _ _ => ⟨r • weierstrassSigmaD, rfl, Set.empty_subset _⟩, ?_⟩
  rintro ⟨huniv, _⟩
  rw [Set.image_empty] at huniv
  have hmem : residual3BasePt k ∈ (∅ : Set ↥(ProjectiveSpace k (Fin 3))) := by
    rw [huniv]; exact Set.mem_univ _
  exact hmem.elim

/-- **Minimality at `hsecond` inside `Residual3`**: take `B' = Option B`,
`σ' = σ ∪ {x₁}` (with `x₁ ∉ σ`), and `π' x = if x = x₁ then none else some (π x)`.
All six non-`hsecond` fields hold (`hdeg` is vacuous since every `π'`-fibre maps into a
singleton under `π`; `hsec'` holds because `x₁ ↦ none` and `σ(p) ↦ some p`), while `hsecond`
fails at `r = 1`. -/
theorem residual3_hsecond_independent (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    ∃ (π' : ↥(weierstrassCY3 k hf hg) → Option ↥(ProjectiveSpace k (Fin 3)))
      (σ' : Set ↥(weierstrassCY3 k hf hg)),
      (weierstrassAVec = weierstrassSigClsVec + weierstrassBNum • weierstrassKBVec) ∧
      (∀ b' : Option ↥(ProjectiveSpace k (Fin 3)),
        weierstrassNSPairing weierstrassSigClsVec weierstrassFibreVec = 1) ∧
      (∀ b' : Option ↥(ProjectiveSpace k (Fin 3)),
        weierstrassNSPairing weierstrassKBVec weierstrassFibreVec = 0) ∧
      (∀ b' : Option ↥(ProjectiveSpace k (Fin 3)),
        0 ≤ weierstrassNSPairing weierstrassDnefVec weierstrassFibreVec) ∧
      (∀ b' : Option ↥(ProjectiveSpace k (Fin 3)),
        Set.Nontrivial (residual3SelfPi k hf hg '' (π' ⁻¹' {b'})) →
          3 ≤ weierstrassNSPairing weierstrassKBVec weierstrassFibreVec) ∧
      (π' '' σ' = Set.univ ∧ Set.InjOn π' σ') ∧
      ¬ (∀ r : ℕ, 1 ≤ r → σ' ≠ residual3SelfSigma k hf hg →
          ∃ E : ℕ, weierstrassLinearlyEquivalent E (r • weierstrassSigmaD) ∧
            σ' ⊆ weierstrassSigmaSupp k hf hg E) := by
  classical
  let x₁ := residual3NonSigmaPt k hf hg
  let σ' : Set ↥(weierstrassCY3 k hf hg) := residual3SelfSigma k hf hg ∪ {x₁}
  let π' : ↥(weierstrassCY3 k hf hg) → Option ↥(ProjectiveSpace k (Fin 3)) :=
    fun x => if x = x₁ then none else some (residual3SelfPi k hf hg x)
  have hne_sig : ∀ x ∈ residual3SelfSigma k hf hg, x ≠ x₁ := fun x hx h =>
    residual3NonSigmaPt_not_mem_sigma k hf hg (by rwa [h] at hx)
  refine ⟨π', σ', rfl, fun _ => weierstrass_I_sigF, fun _ => weierstrass_I_kBF,
    fun _ => weierstrass_hnef_zero_le, ?_, ?_, ?_⟩
  · intro b' hnt
    cases b' with
    | none =>
      rcases hnt with ⟨a, ⟨x, hx, rfl⟩, b, ⟨y, hy, rfl⟩, hab⟩
      have hx1 : x = x₁ := by
        change π' x = none at hx; dsimp only [π'] at hx
        split_ifs at hx with h; exact h
      have hy1 : y = x₁ := by
        change π' y = none at hy; dsimp only [π'] at hy
        split_ifs at hy with h; exact h
      exact absurd (by rw [hx1, hy1]) hab
    | some p =>
      rcases hnt with ⟨a, ⟨x, hx, rfl⟩, b, ⟨y, hy, rfl⟩, hab⟩
      have hxp : residual3SelfPi k hf hg x = p := by
        change π' x = some p at hx; dsimp only [π'] at hx
        split_ifs at hx with h; exact Option.some.inj hx
      have hyp : residual3SelfPi k hf hg y = p := by
        change π' y = some p at hy; dsimp only [π'] at hy
        split_ifs at hy with h; exact Option.some.inj hy
      exact absurd (hxp.trans hyp.symm) hab
  · constructor
    · apply Set.eq_univ_iff_forall.mpr
      intro b'
      cases b' with
      | none => exact ⟨x₁, Or.inr rfl, if_pos rfl⟩
      | some p =>
        refine ⟨(weierstrassSigmaP2 k 3 hf hg).base p, Or.inl ⟨p, rfl⟩, ?_⟩
        rw [show π' _ = some _ from if_neg (hne_sig _ ⟨p, rfl⟩)]
        congr 1
        change (weierstrassSigmaP2 k 3 hf hg ≫ weierstrassPiP2 k 3 hf hg).base p = p
        rw [weierstrassSigmaP2_comp_piP2]; rfl
    · intro x hx y hy hxy
      rcases hx with hx | rfl <;> rcases hy with hy | rfl
      · dsimp only [π'] at hxy
        rw [if_neg (hne_sig x hx), if_neg (hne_sig y hy)] at hxy
        exact (weierstrass_hsecP2 k 3 hf hg).2 hx hy (Option.some.inj hxy)
      · dsimp only [π'] at hxy
        rw [if_neg (hne_sig x hx), if_pos rfl] at hxy
        exact absurd hxy (by simp)
      · dsimp only [π'] at hxy
        rw [if_pos rfl, if_neg (hne_sig y hy)] at hxy
        exact absurd hxy (by simp)
      · rfl
  · intro hsec2
    have hne : σ' ≠ residual3SelfSigma k hf hg := fun h =>
      residual3NonSigmaPt_not_mem_sigma k hf hg (by
        have hmem : x₁ ∈ σ' := Or.inr rfl
        rwa [h] at hmem)
    obtain ⟨E, hE, hsub⟩ := hsec2 1 le_rfl hne
    have hE1 : E = 1 := by
      simpa [weierstrassLinearlyEquivalent, weierstrassSigmaD] using hE
    subst hE1
    have hx1_in : x₁ ∈ weierstrassSigmaSupp k hf hg 1 := hsub (Or.inr rfl)
    simp only [weierstrassSigmaSupp, ite_eq_right (show (1 : ℕ) ≠ 0 by decide)] at hx1_in
    exact residual3NonSigmaPt_not_mem_sigma k hf hg hx1_in

/-! ## 3. Forced numerical uniqueness on the Snapper–Kleiman `ℤ²` / Shioda–Tate lattices -/

/-- **Forced fibre uniqueness on the Snapper–Kleiman `ℤ²` lattice**:
for `b ≥ 2`, `Dnef · F' ≥ 0`, `H · F' ≥ 0`, and `A_b · F' = 1` force `F' = (1, 0)` uniquely. -/
theorem snapper_forced_fibre_eq (k : Type) [Field k] {b : ℤ} (hb : 2 ≤ b) {F' : ℤ × ℤ}
    (hnef : 0 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wDnef F')
    (hH : 0 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wH F')
    (hA : WeierstrassSnapperNS.weierstrassCurvePairing k (WeierstrassSnapperNS.wPolar b) F' = 1) :
    F' = (1, 0) := by
  simp only [WeierstrassSnapperNS.weierstrassCurvePairing_apply,
    WeierstrassSnapperNS.wDnef, WeierstrassSnapperNS.wH,
    WeierstrassSnapperNS.wPolar, WeierstrassSnapperNS.wSig, WeierstrassSnapperNS.wKB,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hnef hH hA
  have hv : F'.2 = 0 := by nlinarith
  have hu : F'.1 = 1 := by nlinarith
  exact Prod.ext hu hv

/-- **Forced `kB'` and `σ'` uniqueness on the Snapper–Kleiman `ℤ²` lattice**:
adding `kB' · F' = 0`, `A_b = σ' + b • kB'`, and section adjunction `σ'² · H = -3` forces
`kB' = wKB` and `σ' = wSig` uniquely. -/
theorem snapper_forced_kB_and_sig_eq (k : Type) [Field k] {b : ℤ} (hb : 2 ≤ b)
    {sigCls' kB' F' : ℤ × ℤ}
    (hnef : 0 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wDnef F')
    (hH : 0 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wH F')
    (hA : WeierstrassSnapperNS.weierstrassCurvePairing k (WeierstrassSnapperNS.wPolar b) F' = 1)
    (hkBF' : WeierstrassSnapperNS.weierstrassCurvePairing k kB' F' = 0)
    (hA' : WeierstrassSnapperNS.wPolar b = sigCls' + b • kB')
    (hadj : WeierstrassSnapperNS.weierstrassHSlicePairing k sigCls' sigCls' = -3) :
    F' = (1, 0) ∧ kB' = WeierstrassSnapperNS.wKB ∧ sigCls' = WeierstrassSnapperNS.wSig := by
  have hF := snapper_forced_fibre_eq k hb hnef hH hA
  subst hF
  simp only [WeierstrassSnapperNS.weierstrassCurvePairing_apply] at hkBF'
  have hkB1 : kB'.1 = 0 := by linarith
  have hfst := congrArg Prod.fst hA'
  have hsnd := congrArg Prod.snd hA'
  simp only [WeierstrassSnapperNS.wPolar, WeierstrassSnapperNS.wSig, WeierstrassSnapperNS.wKB,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hfst hsnd
  have hs1 : sigCls'.1 = 1 := by rw [hkB1, mul_zero, add_zero] at hfst; linarith
  simp only [WeierstrassSnapperNS.weierstrassHSlicePairing_apply, hs1] at hadj
  have hs2 : sigCls'.2 = 0 := by linarith
  have hkB2 : kB'.2 = 3 := by nlinarith
  exact ⟨rfl, Prod.ext hkB1 hkB2, Prod.ext hs1 hs2⟩

/-- **Shioda–Tate forced base fibre uniqueness** (for any Picard rank `ρ = 2 + r`):
even with `r` extra orthogonal fibral / Mordell–Weil classes, `Dnef · F' ≥ 0`, `H · F' ≥ 0`,
and `A_b · F' = 1` (`b ≥ 2`) still force `F'.1 = (1, 0)`. -/
theorem snapper_shiodaTate_forced_base_fibre (k : Type) [Field k] (r : ℕ) {b : ℤ} (hb : 2 ≤ b)
    {F' : (ℤ × ℤ) × (Fin r → ℤ)}
    (hnef : 0 ≤ WeierstrassSnapperNS.weierstrassShiodaTatePairing k r
      (WeierstrassSnapperNS.wDnef, 0) F')
    (hH : 0 ≤ WeierstrassSnapperNS.weierstrassShiodaTatePairing k r
      (WeierstrassSnapperNS.wH, 0) F')
    (hA : WeierstrassSnapperNS.weierstrassShiodaTatePairing k r
      (WeierstrassSnapperNS.wPolar b, 0) F' = 1) :
    F'.1 = (1, 0) := by
  have h1 : ∀ D : ℤ × ℤ,
      WeierstrassSnapperNS.weierstrassShiodaTatePairing k r (D, 0) F' =
        WeierstrassSnapperNS.weierstrassCurvePairing k D F'.1 := fun D => by
    simp [WeierstrassSnapperNS.weierstrassShiodaTatePairing]
  rw [h1] at hnef hH hA
  exact snapper_forced_fibre_eq k hb hnef hH hA

/-- **Sharpness of the `(1, b)` polarization hypothesis**: for any non-`(1, b)` polarization
`A_{a, b} = a • σ + b • kB` with `a ≥ 2`, `A_{a, b} · F = a ≠ 1`. -/
theorem snapper_non_one_b_polar_ne_one (k : Type) [Field k] {a : ℤ} (ha : 2 ≤ a) (b : ℤ) :
    WeierstrassSnapperNS.weierstrassCurvePairing k
        (a • WeierstrassSnapperNS.wSig + b • WeierstrassSnapperNS.wKB) (1, 0) ≠ 1 := by
  simp only [WeierstrassSnapperNS.weierstrassCurvePairing_apply,
    WeierstrassSnapperNS.wSig, WeierstrassSnapperNS.wKB,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  omega

end BirkarProblem6.StringTheory.WeierstrassScheme

end
