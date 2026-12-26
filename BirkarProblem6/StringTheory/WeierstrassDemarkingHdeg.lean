import BirkarProblem6.StringTheory.WeierstrassDemarking
import BirkarProblem6.StringTheory.WeierstrassCY3DemarkingResidual2

/-!
# §8 boundary: `hdeg` is unreachable — the non-curve-image dichotomy of de-marking

`WeierstrassDemarkingCore.demarkingCore_not_isCurveB_image` proves
`¬ IsCurveB (π '' (π' ⁻¹' {b'}))` for a `DemarkingCore` from the kept fields, and its proof
is a single numerical contradiction: with `hb : 2 ≤ b`, `hA'`, `hsigF`, `hkBF'` we get
`1 = A · F'`; with `hA`, `hDnef_def` we get the decomposition
`A · F' = I Dnef F' + (b - 1) · (I kB F')`; with `hnef : 0 ≤ I Dnef F'` and
`hproj : I kB F' = degC b'`, and finally with `hdeg : IsCurveB (π '' (π' ⁻¹' {b'})) → 3 ≤ degC b'`,
the curve image forces `1 ≥ (b - 1) · 3 ≥ 3`.

This module writes that argument as a **positive universal theorem** and states exactly what it
means for the hypothesis `hdeg` itself (§8 boundary):

## 1. Abstract numerical core (`HdegChain`, `hdegChain_*`)

`HdegChain b interA interD interL` packages the four numerical inequalities of the chain:

* `hb : 2 ≤ b`, `hAF : interA = 1`, `hdecomp : interA = interD + (b - 1) * interL`,
  `hnef : 0 ≤ interD`,

where `interA = A · F'`, `interD = Dnef · F'` and `interL = kB · F' = degC` (via `hproj`).

* `hdegChain_interL_le_one : interL ≤ 1` — the chain never proves `3 ≤ interL`; it proves the
  **opposite** bound (`interL ≤ 1`, i.e. `degC ≤ 1 < 3` on the curve-image branch).
* `hdegChain_not_three_le : ¬ (3 ≤ interL)`.
* `hdegChain_not_of_isCurve`: for **any** predicate `IsCurve` on **any** type and **any** `C`,
  the implication `IsCurve C → 3 ≤ interL` is *unsatisfiable*, i.e. `¬ IsCurve C`.
* `hdegChain_hdeg_iff_not`: consequently `(IsCurve C → 3 ≤ interL) ↔ ¬ IsCurve C`. In words:
  in the presence of the chain, the degree bound is **logically equivalent** to the
  non-curve statement — `hdeg` carries no degree information at all, and its antecedent
  (`π '' (π' ⁻¹' {b'})` being a curve) is unsatisfiable, so `hdeg` is hollow in exactly the
  sense that `π(F')` is not a curve.

## 2. Abstract intersection data (`hdegUnreachable_not_isCurveImage`, `..._iff_not_isCurveImage`)

The argument is then stated for **arbitrary abstract data**
`S : BirkarProblem6.Ports.SectionFibreIntersectionFacts N B'` (the abstract package of the five
intersection-theoretic fields `hsigF`, `hkBF'`, `hnef`, `hproj`, `hdeg`, with `IsCurveImage b'`
standing for `IsCurveB (π '' (π' ⁻¹' {b'}))`):

* `hdegUnreachable_not_isCurveImage`: for every `A : N`, `b : ℤ`, `b' : B'` with `2 ≤ b`,
  `A = S.sigCls' + b • S.kB'` and `A = S.Dnef + (b - 1) • S.kB`, one has
  `¬ S.IsCurveImage b'`. Note that `hdeg` is **not** an extra hypothesis: it is a field of `S`,
  and the conclusion is that its antecedent is false for every `b'`.
* `hdegUnreachable_iff_not_isCurveImage`: under the same hypotheses
  `(S.IsCurveImage b' → 3 ≤ S.degC b') ↔ ¬ S.IsCurveImage b'`.

## 3. Instantiation on `WeierstrassCY3DemarkingResidual2` (`residual2_*`)

With the lattice pairing `I = weierstrassNSPairing` on `N = weierstrassNSLattice = ℤ³`, the
model decomposition `A = Dnef + (b - 1) • kB` (`weierstrass_A_eq_Dnef_add`), the bridge
`residual2SectionFibreFacts` (the five fields of the residual package `R` re-read as a
`SectionFibreIntersectionFacts`) and the chain instance `residual2_hdegChain`:

* `residual2_not_isCurveB_image`: `¬ R.IsCurveB (π '' (R.π' ⁻¹' {b'}))` for every `b'` and every
  `R : WeierstrassCY3DemarkingResidual2 k hf hg B'` — the `hdeg`-instance of
  `demarkingCore_not_isCurveB_image`, obtained from the abstract theorem without going through
  `DemarkingCore`.
* `residual2_degC_le_one_of_isCurveB`: **without** using `hdeg`,
  `R.IsCurveB (π '' (R.π' ⁻¹' {b'})) → R.degC b' ≤ 1` — the numerical conflict made explicit.
* `residual2_hdeg_iff_nonCurveB`: the whole-family form
  `(∀ b', R.IsCurveB (...) → 3 ≤ R.degC b') ↔ (∀ b', ¬ R.IsCurveB (...))`.

The **diagonal / self case** (`weierstrassCY3DemarkingResidual2Self`, where `π' = π`,
`IsCurveB = Set.Nontrivial`, `degC = 0`) satisfies this without any numerical input at all:
`selfModel_not_isCurveB_image` proves the fibre image is a singleton, hence not `Set.Nontrivial`,
so the `hdeg` antecedent is unconditionally false there (matching `weierstrass_hdeg_self`).

## 4. Can one `Prop` be dropped in the non-diagonal case?

**No `Prop` can be deleted, but the degree content is redundant.** Precisely:

1. `hdeg` is *equivalent*, modulo the other fields of the reduced package (`hb`, `hA'`,
   `hsigF`, `hkBF'`, `hnef`, `hproj`), to the pure non-curve statement
   `hdegNonCurve : ∀ b', ¬ IsCurveB (π '' (π' ⁻¹' {b'}))`
   (`residual2_hdeg_iff_nonCurveB`, `hdegUnreachable_iff_not_isCurveImage`). So `hdeg` may be
   *restated* in that weaker-looking form; the constant `3` and the degree bound `degC` never do
   any work (`residual2_degC_le_one_of_isCurveB` shows the chain proves `degC ≤ 1` on that
   branch, i.e. the negation of the bound it was assumed to supply).
2. `hdegNonCurve` cannot itself be removed from the reduced package: the numerical block
   (`hb`, `hA'`, `hsigF`, `hkBF'`, `hnef`, `hproj`) does **not** imply it.
   `selfModel_nonempty_counterexample` exhibits the witness: in the diagonal model with
   `IsCurveB = Set.Nonempty` and `degC = 0`, every numerical field holds
   (`A = sigCls + b • kB`, `sigCls · F = 1`, `kB · F = 0 = degC`, `0 ≤ Dnef · F`) while
   `IsCurveImage` holds and `3 ≤ degC` fails. Hence the 9-`Prop` package
   `{hA', hsigF, hkBF', hnef, hproj, hdeg, himage_point, hsec', hsecond}` is sharp as it
   stands: `hdeg` is the non-curve-image statement in disguise, and `himage_point` only
   *consumes* that statement (`¬ IsCurveB → ∃ p, π '' F' = {p}`), so the two fields both stay.

Everything below is proved with the standard axioms only.
-/

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

universe uX uB uB' uN uD

/-! ## 1. The abstract numerical chain of de-marking -/

/-- **Abstract numerical hypotheses of the §8 de-marking chain.** `HdegChain b interA interD
interL` bundles the four numerical facts consumed by `demarkingCore_not_isCurveB_image`:

* `hb : 2 ≤ b` — the polarization bound,
* `hAF : interA = 1` — `A · F' = 1`,
* `hdecomp : interA = interD + (b - 1) * interL` — the decomposition
  `A = Dnef + (b - 1) • kB` evaluated on `F'`,
* `hnef : 0 ≤ interD` — nefness `Dnef · F' ≥ 0`.

Here `interD = Dnef · F'` and `interL = kB · F'`, which equals `degC` by the projection
formula `hproj`. -/
structure HdegChain (b interA interD interL : ℤ) : Prop where
  /-- Polarization bound `b ≥ 2`. -/
  hb : 2 ≤ b
  /-- `A · F' = 1`. -/
  hAF : interA = 1
  /-- `A · F' = Dnef · F' + (b - 1)·(kB · F')`. -/
  hdecomp : interA = interD + (b - 1) * interL
  /-- Nefness `Dnef · F' ≥ 0`. -/
  hnef : 0 ≤ interD

/-- **The chain forces the opposite bound:** under `HdegChain`, `interL ≤ 1` (in particular
`interL ≤ 1 - (b - 2)`). So the chain never produces `3 ≤ interL`; it produces `¬ 3 ≤ interL`. -/
theorem hdegChain_interL_le_one {b interA interD interL : ℤ}
    (hc : HdegChain b interA interD interL) : interL ≤ 1 := by
  obtain ⟨hb, hAF, hdecomp, hnef⟩ := hc
  have hb1 : (1 : ℤ) ≤ b - 1 := by linarith
  have hle : (b - 1) * interL ≤ 1 := by linarith
  by_contra hcon
  have h2 : (2 : ℤ) ≤ interL := by linarith
  have h3 : (1 : ℤ) * 2 ≤ (b - 1) * interL :=
    mul_le_mul hb1 h2 (by norm_num) (by linarith)
  linarith

/-- **`3 ≤ interL` is unreachable:** from `HdegChain` we get `¬ (3 ≤ interL)`. -/
theorem hdegChain_not_three_le {b interA interD interL : ℤ}
    (hc : HdegChain b interA interD interL) : ¬ (3 ≤ interL) := by
  have hlt : interL ≤ 1 := hdegChain_interL_le_one hc
  intro h3
  linarith

/-- **Universal form (1):** for **any** type `α`, **any** predicate `IsCurve : α → Prop` and
**any** `C : α`, the chain plus `IsCurve C → 3 ≤ interL` is contradictory, i.e. `¬ IsCurve C`.
This is the abstract content of `demarkingCore_not_isCurveB_image`: the antecedent
`IsCurveB (π '' (π' ⁻¹' {b'}))` of `hdeg` is unsatisfiable. -/
theorem hdegChain_not_of_isCurve {α : Type uX} {IsCurve : α → Prop} {C : α}
    {b interA interD interL : ℤ} (hc : HdegChain b interA interD interL)
    (hdeg : IsCurve C → 3 ≤ interL) : ¬ IsCurve C := by
  intro hC
  exact hdegChain_not_three_le hc (hdeg hC)

/-- **`hdeg` is exactly the non-curve statement:** in the presence of the chain, the degree
bound `IsCurve C → 3 ≤ interL` is logically equivalent to `¬ IsCurve C`. So the degree bound
adds nothing beyond the non-curve statement, and conversely the non-curve statement is exactly
what `hdeg` supplies. -/
theorem hdegChain_hdeg_iff_not {α : Type uX} {IsCurve : α → Prop} {C : α}
    {b interA interD interL : ℤ} (hc : HdegChain b interA interD interL) :
    (IsCurve C → 3 ≤ interL) ↔ ¬ IsCurve C := by
  constructor
  · exact hdegChain_not_of_isCurve hc
  · intro h hC
    exact absurd hC h

/-! ## 2. Abstract intersection data: `hdeg` is unreachable

`BirkarProblem6.Ports.SectionFibreIntersectionFacts` packages the five intersection-theoretic
fields `hsigF`, `hkBF'`, `hnef`, `hproj`, `hdeg` of the reduced package, with `IsCurveImage b'`
standing for `IsCurveB (π '' (π' ⁻¹' {b'}))`. We now state the universal proposition for
**arbitrary** such data. -/

/-- **Universal proposition (1), intersection form.** Let `S` be any abstract intersection
datum (`I`, `sigCls'`, `kB'`, `kB`, `Dnef`, `fibreClass`, `degC`, `IsCurveImage` and the five
`Prop` fields including `hdeg`), let `A : N` satisfy `A = sigCls' + b • kB'` and
`A = Dnef + (b - 1) • kB` with `2 ≤ b`. Then `S.IsCurveImage b'` is **false** for every
`b' : B'`: the fibre image of a candidate second fibration is never a curve, i.e. the
antecedent of `S.hdeg` is unsatisfiable (so `S.hdeg` is hollow).

The proof uses no geometric input: `A · F' = 1` (`inter_polarized_eq_one`), the decomposition
evaluated on `F'` (`inter_decomp_eq`), nefness (`S.hnef`), the projection formula (`S.hproj`)
and `S.hdeg` itself, combined by `hdegChain_not_of_isCurve`. -/
theorem hdegUnreachable_not_isCurveImage {N : Type uN} [AddCommGroup N] {B' : Type uB'}
    (S : BirkarProblem6.Ports.SectionFibreIntersectionFacts N B') (A : N) (b : ℤ) (b' : B')
    (hb : 2 ≤ b) (hA' : A = S.sigCls' + b • S.kB') (hA : A = S.Dnef + (b - 1) • S.kB) :
    ¬ S.IsCurveImage b' := by
  have hc : HdegChain b (S.I A (S.fibreClass b')) (S.I S.Dnef (S.fibreClass b'))
      (S.I S.kB (S.fibreClass b')) :=
    ⟨hb, BirkarProblem6.Ports.SectionFibreIntersectionFacts.inter_polarized_eq_one S A b hA' b',
      inter_decomp_eq S.I A S.Dnef S.kB (S.fibreClass b') b hA, S.hnef b'⟩
  exact hdegChain_not_of_isCurve (IsCurve := S.IsCurveImage) (C := b') (hc := hc)
    (fun hC => by rw [S.hproj b']; exact S.hdeg b' hC)

/-- **Vacuity of `hdeg`, intersection form:** for abstract intersection data as above,
`S.hdeg b'`'s proposition `IsCurveImage b' → 3 ≤ degC b'` is equivalent to
`¬ S.IsCurveImage b'`. The numerical bound `3 ≤ degC b'` is never independently available: the
same data already proves `degC b' ≤ 1` on that branch. -/
theorem hdegUnreachable_iff_not_isCurveImage {N : Type uN} [AddCommGroup N] {B' : Type uB'}
    (S : BirkarProblem6.Ports.SectionFibreIntersectionFacts N B') (A : N) (b : ℤ) (b' : B')
    (hb : 2 ≤ b) (hA' : A = S.sigCls' + b • S.kB') (hA : A = S.Dnef + (b - 1) • S.kB) :
    (S.IsCurveImage b' → 3 ≤ S.degC b') ↔ ¬ S.IsCurveImage b' := by
  have hc : HdegChain b (S.I A (S.fibreClass b')) (S.I S.Dnef (S.fibreClass b'))
      (S.I S.kB (S.fibreClass b')) :=
    ⟨hb, BirkarProblem6.Ports.SectionFibreIntersectionFacts.inter_polarized_eq_one S A b hA' b',
      inter_decomp_eq S.I A S.Dnef S.kB (S.fibreClass b') b hA, S.hnef b'⟩
  have hiff := hdegChain_hdeg_iff_not (IsCurve := S.IsCurveImage) (C := b') (hc := hc)
  rw [S.hproj b'] at hiff
  exact hiff

end BirkarProblem6.StringTheory

namespace BirkarProblem6.StringTheory.WeierstrassScheme

open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpace

/-! ## 3. Instantiation on the `WeierstrassCY3DemarkingResidual2` data with the `ℤ³` lattice -/

/-- **The lattice-model decomposition `A = Dnef + (b - 1) • kB`.** In `Residual2`'s numerical
model (`N = weierstrassNSLattice = ℤ³`, `b = weierstrassBNum = 2`,
`A = sigCls + b • kB`, `Dnef = sigCls + kB`), the class `A` decomposes as
`Dnef + (b - 1) • kB`; this is `hA`/`hDnef_def` of `DemarkingCore` for the model data. -/
theorem weierstrass_A_eq_Dnef_add :
    weierstrassAVec = weierstrassDnefVec + (weierstrassBNum - 1) • weierstrassKBVec := by
  have h1 : weierstrassAVec = weierstrassSigClsVec + weierstrassBNum • weierstrassKBVec := rfl
  have h2 : weierstrassDnefVec = weierstrassSigClsVec + weierstrassKBVec := rfl
  rw [h1, h2, sub_zsmul, one_zsmul]
  abel

/-- **Chain instance (2) on the `Residual2` data with the lattice pairing `I`.** For every
`R : WeierstrassCY3DemarkingResidual2 k hf hg B'` and `b' : B'`, the numbers
`A · F'`, `Dnef · F'`, `kB · F'` computed with `I = weierstrassNSPairing` satisfy `HdegChain`
with `b = weierstrassBNum = 2`: `A · F' = 1` from `R.hA'`, `R.hsigF`, `R.hkBF'`; the
decomposition from `weierstrass_A_eq_Dnef_add`; nefness from `R.hnef`. -/
theorem residual2_hdegChain {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18} {B' : Type}
    (R : WeierstrassCY3DemarkingResidual2 k hf hg B') (b' : B') :
    HdegChain weierstrassBNum (weierstrassNSPairing weierstrassAVec (R.fibreClass b'))
      (weierstrassNSPairing weierstrassDnefVec (R.fibreClass b'))
      (weierstrassNSPairing weierstrassKBVec (R.fibreClass b')) :=
  ⟨weierstrass_hb,
    inter_polarized_eq_one weierstrassNSPairing weierstrassAVec R.sigCls' R.kB'
      (R.fibreClass b') weierstrassBNum R.hA' (R.hsigF b') (R.hkBF' b'),
    inter_decomp_eq weierstrassNSPairing weierstrassAVec weierstrassDnefVec weierstrassKBVec
      (R.fibreClass b') weierstrassBNum weierstrass_A_eq_Dnef_add,
    R.hnef b'⟩

/-- **Bridge to the abstract intersection package.** The five `Prop` fields and the numerical
data of `R : WeierstrassCY3DemarkingResidual2 k hf hg B'` read as a
`BirkarProblem6.Ports.SectionFibreIntersectionFacts weierstrassNSLattice B'`, with
`IsCurveImage b'` unfolding to `R.IsCurveB (π '' (R.π' ⁻¹' {b'}))` for the scheme fibration
`π = (weierstrassPiP2 k 3 hf hg).base`. -/
def residual2SectionFibreFacts {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18} {B' : Type}
    (R : WeierstrassCY3DemarkingResidual2 k hf hg B') :
    BirkarProblem6.Ports.SectionFibreIntersectionFacts weierstrassNSLattice B' where
  I := weierstrassNSPairing
  sigCls' := R.sigCls'
  kB' := R.kB'
  kB := weierstrassKBVec
  Dnef := weierstrassDnefVec
  fibreClass := R.fibreClass
  degC := R.degC
  IsCurveImage := fun b' =>
    R.IsCurveB ((weierstrassPiP2 k 3 hf hg).base '' (R.π' ⁻¹' {b'}))
  hsigF := R.hsigF
  hkBF' := R.hkBF'
  hnef := R.hnef
  hproj := R.hproj
  hdeg := R.hdeg

/-- **Instance (2): the fibre image is not a curve**, for every `R` and every `b'`. This is the
`Residual2` instance of `demarkingCore_not_isCurveB_image`, derived from the abstract theorem
`hdegUnreachable_not_isCurveImage` applied to `residual2SectionFibreFacts R` with
`A = weierstrassAVec`, `b = weierstrassBNum = 2`. -/
theorem residual2_not_isCurveB_image {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18} {B' : Type}
    (R : WeierstrassCY3DemarkingResidual2 k hf hg B') (b' : B') :
    ¬ R.IsCurveB ((weierstrassPiP2 k 3 hf hg).base '' (R.π' ⁻¹' {b'})) :=
  hdegUnreachable_not_isCurveImage (residual2SectionFibreFacts R) weierstrassAVec
    weierstrassBNum b' weierstrass_hb R.hA' weierstrass_A_eq_Dnef_add

/-- **The numerical conflict without `hdeg`:** from `R`'s numerical fields alone
(`weierstrass_hb`, `R.hA'`, `R.hsigF`, `R.hkBF'`, `R.hnef`, `R.hproj`),
`R.IsCurveB (π '' (R.π' ⁻¹' {b'}))` already forces `R.degC b' ≤ 1`, which contradicts the
bound `3 ≤ R.degC b'` that `R.hdeg` assumes on that branch. -/
theorem residual2_degC_le_one_of_isCurveB {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18} {B' : Type}
    (R : WeierstrassCY3DemarkingResidual2 k hf hg B') (b' : B') :
    R.IsCurveB ((weierstrassPiP2 k 3 hf hg).base '' (R.π' ⁻¹' {b'})) → R.degC b' ≤ 1 := by
  intro _
  have hle : weierstrassNSPairing weierstrassKBVec (R.fibreClass b') ≤ 1 :=
    hdegChain_interL_le_one (residual2_hdegChain R b')
  rw [R.hproj b'] at hle
  exact hle

/-- **Answer to "can one `Prop` be dropped?"** On `Residual2`'s reduced package the hypothesis
`hdeg : ∀ b', IsCurveB (...) → 3 ≤ degC b'` is *equivalent* to the pure non-curve statement
`∀ b', ¬ IsCurveB (...)`. So `hdeg` can be **restated** without any degree bound, but it cannot
be **deleted**: the non-curve statement is real content (see
`selfModel_nonempty_counterexample`), and `himage_point` only consumes it. -/
theorem residual2_hdeg_iff_nonCurveB {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18} {B' : Type}
    (R : WeierstrassCY3DemarkingResidual2 k hf hg B') :
    (∀ b' : B', R.IsCurveB ((weierstrassPiP2 k 3 hf hg).base '' (R.π' ⁻¹' {b'})) →
        3 ≤ R.degC b') ↔
      (∀ b' : B', ¬ R.IsCurveB ((weierstrassPiP2 k 3 hf hg).base '' (R.π' ⁻¹' {b'}))) := by
  constructor
  · intro _ b'
    exact residual2_not_isCurveB_image R b'
  · intro h b' hC
    exact absurd hC (h b')

/-- **The diagonal / self case: the `hdeg` antecedent is false unconditionally.** For the
self fibration `π' = π` the fibre image `π '' (π ⁻¹' {b'})` is the singleton `{b'}` (by
surjectivity of `π`), which is not `Set.Nontrivial`. In the diagonal model
`weierstrassCY3DemarkingResidual2Self` (`IsCurveB = Set.Nontrivial`, `degC = 0`) this is
precisely the vacuity of `hdeg` used by `weierstrass_hdeg_self`, here derived without any
numerical input. -/
theorem selfModel_not_isCurveB_image (k : Type) [Field k] {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (b' : ↥(ProjectiveSpace k (Fin 3))) :
    ¬ Set.Nontrivial ((weierstrassPiP2 k 3 hf hg).base ''
      ((weierstrassPiP2 k 3 hf hg).base ⁻¹' {b'})) := by
  have himg : (weierstrassPiP2 k 3 hf hg).base ''
      ((weierstrassPiP2 k 3 hf hg).base ⁻¹' {b'}) = {b'} :=
    Set.image_preimage_eq _ (weierstrassPiP2_surjective k 3 hf hg)
  rw [himg]
  rintro ⟨x, hx, y, hy, hxy⟩
  rw [Set.mem_singleton_iff] at hx hy
  exact hxy (hx.trans hy.symm)

/-- **Sharpness witness: `hdeg` is not derivable from the numerical block.** In the diagonal
model data with `IsCurveB = Set.Nonempty` and `degC = fun _ => 0` (so `hproj` reads
`kB · F = 0 = degC`), all numerical fields hold — `A = sigCls + b • kB`, `sigCls · F = 1`,
`kB · F = 0`, `0 ≤ Dnef · F` — while the fibre image is **nonempty** (it is `{b'}`), i.e.
`IsCurveImage b'` holds, and `3 ≤ degC b' = 0` fails. Hence `¬ IsCurveImage` is not a
consequence of the numerical fields, `hdeg` cannot be dropped from the reduced package, and
the only honest simplification is the equivalent restatement
`hdeg ⟺ ∀ b', ¬ IsCurveB (π '' (π' ⁻¹' {b'}))` (`residual2_hdeg_iff_nonCurveB`). -/
theorem selfModel_nonempty_counterexample (k : Type) [Field k] {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (b' : ↥(ProjectiveSpace k (Fin 3))) :
    weierstrassAVec = weierstrassSigClsVec + weierstrassBNum • weierstrassKBVec ∧
      weierstrassNSPairing weierstrassSigClsVec weierstrassFibreVec = 1 ∧
      weierstrassNSPairing weierstrassKBVec weierstrassFibreVec = 0 ∧
      0 ≤ weierstrassNSPairing weierstrassDnefVec weierstrassFibreVec ∧
      weierstrassNSPairing weierstrassKBVec weierstrassFibreVec = (0 : ℤ) ∧
      Set.Nonempty ((weierstrassPiP2 k 3 hf hg).base ''
        ((weierstrassPiP2 k 3 hf hg).base ⁻¹' {b'})) ∧
      ¬ ((3 : ℤ) ≤ (0 : ℤ)) := by
  have himg : (weierstrassPiP2 k 3 hf hg).base ''
      ((weierstrassPiP2 k 3 hf hg).base ⁻¹' {b'}) = {b'} :=
    Set.image_preimage_eq _ (weierstrassPiP2_surjective k 3 hf hg)
  refine ⟨rfl, weierstrass_I_sigF, weierstrass_I_kBF, weierstrass_hnef_zero_le,
    weierstrass_I_kBF, ?_, by norm_num⟩
  rw [himg]
  exact ⟨b', by simp⟩

end BirkarProblem6.StringTheory.WeierstrassScheme
