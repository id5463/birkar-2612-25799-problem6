import BirkarProblem6.StringTheory.WeierstrassDemarkingHdeg
import BirkarProblem6.StringTheory.WeierstrassDemarkingCore

/-!
# T1-a: cutting the open `Prop` fields of the scheme-level residual — `Residual3` (9 → 7)

Task **T1-a** of `docs/FutureWork.md` ("`Residual2` count reduction") asked whether the
`hdeg`-unreachability theorem of PR #87 (`BirkarProblem6/StringTheory/WeierstrassDemarkingHdeg.lean`)
lets us replace the open `Prop` fields of the scheme-level residual
`WeierstrassCY3DemarkingResidual2` (9 `Prop` fields on the genuine scheme threefold
`X_{f,g} = weierstrassCY3 k hf hg` over `B = ProjectiveSpace k (Fin 3)`) by theorems. This
module answers the question precisely, and performs **every reduction that is actually
available**. The honest scoreboard:

## 1. `hdeg` cannot be turned into a theorem (negative answer, with a field-level certificate)

PR #87 proves `residual2_hdeg_iff_nonCurveB`: modulo the remaining fields,
`hdeg : ∀ b', IsCurveB (π '' (π' ⁻¹' {b'})) → 3 ≤ degC b'` is *equivalent* to the pure
non-curve statement `∀ b', ¬ IsCurveB (π '' (π' ⁻¹' {b'}))`. So `hdeg` carries no degree
information at all (`residual2_degC_le_one_of_isCurveB` shows the chain proves `degC ≤ 1` on
the branch where `hdeg` asks for `degC ≥ 3`) — **but it is not vacuous, and it cannot be
dropped**. PR #87's sharpness witness was numerical (a countermodel of the numerical block);
this module upgrades it to a **full field-level certificate**:
`residual2_hdeg_independent` exhibits, on the genuine scheme `X_{f,g}`, data for which
**all eight other `Prop` fields of `WeierstrassCY3DemarkingResidual2` hold** while `hdeg`
is **false** (the curve predicate there is `IsCurveB = Set.Nonempty`, which the fibre image
`π '' (π' ⁻¹' {b'}) = {b'}` satisfies, and `degC = 0` gives `3 ≤ 0` false). Hence no proof
of `hdeg` from the other eight fields exists, and `hdeg` is **not** moved into `Residual3`.

## 2. What *does* become theorems: `hproj` and `himage_point` (9 → 7 `Prop` fields)

`WeierstrassCY3DemarkingResidual3` keeps the two genuinely open data of a candidate second
fibration (`B'`, `π'`, `σ'`) and its numerical data (`sigCls'`, `kB'`, `fibreClass`), and
cuts exactly two `Prop` fields of `Residual2` by removing the two free *data* fields they
were quantifying over:

1. **`hproj` is discharged by eliminating the free datum `degC`.** In `Residual2`, `degC` is
   an arbitrary function `B' → ℤ` whose only occurrences in the whole package are the
   definitional equation `hproj` and the conclusion of `hdeg`. In `Residual3`, `degC` is
   *defined* as the model expression `weierstrassResidual3DegC R b' = I kB (fibreClass b')`,
   so `hproj` is `rfl` (`weierstrassResidual3_hproj`). Nothing geometric is assumed or lost.
2. **`himage_point` is discharged by a genuine proof** (`weierstrassResidual3_himage_point`),
   from `hsec'` alone: `hsec'.1` (`π' '' σ' = Set.univ`) makes every fibre image
   `π '' (π' ⁻¹' {b'})` nonempty, and `¬ IsCurveB` with the pinned curve predicate
   `IsCurveB := Set.Nontrivial` ("at least two distinct points" — the same weakest honest
   reading of "the image is a curve" that `weierstrassCY3DemarkingResidual2Self` and
   `demarkingInputModel` already use) says exactly that the image is a subsingleton; a
   nonempty subsingleton is a singleton (`Set.not_nontrivial_iff`,
   `Set.Subsingleton.eq_singleton_of_mem`).

The price of (2) is explicit and honest: `IsCurveB` is **no longer an arbitrary predicate**
in `Residual3`; it is pinned to `Set.Nontrivial`. With an arbitrary `IsCurveB` (as in
`Residual2`) no such proof is available in general: for `IsCurveB := Set.Subsingleton` the
field would assert that a two-point fibre image is a singleton. `WeierstrassCY3DemarkingResidual3.toResidual2`
converts any `Residual3` datum into a `Residual2` datum, so `Residual3` is strictly weaker as
a hypothesis package for the same de-marking conclusion
`weierstrass_cy3_demarking_of_residual3`.

## 3. The 7 remaining `Prop` fields and their honest status

`WeierstrassCY3DemarkingResidual3` has 5 data fields (`π'`, `σ'`, `sigCls'`, `kB'`,
`fibreClass`) and exactly **7 `Prop` fields**: `hA'`, `hsigF`, `hkBF'`, `hnef`, `hdeg`,
`hsec'`, `hsecond`.

* `hdeg` (restated with `I kB (fibreClass b')` in place of `degC`) is *not* derivable
  (`residual2_hdeg_independent`). Modulo the numerical chain it is precisely
  `∀ b', ¬ Set.Nontrivial (π '' (π' ⁻¹' {b'}))` (`residual3_hdeg_iff_nonCurveB`), i.e.
  "`π` is constant on the `π'`-fibres" — the genuine geometric content of de-marking.
* the four numerical fields `hA'`, `hsigF`, `hkBF'`, `hnef` are each **independent** of the
  other six: `residual3_hA'_independent`, `residual3_hsigF_independent`,
  `residual3_hkBF'_independent`, `residual3_hnef_independent` give explicit `ℤ³` witnesses on
  the diagonal geometry (`π' = π`, `σ' = σ`), where the three non-numerical fields hold
  (`residual3Self_hdeg`, `weierstrass_hsecP2`, `weierstrass_hsecond_self`).
* `hsec'` and `hsecond` are **not** discharged: `hsec'` is a geometric section hypothesis on
  the candidate `(π', σ')`, and `hsecond` is the `|mσ|`-member condition (proved only in the
  diagonal case `σ' = σ`, `weierstrass_hsecond_self`).

## 4. What is *not* claimed

* No field of `WeierstrassCY3DemarkingResidual2` is proved redundant, and no existing
  declaration of `WeierstrassCY3DemarkingResidual2.lean` or
  `WeierstrassSchemeDemarkingModel.lean` is modified; this module only adds.
* `hdeg`-independence in `Residual3` (i.e. with `IsCurveB` pinned to `Set.Nontrivial`) is
  **not** certified here: a witness needs two distinct points of `B = ℙ²_k`. The certificate
  given is the `Residual2`-level one, which is the sharpest statement available without
  base-point geometry.
* `hsec'`/`hsecond` independence in `Residual3` is likewise open.

Everything below is proved with the standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`).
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

/-! ## 1. Diagonal geometry, a base point, and `ℤ³` computation helpers -/

/-- The diagonal second fibration `π' = π = (weierstrassPiP2 k 3 hf hg).base` on `X_{f,g}`:
the geometry shared by all sharpness/minimality witnesses of this module. -/
abbrev residual3SelfPi (k : Type) [CommRing k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    ↥(weierstrassCY3 k hf hg) → ↥(ProjectiveSpace k (Fin 3)) :=
  (weierstrassPiP2 k 3 hf hg).base

/-- The diagonal second section range `σ' = σ = Set.range (weierstrassSigmaP2 k 3 hf hg).base`:
the section shared by all sharpness/minimality witnesses of this module. -/
abbrev residual3SelfSigma (k : Type) [CommRing k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    Set ↥(weierstrassCY3 k hf hg) :=
  Set.range (weierstrassSigmaP2 k 3 hf hg).base

/-- A chosen `k`-rational base point of `B = ProjectiveSpace k (Fin 3)` (the image of the
chart-0 point `p2BasePt k 0 0 0` of `p2Base k` under `p2BaseIsoProjectiveSpace k`). It is used
only to instantiate the `∀ b'` quantifiers in the independence certificates below. -/
def residual3BasePt (k : Type) [Field k] : ↥(ProjectiveSpace k (Fin 3)) :=
  (p2BaseIsoProjectiveSpace k).hom.base
    ((p2BasePt k (0 : Fin 3) (0 : k) (0 : k)).base (specFieldPt k))

/-- Explicit evaluation of the lattice pairing `I = weierstrassNSPairing` on triples:
`I (a, b, c) (a', b', c') = a·c' + b·b' + c·a'`. -/
theorem residual3_pairing_triple (a b c a' b' c' : ℤ) :
    weierstrassNSPairing ((a, b, c) : weierstrassNSLattice)
        ((a', b', c') : weierstrassNSLattice) =
      a * c' + b * b' + c * a' := by
  simp only [weierstrassNSPairing_apply]

/-- `Dnef = (1, 1, 0)` in `weierstrassNSLattice`, evaluated. -/
theorem weierstrassDnefVec_eq : weierstrassDnefVec = ((1, 1, 0) : weierstrassNSLattice) := by
  decide

/-- `A = (1, 2, 0)` in `weierstrassNSLattice`, evaluated. -/
theorem weierstrassAVec_eq : weierstrassAVec = ((1, 2, 0) : weierstrassNSLattice) := by
  decide

/-- **`hdeg` is vacuous on the diagonal geometry `π' = π`** for *any* constant fibre class
`F'`: the fibre image `π '' (π ⁻¹' {b'}) = {b'}` is a singleton, hence not `Set.Nontrivial`
(`selfModel_not_isCurveB_image`). This is the version of the `hdeg` field used by the
diagonal witness data of the independence certificates. -/
abbrev residual3SelfHdeg (k : Type) [Field k] {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) (F' : weierstrassNSLattice) : Prop :=
  ∀ b' : ↥(ProjectiveSpace k (Fin 3)),
    Set.Nontrivial (residual3SelfPi k hf hg '' (residual3SelfPi k hf hg ⁻¹' {b'})) →
      3 ≤ weierstrassNSPairing weierstrassKBVec F'

/-- Proof of `residual3SelfHdeg` for every `F'` (vacuity of the `hdeg` antecedent on the
diagonal geometry). -/
theorem residual3Self_hdeg (k : Type) [Field k] {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) (F' : weierstrassNSLattice) :
    residual3SelfHdeg k hf hg F' := by
  intro b' hC
  exact absurd hC (selfModel_not_isCurveB_image k hf hg b')

/-! ## 2. The reduced residual structure `WeierstrassCY3DemarkingResidual3` (7 `Prop` fields) -/

/-- **`WeierstrassCY3DemarkingResidual3`**: the scheme-level residual on the genuine threefold
`X = weierstrassCY3 k hf hg`, with the open `Prop` count cut from 9 (`Residual2`) to **7**.

Data fields: the candidate second fibration/section `π'`, `σ'` and their numerical data
`sigCls'`, `kB'`, `fibreClass` in `N = weierstrassNSLattice = ℤ³` (plus the type parameter
`B'`). Compared with `WeierstrassCY3DemarkingResidual2` two **data** fields are gone:
* `degC` is no longer a free datum — it is *defined* as
  `weierstrassResidual3DegC R b' = I kB (fibreClass b')`, so the projection formula `hproj`
  becomes a theorem (`weierstrassResidual3_hproj`, by `rfl`);
* `IsCurveB` is pinned to `Set.Nontrivial` ("at least two distinct points"), which makes the
  non-curve-image field `himage_point` a theorem (`weierstrassResidual3_himage_point`, from
  `hsec'` alone).

Remaining `Prop` fields (7): `hA'`, `hsigF`, `hkBF'`, `hnef`, `hdeg`, `hsec'`, `hsecond`.
`hdeg` is **not** discharged (see `residual2_hdeg_independent`); the four numerical fields are
independent of the rest (`residual3_*_independent`). -/
structure WeierstrassCY3DemarkingResidual3 (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (B' : Type) where
  /-- Candidate second fibration `π' : X_{f,g} → B'`. -/
  π' : ↥(weierstrassCY3 k hf hg) → B'
  /-- Candidate second section `σ' ⊆ X_{f,g}`. -/
  σ' : Set ↥(weierstrassCY3 k hf hg)
  /-- Numerical class of `σ'` in `weierstrassNSLattice`. -/
  sigCls' : weierstrassNSLattice
  /-- `π'^*(-K_{B'})` numerical class in `weierstrassNSLattice`. -/
  kB' : weierstrassNSLattice
  /-- Numerical class of the `π'`-fibre over `b'`. -/
  fibreClass : B' → weierstrassNSLattice
  /-- `A = sigCls' + b • kB'`. -/
  hA' : weierstrassAVec = sigCls' + weierstrassBNum • kB'
  /-- `σ'·F' = 1`. -/
  hsigF : ∀ b' : B', weierstrassNSPairing sigCls' (fibreClass b') = 1
  /-- `kB'·F' = 0`. -/
  hkBF' : ∀ b' : B', weierstrassNSPairing kB' (fibreClass b') = 0
  /-- `Dnef·F' ≥ 0`. -/
  hnef : ∀ b' : B', 0 ≤ weierstrassNSPairing weierstrassDnefVec (fibreClass b')
  /-- Degree bound on two-point fibre images (`degC b' = I kB (fibreClass b')` by definition):
  if the image `π '' (π' ⁻¹' {b'})` has two distinct points then `3 ≤ I kB F'_{b'}`. Modulo
  the numerical chain this is equivalent to `¬ Set.Nontrivial (π '' (π' ⁻¹' {b'}))`
  (`residual3_hdeg_iff_nonCurveB`), i.e. to `π` being constant on the `π'`-fibres. -/
  hdeg : ∀ b' : B', Set.Nontrivial ((weierstrassPiP2 k 3 hf hg).base '' (π' ⁻¹' {b'})) →
    3 ≤ weierstrassNSPairing weierstrassKBVec (fibreClass b')
  /-- `σ'` is a section of `π'`. -/
  hsec' : π' '' σ' = Set.univ ∧ Set.InjOn π' σ'
  /-- Second member of `|mσ|` containing `σ'` when `σ' ≠ σ`. -/
  hsecond : ∀ r : ℕ, 1 ≤ r → σ' ≠ Set.range (weierstrassSigmaP2 k 3 hf hg).base →
    ∃ E : ℕ, weierstrassLinearlyEquivalent E (r • weierstrassSigmaD) ∧
      σ' ⊆ weierstrassSigmaSupp k hf hg E

/-- Degree functional of a `Residual3` candidate, *by definition*
`degC b' = (-K_B)·π_*(F'_{b'}) = I kB F'_{b'}`. This replaces the free datum `degC` of
`WeierstrassCY3DemarkingResidual2`, which is what discharges the `hproj` field. -/
def weierstrassResidual3DegC {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18} {B' : Type}
    (R : WeierstrassCY3DemarkingResidual3 k hf hg B') (b' : B') : ℤ :=
  weierstrassNSPairing weierstrassKBVec (R.fibreClass b')

/-! ## 3. The two `Prop` fields of `Residual2` that become theorems -/

/-- **`hproj` discharged (`rfl`)**: for `R : WeierstrassCY3DemarkingResidual3` the projection
formula `I kB F' = degC` holds definitionally — the free datum `degC` of `Residual2` has been
eliminated in favour of the model expression `weierstrassResidual3DegC`. -/
theorem weierstrassResidual3_hproj {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18} {B' : Type}
    (R : WeierstrassCY3DemarkingResidual3 k hf hg B') :
    ∀ b' : B', weierstrassNSPairing weierstrassKBVec (R.fibreClass b') =
      weierstrassResidual3DegC R b' := fun _ => rfl

/-- **`himage_point` discharged**: under the pinned curve predicate
`IsCurveB = Set.Nontrivial` a non-curve fibre image of `π'` under `π` is a singleton.
Only `hsec'` is used: `hsec'.1` makes `π '' (π' ⁻¹' {b'})` nonempty (`b' = π' x` for some
`x ∈ σ'`), and `¬ Set.Nontrivial` makes it a subsingleton, so it equals `{p}` for any of its
elements `p`. -/
theorem weierstrassResidual3_himage_point {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18} {B' : Type}
    (R : WeierstrassCY3DemarkingResidual3 k hf hg B') (b' : B') :
    ¬ Set.Nontrivial ((weierstrassPiP2 k 3 hf hg).base '' (R.π' ⁻¹' {b'})) →
      ∃ p : ↥(ProjectiveSpace k (Fin 3)),
        (weierstrassPiP2 k 3 hf hg).base '' (R.π' ⁻¹' {b'}) = {p} := by
  intro h
  have hsub : ((weierstrassPiP2 k 3 hf hg).base '' (R.π' ⁻¹' {b'})).Subsingleton :=
    Set.not_nontrivial_iff.mp h
  have hmem : b' ∈ R.π' '' R.σ' := by
    rw [R.hsec'.1]
    exact Set.mem_univ b'
  obtain ⟨x, _hxσ, hx⟩ := hmem
  have hxpre : x ∈ R.π' ⁻¹' ({b'} : Set B') := by
    rw [Set.mem_preimage, Set.mem_singleton_iff]
    exact hx
  exact ⟨_, hsub.eq_singleton_of_mem ⟨x, hxpre, rfl⟩⟩

/-! ## 4. `toDemarkingCore`, `toResidual2` and the de-marking theorem with 7 `Prop` fields -/

/-- Assemble `DemarkingCore` on the genuine scheme threefold `weierstrassCY3 k hf hg` over
`B = ProjectiveSpace k (Fin 3)`: all 13 model `Prop` fields are supplied by the proved model
theorems of `WeierstrassCY3DemarkingResidual2.lean`, `hproj` is `rfl` (definition of
`weierstrassResidual3DegC`), `himage_point` is proved (`weierstrassResidual3_himage_point`),
and only the **7** genuinely open `Prop` fields and 5 data fields come from `R`. -/
def WeierstrassCY3DemarkingResidual3.toDemarkingCore {k : Type} [Field k]
    {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18}
    {B' : Type}
    (R : WeierstrassCY3DemarkingResidual3 k hf hg B') :
    BirkarProblem6.StringTheory.DemarkingCore
      ↥(weierstrassCY3 k hf hg) ↥(ProjectiveSpace k (Fin 3)) B'
      weierstrassNSLattice ℕ where
  π := (weierstrassPiP2 k 3 hf hg).base
  π' := R.π'
  σ := Set.range (weierstrassSigmaP2 k 3 hf hg).base
  σ' := R.σ'
  I := weierstrassNSPairing
  A := weierstrassAVec
  sigCls := weierstrassSigClsVec
  sigCls' := R.sigCls'
  kB := weierstrassKBVec
  kB' := R.kB'
  Dnef := weierstrassDnefVec
  b := weierstrassBNum
  fibreClass := R.fibreClass
  degC := weierstrassResidual3DegC R
  IsCurveB := Set.Nontrivial
  IsCurveX := weierstrassIsCurveX k hf hg
  h0 := weierstrassSigmaH0 k
  h0ω := BirkarProblem6.Ports.p2H0ω k
  σd := weierstrassSigmaD
  supp := weierstrassSigmaSupp k hf hg
  LinearlyEquivalent := weierstrassLinearlyEquivalent
  hb := weierstrass_hb
  hA := rfl
  hA' := R.hA'
  hDnef_def := rfl
  hsigF := R.hsigF
  hkBF' := R.hkBF'
  hnef := R.hnef
  hproj := fun _ => rfl
  hdeg := R.hdeg
  hF_curve := weierstrass_hF_curve k hf hg
  hcurve_antisym := weierstrass_hcurve_antisym k hf hg
  himage_point := weierstrassResidual3_himage_point R
  hsec := weierstrass_hsecP2 k 3 hf hg
  hsec' := R.hsec'
  h0_zero := weierstrassSigmaH0_zero k
  hLES := weierstrassSigmaH0_hLES k
  h0ω_vanish := BirkarProblem6.Ports.weierstrass_fano_h0omega_vanish k
  h0_pos := weierstrassSigmaH0_pos k
  hlinSys_unique := weierstrassSigmaH0_hlinSys_unique k
  hsupp_smul := weierstrass_hsupp_smul k hf hg
  hsupp_σd := weierstrass_hsupp_sigmaD k hf hg
  hsecond := R.hsecond

/-- **`Residual3 → Residual2`**: any `Residual3` datum gives a `Residual2` datum (with
`IsCurveB = Set.Nontrivial`, `degC = weierstrassResidual3DegC R`), the two extra `Residual2`
fields `hproj` and `himage_point` being supplied by `rfl` and
`weierstrassResidual3_himage_point`. So `Residual3` is a strictly weaker hypothesis package
for the same de-marking conclusion. -/
def WeierstrassCY3DemarkingResidual3.toResidual2 {k : Type} [Field k]
    {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18}
    {B' : Type}
    (R : WeierstrassCY3DemarkingResidual3 k hf hg B') :
    WeierstrassCY3DemarkingResidual2 k hf hg B' where
  π' := R.π'
  σ' := R.σ'
  sigCls' := R.sigCls'
  kB' := R.kB'
  fibreClass := R.fibreClass
  degC := weierstrassResidual3DegC R
  IsCurveB := Set.Nontrivial
  hA' := R.hA'
  hsigF := R.hsigF
  hkBF' := R.hkBF'
  hnef := R.hnef
  hproj := fun _ => rfl
  hdeg := R.hdeg
  himage_point := fun b' => weierstrassResidual3_himage_point R b'
  hsec' := R.hsec'
  hsecond := R.hsecond

/-- **De-marking theorem with 7 `Prop` fields:** assuming only
`R : WeierstrassCY3DemarkingResidual3 k hf hg B'`, the second section equals the scheme zero
section range and `π'` factors through a bijection `α : B ≃ B'` with the scheme fibration
`weierstrassPiP2`. -/
theorem weierstrass_cy3_demarking_of_residual3 {k : Type} [Field k]
    {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18}
    {B' : Type}
    (R : WeierstrassCY3DemarkingResidual3 k hf hg B') :
    R.σ' = Set.range (weierstrassSigmaP2 k 3 hf hg).base ∧
      ∃ α : ↥(ProjectiveSpace k (Fin 3)) ≃ B',
        R.π' = (α : ↥(ProjectiveSpace k (Fin 3)) → B') ∘ (weierstrassPiP2 k 3 hf hg).base :=
  BirkarProblem6.StringTheory.weierstrass_cy3_demarking_core R.toDemarkingCore

/-- **The `hdeg` field of `Residual3` is exactly the non-curve-image statement:** with the
pinned predicate `IsCurveB = Set.Nontrivial`, `hdeg` is equivalent to
`∀ b', ¬ Set.Nontrivial (π '' (π' ⁻¹' {b'}))`, i.e. to "`π` is constant on the `π'`-fibres".
The proof of the forward implication is PR #87's `residual2_not_isCurveB_image` applied to
`R.toResidual2`. -/
theorem residual3_hdeg_iff_nonCurveB {k : Type} [Field k]
    {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18}
    {B' : Type}
    (R : WeierstrassCY3DemarkingResidual3 k hf hg B') :
    (∀ b' : B', Set.Nontrivial ((weierstrassPiP2 k 3 hf hg).base '' (R.π' ⁻¹' {b'})) →
        3 ≤ weierstrassNSPairing weierstrassKBVec (R.fibreClass b')) ↔
      (∀ b' : B', ¬ Set.Nontrivial
        ((weierstrassPiP2 k 3 hf hg).base '' (R.π' ⁻¹' {b'}))) := by
  constructor
  · intro _ b'
    exact residual2_not_isCurveB_image R.toResidual2 b'
  · intro h b' hC
    exact absurd hC (h b')

/-! ## 5. Diagonal self-candidate inhabitant of `Residual3` (zero open `Prop` fields) -/

/-- **Diagonal self-candidate inhabitant of `WeierstrassCY3DemarkingResidual3`** on the genuine
threefold: `B' = B`, `π' = π`, `σ' = σ`, `sigCls' = sigCls`, `kB' = kB`,
`fibreClass = F`. All 7 `Prop` fields are proved theorems here: `hdeg` is vacuous because the
fibre image is the singleton `{b'}` (`selfModel_not_isCurveB_image`), `hsec'` is
`weierstrass_hsecP2` and `hsecond` is vacuous because `σ' = σ`
(`weierstrass_hsecond_self`). -/
def weierstrassCY3DemarkingResidual3Self (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    WeierstrassCY3DemarkingResidual3 k hf hg ↥(ProjectiveSpace k (Fin 3)) where
  π' := (weierstrassPiP2 k 3 hf hg).base
  σ' := Set.range (weierstrassSigmaP2 k 3 hf hg).base
  sigCls' := weierstrassSigClsVec
  kB' := weierstrassKBVec
  fibreClass := fun _ => weierstrassFibreVec
  hA' := rfl
  hsigF _ := weierstrass_I_sigF
  hkBF' _ := weierstrass_I_kBF
  hnef _ := weierstrass_hnef_zero_le
  hdeg b' hC := absurd hC (selfModel_not_isCurveB_image k hf hg b')
  hsec' := weierstrass_hsecP2 k 3 hf hg
  hsecond := weierstrass_hsecond_self k hf hg

/-- Complete `DemarkingCore` on the genuine scheme threefold obtained from the diagonal
`Residual3` inhabitant (all 22 `Prop` fields proved by theorems). -/
def weierstrassDemarkingCoreFull3 (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    BirkarProblem6.StringTheory.DemarkingCore
      ↥(weierstrassCY3 k hf hg) ↥(ProjectiveSpace k (Fin 3)) ↥(ProjectiveSpace k (Fin 3))
      weierstrassNSLattice ℕ :=
  (weierstrassCY3DemarkingResidual3Self k hf hg).toDemarkingCore

/-- **Unconditional de-marking corollary for the diagonal self-fibration data**, derived from
the 7-`Prop`-field `Residual3` package with all fields proved: `σ' = σ` and `π' = α ∘ π` with
`α = Equiv.refl`. -/
theorem weierstrass_cy3_demarking_self3 (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    Set.range (weierstrassSigmaP2 k 3 hf hg).base =
        Set.range (weierstrassSigmaP2 k 3 hf hg).base ∧
      ∃ α : ↥(ProjectiveSpace k (Fin 3)) ≃ ↥(ProjectiveSpace k (Fin 3)),
        (weierstrassPiP2 k 3 hf hg).base =
          (α : ↥(ProjectiveSpace k (Fin 3)) → ↥(ProjectiveSpace k (Fin 3))) ∘
            (weierstrassPiP2 k 3 hf hg).base :=
  BirkarProblem6.StringTheory.weierstrass_cy3_demarking_core
    (weierstrassDemarkingCoreFull3 k hf hg)

/-! ## 6. Honest boundary: `hdeg` is **not** derivable (`Residual2`-level certificate) -/

/-- **`hdeg` is independent of the other eight `Prop` fields of
`WeierstrassCY3DemarkingResidual2`.** On the genuine scheme `X_{f,g}` with the diagonal data
`π' = π`, `σ' = σ`, `sigCls' = sigCls`, `kB' = kB`, `fibreClass = F`, `degC = 0` and the
degenerate curve predicate `IsCurveB = Set.Nonempty`, all eight non-`hdeg` fields hold:
`hA'` (`rfl`), `hsigF` (`weierstrass_I_sigF`), `hkBF'` (`weierstrass_I_kBF`), `hnef`
(`weierstrass_hnef_zero_le`), `hproj` (`0 = 0`), `himage_point` (vacuous: the image `{b'}` is
nonempty), `hsec'` (`weierstrass_hsecP2`) and `hsecond` (`weierstrass_hsecond_self`); yet
`hdeg` fails at `b' = residual3BasePt k`, where `IsCurveB (π '' (π' ⁻¹' {b'}))` holds
(`{b'} ≠ ∅`) while `3 ≤ degC b' = 0` is false. So no proof of `hdeg` from the remaining eight
fields exists — `hdeg` cannot be cut, it can only be *restated* as the non-curve statement
`residual2_hdeg_iff_nonCurveB`. -/
theorem residual2_hdeg_independent (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    -- `hA'`
    (weierstrassAVec = weierstrassSigClsVec + weierstrassBNum • weierstrassKBVec) ∧
    -- `hsigF`
    (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
      weierstrassNSPairing weierstrassSigClsVec weierstrassFibreVec = 1) ∧
    -- `hkBF'`
    (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
      weierstrassNSPairing weierstrassKBVec weierstrassFibreVec = 0) ∧
    -- `hnef`
    (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
      0 ≤ weierstrassNSPairing weierstrassDnefVec weierstrassFibreVec) ∧
    -- `hproj` (`degC = 0`)
    (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
      weierstrassNSPairing weierstrassKBVec weierstrassFibreVec = (0 : ℤ)) ∧
    -- `himage_point` (`IsCurveB = Set.Nonempty`, antecedent always false)
    (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
      ¬ Set.Nonempty (residual3SelfPi k hf hg '' (residual3SelfPi k hf hg ⁻¹' {b'})) →
      ∃ p : ↥(ProjectiveSpace k (Fin 3)),
        residual3SelfPi k hf hg '' (residual3SelfPi k hf hg ⁻¹' {b'}) = {p}) ∧
    -- `hsec'`
    (residual3SelfPi k hf hg '' residual3SelfSigma k hf hg = Set.univ ∧
      Set.InjOn (residual3SelfPi k hf hg) (residual3SelfSigma k hf hg)) ∧
    -- `hsecond`
    (∀ r : ℕ, 1 ≤ r → residual3SelfSigma k hf hg ≠ residual3SelfSigma k hf hg →
      ∃ E : ℕ, weierstrassLinearlyEquivalent E (r • weierstrassSigmaD) ∧
        residual3SelfSigma k hf hg ⊆ weierstrassSigmaSupp k hf hg E) ∧
    -- `¬ hdeg`
    ¬ (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
        Set.Nonempty (residual3SelfPi k hf hg '' (residual3SelfPi k hf hg ⁻¹' {b'})) →
        (3 : ℤ) ≤ (0 : ℤ)) := by
  refine ⟨rfl, fun _ => weierstrass_I_sigF, fun _ => weierstrass_I_kBF,
    fun _ => weierstrass_hnef_zero_le, fun _ => weierstrass_I_kBF, ?_,
    weierstrass_hsecP2 k 3 hf hg, weierstrass_hsecond_self k hf hg, ?_⟩
  · intro b' _
    exact ⟨b', Set.image_preimage_eq _ (weierstrassPiP2_surjective k 3 hf hg)⟩
  · intro h
    have himg : residual3SelfPi k hf hg '' (residual3SelfPi k hf hg ⁻¹' {residual3BasePt k}) =
        {residual3BasePt k} :=
      Set.image_preimage_eq _ (weierstrassPiP2_surjective k 3 hf hg)
    have hmem : residual3BasePt k ∈
        residual3SelfPi k hf hg '' (residual3SelfPi k hf hg ⁻¹' {residual3BasePt k}) := by
      rw [himg]
      exact Set.mem_singleton _
    have h3 : (3 : ℤ) ≤ (0 : ℤ) := h (residual3BasePt k) ⟨residual3BasePt k, hmem⟩
    norm_num at h3

/-! ## 7. Independence of the four numerical fields of `Residual3`

Each theorem below exhibits numerical data `(sigCls', kB', fibreClass)` on the diagonal
geometry `π' = π`, `σ' = σ` for which the six other `Prop` fields of
`WeierstrassCY3DemarkingResidual3` hold (`hdeg` by `residual3Self_hdeg` — vacuous on the
diagonal geometry —, `hsec'` by `weierstrass_hsecP2` and `hsecond` by
`weierstrass_hsecond_self`) while the named numerical field fails. Hence none of the four
numerical fields can be dropped from `Residual3`. -/

/-- **Minimality at `hA'`:** with `sigCls' = (1,0,0)`, `kB' = (0,0,1)`, `fibreClass = (0,0,1)`
the fields `hsigF`, `hkBF'`, `hnef`, `hdeg`, `hsec'`, `hsecond` hold while `hA'` fails
(`A = (1,2,0) ≠ (1,0,0) + 2•(0,0,1) = (1,0,2)`). -/
theorem residual3_hA'_independent (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
      weierstrassNSPairing ((1, 0, 0) : weierstrassNSLattice)
        ((0, 0, 1) : weierstrassNSLattice) = 1) ∧
    (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
      weierstrassNSPairing ((0, 0, 1) : weierstrassNSLattice)
        ((0, 0, 1) : weierstrassNSLattice) = 0) ∧
    (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
      0 ≤ weierstrassNSPairing weierstrassDnefVec ((0, 0, 1) : weierstrassNSLattice)) ∧
    residual3SelfHdeg k hf hg ((0, 0, 1) : weierstrassNSLattice) ∧
    (residual3SelfPi k hf hg '' residual3SelfSigma k hf hg = Set.univ ∧
      Set.InjOn (residual3SelfPi k hf hg) (residual3SelfSigma k hf hg)) ∧
    (∀ r : ℕ, 1 ≤ r → residual3SelfSigma k hf hg ≠ residual3SelfSigma k hf hg →
      ∃ E : ℕ, weierstrassLinearlyEquivalent E (r • weierstrassSigmaD) ∧
        residual3SelfSigma k hf hg ⊆ weierstrassSigmaSupp k hf hg E) ∧
    ¬ (weierstrassAVec = ((1, 0, 0) : weierstrassNSLattice) +
        weierstrassBNum • ((0, 0, 1) : weierstrassNSLattice)) := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_,
    residual3Self_hdeg k hf hg ((0, 0, 1) : weierstrassNSLattice),
    weierstrass_hsecP2 k 3 hf hg, weierstrass_hsecond_self k hf hg, ?_⟩
  · rw [residual3_pairing_triple]; norm_num
  · rw [residual3_pairing_triple]; norm_num
  · rw [weierstrassDnefVec_eq, residual3_pairing_triple]; norm_num
  · decide

/-- **Minimality at `hsigF`:** with `sigCls' = (1,2,0)`, `kB' = (0,0,0)`,
`fibreClass = (0,0,0)` the other six fields hold while `hsigF` fails
(`σ'·F' = 0 ≠ 1`). -/
theorem residual3_hsigF_independent (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    (weierstrassAVec = ((1, 2, 0) : weierstrassNSLattice) +
        weierstrassBNum • ((0, 0, 0) : weierstrassNSLattice)) ∧
    (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
      weierstrassNSPairing ((0, 0, 0) : weierstrassNSLattice)
        ((0, 0, 0) : weierstrassNSLattice) = 0) ∧
    (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
      0 ≤ weierstrassNSPairing weierstrassDnefVec ((0, 0, 0) : weierstrassNSLattice)) ∧
    residual3SelfHdeg k hf hg ((0, 0, 0) : weierstrassNSLattice) ∧
    (residual3SelfPi k hf hg '' residual3SelfSigma k hf hg = Set.univ ∧
      Set.InjOn (residual3SelfPi k hf hg) (residual3SelfSigma k hf hg)) ∧
    (∀ r : ℕ, 1 ≤ r → residual3SelfSigma k hf hg ≠ residual3SelfSigma k hf hg →
      ∃ E : ℕ, weierstrassLinearlyEquivalent E (r • weierstrassSigmaD) ∧
        residual3SelfSigma k hf hg ⊆ weierstrassSigmaSupp k hf hg E) ∧
    ¬ (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
        weierstrassNSPairing ((1, 2, 0) : weierstrassNSLattice)
          ((0, 0, 0) : weierstrassNSLattice) = 1) := by
  refine ⟨?_, fun _ => ?_, fun _ => ?_,
    residual3Self_hdeg k hf hg ((0, 0, 0) : weierstrassNSLattice),
    weierstrass_hsecP2 k 3 hf hg, weierstrass_hsecond_self k hf hg, ?_⟩
  · decide
  · rw [residual3_pairing_triple]; norm_num
  · rw [weierstrassDnefVec_eq, residual3_pairing_triple]; norm_num
  · intro h
    have h0 := h (residual3BasePt k)
    rw [residual3_pairing_triple] at h0
    norm_num at h0

/-- **Minimality at `hkBF'`:** with `sigCls' = (3,2,0)`, `kB' = (-1,0,0)`,
`fibreClass = (0,-1,1)` the other six fields hold while `hkBF'` fails
(`kB'·F' = -1 ≠ 0`). -/
theorem residual3_hkBF'_independent (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    (weierstrassAVec = ((3, 2, 0) : weierstrassNSLattice) +
        weierstrassBNum • ((-1, 0, 0) : weierstrassNSLattice)) ∧
    (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
      weierstrassNSPairing ((3, 2, 0) : weierstrassNSLattice)
        ((0, -1, 1) : weierstrassNSLattice) = 1) ∧
    (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
      0 ≤ weierstrassNSPairing weierstrassDnefVec ((0, -1, 1) : weierstrassNSLattice)) ∧
    residual3SelfHdeg k hf hg ((0, -1, 1) : weierstrassNSLattice) ∧
    (residual3SelfPi k hf hg '' residual3SelfSigma k hf hg = Set.univ ∧
      Set.InjOn (residual3SelfPi k hf hg) (residual3SelfSigma k hf hg)) ∧
    (∀ r : ℕ, 1 ≤ r → residual3SelfSigma k hf hg ≠ residual3SelfSigma k hf hg →
      ∃ E : ℕ, weierstrassLinearlyEquivalent E (r • weierstrassSigmaD) ∧
        residual3SelfSigma k hf hg ⊆ weierstrassSigmaSupp k hf hg E) ∧
    ¬ (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
        weierstrassNSPairing ((-1, 0, 0) : weierstrassNSLattice)
          ((0, -1, 1) : weierstrassNSLattice) = 0) := by
  refine ⟨?_, fun _ => ?_, fun _ => ?_,
    residual3Self_hdeg k hf hg ((0, -1, 1) : weierstrassNSLattice),
    weierstrass_hsecP2 k 3 hf hg, weierstrass_hsecond_self k hf hg, ?_⟩
  · decide
  · rw [residual3_pairing_triple]; norm_num
  · rw [weierstrassDnefVec_eq, residual3_pairing_triple]; norm_num
  · intro h
    have h0 := h (residual3BasePt k)
    rw [residual3_pairing_triple] at h0
    norm_num at h0

/-- **Minimality at `hnef`:** with `sigCls' = (1,2,0)`, `kB' = (0,0,0)`,
`fibreClass = (0,5,-9)` the other six fields hold while `hnef` fails
(`Dnef·F' = 1·(-9) + 1·5 + 0·0 = -4 < 0`). -/
theorem residual3_hnef_independent (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    (weierstrassAVec = ((1, 2, 0) : weierstrassNSLattice) +
        weierstrassBNum • ((0, 0, 0) : weierstrassNSLattice)) ∧
    (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
      weierstrassNSPairing ((1, 2, 0) : weierstrassNSLattice)
        ((0, 5, -9) : weierstrassNSLattice) = 1) ∧
    (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
      weierstrassNSPairing ((0, 0, 0) : weierstrassNSLattice)
        ((0, 5, -9) : weierstrassNSLattice) = 0) ∧
    residual3SelfHdeg k hf hg ((0, 5, -9) : weierstrassNSLattice) ∧
    (residual3SelfPi k hf hg '' residual3SelfSigma k hf hg = Set.univ ∧
      Set.InjOn (residual3SelfPi k hf hg) (residual3SelfSigma k hf hg)) ∧
    (∀ r : ℕ, 1 ≤ r → residual3SelfSigma k hf hg ≠ residual3SelfSigma k hf hg →
      ∃ E : ℕ, weierstrassLinearlyEquivalent E (r • weierstrassSigmaD) ∧
        residual3SelfSigma k hf hg ⊆ weierstrassSigmaSupp k hf hg E) ∧
    ¬ (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
        0 ≤ weierstrassNSPairing weierstrassDnefVec ((0, 5, -9) : weierstrassNSLattice)) := by
  refine ⟨?_, fun _ => ?_, fun _ => ?_,
    residual3Self_hdeg k hf hg ((0, 5, -9) : weierstrassNSLattice),
    weierstrass_hsecP2 k 3 hf hg, weierstrass_hsecond_self k hf hg, ?_⟩
  · decide
  · rw [residual3_pairing_triple]; norm_num
  · rw [residual3_pairing_triple]; norm_num
  · intro h
    have h0 := h (residual3BasePt k)
    rw [weierstrassDnefVec_eq, residual3_pairing_triple] at h0
    norm_num at h0

end BirkarProblem6.StringTheory.WeierstrassScheme

end
