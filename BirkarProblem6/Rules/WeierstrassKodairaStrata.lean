import BirkarProblem6.Rules.WeierstrassA3Loci

/-!
# B2 — Characteristic-free Kodaira-type strata for the remaining types on `ℙ^m_R`

This module implements **Part B** of the A3-loci extension: char-free Kodaira-type strata for the
types beyond `I₀ ∪ I₁` on the projective space `ℙ^m_R` over an arbitrary commutative ring `R`, in
the same characteristic-free `mvHasseDeriv` / `ProjectiveSpectrum.zeroLocus` setting as
`BirkarProblem6/Rules/WeierstrassMultStratification.lean` (`multProjLocus`, `multBaseClosed`,
`multBaseOpens`) and `BirkarProblem6/Rules/WeierstrassA3Loci.lean`.

## Setting

A pair of forms `F, G ∈ R[x₀, …, x_m]` (in the graded `(4, 6)` case, of degrees `4 n` and `6 n`)
carries the short Weierstrass equation `y² = x³ + F x + G` (`a₁ = a₂ = a₃ = 0`, `a₄ = F`, `a₆ = G`).
For a point `b ∈ ℙ^m_R` write

* `ord_b(F) ≥ a` for the closed condition `multProjSet F a ⊆ b.asHomogeneousIdeal` (all Hasse
  derivatives of `F` of order `< a` vanish at `b`, i.e. the linear form of `b` divides `F` to order
  `a` — the char-free form of `π^a ∣ a₄` in the Tate algorithm), and similarly `ord_b(G) ≥ b`.

`depthProjSet F G a b`, `depthProjLocus F G a b`, `depthBaseClosed F G a b`, `depthBaseOpens F G a b`
below implement the simultaneous condition `ord_b(F) ≥ a ∧ ord_b(G) ≥ b`; at `(4, 6)` these are
literally `nonMinimalProjSet46 F G`, `nonMinimalProjLocus46 F G`, `nonMinimalBaseSet46 F G`,
`minOpens46 F G`.

## What is genuinely proved here (zero `sorry`, standard axioms only)

1. **The depth-locus layer.** For **any** `CommRing R`, **any** `m` and **any** forms `F, G`:
   `depthProjLocus F G a b` is Zariski-closed in `ℙ^m_R` (`isClosed_depthProjLocus`),
   `depthProjLocus F G a b = multProjLocus F a ∩ multProjLocus G b` (`depthProjLocus_eq_inter`),
   its projection `depthBaseClosed F G a b` is Zariski-closed in `Spec R`
   (`isClosed_depthBaseClosed`, by unconditional properness of `ℙ^m_R ⟶ Spec R`), it is antitone in
   `(a, b)` (`depthBaseClosed_anti`, `depthBaseOpens_mono`), and it carries the `A3ProjectedOpenLocus`
   contract (`a3DepthBaseOpens`). The **exact base-change law**
   `Spec.map φ ⁻¹ᵁ depthBaseOpens F G a b = depthBaseOpens (F.map φ) (G.map φ) a b` holds for every
   ring homomorphism `φ : R →+* S` and homogeneous `F, G` (`depthBaseOpens_preimage_eq`), with the
   forward inclusion unconditional (`depthBaseOpens_preimage_le`); literal A3 closure follows
   (`depthBaseOpens_baseChange_closed`).
2. **The seven short-form Kodaira strata.** `kodairaII`, `kodairaIII`, `kodairaIV`, `kodairaI0star`,
   `kodairaIVstar`, `kodairaIIIstar`, `kodairaIIstar`: locally closed in `ℙ^m_R`
   (`isLocallyClosed_*`), pairwise **disjoint** (21 `disjoint_kodaira*` theorems),
   **exhausting** `depthProjLocus F G 1 1` together with `depthProjLocus F G 2 3`
   (`kodaira_exhaustion`), with the exact enlargement region isolated
   (`kodaira_shallow_union_eq_diff`), and with `kodaira_residual_subset`: the leftover inside
   `depthProjLocus F G 2 3` is confined to
   `multProjLocus (shortDelta F G) 7 ∪ depthProjLocus F G 4 6`.
3. **The enlarged open locus `Uslc`** and the chain
   `depthBaseOpens F G 1 1 < Uslc < minOpens46 F G` (`uslc_le_minOpens46`,
   `depthBaseOpens_one_one_le_uslc`, `depthBaseOpens_one_one_lt_uslc`, `uslc_lt_minOpens46`,
   all witnessed over an arbitrary field).
4. **An honest correction** (`depthBaseClosed_iUnion_bad_eq`,
   `iInter_compl_depthBaseClosed_eq`): the union of the seven **closed** "at least `T`" depth
   envelopes is *not* new — it collapses to `depthBaseClosed F G 1 1`, so the naive
   `⋂_T (bad_T)ᶜ` is exactly the `I₀ ∪ I₁`-type locus and is *not* larger than it. The enlargement
   comes from the three shallow *locally closed* strata `kodairaII ∪ kodairaIII ∪ kodairaIV`
   (`depth (1, 1)`, `(1, 2)`, `(2, 2)`), whose closed envelopes necessarily swallow the shallowest
   condition.

## The type table (short Weierstrass normal form `y² = x³ + F x + G`, `(p, q) = (ord_b F, ord_b G)`)

Over a DVR `R` with uniformizer `π` and residue field of characteristic `≠ 2, 3`, Tate's algorithm
translated into the depth pair reads (`π^a ∣ a₄`, `π^b ∣ a₆`):

| type | depth pair `(a, b)` | exact condition | cut |
| --- | --- | --- | --- |
| `II` | `(1, 1)` | `p ≥ 1 ∧ q = 1` | `¬(q ≥ 2)` |
| `III` | `(1, 2)` | `p = 1 ∧ q ≥ 2` | `¬(p ≥ 2)` |
| `IV` | `(2, 2)` | `p ≥ 2 ∧ q = 2` | `¬(q ≥ 3)` |
| `I₀*` | `(2, 3)` | `p ≥ 2 ∧ q ≥ 3`, reduced cubic separable (`π⁷ ∤ Δ`) | `Δ`-depth `≥ 7` plus the three deeper strata |
| `IV*` | `(3, 4)` | `p ≥ 3 ∧ q = 4` | `¬(q ≥ 5)` |
| `III*` | `(3, 5)` | `p = 3 ∧ q ≥ 5` | `¬(p ≥ 4)` |
| `II*` | `(4, 5)` | `p ≥ 4 ∧ q = 5` | `¬(q ≥ 6)` |

where `shortDelta F G = 4 F³ + 27 G²` (`C 4 * F^3 + C 27 * G^2`). This reproduces, char-free and
over any `CommRing`, the depth pairs of the gln `Tate` constructors `two`, `three`, `four`,
`star0`, `fourStar`, `threeStar`, `twoStar` (see
`BirkarProblem6/Ports/Gln/Kodaira/Defs.lean` and `TateKodairaType.lean`, ported from
`constantterm/gln` @ `9924a353b78b2920c20fdf585ae0e302d6206451`, Apache-2.0, in PR #102).

## Honest boundaries (NOT claimed here)

* **The split/non-split alternative is dropped, deliberately.** gln's `Tate` records the component
  count `c` and the split condition `(redPoly 0 1 V.a₁ (−V.a₂)).Splits` (a quadratic being a square
  in `ResidueField R`). Being a square is **not** Zariski-closed over a general commutative ring
  (it is finite-étale / constructible), so no closed stratum of this module uses it: the strata
  here are the *geometric* (component-count-free) type conditions. Nothing about component counts
  or Tamagawa numbers is claimed.
* **`IsType`/`Tate` are DVR statements, the strata here are global `ℙ^m_R` statements.** gln's
  `Reach π V i j k l m` quantifies over a variable change `γ : VariableChange R`; the analogous
  global condition ("`∃ γ` making the coefficients `a₁ … a₆` deep") is a projection of a closed
  condition from a non-proper parameter space (`A⁴`), hence constructible and not closed. This
  module therefore works with the **short-form visible** depth conditions directly (no variable
  change), which is why `I_n` (`n ≥ 1`) and `I_n*` (`n ≥ 1`) are *not* among the seven strata:
  those types need `π ∤ b₂ = a₁² + 4 a₂`, which is unreachable for the short normal form
  `a₁ = a₂ = a₃ = 0`. The precise reduction for them is `kodaira_residual_subset`: the residual
  lies in `multProjLocus (shortDelta F G) 7 ∪ depthProjLocus F G 4 6`; closing it needs either
  (a) `GL₂`-descent to a global model with `b₂ ≠ 0 mod π`, or (b) a constructible (not closed)
  locus.
* **The `(4, 6)`-grading is needed only for `shortDelta_isHomogeneous`; the strata themselves are
  defined for arbitrary forms.** The strictness witnesses of §5 use pairs of degrees `(1, 2)` and
  `(4, 5)`. For the graded `(4 n, 6 n)` family the universal substitution
  `(F, G) = (f s⁴ + t⁴, g s⁶ + t⁶)` satisfies `minOpens46 = D(f) ∪ D(g)` exactly
  (`weierstrassSmoothOrNodalOpens16_eq_minOpens46` in
  `WeierstrassFamilySlcAndLiteralA3.lean`), so strictness of the enlarged locus is genuinely a
  statement outside that particular family.
* **`kltOpens` and family-level `IsSlc`/`IsKlt` remain open**, exactly as recorded in
  `BirkarProblem6/Rules/WeierstrassA3Loci.lean` §"Honest boundaries": no openness theorem for
  klt/lc/slc loci in families exists in the repository, and the seven strata are strata of the
  **coefficient** pair `(F, G)`, not of a family `X_{f,g} → B`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace BirkarProblem6.Rules.KodairaStrata

open CategoryTheory Limits AlgebraicGeometry Opposite
open BirkarProblem6.StringTheory
open BirkarProblem6.Rules
open BirkarProblem6.Rules.MultStratification
open BirkarProblem6.Rules.A3Loci

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-! ## 1. Depth-`≥ (a, b)` closed loci on `ℙ^m_R` -/

/-- Generating set of the *depth-`≥ (a, b)`* locus on `ℙ^m_R`: the multivariate Hasse derivatives of
`F` of total order `< a` together with those of `G` of total order `< b`. At `(a, b) = (4, 6)`
this is literally `nonMinimalProjSet46 F G`. -/
def depthProjSet {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (a b : ℕ) :
    Set (MvPolynomial (ULift.{u} (Fin (m + 1))) R) :=
  multProjSet F a ∪ multProjSet G b

/-- `depthProjSet F G a b = multProjSet F a ∪ multProjSet G b` (definitional). -/
theorem depthProjSet_eq_union {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (a b : ℕ) :
    depthProjSet F G a b = multProjSet F a ∪ multProjSet G b :=
  rfl

/-- The incidence locus `{b ∈ ℙ^m_R | ord_b(F) ≥ a ∧ ord_b(G) ≥ b}`. -/
def depthProjLocus {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (a b : ℕ) :
    Set (projSpaceOver R m) :=
  ProjectiveSpectrum.zeroLocus
    (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (m + 1))) R)
    (depthProjSet F G a b)

/-- `depthProjLocus F G a b` is the intersection of the two one-factor multiplicity loci. -/
theorem depthProjLocus_eq_inter {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (a b : ℕ) :
    depthProjLocus F G a b = multProjLocus F a ∩ multProjLocus G b := by
  unfold depthProjLocus multProjLocus depthProjSet
  exact ProjectiveSpectrum.zeroLocus_union _ _ _

/-- `depthProjLocus F G a b` is Zariski-closed in `ℙ^m_R` (characteristic-free). -/
theorem isClosed_depthProjLocus {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (a b : ℕ) :
    IsClosed (depthProjLocus F G a b) :=
  ProjectiveSpectrum.isClosed_zeroLocus _ _

/-- The projected closed locus `{p ∈ Spec R | ∃ b over p, ord_b(F) ≥ a ∧ ord_b(G) ≥ b}`. -/
def depthBaseClosed {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (a b : ℕ) :
    Set (Spec (CommRingCat.of R)) :=
  (ProjectiveSpace.toSpec R (ULift.{u} (Fin (m + 1)))) '' depthProjLocus F G a b

/-- **Unconditional Zariski closedness of the projected depth locus** in `Spec R`
(characteristic-free): the projection `ℙ^m_R ⟶ Spec R` is unconditionally proper. -/
theorem isClosed_depthBaseClosed {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (a b : ℕ) :
    IsClosed (depthBaseClosed F G a b) :=
  isClosed_image_projSpace_toSpec m (isClosed_depthProjLocus F G a b)

/-- The Zariski-open complement `{p ∈ Spec R | ∀ b over p, ¬(ord_b(F) ≥ a ∧ ord_b(G) ≥ b)}`. -/
def depthBaseOpens {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (a b : ℕ) :
    (Spec (CommRingCat.of R)).Opens :=
  ⟨(depthBaseClosed F G a b)ᶜ, (isClosed_depthBaseClosed F G a b).isOpen_compl⟩

/-- `depthBaseOpens F G a b` is Zariski-open in `Spec R`. -/
theorem depthBaseOpens_isOpen {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (a b : ℕ) :
    IsOpen (depthBaseOpens F G a b : Set (Spec (CommRingCat.of R))) :=
  (depthBaseOpens F G a b).isOpen

/-- `depthBaseOpens F G a b` is literally the complement of `depthBaseClosed F G a b`. -/
theorem depthBaseOpens_eq_compl {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (a b : ℕ) :
    (depthBaseOpens F G a b : Set (Spec (CommRingCat.of R))) = (depthBaseClosed F G a b)ᶜ :=
  rfl

/-- **`A3ProjectedOpenLocus` instance for a depth locus**: total space `ℙ^m_R`, closed map
`ℙ^m_R ⟶ Spec R`, closed incidence locus `depthProjLocus F G a b`. -/
def a3DepthBaseOpens {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (a b : ℕ) : A3ProjectedOpenLocus.{u} R where
  total := projSpaceOver.{u} R m
  π := ProjectiveSpace.toSpec R (ULift.{u} (Fin (m + 1)))
  isClosedMap_π := projSpaceOver_isClosedMap R m
  incidence := depthProjLocus F G a b
  isClosed_incidence := isClosed_depthProjLocus F G a b
  baseSet := depthBaseClosed F G a b
  baseSet_eq := rfl
  opens := depthBaseOpens F G a b
  coe_opens := rfl

@[simp] theorem a3DepthBaseOpens_opens {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (a b : ℕ) :
    (a3DepthBaseOpens F G a b).opens = depthBaseOpens F G a b :=
  rfl

@[simp] theorem a3DepthBaseOpens_baseSet {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (a b : ℕ) :
    (a3DepthBaseOpens F G a b).baseSet = depthBaseClosed F G a b :=
  rfl

/-! ### Monotonicity (upper semi-continuity in `(a, b)`) -/

/-- The generating sets grow with `(a, b)`. -/
theorem depthProjSet_mono {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) {a₁ b₁ a₂ b₂ : ℕ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    depthProjSet F G a₁ b₁ ⊆ depthProjSet F G a₂ b₂ :=
  Set.union_subset_union (multProjSet_mono F ha) (multProjSet_mono G hb)

/-- The incidence loci shrink with `(a, b)`. -/
theorem depthProjLocus_anti {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) {a₁ b₁ a₂ b₂ : ℕ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    depthProjLocus F G a₂ b₂ ⊆ depthProjLocus F G a₁ b₁ :=
  fun _ hx => Set.Subset.trans (depthProjSet_mono F G ha hb) hx

/-- The projected closed loci shrink with `(a, b)`. -/
theorem depthBaseClosed_anti {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) {a₁ b₁ a₂ b₂ : ℕ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    depthBaseClosed F G a₂ b₂ ⊆ depthBaseClosed F G a₁ b₁ :=
  Set.image_mono (depthProjLocus_anti F G ha hb)

/-- The open complements grow with `(a, b)`. -/
theorem depthBaseOpens_mono {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) {a₁ b₁ a₂ b₂ : ℕ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    depthBaseOpens F G a₁ b₁ ≤ depthBaseOpens F G a₂ b₂ :=
  fun _ hp hbad => hp (depthBaseClosed_anti F G ha hb hbad)

/-- Every depth locus is contained in the first one-factor multiplicity locus. -/
theorem depthProjLocus_subset_F {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (a b : ℕ) :
    depthProjLocus F G a b ⊆ multProjLocus F a := by
  rw [depthProjLocus_eq_inter]
  exact Set.inter_subset_left

/-- Every depth locus is contained in the second one-factor multiplicity locus. -/
theorem depthProjLocus_subset_G {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (a b : ℕ) :
    depthProjLocus F G a b ⊆ multProjLocus G b := by
  rw [depthProjLocus_eq_inter]
  exact Set.inter_subset_right

/-! ### Base change: exact pullback (literal A3) -/

/-- Forward base-change inclusion of the depth incidence locus in `ℙ^m`. -/
theorem depthProjLocus_comap_subset {R S : Type u} [CommRing R] [CommRing S] {m : ℕ}
    (φ : R →+* S) (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (a b : ℕ) :
    ProjectiveSpace.map φ (ULift.{u} (Fin (m + 1))) ''
        depthProjLocus (MvPolynomial.map φ F) (MvPolynomial.map φ G) a b ⊆
      depthProjLocus F G a b := by
  rintro _ ⟨b', hb', rfl⟩
  change depthProjSet (MvPolynomial.map φ F) (MvPolynomial.map φ G) a b ⊆
    b'.asHomogeneousIdeal at hb'
  change depthProjSet F G a b ⊆
    (ProjectiveSpace.map φ (ULift.{u} (Fin (m + 1))) b').asHomogeneousIdeal
  rintro p (⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩)
  · change MvPolynomial.map φ (mvHasseDeriv α F) ∈ b'.asHomogeneousIdeal
    rw [← mvHasseDeriv_map]
    exact hb' (Or.inl ⟨α, hα, rfl⟩)
  · change MvPolynomial.map φ (mvHasseDeriv α G) ∈ b'.asHomogeneousIdeal
    rw [← mvHasseDeriv_map]
    exact hb' (Or.inr ⟨α, hα, rfl⟩)

/-- Forward base-change inclusion of the projected depth locus. -/
theorem depthBaseClosed_image_subset {R S : Type u} [CommRing R] [CommRing S] {m : ℕ}
    (φ : R →+* S) (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (a b : ℕ) :
    Spec.map (CommRingCat.ofHom φ) ''
        depthBaseClosed (MvPolynomial.map φ F) (MvPolynomial.map φ G) a b ⊆
      depthBaseClosed F G a b := by
  rintro _ ⟨q, ⟨b', hb', rfl⟩, rfl⟩
  exact ⟨ProjectiveSpace.map φ (ULift.{u} (Fin (m + 1))) b',
    depthProjLocus_comap_subset φ F G a b ⟨b', hb', rfl⟩,
    projSpace_map_toSpec_apply φ b'⟩

/-- Unconditional forward inclusion `Spec.map φ ⁻¹ᵁ depthBaseOpens F G a b ≤
depthBaseOpens (F.map φ) (G.map φ) a b` for every `φ` (no degree hypothesis). -/
theorem depthBaseOpens_preimage_le {R S : Type u} [CommRing R] [CommRing S] {m : ℕ}
    (φ : R →+* S) (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (a b : ℕ) :
    Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ depthBaseOpens F G a b ≤
      depthBaseOpens (MvPolynomial.map φ F) (MvPolynomial.map φ G) a b := by
  intro q hq hbad
  exact hq (depthBaseClosed_image_subset φ F G a b ⟨q, hbad, rfl⟩)

/-- Given two injective ring homomorphisms from an integral domain `A₀` into integral domains
`B₀, C₀`, there exists a common field extension `Ω` containing `FractionRing B₀` and
`FractionRing C₀` compatibly over `A₀`. (Local copy of the helper used for
`minOpens46_preimage_eq` in `WeierstrassFamilySlcAndLiteralA3`.) -/
private lemma exists_amalgam_field {A₀ B₀ C₀ : Type u} [CommRing A₀] [CommRing B₀] [CommRing C₀]
    [IsDomain A₀] [IsDomain B₀] [IsDomain C₀]
    (fAB : A₀ →+* B₀) (fAC : A₀ →+* C₀)
    (hfAB : Function.Injective fAB) (hfAC : Function.Injective fAC) :
    ∃ (Ω : Type u) (_ : Field Ω) (ιB : FractionRing B₀ →+* Ω) (ιC : FractionRing C₀ →+* Ω),
      ∀ a : A₀,
        ιB (algebraMap B₀ (FractionRing B₀) (fAB a)) =
          ιC (algebraMap C₀ (FractionRing C₀) (fAC a)) := by
  let K : Type u := FractionRing A₀
  let E : Type u := FractionRing B₀
  let L : Type u := FractionRing C₀
  let fAE : A₀ →+* E := (algebraMap B₀ E).comp fAB
  have hfAE_u : ∀ y : nonZeroDivisors A₀, IsUnit (fAE y) := fun y => by
    have hy : fAB y ≠ 0 := fun h0 =>
      mem_nonZeroDivisors_iff_ne_zero.mp y.2 (hfAB (h0.trans fAB.map_zero.symm))
    exact IsLocalization.map_units E ⟨fAB y, mem_nonZeroDivisors_iff_ne_zero.mpr hy⟩
  let fKE : K →+* E := IsLocalization.lift hfAE_u
  let fAL : A₀ →+* L := (algebraMap C₀ L).comp fAC
  have hfAL_u : ∀ y : nonZeroDivisors A₀, IsUnit (fAL y) := fun y => by
    have hy : fAC y ≠ 0 := fun h0 =>
      mem_nonZeroDivisors_iff_ne_zero.mp y.2 (hfAC (h0.trans fAC.map_zero.symm))
    exact IsLocalization.map_units L ⟨fAC y, mem_nonZeroDivisors_iff_ne_zero.mpr hy⟩
  let fKL : K →+* L := IsLocalization.lift hfAL_u
  let : Algebra K E := fKE.toAlgebra
  let : Algebra K L := fKL.toAlgebra
  have : Nontrivial (TensorProduct K E L) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain K E L
      fKE.injective fKL.injective
  obtain ⟨M, hMmax, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal (TensorProduct K E L)) bot_ne_top
  have : M.IsMaximal := hMmax
  let Ω : Type u := TensorProduct K E L ⧸ M
  let instF : Field Ω := Ideal.Quotient.field M
  let ιE : E →+* Ω := (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeLeftRingHom
  let ιL : L →+* Ω := (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeRight.toRingHom
  have hcomm_K : ∀ x : K, ιE (fKE x) = ιL (fKL x) := by
    intro x
    have hc := (Algebra.TensorProduct.includeRight (R := K) (A := E) (B := L)).commutes x
    change Ideal.Quotient.mk M (Algebra.TensorProduct.includeLeftRingHom (algebraMap K E x)) =
      Ideal.Quotient.mk M
        (Algebra.TensorProduct.includeRight (R := K) (A := E) (B := L) (algebraMap K L x))
    rw [hc, Algebra.TensorProduct.algebraMap_apply]
    rfl
  refine ⟨Ω, instF, ιE, ιL, fun a => ?_⟩
  have h1 : fKL (algebraMap A₀ K a) = algebraMap C₀ L (fAC a) :=
    IsLocalization.lift_eq (M := nonZeroDivisors A₀) hfAL_u a
  have h2 : fKE (algebraMap A₀ K a) = algebraMap B₀ E (fAB a) :=
    IsLocalization.lift_eq (M := nonZeroDivisors A₀) hfAE_u a
  rw [← h1, ← h2]
  exact hcomm_K (algebraMap A₀ K a)

/-- **Exact base-change invariance of every depth open locus** (characteristic-free, arbitrary
`φ : R →+* S` and homogeneous `F, G`):
`Spec.map φ ⁻¹ᵁ depthBaseOpens F G r s = depthBaseOpens (F.map φ) (G.map φ) r s`. -/
theorem depthBaseOpens_preimage_eq {R S : Type u} [CommRing R] [CommRing S] {m : ℕ}
    (φ : R →+* S) (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (r s : ℕ)
    {d₁ d₂ : ℕ} (hF : F.IsHomogeneous d₁) (hG : G.IsHomogeneous d₂) :
    Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ depthBaseOpens F G r s =
      depthBaseOpens (MvPolynomial.map φ F) (MvPolynomial.map φ G) r s := by
  refine le_antisymm (depthBaseOpens_preimage_le φ F G r s) ?_
  intro q hq
  change Spec.map (CommRingCat.ofHom φ) q ∉ depthBaseClosed F G r s
  intro ⟨b, hb, hbp⟩
  apply hq
  let ι : Type u := ULift.{u} (Fin (m + 1))
  let p : PrimeSpectrum R := Spec.map (CommRingCat.ofHom φ) q
  have hp_eq : p.asIdeal = Ideal.comap φ q.asIdeal := rfl
  have hb_over : Ideal.comap (MvPolynomial.C : R →+* MvPolynomial ι R) b.asHomogeneousIdeal.toIdeal =
      p.asIdeal := by
    rw [← projSpace_toSpec_asIdeal b, hbp]
  have hcov : b ∈ ⨆ i : ι, ProjectiveSpace.coordinateOpen R ι i := by
    rw [ProjectiveSpace.iSup_coordinateOpen_eq_top]
    trivial
  obtain ⟨i₀, hi₀⟩ := TopologicalSpace.Opens.mem_iSup.mp hcov
  let A : Type u := MvPolynomial ι R ⧸ b.asHomogeneousIdeal.toIdeal
  have : IsDomain A :=
    Ideal.Quotient.isDomain (I := b.asHomogeneousIdeal.toIdeal) (hI := b.isPrime)
  have : IsDomain (R ⧸ p.asIdeal) :=
    Ideal.Quotient.isDomain (I := p.asIdeal) (hI := p.isPrime)
  have : IsDomain (S ⧸ q.asIdeal) :=
    Ideal.Quotient.isDomain (I := q.asIdeal) (hI := (q : PrimeSpectrum S).isPrime)
  let evAq : R ⧸ p.asIdeal →+* A :=
    Ideal.Quotient.lift p.asIdeal
      ((Ideal.Quotient.mk b.asHomogeneousIdeal.toIdeal).comp MvPolynomial.C)
      (fun r hr => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hb_over]
        exact hr)
  have hevAq_inj : Function.Injective evAq := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Quotient.ind with
    | _ r =>
      change Ideal.Quotient.mk b.asHomogeneousIdeal.toIdeal (MvPolynomial.C r) = 0 at hx
      rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hb_over] at hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  let fRpSq : R ⧸ p.asIdeal →+* S ⧸ q.asIdeal :=
    Ideal.Quotient.lift p.asIdeal ((Ideal.Quotient.mk q.asIdeal).comp φ) (fun r hr => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact (Ideal.mem_comap.mp (hp_eq ▸ hr)))
  have hfRpSq_inj : Function.Injective fRpSq := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Quotient.ind with
    | _ r =>
      change Ideal.Quotient.mk q.asIdeal (φ r) = 0 at hx
      rw [Ideal.Quotient.eq_zero_iff_mem] at hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hp_eq.symm ▸ Ideal.mem_comap.mpr hx)
  obtain ⟨Ω, _, ιE, ιL, hcomm⟩ := exists_amalgam_field evAq fRpSq hevAq_inj hfRpSq_inj
  let evA : MvPolynomial ι R →+* FractionRing A :=
    (algebraMap A (FractionRing A)).comp (Ideal.Quotient.mk b.asHomogeneousIdeal.toIdeal)
  let ψS : S →+* Ω :=
    ιL.comp ((algebraMap (S ⧸ q.asIdeal) (FractionRing (S ⧸ q.asIdeal))).comp
      (Ideal.Quotient.mk q.asIdeal))
  have hker_ψS : RingHom.ker ψS = q.asIdeal := by
    ext s
    rw [RingHom.mem_ker]
    change ιL (algebraMap (S ⧸ q.asIdeal) (FractionRing (S ⧸ q.asIdeal))
      (Ideal.Quotient.mk q.asIdeal s)) = 0 ↔ _
    rw [map_eq_zero_iff ιL ιL.injective,
      map_eq_zero_iff _ (IsFractionRing.injective (S ⧸ q.asIdeal) (FractionRing (S ⧸ q.asIdeal))),
      Ideal.Quotient.eq_zero_iff_mem]
  have hψ_comp : ψS.comp φ = ιE.comp (evA.comp MvPolynomial.C) := by
    ext r
    have h1 : fRpSq (Ideal.Quotient.mk p.asIdeal r) = Ideal.Quotient.mk q.asIdeal (φ r) :=
      Ideal.Quotient.lift_mk _ _ _
    have h2 : evAq (Ideal.Quotient.mk p.asIdeal r) =
        Ideal.Quotient.mk b.asHomogeneousIdeal.toIdeal (MvPolynomial.C r) :=
      Ideal.Quotient.lift_mk _ _ _
    have hc := (hcomm (Ideal.Quotient.mk p.asIdeal r)).symm
    rw [h1, h2] at hc
    exact hc
  let a : ι → Ω := fun i => ιE (evA (MvPolynomial.X i))
  have ha0 : a i₀ ≠ 0 := by
    intro h0
    have h1 : algebraMap A (FractionRing A)
        (Ideal.Quotient.mk b.asHomogeneousIdeal.toIdeal (MvPolynomial.X i₀)) = 0 :=
      ιE.injective (h0.trans ιE.map_zero.symm)
    have h2 : Ideal.Quotient.mk b.asHomogeneousIdeal.toIdeal (MvPolynomial.X i₀) = 0 :=
      IsFractionRing.injective A (FractionRing A)
        (h1.trans (algebraMap A (FractionRing A)).map_zero.symm)
    exact hi₀ (Ideal.Quotient.eq_zero_iff_mem.mp h2)
  let b' := projPointOfTuple ψS a i₀ ha0
  have hcomp_eq : ιE.comp evA =
      MvPolynomial.eval₂Hom (ιE.comp (evA.comp MvPolynomial.C)) a := by
    apply MvPolynomial.ringHom_ext
    · intro r; rw [MvPolynomial.eval₂Hom_C]; rfl
    · intro i; rw [MvPolynomial.eval₂Hom_X']; rfl
  have hvan : ∀ {P : MvPolynomial ι R} {d : ℕ}, P.IsHomogeneous d →
      P ∈ b.asHomogeneousIdeal → MvPolynomial.map φ P ∈ b'.asHomogeneousIdeal := by
    intro P d hP hmem
    refine (projPointOfTuple_mem_iff_of_isHomogeneous ψS a i₀ ha0 (hP.map φ)).mpr ?_
    rw [MvPolynomial.eval₂_map, hψ_comp]
    have hfac : MvPolynomial.eval₂ (ιE.comp (evA.comp MvPolynomial.C)) a P = ιE (evA P) :=
      (congrArg (fun f : MvPolynomial ι R →+* Ω => f P) hcomp_eq).symm
    rw [hfac]
    have hq0 : Ideal.Quotient.mk b.asHomogeneousIdeal.toIdeal P = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    have hz : evA P = 0 :=
      (congrArg (algebraMap A (FractionRing A)) hq0).trans
        (algebraMap A (FractionRing A)).map_zero
    rw [hz]
    exact ιE.map_zero
  refine ⟨b', ?_, ?_⟩
  · change depthProjSet (MvPolynomial.map φ F) (MvPolynomial.map φ G) r s ⊆
      b'.asHomogeneousIdeal
    rintro P (⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩)
    · rw [mvHasseDeriv_map]
      obtain ⟨_, he⟩ := mvHasseDeriv_exists_isHomogeneous α hF
      exact hvan he (hb (Or.inl ⟨α, hα, rfl⟩))
    · rw [mvHasseDeriv_map]
      obtain ⟨_, he⟩ := mvHasseDeriv_exists_isHomogeneous α hG
      exact hvan he (hb (Or.inr ⟨α, hα, rfl⟩))
  · apply PrimeSpectrum.ext
    rw [projPointOfTuple_toSpec_asIdeal, hker_ψS]

/-- **Literal A3 base-change closure for every depth open locus**: membership in
`depthBaseOpens F G a b` survives every base change `g : T ⟶ S` of test schemes. -/
theorem depthBaseOpens_baseChange_closed {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (a b : ℕ)
    {S T : Scheme.{u}} (g : T ⟶ S) (x : S ⟶ Spec (CommRingCat.of R))
    (hx : ∃ y : S ⟶ (depthBaseOpens F G a b).toScheme, y ≫ (depthBaseOpens F G a b).ι = x) :
    ∃ y : T ⟶ (depthBaseOpens F G a b).toScheme, y ≫ (depthBaseOpens F G a b).ι = g ≫ x :=
  openSubfunctor_baseChange_closed (depthBaseOpens F G a b) g x hx

/-! ## 2. `minOpens46` is the `(4, 6)` depth locus -/

/-- At `(a, b) = (4, 6)` the depth generating set is literally `nonMinimalProjSet46`. -/
theorem depthProjSet_four_six_eq_nonMinimalProjSet46 {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    depthProjSet F G 4 6 = nonMinimalProjSet46 F G := by
  rw [depthProjSet_eq_union, nonMinimalProjSet46_eq_union]

/-- At `(a, b) = (4, 6)` the depth incidence locus is literally `nonMinimalProjLocus46`. -/
theorem depthProjLocus_four_six_eq_nonMinimalProjLocus46 {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    depthProjLocus F G 4 6 = nonMinimalProjLocus46 F G := by
  rw [depthProjLocus_eq_inter, ← nonMinimalProjLocus46_eq_inter]

/-- At `(a, b) = (4, 6)` the projected closed depth locus is literally `nonMinimalBaseSet46`. -/
theorem depthBaseClosed_four_six_eq_nonMinimalBaseSet46 {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    depthBaseClosed F G 4 6 = nonMinimalBaseSet46 F G := by
  rw [depthBaseClosed, nonMinimalBaseSet46, depthProjLocus_four_six_eq_nonMinimalProjLocus46]

/-- **The `(4, 6)` minimality locus is the `(4, 6)` depth open locus**:
`minOpens46 F G = depthBaseOpens F G 4 6`. -/
theorem minOpens46_eq_depthBaseOpens {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    minOpens46 F G = depthBaseOpens F G 4 6 := by
  ext q
  rw [minOpens46_eq_compl, depthBaseOpens_eq_compl,
    depthBaseClosed_four_six_eq_nonMinimalBaseSet46]

/-! ## 3. The seven short-form Kodaira strata on `ℙ^m_R` -/

/-- The short-Weierstrass discriminant form `Δ = 4 F³ + 27 G²` attached to the pair `(F, G)` of the
Weierstrass equation `y² = x³ + F x + G`. Over `ℤ[1/6]` (where `16` is a unit) this is the genuine
Weierstrass discriminant `−16 (4 F³ + 27 G²)` up to a unit; as a formal polynomial expression it is
defined over any commutative ring. -/
def shortDelta {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    MvPolynomial (ULift.{u} (Fin (m + 1))) R :=
  MvPolynomial.C (4 : R) * F ^ 3 + MvPolynomial.C (27 : R) * G ^ 2

/-- For a `(4, 6)`-graded pair `(F, G)`, `shortDelta F G` is homogeneous of degree `12`. -/
theorem shortDelta_isHomogeneous {R : Type u} [CommRing R] {m : ℕ}
    {F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R}
    (hF : F.IsHomogeneous 4) (hG : G.IsHomogeneous 6) :
    (shortDelta F G).IsHomogeneous 12 := by
  have hF3 : (F ^ 3).IsHomogeneous 12 := by
    have h := hF.pow 3
    simpa using h
  have hG2 : (G ^ 2).IsHomogeneous 12 := by
    have h := hG.pow 2
    simpa using h
  have h1 : (MvPolynomial.C (4 : R) * F ^ 3).IsHomogeneous 12 := by
    simpa using hF3.C_mul (4 : R)
  have h2 : (MvPolynomial.C (27 : R) * G ^ 2).IsHomogeneous 12 := by
    simpa using hG2.C_mul (27 : R)
  exact h1.add h2

/-- The closed "worse than `I₀*`" locus on `ℙ^m_R`: `Δ`-depth `≥ 7` (the reduced cubic
`X³ + (F/π²) X + (G/π³)` is inseparable mod `π`, so the type is *not* `I₀*`) together with the
three deeper depth loci `(3, 4)`, `(3, 5)`, `(4, 5)` (`IV*`, `III*`, `II*`). -/
def kodairaWorseI0star {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) : Set (projSpaceOver R m) :=
  multProjLocus (shortDelta F G) 7 ∪ depthProjLocus F G 3 4 ∪ depthProjLocus F G 3 5 ∪
    depthProjLocus F G 4 5

/-- `kodairaWorseI0star F G` is Zariski-closed in `ℙ^m_R`. -/
theorem isClosed_kodairaWorseI0star {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    IsClosed (kodairaWorseI0star F G) := by
  unfold kodairaWorseI0star
  exact (((isClosed_multProjLocus (shortDelta F G) 7).union
      (isClosed_depthProjLocus F G 3 4)).union
      (isClosed_depthProjLocus F G 3 5)).union (isClosed_depthProjLocus F G 4 5)

/-- The `Δ`-depth `≥ 7` closed locus is part of `kodairaWorseI0star F G`. -/
theorem subset_kodairaWorseI0star_delta {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    multProjLocus (shortDelta F G) 7 ⊆ kodairaWorseI0star F G :=
  Set.Subset.trans Set.subset_union_left
    (Set.Subset.trans Set.subset_union_left Set.subset_union_left)

/-- `depthProjLocus F G 3 4` is part of `kodairaWorseI0star F G`. -/
theorem subset_kodairaWorseI0star_three_four {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    depthProjLocus F G 3 4 ⊆ kodairaWorseI0star F G :=
  Set.Subset.trans Set.subset_union_right
    (Set.Subset.trans Set.subset_union_left Set.subset_union_left)

/-- `depthProjLocus F G 3 5` is part of `kodairaWorseI0star F G`. -/
theorem subset_kodairaWorseI0star_three_five {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    depthProjLocus F G 3 5 ⊆ kodairaWorseI0star F G :=
  Set.Subset.trans Set.subset_union_right Set.subset_union_left

/-- `depthProjLocus F G 4 5` is part of `kodairaWorseI0star F G`. -/
theorem subset_kodairaWorseI0star_four_five {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    depthProjLocus F G 4 5 ⊆ kodairaWorseI0star F G :=
  Set.subset_union_right

/-- **Type `II`**: `ord_b F ≥ 1 ∧ ord_b G = 1` (the additive cuspidal fibre; Tate constructor
`two`). -/
def kodairaII {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) : Set (projSpaceOver R m) :=
  depthProjLocus F G 1 1 \ multProjLocus G 2

/-- **Type `III`**: `ord_b F = 1 ∧ ord_b G ≥ 2` (Tate constructor `three`). -/
def kodairaIII {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) : Set (projSpaceOver R m) :=
  depthProjLocus F G 1 2 \ multProjLocus F 2

/-- **Type `IV`**: `ord_b F ≥ 2 ∧ ord_b G = 2` (Tate constructor `four`). -/
def kodairaIV {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) : Set (projSpaceOver R m) :=
  depthProjLocus F G 2 2 \ multProjLocus G 3

/-- **Type `I₀*`**: `ord_b F ≥ 2`, `ord_b G ≥ 3` and `Δ`-depth `< 7` (the reduced cubic
`X³ + (F/L²) X + (G/L³)` is separable; Tate constructor `star0`), cut also by the three deeper
depth loci. -/
def kodairaI0star {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) : Set (projSpaceOver R m) :=
  depthProjLocus F G 2 3 \ kodairaWorseI0star F G

/-- **Type `IV*`**: `ord_b F ≥ 3 ∧ ord_b G = 4` (Tate constructor `fourStar`). -/
def kodairaIVstar {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) : Set (projSpaceOver R m) :=
  depthProjLocus F G 3 4 \ multProjLocus G 5

/-- **Type `III*`**: `ord_b F = 3 ∧ ord_b G ≥ 5` (Tate constructor `threeStar`). -/
def kodairaIIIstar {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) : Set (projSpaceOver R m) :=
  depthProjLocus F G 3 5 \ multProjLocus F 4

/-- **Type `II*`**: `ord_b F ≥ 4 ∧ ord_b G = 5` (Tate constructor `twoStar`). -/
def kodairaIIstar {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) : Set (projSpaceOver R m) :=
  depthProjLocus F G 4 5 \ multProjLocus G 6

/-! ### Local closedness -/

/-- The difference of two Zariski-closed sets is locally closed. -/
theorem isLocallyClosed_diff_closed {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsClosed s) (ht : IsClosed t) : IsLocallyClosed (s \ t) := by
  have h : s \ t = s ∩ tᶜ := by
    ext x
    simp [Set.mem_sdiff]
  rw [h]
  exact hs.isLocallyClosed.inter ht.isOpen_compl.isLocallyClosed

theorem isLocallyClosed_kodairaII {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    IsLocallyClosed (kodairaII F G) :=
  isLocallyClosed_diff_closed (isClosed_depthProjLocus F G 1 1) (isClosed_multProjLocus G 2)

theorem isLocallyClosed_kodairaIII {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    IsLocallyClosed (kodairaIII F G) :=
  isLocallyClosed_diff_closed (isClosed_depthProjLocus F G 1 2) (isClosed_multProjLocus F 2)

theorem isLocallyClosed_kodairaIV {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    IsLocallyClosed (kodairaIV F G) :=
  isLocallyClosed_diff_closed (isClosed_depthProjLocus F G 2 2) (isClosed_multProjLocus G 3)

theorem isLocallyClosed_kodairaI0star {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    IsLocallyClosed (kodairaI0star F G) :=
  isLocallyClosed_diff_closed (isClosed_depthProjLocus F G 2 3)
    (isClosed_kodairaWorseI0star F G)

theorem isLocallyClosed_kodairaIVstar {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    IsLocallyClosed (kodairaIVstar F G) :=
  isLocallyClosed_diff_closed (isClosed_depthProjLocus F G 3 4) (isClosed_multProjLocus G 5)

theorem isLocallyClosed_kodairaIIIstar {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    IsLocallyClosed (kodairaIIIstar F G) :=
  isLocallyClosed_diff_closed (isClosed_depthProjLocus F G 3 5) (isClosed_multProjLocus F 4)

theorem isLocallyClosed_kodairaIIstar {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    IsLocallyClosed (kodairaIIstar F G) :=
  isLocallyClosed_diff_closed (isClosed_depthProjLocus F G 4 5) (isClosed_multProjLocus G 6)

/-! ### Disjointness of the seven strata -/

/-- A stratum whose cut is `¬ (ord_b G ≥ c)` is disjoint from any set contained in a depth locus
with second coordinate `≥ c`. -/
theorem disjoint_of_cut_G {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) {a₁ b₁ a₂ b₂ c : ℕ} (h : c ≤ b₂)
    {s : Set (projSpaceOver R m)} (hs : s ⊆ depthProjLocus F G a₂ b₂) :
    Disjoint (depthProjLocus F G a₁ b₁ \ multProjLocus G c) s := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hx2' : x ∈ multProjLocus G b₂ := depthProjLocus_subset_G F G a₂ b₂ (hs hx2)
  exact hx1.2 (multProjLocus_anti G h hx2')

/-- A stratum whose cut is `¬ (ord_b F ≥ c)` is disjoint from any set contained in a depth locus
with first coordinate `≥ c`. -/
theorem disjoint_of_cut_F {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) {a₁ b₁ a₂ b₂ c : ℕ} (h : c ≤ a₂)
    {s : Set (projSpaceOver R m)} (hs : s ⊆ depthProjLocus F G a₂ b₂) :
    Disjoint (depthProjLocus F G a₁ b₁ \ multProjLocus F c) s := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hx2' : x ∈ multProjLocus F a₂ := depthProjLocus_subset_F F G a₂ b₂ (hs hx2)
  exact hx1.2 (multProjLocus_anti F h hx2')

theorem disjoint_kodairaII_III {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Disjoint (kodairaII F G) (kodairaIII F G) :=
  disjoint_of_cut_G F G (a₂ := 1) (b₂ := 2) (c := 2) (le_refl 2) Set.sdiff_subset

theorem disjoint_kodairaII_IV {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Disjoint (kodairaII F G) (kodairaIV F G) :=
  disjoint_of_cut_G F G (a₂ := 2) (b₂ := 2) (c := 2) (le_refl 2) Set.sdiff_subset

theorem disjoint_kodairaII_I0star {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Disjoint (kodairaII F G) (kodairaI0star F G) :=
  disjoint_of_cut_G F G (a₂ := 2) (b₂ := 3) (c := 2) (by decide) Set.sdiff_subset

theorem disjoint_kodairaII_IVstar {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Disjoint (kodairaII F G) (kodairaIVstar F G) :=
  disjoint_of_cut_G F G (a₂ := 3) (b₂ := 4) (c := 2) (by decide) Set.sdiff_subset

theorem disjoint_kodairaII_IIIstar {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Disjoint (kodairaII F G) (kodairaIIIstar F G) :=
  disjoint_of_cut_G F G (a₂ := 3) (b₂ := 5) (c := 2) (by decide) Set.sdiff_subset

theorem disjoint_kodairaII_IIstar {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Disjoint (kodairaII F G) (kodairaIIstar F G) :=
  disjoint_of_cut_G F G (a₂ := 4) (b₂ := 5) (c := 2) (by decide) Set.sdiff_subset

theorem disjoint_kodairaIII_IV {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Disjoint (kodairaIII F G) (kodairaIV F G) :=
  disjoint_of_cut_F F G (a₂ := 2) (b₂ := 2) (c := 2) (le_refl 2) Set.sdiff_subset

theorem disjoint_kodairaIII_I0star {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Disjoint (kodairaIII F G) (kodairaI0star F G) :=
  disjoint_of_cut_F F G (a₂ := 2) (b₂ := 3) (c := 2) (le_refl 2) Set.sdiff_subset

theorem disjoint_kodairaIII_IVstar {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Disjoint (kodairaIII F G) (kodairaIVstar F G) :=
  disjoint_of_cut_F F G (a₂ := 3) (b₂ := 4) (c := 2) (by decide) Set.sdiff_subset

theorem disjoint_kodairaIII_IIIstar {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Disjoint (kodairaIII F G) (kodairaIIIstar F G) :=
  disjoint_of_cut_F F G (a₂ := 3) (b₂ := 5) (c := 2) (by decide) Set.sdiff_subset

theorem disjoint_kodairaIII_IIstar {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Disjoint (kodairaIII F G) (kodairaIIstar F G) :=
  disjoint_of_cut_F F G (a₂ := 4) (b₂ := 5) (c := 2) (by decide) Set.sdiff_subset

theorem disjoint_kodairaIV_I0star {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Disjoint (kodairaIV F G) (kodairaI0star F G) :=
  disjoint_of_cut_G F G (a₂ := 2) (b₂ := 3) (c := 3) (le_refl 3) Set.sdiff_subset

theorem disjoint_kodairaIV_IVstar {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Disjoint (kodairaIV F G) (kodairaIVstar F G) :=
  disjoint_of_cut_G F G (a₂ := 3) (b₂ := 4) (c := 3) (by decide) Set.sdiff_subset

theorem disjoint_kodairaIV_IIIstar {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Disjoint (kodairaIV F G) (kodairaIIIstar F G) :=
  disjoint_of_cut_G F G (a₂ := 3) (b₂ := 5) (c := 3) (by decide) Set.sdiff_subset

theorem disjoint_kodairaIV_IIstar {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Disjoint (kodairaIV F G) (kodairaIIstar F G) :=
  disjoint_of_cut_G F G (a₂ := 4) (b₂ := 5) (c := 3) (by decide) Set.sdiff_subset

theorem disjoint_kodairaI0star_IVstar {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Disjoint (kodairaI0star F G) (kodairaIVstar F G) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  exact hx1.2 (subset_kodairaWorseI0star_three_four F G hx2.1)

theorem disjoint_kodairaI0star_IIIstar {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Disjoint (kodairaI0star F G) (kodairaIIIstar F G) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  exact hx1.2 (subset_kodairaWorseI0star_three_five F G hx2.1)

theorem disjoint_kodairaI0star_IIstar {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Disjoint (kodairaI0star F G) (kodairaIIstar F G) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  exact hx1.2 (subset_kodairaWorseI0star_four_five F G hx2.1)

theorem disjoint_kodairaIVstar_IIIstar {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Disjoint (kodairaIVstar F G) (kodairaIIIstar F G) :=
  disjoint_of_cut_G F G (a₂ := 3) (b₂ := 5) (c := 5) (le_refl 5) Set.sdiff_subset

theorem disjoint_kodairaIVstar_IIstar {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Disjoint (kodairaIVstar F G) (kodairaIIstar F G) :=
  disjoint_of_cut_G F G (a₂ := 4) (b₂ := 5) (c := 5) (le_refl 5) Set.sdiff_subset

theorem disjoint_kodairaIIIstar_IIstar {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Disjoint (kodairaIIIstar F G) (kodairaIIstar F G) :=
  disjoint_of_cut_F F G (a₂ := 4) (b₂ := 5) (c := 4) (le_refl 4) Set.sdiff_subset

/-! ### Exhaustion and the exact residual -/

/-- **Exhaustion of the shallow region**: the three shallow strata `II`, `III`, `IV` together with
the `(2, 3)` depth locus exhaust the whole `(1, 1)` depth locus. -/
theorem kodaira_exhaustion {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    depthProjLocus F G 1 1 =
      kodairaII F G ∪ kodairaIII F G ∪ kodairaIV F G ∪ depthProjLocus F G 2 3 := by
  ext x
  constructor
  · intro hx
    have hP1 : x ∈ multProjLocus F 1 := depthProjLocus_subset_F F G 1 1 hx
    have hQ1 : x ∈ multProjLocus G 1 := depthProjLocus_subset_G F G 1 1 hx
    by_cases hQ2 : x ∈ multProjLocus G 2
    · by_cases hP2 : x ∈ multProjLocus F 2
      · by_cases hQ3 : x ∈ multProjLocus G 3
        · exact Or.inr (by
            rw [depthProjLocus_eq_inter]
            exact ⟨hP2, hQ3⟩)
        · exact Or.inl (Or.inr ⟨by
            rw [depthProjLocus_eq_inter]
            exact ⟨hP2, hQ2⟩, hQ3⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨by
          rw [depthProjLocus_eq_inter]
          exact ⟨hP1, hQ2⟩, hP2⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨by
        rw [depthProjLocus_eq_inter]
        exact ⟨hP1, hQ1⟩, hQ2⟩))
  · rintro (((h1 | h2) | h3) | h4)
    · exact h1.1
    · exact depthProjLocus_anti F G (a₁ := 1) (b₁ := 1) (a₂ := 1) (b₂ := 2)
        (by decide) (by decide) h2.1
    · exact depthProjLocus_anti F G (a₁ := 1) (b₁ := 1) (a₂ := 2) (b₂ := 2)
        (by decide) (by decide) h3.1
    · exact depthProjLocus_anti F G (a₁ := 1) (b₁ := 1) (a₂ := 2) (b₂ := 3)
        (by decide) (by decide) h4

/-- **The shallow strata are exactly the enlargement region**:
`kodairaII ∪ kodairaIII ∪ kodairaIV = depthProjLocus F G 1 1 \ depthProjLocus F G 2 3`. -/
theorem kodaira_shallow_union_eq_diff {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    kodairaII F G ∪ kodairaIII F G ∪ kodairaIV F G =
      depthProjLocus F G 1 1 \ depthProjLocus F G 2 3 := by
  ext x
  constructor
  · rintro ((h1 | h2) | h3)
    · refine ⟨h1.1, fun hmem => h1.2 ?_⟩
      exact multProjLocus_anti G (r₁ := 2) (r₂ := 3) (by decide)
        (depthProjLocus_subset_G F G 2 3 hmem)
    · refine ⟨depthProjLocus_anti F G (a₁ := 1) (b₁ := 1) (a₂ := 1) (b₂ := 2)
        (by decide) (by decide) h2.1, fun hmem => h2.2 ?_⟩
      exact depthProjLocus_subset_F F G 2 3 hmem
    · refine ⟨depthProjLocus_anti F G (a₁ := 1) (b₁ := 1) (a₂ := 2) (b₂ := 2)
        (by decide) (by decide) h3.1, fun hmem => h3.2 ?_⟩
      exact depthProjLocus_subset_G F G 2 3 hmem
  · rintro ⟨hx, hxnot⟩
    rw [kodaira_exhaustion F G] at hx
    rcases hx with ((h1 | h2) | h3) | h4
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3
    · exact absurd h4 hxnot

/-- **The residual inside `depthProjLocus F G 2 3`**: after removing the four deep strata
`I₀*`, `IV*`, `III*`, `II*`, what remains lies entirely in the `Δ`-depth `≥ 7` locus together with
the `(4, 6)` non-minimal locus. This is the exact reduction for the types `I_n` (`n ≥ 1`) and
`I_n*` (`n ≥ 1`), which need `π ∤ b₂ = a₁² + 4 a₂` and hence are invisible to the short normal
form. -/
theorem kodaira_residual_subset {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    depthProjLocus F G 2 3 \
        (kodairaI0star F G ∪ kodairaIVstar F G ∪ kodairaIIIstar F G ∪ kodairaIIstar F G) ⊆
      multProjLocus (shortDelta F G) 7 ∪ depthProjLocus F G 4 6 := by
  rintro x ⟨hx, hxcut⟩
  have hxI0 : x ∉ kodairaI0star F G := fun h => hxcut (Or.inl (Or.inl (Or.inl h)))
  have hxIVs : x ∉ kodairaIVstar F G := fun h => hxcut (Or.inl (Or.inl (Or.inr h)))
  have hxIIIs : x ∉ kodairaIIIstar F G := fun h => hxcut (Or.inl (Or.inr h))
  have hxIIs : x ∉ kodairaIIstar F G := fun h => hxcut (Or.inr h)
  have hW : x ∈ kodairaWorseI0star F G := by
    by_contra hcon
    exact hxI0 ⟨hx, hcon⟩
  rcases hW with ((hΔ | h34) | h35) | h45
  · exact Or.inl hΔ
  · by_cases h5 : x ∈ multProjLocus G 5
    · have h35' : x ∈ depthProjLocus F G 3 5 := by
        rw [depthProjLocus_eq_inter] at h34 ⊢
        exact ⟨h34.1, h5⟩
      by_cases h4 : x ∈ multProjLocus F 4
      · by_cases h6 : x ∈ multProjLocus G 6
        · exact Or.inr (by
            rw [depthProjLocus_eq_inter]
            exact ⟨h4, h6⟩)
        · exact absurd ⟨by
            rw [depthProjLocus_eq_inter]
            exact ⟨h4, h5⟩, h6⟩ hxIIs
      · exact absurd ⟨h35', h4⟩ hxIIIs
    · exact absurd ⟨h34, h5⟩ hxIVs
  · by_cases h4 : x ∈ multProjLocus F 4
    · by_cases h6 : x ∈ multProjLocus G 6
      · exact Or.inr (by
          rw [depthProjLocus_eq_inter]
          exact ⟨h4, h6⟩)
      · have hQ5 : x ∈ multProjLocus G 5 := depthProjLocus_subset_G F G 3 5 h35
        exact absurd ⟨by
          rw [depthProjLocus_eq_inter]
          exact ⟨h4, hQ5⟩, h6⟩ hxIIs
    · exact absurd ⟨h35, h4⟩ hxIIIs
  · by_cases h6 : x ∈ multProjLocus G 6
    · exact Or.inr (by
        rw [depthProjLocus_eq_inter]
        exact ⟨depthProjLocus_subset_F F G 4 5 h45, h6⟩)
    · exact absurd ⟨h45, h6⟩ hxIIs

/-! ## 4. The enlarged open locus `Uslc` and the collapse of the closed envelopes -/

/-- **`Uslc`**: the Zariski-open locus of base points `p ∈ Spec R` over which no fibre point of the
short Weierstrass family `y² = x³ + F x + G` reaches depth `(2, 3)`, i.e. every fibre point has
`ord_b(F) ≤ 1` or `ord_b(G) ≤ 2`. Such a fibre point carries one of the five shallow types
`I₀`, `I₁`, `II`, `III`, `IV`. -/
def uslc {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    (Spec (CommRingCat.of R)).Opens :=
  depthBaseOpens F G 2 3

/-- `Uslc` is Zariski-open in `Spec R`. -/
theorem uslc_isOpen {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    IsOpen (uslc F G : Set (Spec (CommRingCat.of R))) :=
  depthBaseOpens_isOpen F G 2 3

/-- **`Uslc ≤ minOpens46`**: the `(2, 3)`-shallow locus is contained in the `(4, 6)`-minimal
locus. -/
theorem uslc_le_minOpens46 {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    uslc F G ≤ minOpens46 F G := by
  unfold uslc
  rw [minOpens46_eq_depthBaseOpens]
  exact depthBaseOpens_mono F G (a₁ := 2) (b₁ := 3) (a₂ := 4) (b₂ := 6)
    (by decide) (by decide)

/-- **`Uslc` contains the `I₀ ∪ I₁` locus**: the `(1, 1)`-shallow locus is contained in `Uslc`. -/
theorem depthBaseOpens_one_one_le_uslc {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    depthBaseOpens F G 1 1 ≤ uslc F G :=
  depthBaseOpens_mono F G (a₁ := 1) (b₁ := 1) (a₂ := 2) (b₂ := 3)
    (by decide) (by decide)

/-- **Literal A3 base-change closure for `Uslc`**. -/
theorem uslc_baseChange_closed {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R)
    {S T : Scheme.{u}} (g : T ⟶ S) (x : S ⟶ Spec (CommRingCat.of R))
    (hx : ∃ y : S ⟶ (uslc F G).toScheme, y ≫ (uslc F G).ι = x) :
    ∃ y : T ⟶ (uslc F G).toScheme, y ≫ (uslc F G).ι = g ≫ x :=
  openSubfunctor_baseChange_closed (uslc F G) g x hx

/-- **Exact base-change law for `Uslc`**. -/
theorem uslc_preimage_eq {R S : Type u} [CommRing R] [CommRing S] {m : ℕ}
    (φ : R →+* S) (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R)
    {d₁ d₂ : ℕ} (hF : F.IsHomogeneous d₁) (hG : G.IsHomogeneous d₂) :
    Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ uslc F G =
      uslc (MvPolynomial.map φ F) (MvPolynomial.map φ G) :=
  depthBaseOpens_preimage_eq φ F G 2 3 hF hG

/-- The seven depth pairs of §3, indexed by `Fin 7`: `(1,1)`, `(1,2)`, `(2,2)`, `(2,3)`, `(3,4)`,
`(3,5)`, `(4,5)`. -/
def kodairaBadPair : Fin 7 → ℕ × ℕ
  | 0 => (1, 1)
  | 1 => (1, 2)
  | 2 => (2, 2)
  | 3 => (2, 3)
  | 4 => (3, 4)
  | 5 => (3, 5)
  | 6 => (4, 5)

/-- **Collapse of the closed envelopes (honest correction)**: any family of closed "at least `T`"
depth envelopes whose depth pairs all dominate `(1, 1)` and which contains `(1, 1)` itself has
union equal to `depthBaseClosed F G 1 1`. -/
theorem iUnion_depthBaseClosed_eq_one_one {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) {ι : Type*} {p : ι → ℕ × ℕ} (i₀ : ι)
    (hp₀ : p i₀ = (1, 1)) (ha : ∀ i, 1 ≤ (p i).1) (hb : ∀ i, 1 ≤ (p i).2) :
    (⋃ i, depthBaseClosed F G (p i).1 (p i).2) = depthBaseClosed F G 1 1 := by
  refine le_antisymm (Set.iUnion_subset fun i => depthBaseClosed_anti F G (ha i) (hb i)) ?_
  rintro x hx
  have h1 : (p i₀).1 = 1 := congrArg Prod.fst hp₀
  have h2 : (p i₀).2 = 1 := congrArg Prod.snd hp₀
  have hx' : x ∈ depthBaseClosed F G (p i₀).1 (p i₀).2 := by
    rw [h1, h2]
    exact hx
  exact Set.mem_iUnion_of_mem i₀ hx'

/-- **The union of the seven closed "at least `T`" depth envelopes is `depthBaseClosed F G 1 1`**
(not a new locus). -/
theorem depthBaseClosed_iUnion_bad_eq {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    (⋃ i : Fin 7, depthBaseClosed F G (kodairaBadPair i).1 (kodairaBadPair i).2) =
      depthBaseClosed F G 1 1 :=
  iUnion_depthBaseClosed_eq_one_one F G (p := kodairaBadPair) 0 rfl
    (fun i => by fin_cases i <;> simp only [kodairaBadPair] <;> decide)
    (fun i => by fin_cases i <;> simp only [kodairaBadPair] <;> decide)

/-- **Consequence (the honest form of `⋂_T (bad_T)ᶜ`)**: the intersection of the open complements
of the seven closed envelopes is the `I₀ ∪ I₁` locus, not a strictly larger one. -/
theorem iInter_compl_depthBaseClosed_eq {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    (⋂ i : Fin 7, (depthBaseClosed F G (kodairaBadPair i).1 (kodairaBadPair i).2 :
        Set (Spec (CommRingCat.of R)))ᶜ) =
      (depthBaseOpens F G 1 1 : Set (Spec (CommRingCat.of R))) := by
  rw [← Set.compl_iUnion, depthBaseClosed_iUnion_bad_eq, depthBaseOpens_eq_compl]

/-! ## 5. Strictness witnesses -/

/-- If a multiplicity generating set contains the unit `1`, the incidence locus is empty (a
homogeneous prime ideal cannot contain `1`). -/
theorem multProjLocus_eq_empty_of_one_mem {R : Type u} [CommRing R] {m : ℕ}
    (F : MvPolynomial (ULift.{u} (Fin (m + 1))) R) {r : ℕ}
    (h : (1 : MvPolynomial (ULift.{u} (Fin (m + 1))) R) ∈ multProjSet F r) :
    multProjLocus F r = ∅ := by
  ext b
  rw [Set.mem_empty_iff_false, iff_false]
  intro hb
  have hsub : multProjSet F r ⊆ b.asHomogeneousIdeal := hb
  have hmem : (1 : MvPolynomial (ULift.{u} (Fin (m + 1))) R) ∈ b.asHomogeneousIdeal.toIdeal :=
    hsub h
  exact b.isPrime.ne_top ((Ideal.eq_top_iff_one b.asHomogeneousIdeal.toIdeal).mpr hmem)

/-- `depthProjLocus F G a b = ∅` as soon as the `F`-generating set contains `1`. -/
theorem depthProjLocus_eq_empty_of_one_mem_F {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) {a b : ℕ}
    (h : (1 : MvPolynomial (ULift.{u} (Fin (m + 1))) R) ∈ multProjSet F a) :
    depthProjLocus F G a b = ∅ := by
  rw [depthProjLocus_eq_inter, multProjLocus_eq_empty_of_one_mem F h, Set.empty_inter]

/-- `depthProjLocus F G a b = ∅` as soon as the `G`-generating set contains `1`. -/
theorem depthProjLocus_eq_empty_of_one_mem_G {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) {a b : ℕ}
    (h : (1 : MvPolynomial (ULift.{u} (Fin (m + 1))) R) ∈ multProjSet G b) :
    depthProjLocus F G a b = ∅ := by
  rw [depthProjLocus_eq_inter, multProjLocus_eq_empty_of_one_mem G h, Set.inter_empty]

/-- `depthProjLocus F G a b = ∅` implies `depthBaseClosed F G a b = ∅`. -/
theorem depthBaseClosed_eq_empty_of_depthProjLocus_eq_empty {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) {a b : ℕ}
    (h : depthProjLocus F G a b = ∅) : depthBaseClosed F G a b = ∅ := by
  rw [depthBaseClosed, h, Set.image_empty]

/-- `depthBaseOpens F G a b = ⊤` whenever `depthBaseClosed F G a b = ∅`. -/
theorem depthBaseOpens_eq_top_of_eq_empty {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) {a b : ℕ}
    (h : depthBaseClosed F G a b = ∅) : depthBaseOpens F G a b = ⊤ := by
  apply TopologicalSpace.Opens.ext
  rw [TopologicalSpace.Opens.coe_top]
  change (depthBaseClosed F G a b)ᶜ = (Set.univ : Set (Spec (CommRingCat.of R)))
  rw [h]
  simp

/-- **A point of `ℙ¹_k` in `multProjLocus F r` from an `X p1S`-divisibility**: for a homogeneous
binary form `F` of degree `d` over a field `k`, if `X p1S ^ r ∣ F` then the origin `[0 : 1]` lies
in `multProjLocus F r`. -/
theorem p1Origin_mem_multProjLocus_of_dvd {k : Type u} [Field k] {F : MvPolynomial P1Coord.{u} k}
    {d : ℕ} (hF : F.IsHomogeneous d) {r : ℕ} (hdvd : MvPolynomial.X p1S.{u} ^ r ∣ F) :
    p1Origin k ∈ multProjLocus F r := by
  change multProjSet F r ⊆ (p1Origin k).asHomogeneousIdeal
  rintro q ⟨α, hα, rfl⟩
  have hL : (MvPolynomial.C (1 : k) * MvPolynomial.X p1S.{u} -
      MvPolynomial.C (0 : k) * MvPolynomial.X p1T.{u}) ^ r ∣ F := by
    simpa only [map_one, one_mul, map_zero, zero_mul, sub_zero] using hdvd
  have hall := (homogeneous_dvd_pow_iff_mvHasseDeriv_zero (s₀ := (0 : k)) (t₀ := (1 : k)) hF
    (Or.inr one_ne_zero) r).mpr hL
  obtain ⟨_, he⟩ := mvHasseDeriv_exists_isHomogeneous α hF
  refine (projPointOfTuple_mem_iff_of_isHomogeneous (RingHom.id k)
    (fun i : P1Coord.{u} => if i = p1S.{u} then (0 : k) else 1) p1T.{u}
    (by
      show (if (p1T.{u} : P1Coord.{u}) = p1S.{u} then (0 : k) else 1) ≠ 0
      rw [if_neg p1S_ne_p1T.{u}.symm]
      exact one_ne_zero) he).mpr ?_
  simpa only [MvPolynomial.eval₂_id] using hall α hα

/-- The shallow witness pair `(s, s t)` over any commutative ring. -/
def shallowF (k : Type u) [CommRing k] : MvPolynomial P1Coord.{u} k :=
  MvPolynomial.X p1S.{u}

/-- The shallow witness pair `(s, s t)` over any commutative ring. -/
def shallowG (k : Type u) [CommRing k] : MvPolynomial P1Coord.{u} k :=
  MvPolynomial.X p1S.{u} * MvPolynomial.X p1T.{u}

theorem shallowF_isHomogeneous (k : Type u) [CommRing k] :
    (shallowF k).IsHomogeneous 1 := by
  have h := MvPolynomial.isHomogeneous_X (R := k) p1S.{u}
  simpa [shallowF] using h

theorem shallowG_isHomogeneous (k : Type u) [CommRing k] :
    (shallowG k).IsHomogeneous 2 := by
  have h := (MvPolynomial.isHomogeneous_X (R := k) p1S.{u}).mul
    (MvPolynomial.isHomogeneous_X (R := k) p1T.{u})
  simpa [shallowG] using h

/-- `1 ∈ multProjSet (shallowF k) 2`: the order-`1` Hasse derivative of `s` is `1`. -/
theorem one_mem_multProjSet_shallowF (k : Type u) [CommRing k] :
    (1 : MvPolynomial P1Coord.{u} k) ∈ multProjSet (shallowF k) 2 := by
  refine ⟨Finsupp.single p1S.{u} 1, ?_, ?_⟩
  · rw [Finsupp.degree_single]
    decide
  · rw [mvHasseDeriv_of_eq_degree (shallowF_isHomogeneous k)
      (Finsupp.degree_single p1S.{u} 1)]
    unfold shallowF
    rw [MvPolynomial.coeff_X, if_pos rfl, MvPolynomial.C_1]

/-- **`depthProjLocus (shallowF k) (shallowG k) 2 3 = ∅`**: no fibre point of the pair `(s, s t)`
reaches depth `(2, 3)`. -/
theorem depthProjLocus_shallow_two_three_eq_empty (k : Type u) [CommRing k] :
    depthProjLocus (shallowF k) (shallowG k) 2 3 = ∅ :=
  depthProjLocus_eq_empty_of_one_mem_F _ _ (one_mem_multProjSet_shallowF k)

/-- **Strictness at the shallow end**: `depthBaseOpens (shallowF k) (shallowG k) 1 1 <
uslc (shallowF k) (shallowG k)` over any field — the origin `[0 : 1]` has depth pair `(1, 1)`
(type `II`) while no fibre point reaches `(2, 3)`. -/
theorem depthBaseOpens_one_one_lt_uslc (k : Type u) [Field k] :
    depthBaseOpens (shallowF k) (shallowG k) 1 1 < uslc (shallowF k) (shallowG k) := by
  refine lt_of_le_of_ne (depthBaseOpens_one_one_le_uslc _ _) ?_
  intro heq
  have htop : uslc (shallowF k) (shallowG k) = ⊤ :=
    depthBaseOpens_eq_top_of_eq_empty _ _
      (depthBaseClosed_eq_empty_of_depthProjLocus_eq_empty _ _
        (depthProjLocus_shallow_two_three_eq_empty k))
  have hmem : p1Origin k ∈ depthProjLocus (shallowF k) (shallowG k) 1 1 := by
    rw [depthProjLocus_eq_inter]
    refine ⟨p1Origin_mem_multProjLocus_of_dvd (shallowF_isHomogeneous k) ?_,
      p1Origin_mem_multProjLocus_of_dvd (shallowG_isHomogeneous k) ?_⟩
    · show MvPolynomial.X p1S.{u} ^ 1 ∣ shallowF k
      rw [pow_one]
      exact dvd_refl _
    · show MvPolynomial.X p1S.{u} ^ 1 ∣ shallowG k
      rw [pow_one]
      exact dvd_mul_right _ _
  have hq : ProjectiveSpace.toSpec k P1Coord.{u} (p1Origin k) ∈
      (uslc (shallowF k) (shallowG k) : Set (Spec (CommRingCat.of k))) := by
    rw [htop, TopologicalSpace.Opens.coe_top]
    exact Set.mem_univ _
  rw [← heq, depthBaseOpens_eq_compl] at hq
  exact hq ⟨p1Origin k, hmem, rfl⟩

/-! ### The `(4, 5)`-graded strictness witness for `Uslc < minOpens46` -/

/-- `s² t²` over any commutative ring. -/
def witnessF (k : Type u) [CommRing k] : MvPolynomial P1Coord.{u} k :=
  MvPolynomial.X p1S.{u} ^ 2 * MvPolynomial.X p1T.{u} ^ 2

/-- `s³ t²` over any commutative ring (degree `5`; see the module docstring for why the witness is
not `(4, 6)`-graded). -/
def witnessG (k : Type u) [CommRing k] : MvPolynomial P1Coord.{u} k :=
  MvPolynomial.X p1S.{u} ^ 3 * MvPolynomial.X p1T.{u} ^ 2

theorem witnessF_isHomogeneous (k : Type u) [CommRing k] :
    (witnessF k).IsHomogeneous 4 := by
  have h := (MvPolynomial.isHomogeneous_X_pow (R := k) p1S.{u} 2).mul
    (MvPolynomial.isHomogeneous_X_pow (R := k) p1T.{u} 2)
  simpa [witnessF] using h

theorem witnessG_isHomogeneous (k : Type u) [CommRing k] :
    (witnessG k).IsHomogeneous 5 := by
  have h := (MvPolynomial.isHomogeneous_X_pow (R := k) p1S.{u} 3).mul
    (MvPolynomial.isHomogeneous_X_pow (R := k) p1T.{u} 2)
  simpa [witnessG] using h

/-- The coefficient of the monomial `s³ t²` inside `witnessG k` is `1`. -/
theorem witnessG_coeff (k : Type u) [CommRing k] :
    (witnessG k).coeff (Finsupp.single p1S.{u} 3 + Finsupp.single p1T.{u} 2) = 1 := by
  unfold witnessG
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial, if_pos rfl, mul_one]

/-- `1 ∈ multProjSet (witnessG k) 6`: a degree-`5` form has a constant Hasse derivative of order
`5 < 6`. -/
theorem one_mem_multProjSet_witnessG (k : Type u) [CommRing k] :
    (1 : MvPolynomial P1Coord.{u} k) ∈ multProjSet (witnessG k) 6 := by
  refine ⟨Finsupp.single p1S.{u} 3 + Finsupp.single p1T.{u} 2, ?_, ?_⟩
  · rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
    decide
  · rw [mvHasseDeriv_of_eq_degree (witnessG_isHomogeneous k) (by
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single]),
      witnessG_coeff, MvPolynomial.C_1]

/-- **`depthBaseClosed (witnessF k) (witnessG k) 4 6 = ∅`**. -/
theorem depthBaseClosed_witness_eq_empty (k : Type u) [CommRing k] :
    depthBaseClosed (witnessF k) (witnessG k) 4 6 = ∅ :=
  depthBaseClosed_eq_empty_of_depthProjLocus_eq_empty _ _
    (depthProjLocus_eq_empty_of_one_mem_G _ _ (one_mem_multProjSet_witnessG k))

/-- `[0 : 1] ∈ depthProjLocus (witnessF k) (witnessG k) 2 3`. -/
theorem p1Origin_mem_depthProjLocus_witness (k : Type u) [Field k] :
    p1Origin k ∈ depthProjLocus (witnessF k) (witnessG k) 2 3 := by
  rw [depthProjLocus_eq_inter]
  refine ⟨p1Origin_mem_multProjLocus_of_dvd (witnessF_isHomogeneous k) ?_,
    p1Origin_mem_multProjLocus_of_dvd (witnessG_isHomogeneous k) ?_⟩
  · show MvPolynomial.X p1S.{u} ^ 2 ∣ witnessF k
    exact ⟨MvPolynomial.X p1T.{u} ^ 2, rfl⟩
  · show MvPolynomial.X p1S.{u} ^ 3 ∣ witnessG k
    exact ⟨MvPolynomial.X p1T.{u} ^ 2, rfl⟩

/-- **Strictness at the deep end**: `uslc (witnessF k) (witnessG k) < minOpens46 (witnessF k)
(witnessG k)` over any field — the origin `[0 : 1]` lies in `depthProjLocus 2 3`, while
`(4, 6)`-minimality is automatic (a degree-`5` form has a unit Hasse derivative of order `< 6`). -/
theorem uslc_lt_minOpens46 (k : Type u) [Field k] :
    uslc (witnessF k) (witnessG k) <
      minOpens46 (witnessF k) (witnessG k) := by
  refine lt_of_le_of_ne (uslc_le_minOpens46 _ _) ?_
  intro heq
  have hmem : p1Origin k ∈ depthProjLocus (witnessF k) (witnessG k) 2 3 :=
    p1Origin_mem_depthProjLocus_witness k
  have hq : ProjectiveSpace.toSpec k P1Coord.{u} (p1Origin k) ∈
      (minOpens46 (witnessF k) (witnessG k) : Set (Spec (CommRingCat.of k))) := by
    rw [minOpens46_eq_depthBaseOpens, depthBaseOpens_eq_compl, depthBaseClosed_witness_eq_empty k]
    simp
  rw [← heq] at hq
  unfold uslc at hq
  rw [depthBaseOpens_eq_compl] at hq
  exact hq ⟨p1Origin k, hmem, rfl⟩

end BirkarProblem6.Rules.KodairaStrata

end
