import BirkarProblem6.Rules.WeierstrassMultStratification

/-!
# A3 open-locus extension: the `A3OpenLocus` contract, a `ℙ^m`-universal `(4n, 6n)` lift, and the
restricted ↔ literal quantifier equivalence

This module implements **Part A** of the A3-loci extension on top of
`BirkarProblem6/Rules/WeierstrassFamilySlcAndLiteralA3.lean` (literal A3 on `minOpens46`) and
`BirkarProblem6/Rules/WeierstrassMultStratification.lean` (characteristic-free multiplicity loci
`multBaseOpens F r` over arbitrary `CommRing R` and arbitrary `ℙ^m`).

## 1. `A1` — unifying the `(4, 6)` loci with the multiplicity stratification

`nonMinimalProjSet46 F G = multProjSet F 4 ∪ multProjSet G 6` holds **definitionally**
(`nonMinimalProjSet46_eq_union`). Because `ProjectiveSpectrum.zeroLocus` reverses unions of
polynomial sets into **intersections** of loci (`ProjectiveSpectrum.zeroLocus_union`), the
`(4, 6)` incidence locus is

  `nonMinimalProjLocus46 F G = multProjLocus F 4 ∩ multProjLocus G 6`
  (`nonMinimalProjLocus46_eq_inter`),

so projecting along the proper map `ℙ^m_R ⟶ Spec R` gives only an **inclusion**

  `nonMinimalBaseSet46 F G ⊆ multBaseClosed F 4 ∩ multBaseClosed G 6`
  (`nonMinimalBaseSet46_subset_inter`), hence
  `multBaseOpens F 4 ⊓ multBaseOpens G 6 ≤ minOpens46 F G`
  (`multBaseOpens_inf_le_minOpens46`, and the stronger one-factor forms
  `multBaseOpens_le_minOpens46_left` / `_right`).

**Warning (correction of a natural conjecture).** The inclusion is *strict in general*:
`minOpens46` tests the **simultaneous** `(4, 6)` condition at **one** point of the fibre, whereas
`multBaseOpens F 4 ⊓ multBaseOpens G 6` allows the `mult ≥ 4` point of `F` and the `mult ≥ 6` point
of `G` to be two *different* points of the fibre. The pair `(F, G) = (s⁴, t⁶)` over a field witnesses
strictness: `minOpens46 (s⁴) (t⁶) = ⊤` (`minOpens46_s4_t6_eq_top`) while
`multBaseOpens (s⁴) 4 ≠ ⊤` (`multBaseOpens_s4_ne_top`, witnessed by `[0 : 1] ∈ ℙ¹_k`,
`p1Origin_mem_multProjLocus_s4`). Hence the equality
`minOpens46 F G = multBaseOpens F 4 ⊓ multBaseOpens G 6` is **false**; only the inclusion and its
strictness are proved (`minOpens46_ne_inf_multBaseOpens`).

## 2. `A2` — one contract: `A3OpenLocus` / `A3ProjectedOpenLocus`

`A3OpenLocus R` bundles a Zariski-open locus in `Spec R` together with the closed "bad" locus it
complements; `A3ProjectedOpenLocus R` extends it by the genuine projection data (total space
`total`, closed map `π : total ⟶ Spec R`, closed incidence locus `incidence`, and
`baseSet = π '' incidence`). Closedness of the bad locus is then a *theorem*
(`A3ProjectedOpenLocus.isClosed_baseSet_via_proper`), not an extra input.

Instances: `a3MinOpens46` (`minOpens46`, carrier `ℙ^m_R`), `a3MultBaseOpens`
(`multBaseOpens F r`, carrier `ℙ^m_R`), `a3DiscriminantOpens` (`D(Δ) ⊆ Spec R[f, g]`),
`a3SmoothOrNodalOpens` (`D(f) ∪ D(g) ⊆ Spec R[f, g]`), the intersection `A3OpenLocus.inf`, and the
order chain (`Le`, `inf_le_left_inf`, `inf_le_right_inf`, `le_inf_inf`, `mem_mono`).

## 3. `A3` — a `ℙ^m`-universal `(4n, 6n)` lift

`coeffRing46Pm R n m = R[c_α : |α| = 4n][c_β : |β| = 6n]` (one coefficient variable per monomial of
degree `4n`, resp. `6n`, in `m + 1` variables — the degree-`d` multi-index type `MonomDeg m d` is
finite by `Finsupp.finite_of_degree_eq`), `univFormFPm` / `univFormGPm`, the universal open
`univMinOpens46Pm R n m` and its exact base-change law `univMinOpens46Pm_preimage_eq`. This
generalizes `coeffRing46P1` / `univMinOpens46P1` (the `m = 1` binary-form case) to arbitrary
`m ≥ 1` and arbitrary `CommRing R`, characteristic-free.

## 4. `A4` — restricted ↔ literal equivalence

`LiteralA3 Q` says membership in `Q` survives every base change `g : T ⟶ S`; `RestrictedA3 P Q`
says it survives those base changes for which the base-changed family stays in the source class `P`
(the paper's `𝔉`). `literalA3_iff_restrictedA3` proves

  **`LiteralA3 Q ↔ RestrictedA3 P Q` whenever `Q ⊆ P` and `P` is base-change closed,

which is the formal content of `paper30b/sec1.tex` `thm:A3` + `rem:restricted`. For open
subfunctors `Q = A3Mem U ⊆ P = A3Mem V` the hypothesis is discharged by
`a3Mem_baseChange_closed`: every open subfunctor is base-change closed.

## 5. `A5` — the homogeneity side condition of `minOpens46_preimage_eq`

The forward inclusion `minOpens46_preimage_le` is unconditional (a pure `ProjectiveSpace.map`
push-forward). The reverse inclusion genuinely uses homogeneity of `F` and `G`, and only through
`mvHasseDeriv_exists_isHomogeneous`. What is added here:

* `minOpens46_preimage_eq_of_exists_homogeneous`: only the *existence* of homogeneous degrees matters
  (the degrees `d₁`, `d₂` themselves are irrelevant);
* `map_homogeneousComponent`: `MvPolynomial.map` commutes with homogeneous components (the ingredient
  needed to weaken the hypothesis further, to "every relevant Hasse derivative is homogeneous");
* `eval₂_eq_zero_of_mem_projPointOfTuple`: the direction of
  `projPointOfTuple_mem_iff_of_isHomogeneous` that needs **no** homogeneity;
* `eval₂_nonHomogPoly_eq_zero` / `nonHomogPoly_not_mem_p1One`: an explicit **obstruction** showing
  that the converse direction cannot hold without homogeneity — over `ℚ` the non-homogeneous
  `s - s²` vanishes at `[1 : 1] ∈ ℙ¹_ℚ` but is not in the homogeneous prime ideal of the point.

## Honest boundaries (NOT claimed here)

* `minOpens46 F G = multBaseOpens F 4 ⊓ multBaseOpens G 6` is **false** — only the inclusion and its
  strictness are proved (see `## 1`).
* The `kltOpens` field of `OpenKltMinLocus` remains an **input**: there is still no family-level
  `IsSlc` / `IsKlt` in the repository (the vendored `Vendor/LogPairs.lean` `IsKlt` is per-variety over
  a field and conditional on `HasModelCalculus`, a class with no instance), and no openness theorem
  for klt/lc/slc loci in families (Kollár *Families of Varieties of General Type*, Thm 4.7) is
  formalized.
* The two failure instances of `rem:restricted` — (i) klt not being specialization-closed, and
  (ii) the codim-2 obstruction `g_m = s⁵t⁵(s + tᵐ)` over `Spec ℚ[s, t]` — are **not** formalized
  here; only the *locus-level* statement `nonMinimalBaseSet46` / `minOpens46` (which already
  detects (ii) at every base point, not just height one) is available.
* No feeding of `minOpens46` / `multBaseOpens` into the divisor rule chain
  (`PseudoFunctorialDivisorRule.assign_baseChange`, whose base-change quantifier is *already*
  literal over all scheme morphisms) is claimed: only the membership (`smmObj`, axiom A1) is
  restricted there, and that restriction is not changed by this module.
* Flatness of the glued family `X_{f,g} → B` over a general base, scheme-level `slc`/`klt`,
  Kodaira strata for the eight types beyond `I₀ ∪ I₁`, and `Pic(X_{f,g}) →+ ℤ²` surjectivity are
  untouched.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace BirkarProblem6.Rules.A3Loci

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom
open BirkarProblem6.Core
open BirkarProblem6.StringTheory
open BirkarProblem6.Rules
open BirkarProblem6.Rules.MultStratification

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-! ## 1. `A1`: unifying the `(4, 6)` loci with the multiplicity stratification -/

/-- The generating set of the global `(4, 6)` non-minimality locus on `ℙ^m_R` is literally the union
of the two multiplicity generating sets `multProjSet F 4` and `multProjSet G 6`. -/
theorem nonMinimalProjSet46_eq_union {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    nonMinimalProjSet46 F G = multProjSet F 4 ∪ multProjSet G 6 :=
  rfl

/-- **`Z_{4,6} ⊆ ℙ^m_R` is the *intersection* of the two multiplicity loci** `{mult ≥ 4}` and
`{mult ≥ 6}`: `ProjectiveSpectrum.zeroLocus` reverses unions of polynomial sets into intersections. -/
theorem nonMinimalProjLocus46_eq_inter {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    nonMinimalProjLocus46 F G = multProjLocus F 4 ∩ multProjLocus G 6 := by
  unfold nonMinimalProjLocus46 multProjLocus
  rw [nonMinimalProjSet46_eq_union]
  exact ProjectiveSpectrum.zeroLocus_union _ _ _

/-- The projected `(4, 6)` bad locus is contained in the projected multiplicity-`≥ 4` locus. -/
theorem nonMinimalBaseSet46_subset_multBaseClosed_left {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    nonMinimalBaseSet46 F G ⊆ multBaseClosed F 4 := by
  rintro x ⟨b, hb, rfl⟩
  rw [nonMinimalProjLocus46_eq_inter] at hb
  exact ⟨b, Set.inter_subset_left hb, rfl⟩

/-- The projected `(4, 6)` bad locus is contained in the projected multiplicity-`≥ 6` locus. -/
theorem nonMinimalBaseSet46_subset_multBaseClosed_right {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    nonMinimalBaseSet46 F G ⊆ multBaseClosed G 6 := by
  rintro x ⟨b, hb, rfl⟩
  rw [nonMinimalProjLocus46_eq_inter] at hb
  exact ⟨b, Set.inter_subset_right hb, rfl⟩

/-- **Base-level inclusion**: the projected `(4, 6)` bad locus lies in the intersection of the two
projected multiplicity loci. (Strict in general, see
`exists_mem_multBaseClosed_s4_not_mem_nonMinimalBaseSet46`.) -/
theorem nonMinimalBaseSet46_subset_inter {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    nonMinimalBaseSet46 F G ⊆ multBaseClosed F 4 ∩ multBaseClosed G 6 :=
  Set.subset_inter (nonMinimalBaseSet46_subset_multBaseClosed_left F G)
    (nonMinimalBaseSet46_subset_multBaseClosed_right F G)

/-- **Open-level transfer (one factor)**: `(4, 6)` minimality implies `mult < 4` at every fibre
point, i.e. `multBaseOpens F 4 ≤ minOpens46 F G`. -/
theorem multBaseOpens_le_minOpens46_left {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    multBaseOpens F 4 ≤ minOpens46 F G :=
  fun _ hp hbad => hp (nonMinimalBaseSet46_subset_multBaseClosed_left F G hbad)

/-- **Open-level transfer (other factor)**: `multBaseOpens G 6 ≤ minOpens46 F G`. -/
theorem multBaseOpens_le_minOpens46_right {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    multBaseOpens G 6 ≤ minOpens46 F G :=
  fun _ hp hbad => hp (nonMinimalBaseSet46_subset_multBaseClosed_right F G hbad)

/-- **The transfer of the multiplicity filtration to the `(4, 6)` locus**:
`multBaseOpens F 4 ⊓ multBaseOpens G 6 ≤ minOpens46 F G`. This is an **inclusion, not an
equality** (see `minOpens46_ne_inf_multBaseOpens`). -/
theorem multBaseOpens_inf_le_minOpens46 {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    multBaseOpens F 4 ⊓ multBaseOpens G 6 ≤ minOpens46 F G :=
  le_trans inf_le_left (multBaseOpens_le_minOpens46_left F G)

/-- The point `[0 : 1] ∈ ℙ¹_k`, as a point of the projective spectrum over any field `k`. -/
def p1Origin (k : Type u) [Field k] : ProjectiveSpace k P1Coord.{u} :=
  projPointOfTuple (RingHom.id k) (fun i : P1Coord.{u} => if i = p1S.{u} then (0 : k) else 1)
    p1T.{u} (by
      show (if (p1T.{u} : P1Coord.{u}) = p1S.{u} then (0 : k) else 1) ≠ 0
      rw [if_neg p1S_ne_p1T.{u}.symm]
      exact one_ne_zero)

/-- `[0 : 1] ∈ ℙ¹_k` lies over the generic point `RingHom.ker (RingHom.id k) ∈ Spec k`. -/
theorem p1Origin_toSpec_asIdeal (k : Type u) [Field k] :
    (ProjectiveSpace.toSpec k P1Coord.{u} (p1Origin k)).asIdeal = RingHom.ker (RingHom.id k) :=
  projPointOfTuple_toSpec_asIdeal (RingHom.id k)
    (fun i : P1Coord.{u} => if i = p1S.{u} then (0 : k) else 1) p1T.{u}
    (by
      show (if (p1T.{u} : P1Coord.{u}) = p1S.{u} then (0 : k) else 1) ≠ 0
      rw [if_neg p1S_ne_p1T.{u}.symm]
      exact one_ne_zero)

/-- The explicit witness `[0 : 1] ∈ ℙ¹_k ∈ {mult(s⁴) ≥ 4}`, by the characteristic-free `ℙ¹`
multiplicity characterisation (`s⁴ ∣ s⁴`). -/
theorem p1Origin_mem_multProjLocus_s4 (k : Type u) [Field k] :
    p1Origin k ∈ multProjLocus (MvPolynomial.X p1S.{u} ^ 4 : MvPolynomial P1Coord.{u} k) 4 := by
  change multProjSet (MvPolynomial.X p1S.{u} ^ 4 : MvPolynomial P1Coord.{u} k) 4 ⊆
    (p1Origin k).asHomogeneousIdeal
  rintro q ⟨α, hα, rfl⟩
  unfold p1Origin
  have hF : (MvPolynomial.X p1S.{u} ^ 4 : MvPolynomial P1Coord.{u} k).IsHomogeneous 4 :=
    MvPolynomial.isHomogeneous_X_pow p1S.{u} 4
  obtain ⟨_, he⟩ := mvHasseDeriv_exists_isHomogeneous α hF
  have hdvd : (MvPolynomial.C (1 : k) * MvPolynomial.X p1S.{u} -
      MvPolynomial.C (0 : k) * MvPolynomial.X p1T.{u}) ^ 4 ∣
      (MvPolynomial.X p1S.{u} ^ 4 : MvPolynomial P1Coord.{u} k) := by
    simpa only [map_one, one_mul, map_zero, zero_mul, sub_zero] using
      dvd_refl (MvPolynomial.X p1S.{u} ^ 4 : MvPolynomial P1Coord.{u} k)
  have hall := (homogeneous_dvd_pow_iff_mvHasseDeriv_zero hF
    (Or.inr (one_ne_zero : (1 : k) ≠ 0)) 4).mpr hdvd
  refine (projPointOfTuple_mem_iff_of_isHomogeneous (RingHom.id k)
    (fun i : P1Coord.{u} => if i = p1S.{u} then (0 : k) else 1) p1T.{u}
    (by
      show (if (p1T.{u} : P1Coord.{u}) = p1S.{u} then (0 : k) else 1) ≠ 0
      rw [if_neg p1S_ne_p1T.{u}.symm]
      exact one_ne_zero) he).mpr ?_
  simpa only [MvPolynomial.eval₂_id] using hall α hα

/-- Over a field, the projected multiplicity-`≥ 4` bad locus of `s⁴` is nonempty. -/
theorem multBaseClosed_s4_nonempty (k : Type u) [Field k] :
    (multBaseClosed (MvPolynomial.X p1S.{u} ^ 4 : MvPolynomial P1Coord.{u} k) 4).Nonempty :=
  ⟨_, ⟨p1Origin k, p1Origin_mem_multProjLocus_s4 k, rfl⟩⟩

/-- Over a field, `multBaseOpens (s⁴) 4 ≠ ⊤`. -/
theorem multBaseOpens_s4_ne_top (k : Type u) [Field k] :
    multBaseOpens (MvPolynomial.X p1S.{u} ^ 4 : MvPolynomial P1Coord.{u} k) 4 ≠ ⊤ := by
  obtain ⟨q, hq⟩ := multBaseClosed_s4_nonempty k
  intro h
  have hq' : q ∈ (multBaseOpens (MvPolynomial.X p1S.{u} ^ 4 : MvPolynomial P1Coord.{u} k) 4 :
      Set (Spec (CommRingCat.of k))) := by
    rw [h, TopologicalSpace.Opens.coe_top]
    trivial
  exact hq' hq

/-- **The unification is an inclusion, not an equality**: over a field, `minOpens46 (s⁴) (t⁶) = ⊤`
but `multBaseOpens (s⁴) 4 ⊓ multBaseOpens (t⁶) 6 ≠ ⊤`, because the two conditions are realised at
two *different* points `[0 : 1]` and `[1 : 0]` of `ℙ¹_k`. -/
theorem minOpens46_ne_inf_multBaseOpens (k : Type u) [Field k] :
    minOpens46 (MvPolynomial.X p1S.{u} ^ 4 : MvPolynomial P1Coord.{u} k)
        (MvPolynomial.X p1T.{u} ^ 6) ≠
      multBaseOpens (MvPolynomial.X p1S.{u} ^ 4 : MvPolynomial P1Coord.{u} k) 4 ⊓
        multBaseOpens (MvPolynomial.X p1T.{u} ^ 6) 6 := by
  rw [minOpens46_s4_t6_eq_top k]
  intro h
  have hleft : multBaseOpens (MvPolynomial.X p1S.{u} ^ 4 : MvPolynomial P1Coord.{u} k) 4 = ⊤ := by
    refine le_antisymm le_top ?_
    rw [h]
    exact inf_le_left
  exact multBaseOpens_s4_ne_top k hleft

/-- **Strictness of the base-level inclusion**: over a field there is a base point in
`multBaseClosed (s⁴) 4` which is *not* in the `(4, 6)` bad locus. -/
theorem exists_mem_multBaseClosed_s4_not_mem_nonMinimalBaseSet46 (k : Type u) [Field k] :
    ∃ p : Spec (CommRingCat.of k),
      p ∈ multBaseClosed (MvPolynomial.X p1S.{u} ^ 4 : MvPolynomial P1Coord.{u} k) 4 ∧
        p ∉ nonMinimalBaseSet46 (MvPolynomial.X p1S.{u} ^ 4 : MvPolynomial P1Coord.{u} k)
          (MvPolynomial.X p1T.{u} ^ 6) := by
  obtain ⟨p, hp⟩ := multBaseClosed_s4_nonempty k
  refine ⟨p, hp, ?_⟩
  have hempty : nonMinimalBaseSet46 (MvPolynomial.X p1S.{u} ^ 4 : MvPolynomial P1Coord.{u} k)
      (MvPolynomial.X p1T.{u} ^ 6) = (∅ : Set (Spec (CommRingCat.of k))) := by
    have hc := minOpens46_eq_compl (R := k)
      (MvPolynomial.X p1S.{u} ^ 4 : MvPolynomial P1Coord.{u} k) (MvPolynomial.X p1T.{u} ^ 6)
    rw [minOpens46_s4_t6_eq_top k] at hc
    have hc' : (Set.univ : Set (Spec (CommRingCat.of k))) =
        (nonMinimalBaseSet46 (MvPolynomial.X p1S.{u} ^ 4 : MvPolynomial P1Coord.{u} k)
          (MvPolynomial.X p1T.{u} ^ 6))ᶜ := by
      simpa only [TopologicalSpace.Opens.coe_top] using hc
    have hcomp := congrArg (fun s : Set (Spec (CommRingCat.of k)) => sᶜ) hc'
    simpa using hcomp.symm
  rw [hempty]
  simp

/-! ## 2. `A2`: one contract for every A3 open locus -/

/-- Membership of a test point `x : S ⟶ X` in an open subfunctor `U ⊆ X`: the point "lands in `U`",
i.e. it factors through the open subscheme `U.toScheme`. -/
def A3Mem {X S : Scheme.{u}} (U : X.Opens) (x : S ⟶ X) : Prop :=
  ∃ y : S ⟶ U.toScheme, y ≫ U.ι = x

/-- `A3Mem` in range form. -/
theorem a3Mem_iff {X S : Scheme.{u}} (U : X.Opens) (x : S ⟶ X) :
    A3Mem U x ↔ Set.range x ⊆ (U : Set X) :=
  openSubfunctor_mem_iff U x

/-- **Literal A3 membership closure**: membership in an open subfunctor survives every base change
`g : T ⟶ S` (the tautology of open immersions). -/
theorem a3Mem_baseChange_closed {X S T : Scheme.{u}} (U : X.Opens) (g : T ⟶ S) (x : S ⟶ X)
    (hx : A3Mem U x) : A3Mem U (g ≫ x) :=
  openSubfunctor_baseChange_closed U g x hx

/-- `A3Mem` is monotone in the open subfunctor. -/
theorem a3Mem_mono {X S : Scheme.{u}} {U V : X.Opens} (hUV : U ≤ V) {x : S ⟶ X} (h : A3Mem U x) :
    A3Mem V x := by
  have h1 : Set.range x ⊆ (U : Set X) := (a3Mem_iff U x).mp h
  exact (a3Mem_iff V x).mpr (h1.trans (SetLike.coe_subset_coe.mpr hUV))

/-- Membership in an intersection of open subfunctors is the conjunction. -/
theorem a3Mem_inf_iff {X S : Scheme.{u}} (U V : X.Opens) (x : S ⟶ X) :
    A3Mem (U ⊓ V) x ↔ A3Mem U x ∧ A3Mem V x := by
  have hL : A3Mem (U ⊓ V) x ↔ Set.range x ⊆ ((U ⊓ V : X.Opens) : Set X) := a3Mem_iff (U ⊓ V) x
  have hU : A3Mem U x ↔ Set.range x ⊆ (U : Set X) := a3Mem_iff U x
  have hV : A3Mem V x ↔ Set.range x ⊆ (V : Set X) := a3Mem_iff V x
  rw [hL, hU, hV, TopologicalSpace.Opens.coe_inf, Set.subset_inter_iff]

/-- **The A3 open-locus contract.** A Zariski-open locus `opens ⊆ Spec R`, presented as the
complement of a closed "bad" locus `baseSet ⊆ Spec R`. -/
structure A3OpenLocus (R : Type u) [CommRing R] : Type u where
  /-- The open locus. -/
  opens : (Spec (CommRingCat.of R)).Opens
  /-- The closed bad locus in the parameter base. -/
  baseSet : Set (Spec (CommRingCat.of R))
  /-- The open locus is the complement of the bad locus. -/
  coe_opens : (opens : Set (Spec (CommRingCat.of R))) = baseSetᶜ

namespace A3OpenLocus

variable {R : Type u} [CommRing R]

/-- Two `A3OpenLocus`es with the same underlying open are equal (the bad locus is determined by the
open, and the remaining field is a proposition). -/
@[ext] theorem ext {L L' : A3OpenLocus R} (h : L.opens = L'.opens) : L = L' := by
  have hb : L.baseSet = L'.baseSet := by
    have h1 : L.baseSet = (L.opens : Set (Spec (CommRingCat.of R)))ᶜ := by
      rw [L.coe_opens]; simp
    have h2 : L'.baseSet = (L'.opens : Set (Spec (CommRingCat.of R)))ᶜ := by
      rw [L'.coe_opens]; simp
    rw [h1, h2, h]
  obtain ⟨o, b, hc⟩ := L
  obtain ⟨o', b', hc'⟩ := L'
  dsimp only at h hb
  subst h
  subst hb
  rfl

/-- The membership predicate of an `A3OpenLocus`. -/
def Mem (L : A3OpenLocus R) (p : Spec (CommRingCat.of R)) : Prop :=
  p ∈ L.opens

/-- Membership is non-membership of the bad locus. -/
theorem mem_iff (L : A3OpenLocus R) (p : Spec (CommRingCat.of R)) :
    L.Mem p ↔ p ∉ L.baseSet := by
  have h := Set.ext_iff.mp L.coe_opens p
  constructor
  · intro hp hb
    exact h.mp hp hb
  · intro hp
    exact h.mpr hp

/-- The bad locus of an `A3OpenLocus` is Zariski-closed. -/
theorem isClosed_baseSet (L : A3OpenLocus R) : IsClosed L.baseSet := by
  have h : L.baseSet = (L.opens : Set (Spec (CommRingCat.of R)))ᶜ := by
    rw [L.coe_opens]; simp
  rw [h]
  exact L.opens.isOpen.isClosed_compl

/-- The trivial `A3OpenLocus` of an arbitrary open `U ⊆ Spec R` (its bad locus is `Uᶜ`). -/
def ofOpens (U : (Spec (CommRingCat.of R)).Opens) : A3OpenLocus R where
  opens := U
  baseSet := (U : Set (Spec (CommRingCat.of R)))ᶜ
  coe_opens := by simp

@[simp] theorem ofOpens_opens (U : (Spec (CommRingCat.of R)).Opens) :
    (ofOpens U).opens = U :=
  rfl

@[simp] theorem ofOpens_baseSet (U : (Spec (CommRingCat.of R)).Opens) :
    (ofOpens U).baseSet = (U : Set (Spec (CommRingCat.of R)))ᶜ :=
  rfl

/-- Intersection of two `A3OpenLocus`es: the opens intersect, the bad loci union. -/
def inf (L L' : A3OpenLocus R) : A3OpenLocus R where
  opens := L.opens ⊓ L'.opens
  baseSet := L.baseSet ∪ L'.baseSet
  coe_opens := by
    rw [TopologicalSpace.Opens.coe_inf, L.coe_opens, L'.coe_opens, Set.compl_union]

@[simp] theorem inf_opens (L L' : A3OpenLocus R) :
    (L.inf L').opens = L.opens ⊓ L'.opens :=
  rfl

@[simp] theorem inf_baseSet (L L' : A3OpenLocus R) :
    (L.inf L').baseSet = L.baseSet ∪ L'.baseSet :=
  rfl

/-- The order on `A3OpenLocus`es: inclusion of the underlying opens. -/
def Le (L L' : A3OpenLocus R) : Prop :=
  L.opens ≤ L'.opens

theorem le_refl_self (L : A3OpenLocus R) : L.Le L :=
  _root_.le_refl L.opens

theorem inf_le_left_inf (L L' : A3OpenLocus R) : (L.inf L').Le L :=
  _root_.inf_le_left

theorem inf_le_right_inf (L L' : A3OpenLocus R) : (L.inf L').Le L' :=
  _root_.inf_le_right

theorem le_inf_inf {L L' M : A3OpenLocus R} (h1 : M.Le L) (h2 : M.Le L') : M.Le (L.inf L') :=
  _root_.le_inf h1 h2

/-- Membership is monotone for the order `Le`. -/
theorem mem_mono {L L' : A3OpenLocus R} (h : L.Le L') {p : Spec (CommRingCat.of R)}
    (hp : L.Mem p) : L'.Mem p :=
  h hp

end A3OpenLocus

/-- **Projected A3 open locus**: an `A3OpenLocus` whose bad locus is the image of a closed incidence
locus in a total space `total` along a closed map `π : total ⟶ Spec R` (e.g. the proper projection
`ℙ^m_R ⟶ Spec R`). -/
structure A3ProjectedOpenLocus (R : Type u) [CommRing R] extends A3OpenLocus R where
  /-- The total space carrying the incidence locus (e.g. `ℙ^m_R`). -/
  total : Scheme.{u}
  /-- The projection to the parameter base. -/
  π : total ⟶ Spec (CommRingCat.of R)
  /-- The projection is a closed map. -/
  isClosedMap_π : IsClosedMap π
  /-- The closed incidence locus in the total space. -/
  incidence : Set total
  /-- Closedness of the incidence locus. -/
  isClosed_incidence : IsClosed incidence
  /-- The bad locus is the image of the incidence locus under the projection. -/
  baseSet_eq : baseSet = π '' incidence

/-- Closedness of the bad locus from properness (closedness) of the projection — the honest content
of the projected contract. -/
theorem A3ProjectedOpenLocus.isClosed_baseSet_via_proper {R : Type u} [CommRing R]
    (L : A3ProjectedOpenLocus R) : IsClosed L.baseSet := by
  rw [L.baseSet_eq]
  exact isClosed_image_of_proper_projection L.isClosedMap_π L.isClosed_incidence

/-- **Instance: the `(4, 6)` minimality locus** `minOpens46 F G ⊆ Spec R`, with carrier `ℙ^m_R` and
closed incidence locus `Z_{4,6} = nonMinimalProjLocus46 F G`. -/
def a3MinOpens46 {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) : A3ProjectedOpenLocus.{u} R where
  total := projSpaceOver.{u} R m
  π := ProjectiveSpace.toSpec R (ULift.{u} (Fin (m + 1)))
  isClosedMap_π := projSpaceOver_isClosedMap R m
  incidence := nonMinimalProjLocus46 F G
  isClosed_incidence := isClosed_nonMinimalProjLocus46 F G
  baseSet := nonMinimalBaseSet46 F G
  baseSet_eq := rfl
  opens := minOpens46 F G
  coe_opens := rfl

@[simp] theorem a3MinOpens46_opens {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    (a3MinOpens46 F G).opens = minOpens46 F G :=
  rfl

@[simp] theorem a3MinOpens46_baseSet {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    (a3MinOpens46 F G).baseSet = nonMinimalBaseSet46 F G :=
  rfl

/-- **Instance: the multiplicity-`< r` locus** `multBaseOpens F r ⊆ Spec R`, with carrier `ℙ^m_R`
and closed incidence locus `multProjLocus F r`. -/
def a3MultBaseOpens {R : Type u} [CommRing R] {m : ℕ}
    (F : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (r : ℕ) : A3ProjectedOpenLocus.{u} R where
  total := projSpaceOver.{u} R m
  π := ProjectiveSpace.toSpec R (ULift.{u} (Fin (m + 1)))
  isClosedMap_π := projSpaceOver_isClosedMap R m
  incidence := multProjLocus F r
  isClosed_incidence := isClosed_multProjLocus F r
  baseSet := multBaseClosed F r
  baseSet_eq := rfl
  opens := multBaseOpens F r
  coe_opens := rfl

@[simp] theorem a3MultBaseOpens_opens {R : Type u} [CommRing R] {m : ℕ}
    (F : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (r : ℕ) :
    (a3MultBaseOpens F r).opens = multBaseOpens F r :=
  rfl

@[simp] theorem a3MultBaseOpens_baseSet {R : Type u} [CommRing R] {m : ℕ}
    (F : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (r : ℕ) :
    (a3MultBaseOpens F r).baseSet = multBaseClosed F r :=
  rfl

/-- **Instance: the discriminant open locus** `D(Δ) ⊆ Spec R[f, g]`. -/
def a3DiscriminantOpens (R : Type u) [CommRing R] : A3OpenLocus.{u} (MvPolynomial (Fin 2) R) :=
  A3OpenLocus.ofOpens (weierstrassSmoothOpensOver R)

/-- **Instance: the smooth-or-nodal open locus** `D(f) ∪ D(g) ⊆ Spec R[f, g]`. -/
def a3SmoothOrNodalOpens (R : Type u) [CommRing R] : A3OpenLocus.{u} (MvPolynomial (Fin 2) R) :=
  A3OpenLocus.ofOpens (weierstrassSmoothOrNodalOpensOver R)

@[simp] theorem a3DiscriminantOpens_opens (R : Type u) [CommRing R] :
    (a3DiscriminantOpens R).opens = weierstrassSmoothOpensOver R :=
  rfl

@[simp] theorem a3SmoothOrNodalOpens_opens (R : Type u) [CommRing R] :
    (a3SmoothOrNodalOpens R).opens = weierstrassSmoothOrNodalOpensOver R :=
  rfl

/-- `D(Δ) ≤ D(f) ∪ D(g)` in the `A3OpenLocus` order. -/
theorem a3DiscriminantOpens_le_a3SmoothOrNodalOpens (R : Type u) [CommRing R] :
    (a3DiscriminantOpens R).Le (a3SmoothOrNodalOpens R) :=
  weierstrassSmoothOpensOver_le_smoothOrNodalOver R

/-- **Strictness over `ℤ[1/6][f, g]`**: `D(Δ) ≠ D(f) ∪ D(g)` (witnessed by the `I₁` nodal point
`(f, g) = (-3, 2)`). -/
theorem a3DiscriminantOpens_ne_a3SmoothOrNodalOpens16 :
    a3DiscriminantOpens Z16Univ.{u} ≠ a3SmoothOrNodalOpens Z16Univ.{u} := by
  intro h
  have h' : weierstrassSmoothOpensOver Z16Univ.{u} = weierstrassSmoothOrNodalOpens16.{u} := by
    have hopen := congrArg (fun L : A3OpenLocus.{u} (MvPolynomial (Fin 2) Z16Univ.{u}) => L.opens) h
    simpa using hopen
  exact (weierstrassSmoothOpens16_lt_smoothOrNodal16.{u}).ne h'

/-- **The order chain at the contract level**: `multBaseOpens F 4 ≤ minOpens46 F G`. -/
theorem a3MultBaseOpens_le_a3MinOpens46_left {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    (a3MultBaseOpens F 4).opens ≤ (a3MinOpens46 F G).opens :=
  multBaseOpens_le_minOpens46_left F G

/-- **The order chain at the contract level**: `multBaseOpens G 6 ≤ minOpens46 F G`. -/
theorem a3MultBaseOpens_le_a3MinOpens46_right {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    (a3MultBaseOpens G 6).opens ≤ (a3MinOpens46 F G).opens :=
  multBaseOpens_le_minOpens46_right F G

/-- **The order chain at the contract level**:
`multBaseOpens F 4 ⊓ multBaseOpens G 6 ≤ minOpens46 F G`. -/
theorem a3MultBaseOpens_inf_le_a3MinOpens46 {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    ((a3MultBaseOpens F 4).toA3OpenLocus.inf (a3MultBaseOpens G 6).toA3OpenLocus).opens ≤
      (a3MinOpens46 F G).opens :=
  multBaseOpens_inf_le_minOpens46 F G

/-- **Literal A3 at the contract level**: membership in the open locus `L.opens` survives every base
change of test schemes. -/
theorem A3OpenLocus.baseChange_closed {R : Type u} [CommRing R] (L : A3OpenLocus R)
    {S T : Scheme.{u}} (g : T ⟶ S) (x : S ⟶ Spec (CommRingCat.of R))
    (hx : A3Mem L.opens x) : A3Mem L.opens (g ≫ x) :=
  a3Mem_baseChange_closed L.opens g x hx

/-! ## 3. `A3`: a `ℙ^m`-universal `(4n, 6n)` lift over arbitrary `CommRing R` -/

/-- The finite type of multi-indices of total degree `d` on `ℙ^m`, i.e. of degree-`d` monomials in
`m + 1` variables. -/
abbrev MonomDeg (m d : ℕ) : Type u :=
  {α : ULift.{u} (Fin (m + 1)) →₀ ℕ // α.degree = d}

/-- There are finitely many multi-indices of bounded degree (`Finsupp.finite_of_degree_eq`). -/
noncomputable instance instFintypeMonomDeg (m d : ℕ) : Fintype (MonomDeg.{u} m d) :=
  (Finsupp.finite_of_degree_eq (σ := ULift.{u} (Fin (m + 1))) d).fintype

/-- The universal coefficient ring for `(4n, 6n)` pairs of homogeneous forms on `ℙ^m_R`: one
variable per degree-`4n` monomial and per degree-`6n` monomial. -/
abbrev coeffRing46Pm (R : Type u) [CommRing R] (n m : ℕ) : Type u :=
  MvPolynomial (MonomDeg.{u} m (4 * n) ⊕ MonomDeg.{u} m (6 * n)) R

/-- The universal homogeneous form of degree `4n` on `ℙ^m`, with one coefficient variable per
monomial. -/
def univFormFPm (R : Type u) [CommRing R] (n m : ℕ) :
    MvPolynomial (ULift.{u} (Fin (m + 1))) (coeffRing46Pm.{u} R n m) :=
  ∑ α : MonomDeg.{u} m (4 * n),
    MvPolynomial.monomial α.val (MvPolynomial.X (Sum.inl α))

/-- The universal homogeneous form of degree `6n` on `ℙ^m`. -/
def univFormGPm (R : Type u) [CommRing R] (n m : ℕ) :
    MvPolynomial (ULift.{u} (Fin (m + 1))) (coeffRing46Pm.{u} R n m) :=
  ∑ α : MonomDeg.{u} m (6 * n),
    MvPolynomial.monomial α.val (MvPolynomial.X (Sum.inr α))

/-- `univFormFPm R n m` is homogeneous of degree `4 * n`. -/
theorem univFormFPm_isHomogeneous (R : Type u) [CommRing R] (n m : ℕ) :
    (univFormFPm R n m).IsHomogeneous (4 * n) := by
  apply MvPolynomial.IsHomogeneous.sum
  intro α _
  exact MvPolynomial.isHomogeneous_monomial _ α.property

/-- `univFormGPm R n m` is homogeneous of degree `6 * n`. -/
theorem univFormGPm_isHomogeneous (R : Type u) [CommRing R] (n m : ℕ) :
    (univFormGPm R n m).IsHomogeneous (6 * n) := by
  apply MvPolynomial.IsHomogeneous.sum
  intro α _
  exact MvPolynomial.isHomogeneous_monomial _ α.property

/-- The universal Zariski-open `(4n, 6n)` minimality locus over `ℙ^m_R`. -/
def univMinOpens46Pm (R : Type u) [CommRing R] (n m : ℕ) :
    (Spec (CommRingCat.of (coeffRing46Pm.{u} R n m))).Opens :=
  minOpens46 (univFormFPm R n m) (univFormGPm R n m)

/-- **Exact base-change law of the `ℙ^m`-universal `(4n, 6n)` locus**: specialization along any
ring hom `ev` out of the universal coefficient ring gives literally `minOpens46` of the
specialized forms. -/
theorem univMinOpens46Pm_preimage_eq {R S : Type u} [CommRing R] [CommRing S] (n m : ℕ)
    (ev : coeffRing46Pm.{u} R n m →+* S) :
    Spec.map (CommRingCat.ofHom ev) ⁻¹ᵁ univMinOpens46Pm.{u} R n m =
      minOpens46 (MvPolynomial.map ev (univFormFPm R n m))
        (MvPolynomial.map ev (univFormGPm R n m)) :=
  minOpens46_preimage_eq ev (univFormFPm R n m) (univFormGPm R n m)
    (univFormFPm_isHomogeneous R n m) (univFormGPm_isHomogeneous R n m)

/-- The `ℙ^m`-universal `(4n, 6n)` locus is Zariski-open. -/
theorem univMinOpens46Pm_isOpen (R : Type u) [CommRing R] (n m : ℕ) :
    IsOpen (univMinOpens46Pm.{u} R n m :
      Set (Spec (CommRingCat.of (coeffRing46Pm.{u} R n m)))) :=
  minOpens46_isOpen (univFormFPm R n m) (univFormGPm R n m)

/-- The `ℙ^m`-universal `(4n, 6n)` locus is the complement of the projected `(4, 6)` bad locus. -/
theorem univMinOpens46Pm_eq_compl (R : Type u) [CommRing R] (n m : ℕ) :
    (univMinOpens46Pm.{u} R n m :
        Set (Spec (CommRingCat.of (coeffRing46Pm.{u} R n m)))) =
      (nonMinimalBaseSet46 (univFormFPm R n m) (univFormGPm R n m))ᶜ :=
  minOpens46_eq_compl (univFormFPm R n m) (univFormGPm R n m)

/-- **Literal A3 for the `ℙ^m`-universal family**: membership in `univMinOpens46Pm R n m` survives
every base change of test schemes, over any commutative ring `R` and any `m`. -/
theorem univMinOpens46Pm_baseChange_closed (R : Type u) [CommRing R] (n m : ℕ)
    {S T : Scheme.{u}} (g : T ⟶ S)
    (x : S ⟶ Spec (CommRingCat.of (coeffRing46Pm.{u} R n m)))
    (hx : A3Mem (univMinOpens46Pm.{u} R n m) x) :
    A3Mem (univMinOpens46Pm.{u} R n m) (g ≫ x) :=
  a3Mem_baseChange_closed _ g x hx

/-- The `ℙ^m`-universal `(4n, 6n)` minimality locus as an `A3ProjectedOpenLocus` with carrier
`ℙ^m` over the universal coefficient ring. -/
def a3UnivMinOpens46Pm (R : Type u) [CommRing R] (n m : ℕ) :
    A3ProjectedOpenLocus.{u} (coeffRing46Pm.{u} R n m) :=
  a3MinOpens46 (univFormFPm R n m) (univFormGPm R n m)

@[simp] theorem a3UnivMinOpens46Pm_opens (R : Type u) [CommRing R] (n m : ℕ) :
    (a3UnivMinOpens46Pm R n m).opens = univMinOpens46Pm R n m :=
  rfl

/-! ## 4. `A4`: restricted-quantifier A3 versus literal A3 -/

/-- The **literal-quantifier A3** for a predicate `Q` on test points: membership in `Q` is preserved
by *every* base change `g : T ⟶ S`. -/
def LiteralA3 {X : Scheme.{u}} (Q : ∀ {S : Scheme.{u}}, (S ⟶ X) → Prop) : Prop :=
  ∀ {S T : Scheme.{u}} (g : T ⟶ S) (x : S ⟶ X), Q x → Q (g ≫ x)

/-- The **restricted-quantifier A3**: membership in `Q` is preserved only for those base changes
`g : T ⟶ S` for which the base-changed family `g ≫ x` stays in the source class `P` (the paper's
`𝔉`). -/
def RestrictedA3 {X : Scheme.{u}} (P Q : ∀ {S : Scheme.{u}}, (S ⟶ X) → Prop) : Prop :=
  ∀ {S T : Scheme.{u}} (g : T ⟶ S) (x : S ⟶ X), Q x → P (g ≫ x) → Q (g ≫ x)

/-- **Literal A3 implies restricted A3** (weaken the conclusion by adding a hypothesis). -/
theorem restrictedA3_of_literalA3 {X : Scheme.{u}} {P Q : ∀ {S : Scheme.{u}}, (S ⟶ X) → Prop}
    (h : LiteralA3 Q) : RestrictedA3 P Q := by
  intro S T g x hx _
  exact h g x hx

/-- **Restricted A3 implies literal A3**, provided the source class `P` contains `Q` and is itself
base-change closed. -/
theorem literalA3_of_restrictedA3 {X : Scheme.{u}} {P Q : ∀ {S : Scheme.{u}}, (S ⟶ X) → Prop}
    (h : RestrictedA3 P Q) (hPQ : ∀ {S : Scheme.{u}} (x : S ⟶ X), Q x → P x)
    (hP : LiteralA3 P) : LiteralA3 Q := by
  intro S T g x hx
  exact h g x hx (hP g x (hPQ x hx))

/-- **A4: the restricted-quantifier A3 and the literal A3 are equivalent** whenever the source
class `P` is base-change closed and contains the locus `Q`. This is the formal content of
`paper30b/sec1.tex` `thm:A3` + `rem:restricted`: literal A3 fails for a general source class only
because such a class is not specialization-closed (so `P` is not base-change closed), not because
the quantifier on `T ⟶ S` differs. -/
theorem literalA3_iff_restrictedA3 {X : Scheme.{u}} {P Q : ∀ {S : Scheme.{u}}, (S ⟶ X) → Prop}
    (hPQ : ∀ {S : Scheme.{u}} (x : S ⟶ X), Q x → P x) (hP : LiteralA3 P) :
    LiteralA3 Q ↔ RestrictedA3 P Q :=
  ⟨fun h => restrictedA3_of_literalA3 h, fun h => literalA3_of_restrictedA3 h hPQ hP⟩

/-- **Every open subfunctor satisfies literal A3** (membership is preserved by all base changes). -/
theorem literalA3_of_open {X : Scheme.{u}} (U : X.Opens) :
    LiteralA3 (fun {S : Scheme.{u}} (x : S ⟶ X) => A3Mem U x) := by
  intro S T g x hx
  exact a3Mem_baseChange_closed U g x hx

/-- **A4 for open loci**: with `P = A3Mem V` (source class, `U ≤ V`) and `Q = A3Mem U`, the
restricted and literal formulations agree. The hypothesis `LiteralA3 P` is discharged by
`literalA3_of_open`, so in this formulation the two quantifier conventions are *provably* the same —
all content of A3 is carried by the openness of `U`, not by the quantifier. -/
theorem literalA3_iff_restrictedA3_open {X : Scheme.{u}} (U V : X.Opens) (hUV : U ≤ V) :
    LiteralA3 (fun {S : Scheme.{u}} (x : S ⟶ X) => A3Mem U x) ↔
      RestrictedA3 (fun {S : Scheme.{u}} (x : S ⟶ X) => A3Mem V x)
        (fun {S : Scheme.{u}} (x : S ⟶ X) => A3Mem U x) :=
  literalA3_iff_restrictedA3 (fun _ hx => a3Mem_mono hUV hx) (literalA3_of_open V)

/-- The **restricted ⇒ literal** direction at the level of open loci: restricted A3 for
`A3Mem U ⊆ A3Mem V` implies literal A3 for `A3Mem U`. -/
theorem literalA3_of_restrictedA3_open {X : Scheme.{u}} (U V : X.Opens) (hUV : U ≤ V)
    (h : RestrictedA3 (fun {S : Scheme.{u}} (x : S ⟶ X) => A3Mem V x)
      (fun {S : Scheme.{u}} (x : S ⟶ X) => A3Mem U x)) :
    LiteralA3 (fun {S : Scheme.{u}} (x : S ⟶ X) => A3Mem U x) :=
  literalA3_of_restrictedA3 h (fun _ hx => a3Mem_mono hUV hx) (literalA3_of_open V)

/-- Literal A3 for `minOpens46 F G`: membership survives every base change of test schemes. -/
theorem literalA3_minOpens46 {R : Type u} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    LiteralA3 (fun {S : Scheme.{u}} (x : S ⟶ Spec (CommRingCat.of R)) =>
      A3Mem (minOpens46 F G) x) :=
  literalA3_of_open (minOpens46 F G)

/-- Literal A3 for `multBaseOpens F r`. -/
theorem literalA3_multBaseOpens {R : Type u} [CommRing R] {m : ℕ}
    (F : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (r : ℕ) :
    LiteralA3 (fun {S : Scheme.{u}} (x : S ⟶ Spec (CommRingCat.of R)) =>
      A3Mem (multBaseOpens F r) x) :=
  literalA3_of_open (multBaseOpens F r)

/-- Literal A3 for the discriminant locus `D(Δ) ⊆ Spec R[f, g]`. -/
theorem literalA3_discriminantOpens (R : Type u) [CommRing R] :
    LiteralA3 (fun {S : Scheme.{u}}
      (x : S ⟶ Spec (CommRingCat.of (MvPolynomial (Fin 2) R))) =>
      A3Mem (a3DiscriminantOpens R).opens x) :=
  literalA3_of_open (a3DiscriminantOpens R).opens

/-- Literal A3 for the smooth-or-nodal locus `D(f) ∪ D(g) ⊆ Spec R[f, g]`. -/
theorem literalA3_smoothOrNodalOpens (R : Type u) [CommRing R] :
    LiteralA3 (fun {S : Scheme.{u}}
      (x : S ⟶ Spec (CommRingCat.of (MvPolynomial (Fin 2) R))) =>
      A3Mem (a3SmoothOrNodalOpens R).opens x) :=
  literalA3_of_open (a3SmoothOrNodalOpens R).opens

/-- Literal A3 for an `A3OpenLocus`. -/
theorem A3OpenLocus.literalA3 (R : Type u) [CommRing R] (L : A3OpenLocus R) :
    LiteralA3 (fun {S : Scheme.{u}} (x : S ⟶ Spec (CommRingCat.of R)) => A3Mem L.opens x) :=
  literalA3_of_open L.opens

/-- Literal A3 for an intersection of two open loci: both factors satisfy it (and conversely). -/
theorem literalA3_inf_iff {X : Scheme.{u}} (U V : X.Opens) :
    LiteralA3 (fun {S : Scheme.{u}} (x : S ⟶ X) => A3Mem (U ⊓ V) x) ↔
      LiteralA3 (fun {S : Scheme.{u}} (x : S ⟶ X) => A3Mem U x) ∧
        LiteralA3 (fun {S : Scheme.{u}} (x : S ⟶ X) => A3Mem V x) := by
  constructor
  · intro _
    exact ⟨literalA3_of_open U, literalA3_of_open V⟩
  · intro _
    exact literalA3_of_open (U ⊓ V)

/-! ## 5. `A5`: the homogeneity side condition of `minOpens46_preimage_eq` -/

/-- **The unconditional half of A3**: the base-change *inclusion* `minOpens46_preimage_le` needs no
homogeneity at all (it is a `ProjectiveSpace.map` push-forward). -/
theorem minOpens46_preimage_le_unconditional {R S : Type u} [CommRing R] [CommRing S] {m : ℕ}
    (φ : R →+* S) (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R) :
    Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ minOpens46 F G ≤
      minOpens46 (MvPolynomial.map φ F) (MvPolynomial.map φ G) :=
  minOpens46_preimage_le φ F G

/-- **Weakening of the homogeneity side condition**: in `minOpens46_preimage_eq` only the
*existence* of homogeneous degrees for `F` and `G` matters, never their values. -/
theorem minOpens46_preimage_eq_of_exists_homogeneous {R S : Type u} [CommRing R] [CommRing S]
    {m : ℕ} (φ : R →+* S) (F G : MvPolynomial (ULift.{u} (Fin (m + 1))) R)
    (hF : ∃ d : ℕ, F.IsHomogeneous d) (hG : ∃ d : ℕ, G.IsHomogeneous d) :
    Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ minOpens46 F G =
      minOpens46 (MvPolynomial.map φ F) (MvPolynomial.map φ G) := by
  obtain ⟨d₁, hF⟩ := hF
  obtain ⟨d₂, hG⟩ := hG
  exact minOpens46_preimage_eq φ F G hF hG

/-- `MvPolynomial.map` commutes with the homogeneous components of the `ℕ`-grading. (The ingredient
needed to weaken the homogeneity hypothesis of `minOpens46_preimage_eq` further, to "every relevant
Hasse derivative is homogeneous".) -/
theorem map_homogeneousComponent {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {σ : Type*} (n : ℕ) (P : MvPolynomial σ R) :
    MvPolynomial.map φ (MvPolynomial.homogeneousComponent n P) =
      MvPolynomial.homogeneousComponent n (MvPolynomial.map φ P) := by
  ext γ
  have hL : (MvPolynomial.map φ (MvPolynomial.homogeneousComponent n P)).coeff γ =
      φ (if γ.degree = n then P.coeff γ else 0) := by
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_homogeneousComponent]
  have hR : (MvPolynomial.homogeneousComponent n (MvPolynomial.map φ P)).coeff γ =
      if γ.degree = n then φ (P.coeff γ) else 0 := by
    simp only [MvPolynomial.coeff_homogeneousComponent]
    by_cases h : γ.degree = n
    · simp only [if_pos h, MvPolynomial.coeff_map]
    · simp only [if_neg h]
  rw [hL, hR]
  by_cases h : γ.degree = n
  · simp only [if_pos h]
  · simp only [if_neg h, map_zero]

/-- **Vanishing at a projective point is necessary for membership, with no homogeneity hypothesis**:
if `Q` lies in the homogeneous prime ideal of `projPointOfTuple ψ a i₀ hi₀`, then `Q` vanishes at
`[a]`. This is the direction of `projPointOfTuple_mem_iff_of_isHomogeneous` that does not use
homogeneity. -/
theorem eval₂_eq_zero_of_mem_projPointOfTuple {R Ω : Type u} [CommRing R] [Field Ω] {ι : Type u}
    (ψ : R →+* Ω) (a : ι → Ω) (i₀ : ι) (hi₀ : a i₀ ≠ 0) {Q : MvPolynomial ι R}
    (hQ : Q ∈ (projPointOfTuple ψ a i₀ hi₀).asHomogeneousIdeal) :
    MvPolynomial.eval₂ ψ a Q = 0 := by
  have h0 : projPointEvalHom ψ a Q = 0 := hQ
  have hsum : Q = ∑ d ∈ Finset.range (Q.totalDegree + 1),
      MvPolynomial.homogeneousComponent d Q :=
    (MvPolynomial.sum_homogeneousComponent Q).symm
  rw [hsum, MvPolynomial.eval₂_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  have hc : (projPointEvalHom ψ a Q).coeff d = 0 := by
    rw [h0]
    exact Polynomial.coeff_zero d
  rw [projPointEvalHom_coeff] at hc
  exact hc

/-- The non-homogeneous polynomial `s - s² ∈ ℚ[s, t]` witnessing that vanishing at a projective point
does **not** imply membership in the homogeneous prime ideal of that point. -/
def nonHomogPoly : MvPolynomial P1Coord.{0} ℚ :=
  MvPolynomial.X p1S.{0} - MvPolynomial.X p1S.{0} ^ 2

/-- The point `[1 : 1] ∈ ℙ¹_ℚ`. -/
def p1One : ProjectiveSpace ℚ P1Coord.{0} :=
  projPointOfTuple (RingHom.id ℚ) (fun _ : P1Coord.{0} => (1 : ℚ)) p1S.{0} one_ne_zero

/-- `s - s²` vanishes at `[1 : 1] ∈ ℙ¹_ℚ`. -/
theorem eval₂_nonHomogPoly_eq_zero :
    MvPolynomial.eval₂ (RingHom.id ℚ) (fun _ : P1Coord.{0} => (1 : ℚ)) nonHomogPoly = 0 := by
  have h : MvPolynomial.eval₂Hom (RingHom.id ℚ) (fun _ : P1Coord.{0} => (1 : ℚ))
      nonHomogPoly = 0 := by
    unfold nonHomogPoly
    simp only [map_sub, map_pow, MvPolynomial.eval₂Hom_X']
    simp
  simpa using h

/-- **The obstruction to dropping homogeneity**: `s - s²` vanishes at `[1 : 1] ∈ ℙ¹_ℚ` yet does not
lie in the homogeneous prime ideal of that point. -/
theorem nonHomogPoly_not_mem_p1One :
    nonHomogPoly ∉ (p1One : ProjectiveSpace ℚ P1Coord.{0}).asHomogeneousIdeal := by
  unfold p1One nonHomogPoly
  intro hmem
  have h0 : projPointEvalHom (RingHom.id ℚ) (fun _ : P1Coord.{0} => (1 : ℚ))
      (MvPolynomial.X p1S.{0} - MvPolynomial.X p1S.{0} ^ 2) = 0 := hmem
  have h1 : projPointEvalHom (RingHom.id ℚ) (fun _ : P1Coord.{0} => (1 : ℚ))
      (MvPolynomial.X p1S.{0} - MvPolynomial.X p1S.{0} ^ 2) =
      Polynomial.X - Polynomial.X ^ 2 := by
    unfold projPointEvalHom
    simp only [map_sub, map_pow, MvPolynomial.eval₂Hom_X']
    simp
  rw [h1] at h0
  have hne : (Polynomial.X - Polynomial.X ^ 2 : Polynomial ℚ) ≠ 0 := by
    intro h
    have hc := congrArg (fun q : Polynomial ℚ => q.coeff 1) h
    simp at hc
  exact hne h0

end BirkarProblem6.Rules.A3Loci
