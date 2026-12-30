import BirkarProblem6.Rules.WeierstrassMultStratification
import BirkarProblem6.Ports.GlnLocallyClosedLocus

/-!
# A3 maximality: openness of the pointwise locus **is** maximality of the open subfunctor

This module is the formal bridge between

* the functor-of-points open-locus machine of `constantterm/gln`
  (`BirkarProblem6/Ports/GlnLocallyClosedLocus.lean`,
  `exists_opens_forall_range_subset_iff_eq_univ_of_forall_isOpen`: a base-change-stable *open*
  condition `U R s ⊆ Spec R` on the `R`-valued points of a scheme `E` is cut out by an open
  subscheme `V : E.Opens` with `s.base ⁻¹' V = U R s` for every test point `s`, **and**
  `Set.range s.base ⊆ V ↔ U R s = Set.univ`), and

* our multiplicity strata open subfunctors of axiom **A3**
  (`BirkarProblem6/Rules/WeierstrassMultStratification.lean`: `multBaseOpens F r` is Zariski open
  in `Spec R`, `multBaseOpens_preimage_eq` is exact base-change invariance, and
  `multBaseOpens_baseChange_closed` is the literal-A3 closure).

## What is proved here (zero `sorry`, standard axioms only)

1. `exists_opens_forall_preimage_eq_of_opens`: gln's theorem at the pointwise condition
   `U R s := s.base ⁻¹' V` attached to a *given* open `V : E.Opens`.  It is open (preimage of an
   open) and base-change stable (preimages compose), so gln applies and returns an open `W` with
   `s.base ⁻¹' W = s.base ⁻¹' V` for every test point, together with the `↔ univ` maximality
   clause.  That is the sense in which the functor-of-points description *determines* the locus.
2. `exists_comp_ι_eq_iff_preimage_eq_univ`: the dictionary "a test point factors through the open
   subscheme `V : (Spec R).Opens` iff `V` pulls back to all of `Spec S`", obtained from the
   ported `LocallyClosedRepresentability.exists_comp_ι_eq_iff` and `Set.preimage_eq_univ_iff`.
   This is the concrete reading of gln's `↔ univ` conjunct.
3. `opens_le_of_forall_range_subset_spec`: **maximality**.  If `V, V' : E.Opens` are opens such
   that every test point `s : Spec R ⟶ E` landing in `V'` sees `V` at *all* of its points
   (`s.base ⁻¹' V = univ`), then `V' ≤ V`.  Nothing larger than the pointwise locus is an open
   subfunctor on which the pointwise condition holds — the honest content of "the maximal
   base-change-closed open subfunctor" (compare `docs/FutureWork.md` Tier 3 and
   `I:\birkar-paper-draft\a3-extension-notes.md` §5 B3/D2: the *maximality* of the A3 locus).
   The proof is the affine-basis argument (`Scheme.isBasis_affineOpens`,
   `IsAffineOpen.range_fromSpec`) applied to the chart test point `W.fromSpec`.
4. `factors_through_of_factors` / `range_subset_of_range_subset`: base-change closure of the
   factoring condition through an open subscheme, i.e. the *restricted* and *literal* readings of
   A3 coincide for a locus of the form "factors through an open" (Part A, item A4 of the A3
   notes).  Both are consequences of `openSubfunctor_baseChange_closed` in shape; they are
   recorded here in the `Set.range` vocabulary used by the gln `↔ univ` clause.
5. `exists_opens_forall_range_subset_multBaseOpens`, `isOpen_preimage_multBaseOpens`,
   `multBaseOpens_exists_comp_iff`, `multBaseOpens_maximal`: the above instantiating
   `multBaseOpens F r` — the characteristic-free `(≥ r)`-minimality locus on `ℙ^m_R` — over an
   arbitrary commutative ring `R` and arbitrary `m`.

## Honest boundaries

* **Nothing here enlarges the literal-A3 locus.**  These are formal consequences of an open
  locus being given: they identify "maximality" with "openness of the pointwise locus" and make
  the `↔ univ` clause explicit.  They do **not** produce a family-level `IsSlc` / `IsKlt`
  predicated on geometric fibres, nor the openness theorem for such a predicate (Kollár,
  *Families of Varieties of General Type*, Def–Thm 4.7), nor a `Flat` instance for the glued
  family `X_{f,g} ⟶ B` over a general base.  Those remain open (see `docs/FutureWork.md`).
* `minOpens46 F G` and the `opens` field of an `A3OpenLocus R` (`Rules/WeierstrassA3Loci`, on
  `main` since PR #104) are `(Spec R).Opens` of exactly the same shape as `multBaseOpens`, so
  items 1–4 instantiate at them verbatim (one line each); only `multBaseOpens F r` is
  instantiated explicitly here, to keep this module independent of the `minOpens46` /
  `A3OpenLocus` layer.  That module also records the correction that
  `minOpens46 F G = multBaseOpens F 4 ⊓ multBaseOpens G 6` is **false**
  (`minOpens46_ne_inf_multBaseOpens`): what holds is the inclusion
  `multBaseOpens F 4 ⊓ multBaseOpens G 6 ≤ minOpens46 F G` (`multBaseOpens_inf_le_minOpens46`)
  and its strictness.  Nothing in this module states or uses either.
-/

noncomputable section

-- Same compiler options as `BirkarProblem6/Ports/GlnLocallyClosedLocus.lean`, i.e. the `s2_L1`
-- lean_lib `leanOptions` of gln's `lakefile.toml`: the ported declarations this file applies
-- were elaborated with them.
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

namespace BirkarProblem6.Rules.A3Maximality

open CategoryTheory Limits AlgebraicGeometry
open BirkarProblem6.Rules.MultStratification
open BirkarProblem6.Ports.GlnLocallyClosedLocus
open BirkarProblem6.Ports.GlnLocallyClosedLocus.LocallyClosedRepresentability

universe u

/-! ## 1. The pointwise condition of a fixed open subscheme, and gln's representation theorem -/

/-- **gln's representation theorem at the pointwise condition attached to a given open `V`.**

For `V : E.Opens`, the condition `U R s := s.base ⁻¹' V` on a test point
`s : Spec R ⟶ E` is open (`IsOpen.preimage`) and base-change stable (preimages compose).
`exists_opens_forall_range_subset_iff_eq_univ_of_forall_isOpen` therefore produces an open
subscheme `W : E.Opens` whose functor of points is `U` for every test point, together with the
clause `Set.range s.base ⊆ W ↔ s.base ⁻¹' V = Set.univ`. -/
theorem exists_opens_forall_preimage_eq_of_opens {E : Scheme.{u}} (V : E.Opens) :
    ∃ W : E.Opens,
      (∀ (R : Type u) [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E),
        s.base ⁻¹' (W : Set E) = s.base ⁻¹' (V : Set E)) ∧
      ∀ (R : Type u) [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E),
        Set.range s.base ⊆ (W : Set E) ↔ s.base ⁻¹' (V : Set E) = Set.univ := by
  classical
  refine exists_opens_forall_range_subset_iff_eq_univ_of_forall_isOpen E
    (fun R _ s => s.base ⁻¹' (V : Set E)) ?_ ?_
  · intro R _ s
    exact IsOpen.preimage s.continuous V.isOpen
  · intro R R' _ _ ψ s
    ext x
    simp only [Set.mem_preimage, Scheme.Hom.comp_apply]

/-- **The `↔ univ` clause in the factoring vocabulary**: for an open subscheme `V` of an affine
scheme `Spec R`, a test point `s : Spec S ⟶ Spec R` factors through `V` if and only if `V` pulls
back to all of `Spec S`. -/
theorem exists_comp_ι_eq_iff_preimage_eq_univ
    {R : Type u} [CommRing R] (V : (Spec (CommRingCat.of R)).Opens)
    (S : Type u) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)) :
    (∃ y : Spec (CommRingCat.of S) ⟶ ↑V, y ≫ V.ι = s) ↔
      s.base ⁻¹' (V : Set (Spec (CommRingCat.of R))) = Set.univ :=
  (exists_comp_ι_eq_iff V s).trans Set.preimage_eq_univ_iff.symm

/-! ## 2. Maximality: nothing larger is an open subfunctor on which the condition holds -/

/-- **Maximality of the open locus cut out by a pointwise condition.**

If `V, V' : E.Opens` are opens of `E` such that every test point `s : Spec R ⟶ E` factoring
through `V'` sees `V` at *all* of its points (`s.base ⁻¹' V = univ`), then `V' ≤ V`.

So an open subscheme cannot strictly contain the pointwise locus and still have the pointwise
condition hold everywhere: `Sets`-theoretically, the pointwise locus is the **largest** open
subfunctor satisfying the condition at every test point.

Proof: for `x ∈ V'`, the affine-open basis `Scheme.isBasis_affineOpens` gives an affine open
`W ≤ V'` with `x ∈ W`; the chart test point `s := W.fromSpec : Spec Γ(E, W) ⟶ E` has range
exactly `W` (`IsAffineOpen.range_fromSpec`), so `s.base ⁻¹' V = univ`, and `x` is in the range
of `s`. -/
theorem opens_le_of_forall_range_subset_spec {E : Scheme.{u}} {V V' : E.Opens}
    (h : ∀ (R : Type u) [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E),
      Set.range s.base ⊆ (V' : Set E) → s.base ⁻¹' (V : Set E) = Set.univ) :
    V' ≤ V := by
  intro x hx
  obtain ⟨W, hWaff, hxW, hWV'⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp E.isBasis_affineOpens) (show x ∈ V' from hx)
  have hW : IsAffineOpen W := hWaff
  have hrange : Set.range hW.fromSpec ⊆ (V' : Set E) := by
    rw [IsAffineOpen.range_fromSpec]
    exact hWV'
  have hpre : hW.fromSpec ⁻¹' (V : Set E) = Set.univ :=
    h (Γ(E, W)) hW.fromSpec hrange
  have hxr : x ∈ Set.range hW.fromSpec := by
    rw [IsAffineOpen.range_fromSpec]
    exact hxW
  obtain ⟨y, hy⟩ := hxr
  have h1 : y ∈ hW.fromSpec ⁻¹' (V : Set E) := by
    rw [hpre]
    trivial
  rw [Set.mem_preimage] at h1
  rw [hy] at h1
  exact h1

/-! ## 3. Restricted versus literal A3 for a locus given by factoring through an open -/

/-- **Base-change closure of factoring through an open subscheme.**  If `x : S ⟶ E` factors
through `V : E.Opens`, then so does `g ≫ x` for every `g : T ⟶ S`. -/
theorem factors_through_of_factors {E : Scheme.{u}} (V : E.Opens) {S T : Scheme.{u}}
    (g : T ⟶ S) (x : S ⟶ E) (hx : ∃ y : S ⟶ ↑V, y ≫ V.ι = x) :
    ∃ z : T ⟶ ↑V, z ≫ V.ι = g ≫ x := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨g ≫ y, Category.assoc g y V.ι⟩

/-- **The literal-quantifier form**: the image of a test point inside `V` stays inside `V` after
every base change.  Together with `exists_comp_ι_eq_iff` this is the equivalence of the
*restricted* and *literal* readings of axiom A3 for an open subfunctor. -/
theorem range_subset_of_range_subset {E : Scheme.{u}} (V : E.Opens) {S T : Scheme.{u}}
    (g : T ⟶ S) (x : S ⟶ E) (hx : Set.range x.base ⊆ (V : Set E)) :
    Set.range (g ≫ x).base ⊆ (V : Set E) := by
  rintro _ ⟨t, rfl⟩
  rw [Scheme.Hom.comp_apply]
  exact hx ⟨g.base t, rfl⟩

/-! ## 4. The multiplicity loci `multBaseOpens F r` -/

/-- **The `IsOpen` pointwise description of `multBaseOpens F r`**: over any test point the
`(≥ r)`-minimality locus pulls back to an open subset. -/
theorem isOpen_preimage_multBaseOpens {R : Type u} [CommRing R] {m : ℕ}
    (F : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (r : ℕ)
    (S : Type u) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)) :
    IsOpen (s.base ⁻¹' (multBaseOpens F r : Set (Spec (CommRingCat.of R)))) :=
  IsOpen.preimage s.continuous (multBaseOpens F r).isOpen

/-- **The `↔ univ` maximality clause for `multBaseOpens F r`**: a test point
`s : Spec S ⟶ Spec R` factors through the `(≥ r)`-minimality locus if and only if that locus
pulls back to all of `Spec S`. -/
theorem multBaseOpens_exists_comp_iff {R : Type u} [CommRing R] {m : ℕ}
    (F : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (r : ℕ)
    (S : Type u) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)) :
    (∃ y : Spec (CommRingCat.of S) ⟶ ↑(multBaseOpens F r),
        y ≫ (multBaseOpens F r).ι = s) ↔
      s.base ⁻¹' (multBaseOpens F r : Set (Spec (CommRingCat.of R))) = Set.univ :=
  exists_comp_ι_eq_iff_preimage_eq_univ (multBaseOpens F r) S s

/-- **gln's representation theorem at `V = multBaseOpens F r`.** -/
theorem exists_opens_forall_range_subset_multBaseOpens {R : Type u} [CommRing R] {m : ℕ}
    (F : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (r : ℕ) :
    ∃ W : (Spec (CommRingCat.of R)).Opens,
      (∀ (S : Type u) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)),
        s.base ⁻¹' (W : Set (Spec (CommRingCat.of R))) =
          s.base ⁻¹' (multBaseOpens F r : Set (Spec (CommRingCat.of R)))) ∧
      ∀ (S : Type u) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)),
        Set.range s.base ⊆ (W : Set (Spec (CommRingCat.of R))) ↔
          s.base ⁻¹' (multBaseOpens F r : Set (Spec (CommRingCat.of R))) = Set.univ :=
  exists_opens_forall_preimage_eq_of_opens (multBaseOpens F r)

/-- **Maximality of the `(≥ r)`-minimality locus `multBaseOpens F r`.**  Any open subscheme
`V'` of `Spec R` on which the `(≥ r)`-minimality condition holds at every point of every test
point that lands in `V'` is contained in `multBaseOpens F r`. -/
theorem multBaseOpens_maximal {R : Type u} [CommRing R] {m : ℕ}
    (F : MvPolynomial (ULift.{u} (Fin (m + 1))) R) (r : ℕ)
    {V' : (Spec (CommRingCat.of R)).Opens}
    (hV' : ∀ (S : Type u) [CommRing S]
      (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)),
      Set.range s.base ⊆ (V' : Set (Spec (CommRingCat.of R))) →
        s.base ⁻¹' (multBaseOpens F r : Set (Spec (CommRingCat.of R))) = Set.univ) :
    V' ≤ multBaseOpens F r :=
  opens_le_of_forall_range_subset_spec hV'

end BirkarProblem6.Rules.A3Maximality
