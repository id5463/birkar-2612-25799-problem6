# Origin-free `R_2(L)` divisor rule: proof and Lean integration specification

This note is the exact mathematical contract for turning the verified `PolarizedFlexLevel`
and `WeierstrassJetWronskian` cores into a Birkar §3.1 rule. It is not a claim that the
remaining scheme-level steps are already formalized in the `v4.34.1` repository.

## 1. Exact source subfunctor

Fix characteristic `0` (or a field `k` of characteristic zero), and let bases `S,T` range
over reduced locally Noetherian `k`-schemes, as in paper lines 785–829.

Source numerical data:
`Ξ = (1, Φ_0, {3}, 3t)` (`d = 1`, `c = 0`, so boundary `B = 0` and `Φ_0 = {0}`).

Define `F ⊆ 𝔉_slc(1, Φ_0, {3}, 3t)` as the subfunctor whose families `(X,B),A → S` are
isomorphism classes (isomorphism preserves `B` and `A`, paper line 805) represented by:

1. `p : X → S` smooth, projective, relative dimension `1`, with geometrically integral
   geometric fibers (hence smooth projective curves of genus `1`; connected fibers follow
   from geometric integrality plus smoothness/pointedness or from the elliptic polarization).
2. `B = 0` (hence `B = c·M` with `c = 0`, coefficients `0 ∈ Φ_0`).
3. `A` lies in the image `Pic(X/S) ↪ MCl(X/S)` (paper line 639) and has degree `3` on every
   geometric fiber. (Equivalently `A` is a relative Cartier class with `deg A_s = 3`.)

Verification that these representatives lie in `𝔉_slc(1, Φ_0, {3}, 3t)` on every geometric
fiber `(E,0), A_E`:

- `(E,0)` is a projective connected smooth curve, hence normal and slc, of dimension `1`;
  coefficients of `B = 0` belong to `Φ_0`.
- `K_E ~ 0`, so `K_E` is semi-ample and defines the constant contraction `f : E → Z` to a point
  (`Z = Spec field`; paper lines 773–778).
- `A_E` has degree `3 > 0` on a projective curve, hence is globally ample (`A` ample over `Z`).
- `vol(A_E) = deg A_E = 3 ∈ {3}` (the global-volume reading for `K_E+B≡0`, paper line 776).
- `vol(K_E + tA_E) = deg(tA_E) = 3t = σ(t)` for `t > 0` (paper lines 766–771, 777).
- Family local stability of `(X,0) → S`: `X → S` is smooth and projective; boundary is `0`,
  relative canonical sheaf is a line bundle, and all fibers are smooth curves (`slc`). This
  is the smooth-family instance of local stability (Kollár Def–Thm 4.7).

Non-emptiness: over `S = Spec ℂ` take any elliptic curve `E` and `L = O_E(3O)`, so
`A = [L] ∈ Pic(X)` has degree `3`. (Any plane cubic with smooth discriminant works.)

Subfunctor closure (paper lines 818–824): for any morphism `T → S` between reduced locally
Noetherian bases, smooth projective relative curves, geometric integrality, `B = 0`, `Pic`
membership, and fiber degree `3` are all preserved under pullback of families and classes.
Thus `F` is a genuine subfunctor of `𝔉_slc` on isomorphism classes, with no external section
or coordinate data in objects.

## 2. Assigned divisor and exact canonicality on `Pic(X/S)` classes

For a family `p : X → S` in `F` and a representative invertible sheaf `L` on `X` whose class
is `A` (degree `3` on fibers), define the assigned divisor using **`m = 2`**:

`D_{R}(X/S, 0, A) := R_2(X/S, L) = Z(s_2)` (`c' = 1`, `N_R = R_2`, an integral divisor).

Justification of the fiberwise hypotheses of `cor-relative-wronskians` (lines 6858–6883)
and `prop-relative-jet-divisors` (lines 2968–3031):

1. `p` is smooth, separated, projective, relative dimension `1`, with geometrically integral
   fibers — given by source domain.
2. On each geometric curve `(E, L_E)` of genus `g = 1` and `deg L_E = 3 > 0`, Riemann–Roch gives
   `χ(L_E) = deg L_E + 1 − g = 3` and vanishing `h¹(L_E) = 0` (since `deg L_E > 2g−2 = 0`).
   Hence `h⁰(L_E) = 3 = m + 1` for `m = 2`. By `lem-wronskian` (lines 6725–6733), `(E, L_E)` is
   `2`-jet stable; its jet evaluation map is therefore an isomorphism at the generic point,
   verifying `prop-relative-jet-divisors` hypothesis (2).
3. The family hypothesis `H = p_* L` locally free of rank `m+1 = 3` with formation commuting
   with arbitrary base change holds by Riemann–Roch + cohomology base change for the flat
   projective family (`deg L_E = 3` constant and `h¹ = 0` on all fibers). In the literature
   ledger this is an external classical theorem (Grothendieck/EGA or Stacks cohomology base
   change + RR), explicitly cited — not one of Birkar's own lemmas to be axiomatized.

Under these, `cor-relative-wronskians` with `m = 2`, `ℓ = 3`, `g = 1` gives:
- `R_2` is finite and flat over `S`, and by `prop-relative-jet-divisors` (1) it is a relative
  effective Cartier divisor (so also a relative Mumford divisor, paper lines 617–623);
- fibrewise degree `(m+1)(ℓ + m(g−1)) = 3·3 = ℓ² = 9` (`cor-relative-wronskians`, lines 6874–6882);
- strict base-change compatibility `R_2(X_T/T, L_T) = g_X^* R_2(X/S, L)` (line 3005) and
  isomorphism invariance for isomorphisms of families with their line bundles (line 3029).

### Representative-independence under `L ↦ L ⊗ p^* N` (`N ∈ Pic(S)`)

We need invariance under representatives of the same class in `Pic(X/S)` (relative Picard
group modulo base pullbacks). By projection formula and the rank-3 assumption:

- `p_*(L ⊗ p^* N) ≅ p_* L ⊗ N` on `S`, so `p^* p_*(L ⊗ p^* N) ≅ (p^* p_* L) ⊗ p^* N` on `X`;
- relative principal parts of order `m` commute with tensoring by a line bundle pulled back
  from the base (relative differentials of base-pulled functions vanish along fibers):
  `P^m(L ⊗ p^* N) ≅ P^m(L) ⊗ p^* N`.

Consequently both source and target rank-`r` determinants (`r = r_{1,2} = 3`) twist by the
SAME factor `(p^* N)^{⊗ 3}`:

- `det P^m(L ⊗ p^* N) ≅ det P^m(L) ⊗ (p^* N)^{⊗3}`;
- `det(p^* p_*(L ⊗ p^* N)) ≅ det(p^* p_* L) ⊗ (p^* N)^{⊗3}`.

In the normalized line bundle from paper lines 2985–2988,
`M_m(L) := det P^m(L) ⊗ (det p^* p_* L)^{-1}`, the two `(p^* N)^{⊗3}` factors cancel exactly:
`M_m(L ⊗ p^* N) ≅ M_m(L)`. Under the corresponding identification, the normalized
determinant section `det j^m` is unchanged (`j^m_{L⊗p^*N}` factors as `j^m_L ⊗ id` on the
relevant modules), so the zero schemes are **strictly equal as closed subschemes of `X`**:

`R_2(X/S, L ⊗ p^* N) = R_2(X/S, L)`.

This also matches the line-bundle formula (paper lines 3017–3027): `O(R_2)` is isomorphic to
`L^{⊗3} ⊗ ω_{X/S}^{⊗3} ⊗ (det p^* p_* L)^{-1}`, and `(p^* N)^{⊗3}` in the `L³` factor cancels
the `(p^* N)^{⊗3}` factor in `(det p^* p_* L)^{-1}`.

Therefore `assign` is independent of the representative line bundle of `A ∈ Pic(X/S)` and
defines a function on isomorphism classes of `Pic`-polarized families in `F`. Together with
strict base change above, both Axiom (2) (for isomorphisms preserving `B` and `A`, via
functoriality of relative Pic classes and the line-bundle jet map) and Axiom (3) hold.

## 3. Geometric and target fiber conditions

Target data: **`Ξ' = (1, Φ_{1}, {1, 9}, 9t)`**, `c' = 1`, `N_R = R_2` (integral Cartier).

For a geometric fiber `(E,0), A_E` with representative `L_E` (`deg L_E = 3`, genus `1`):

1. `(E,0)` is projective, connected, smooth, hence slc, dimension `1`; coefficients of `B = 0`
   and of `D_R = R_2` are integers (`0` or `1` as shown below), all in `Φ_1`; `D_R ≥ 0` is
   effective. Also `D_R = 1 · N_R` with `N_R` an effective relative Mumford divisor, and
   `B = 0 = 1 · 0`, satisfying family expressions (lines 966–967).
2. `K_E ~ 0` semi-ample, constant contraction `f` to `Z = Spec k`, `D_R` ample over `Z` because
   `deg D_R = 9 > 0` on a projective curve. Equivalently `D_R ~ 3A + 3K_E` in `MCl`
   (`r_{1,2} = 3`, `c_{1,2} = 3`, so `r A + c K_E = 3A` on an elliptic curve), matching Prop 3.4
   with `a = 3 > 0`, `b = 0`.
3. Small-`t` `slc` (sharp klt interval):
   - `lem-wronskian` gives `mult_x R_2 = Σ_{i=0}^2 (a_i(x) - i)` for vanishing sequence
     `a_0 < a_1 < a_2` (line 6751). In the complete linear system `|L_E|` (`h⁰ = 3`) on a smooth
     plane cubic embedding, `a_0 = 0` (a line avoiding `x` exists by dimension count) and
     `a_1 = 1` (a non-tangent line through `x` exists and cuts `x` simply).
   - Every section restricting a line has divisor of degree `3`, so vanishing order at `x`
     is at most `3` by Bézout; for `a_2 > a_1 = 1` we get `a_2 ∈ {2, 3}` (`n = 2` ordinary
     point, `n = 3` flex). Hence vanishing sequence is `(0,1,n)` and multiplicity is `n−2 ∈ {0,1}`.
   - Total degree is `9`, so all nine points counted with multiplicity occur and `D_R` is a
     sum of `9` **distinct** points with coefficient `1`.
   - On a smooth curve, every divisorial valuation at a closed point has log discrepancy
     `1 − t·m_p` for `(E, tD_R)`. For `0 ≤ t < 1` all `t·m_p ≤ t < 1` (klt, hence lc/slc).
     At `t = 1` each of the `9` points has log discrepancy `0` (lc, not klt). So the uniform
     klt interval across all fibers is exactly `0 ≤ t < 1`.
4. Family local stability `(X, tD_R) → S` for small rational `t` (paper line 970): using the
   uniform rational interval `[0, 1]` of `lc` on all geometric fibers and `K_{X/S} + tD_R`
   globally `ℚ`-Cartier (`D_R` is Cartier, `t` rational) with `tD_R` from relative Mumford
   divisors, Kollár Definition–Theorem 4.7 (external citation, used in the paper at lines
   2591–2597) gives local stability for rational `t ∈ [0,1]`. This is an external literature
   bridge in the ledger or a ported theorem — not a Birkar-paper lemma.
5. Volume conditions for `Ξ'`:
   - General fibers of constant `f` are zero-dimensional points (with paper's convention
     `vol = 1`, line 780) while literal global volume reading under `K+B≡0` (line 776) gives
     `D_R^1 = 9`; `Γ' = {1, 9}` is a finite subset of `ℚ_{>0}` containing the actual value
     under either reading (paper explicitly allows non-minimal `Γ'`, lines 1059–1061).
   - `vol(K_E + t D_R) = deg(t D_R) = 9t` for `0 < t ≪ 1` (`σ'(t) = 9t`), and also equals
     `targetVolumePoly 1 3 0 (3t)` = `9t` (proved in `PolarizedFlexLevel.lean`).
   - Source `c = 0`, target `c' = 1` gives `c/c' = 0 ∈ ℤ_{≥0}` (lines 1023).

## 4. Reconstructibility (Prop 3.8 route)

This is stronger than §3.1 requires but true on our domain.

- Because `D_L = R_2` is reduced with all 9 point coefficients equal to `1` (step 3 above),
  equality `D_L = D_{L'}` as divisors on a fixed smooth curve implies equality of the
  underlying 9-point **sets** `S_L = S_{L'}`, where `S_L = {p : O_E(3p) ≅ L}` (a coset of `E[3]`).
- Both sets are non-empty (`ℓ=3` division on an elliptic curve over algebraically closed
  field of char `0` is surjective). Choose any common point `p ∈ S_L = S_{L'}`. By definition
  `O_E(3p) ≅ L` and `O_E(3p) ≅ L'`, hence **`L ≅ L'`** directly — without invoking the
  non-torsion-freeness of `Pic^0(E)` and without merely deducing `3(L−L') = 0`.
- To lift to family classes over base `S`: equality of relative Cartier divisors `D_R(L) =
  D_R(L')` implies equality on every geometric fiber (paper line 3009–3015 gives fiber
  restriction of `R_2`), so `L_E ≅ L'_E` on every geometric fiber. For a smooth projective
  geometrically integral curve family over reduced locally Noetherian `S`, `p_* O_X ≅ O_S`
  (with base change); by the seesaw theorem (external classical citation) two line bundles
  isomorphic on all geometric fibers differ by a pullback `p^* N` from `Pic(S)`. Therefore
  `[L] = [L']` in `Pic(X/S)`, and hence in `MCl(X/S)` by `Pic(X/S) ↪ MCl(X/S)`.
- By paper Prop 3.8 (`prop-reconstruction-criterion`, lines 1401–1413), the rule is
  reconstructible. Note again: only **equality of actual reduced divisors** gives this; class
  equality `D_L ∼ D_{L'}` alone (`L³ ≅ L'³`) would leave the `E[3]` torsor ambiguity.

## 5. Lean integration checklist (toolchain-neutral spec)

Target formal objects and exact source files in current `birkar-2612-25799-problem6`:

Already cloud-verified on `main` (`986d9ae`, 517 audited declarations):
- `PolarizedFlexLevel.lean` (PR #6):
  - `levelFlex_parameter_injective` / `levelFlex_set_eq_iff` (pure group level-set model of
    reconstructibility, no parameter torsion-free assumption);
  - `levelFlex_disjoint_of_ne`, `levelFlex_natCard_eq_torsion` and `levelFlex_concrete_card_nine`
    (coset/cardinality model);
  - `levelFlex_smooth_klt_coeff_interval`, `levelFlex_t_one_coeff_eq_one`;
  - `levelFlexTargetC`, `levelFlexTargetGamma`, `levelFlexTargetSigma` and proofs of
    `c' > 0`, `c/c' ∈ ℤ`, `Φ_1` membership, `Γ'` positivity and `9 ∈ Γ'`, and
    `levelFlex_targetVolumePoly_consistency`.
- `WeierstrassFlexProjective.lean` (PR #3) and `WeierstrassFlex.lean` (PR #1): explicit
  Cartier / rank-9 (`Q_Z × k`) and rank-8 coordinate-ring calculations for `L = O_E(3O)` on
  short Weierstrass curves (arbitrary field `k`, `3 ≠ 0`, including `Δ = 0` and `char k = 2`).
- `WeierstrassJetWronskian.lean` (PR #7): explicit `2`-jet determinant identity
  `det M₂ = 2 Ψ₃(x) + 24x(y² − (x³+fx+g))` and unit-`2` principal ideal equality.
- `WeierstrassPsiSeparable.lean` (PR #8): Bézout separability and squarefreeness of `Ψ₃`
  (`12 ≠ 0`, `Δ ≠ 0`).
- `RelativePicLevelBridge.lean` (PR #10): seesaw-to-relative-class quotient bridge.
- `WeierstrassJetCartierBridge.lean` (PR #11): 2-jet determinant ideal equals Cartier flex
  section in `W.toAffine.CoordinateRing`.
- `WeierstrassFlexPointSet.lean` (PR #12): exact 8-point affine flex set (`Set.ncard = 8`,
  algebraically closed `k`, `12 ≠ 0`, `Δ ≠ 0`).
- `WeierstrassFlexSupportPoints.lean` (PR #13): 8 distinct maximal-ideal closed points in
  flex Cartier support.

Pending PR:
- PR #14 (`agent/flex-reduced-quotient`, `6e76a8a`, `WeierstrassFlexReducedQuotient.lean`):
  smooth affine flex quotient `IsReduced` (4 minor compiler errors in CI run `50993349421`).

Reuse before writing (2026-12-22 lookup audit — see [`docs/ExternalLean4LookupReport2026.md`](ExternalLean4LookupReport2026.md) §6):
- **`kangxyz/aglib` (`4f65be4e`, Lake dep, `v4.34.1`):** check `Curves/Picard/*` and
  `RightDerivedFunctorPlus/BaseChange/*` before writing new relative curve Picard or base-change lemmas.
- **`openai/math` (`25d68c07`, `v4.34.1`, non-dep):** `Quotients/FiniteDescent/Seesaw.lean`
  (`Scheme.{u}`) and `Divisors/LineBundles/Relative/CartierBaseChange.lean` (`Scheme.{0}`).
- **`TauCetiProject/TauCeti` (`98f1a4b6`, Apache-2.0, `v4.38.0-rc2`, non-dep):** reference for
  `Modules/FittingIdeal/Pullback.lean`, `PicardFunctor/Abel/GenusOne.lean`, and `Div_{X/S}`.
- **`AxiomMath/MMP` (`53e5ba1a`, `v4.36.0`, non-dep):** reference for
  `MMP/Abundance/Curve/SlcPrescribedSections.lean` and `Positivity/Kleiman/RelativeCartier.lean`.

Needed from full-paper repository (priority requested of `paper-owner`):
1. Paper labels `r_{d,m}` / `c_{d,m}` and numerical identities (`r_{1,2} = 3`, `c_{1,2} = 3`,
   `c_{1,m} = m(m+1)/2`); `PhiSet` / coefficient arithmetic (already `coeffSet` in `Basic.lean`).
2. Paper theorem labels `prop-relative-jet-divisors` (lines 2968–3031), `lem-wronskian`
   (6725–6753), and `cor-relative-wronskians` (6858–6897) proved without axioms for Birkar's
   own results. Their internal dependencies on external classical theorems (determinantal
   Fitting/divisor facts, cohomology base change) may use PaperLib library or audited external
   citations according to the ledger policy.
3. Scheme-level structures for `Pic(X/S)` and `MCl(X/S)` (Birkar's Mumford class group),
   `IsRelativeEffectiveCartier` / relative Mumford divisor (Aglib and PaperLib APIs), `IsSLC` /
   `IsKlt` for curves, and a `vol` function or self-intersection definition with external
   lemmas connecting volume to degree/intersection on projective curves (external literature).
4. External literature bridges in ledger: Riemann–Roch on curves, cohomology base change,
   projection formula, seesaw theorem, Kollár Def–Thm 4.7. All must be cited to external works
   (`Mumford`, `Kollár–Moduli`, `EGA IV`, `Stacks Project`), never marked as Birkar's own
   theorems.

Once these exist, construct `F` as above, `S' = 𝔖_{Ξ'}`, `smmObj x D` = the exact target
family membership predicate (including `N_R` being relative Mumford, `D_R = c'N_R`,
fiberwise `Ξ'`-stable minimal model and family local stability), and `toSMM x D h` returning
the target object containing `(x pair, D)` rather than discarding `D`. Apply
`PseudoFunctorialDivisorRule.toNatTrans` to obtain `F ⟶ S_{Ξ'}` without needing coarse moduli
spaces. Coarse moduli `M_F`, `M_{Ξ'}` and `ρ_R` quasi-finiteness/projective compactification
are separate downstream milestones.
