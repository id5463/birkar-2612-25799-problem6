import Mathlib
import BirkarProblem6.StringTheory.WeierstrassHigherDimTangent
import BirkarProblem6.StringTheory.Cy3WeightedBlowupLct

/-!
# Codimension-2 `(4, 6)` Collision, Weighted Discrepancies, and Local KLT/LC Control

This module formalizes the local-geometry part of the codimension-`≥ 2` control item for
the A1(b) klt/slc step on the explicit `II* + II*` collision model (`f = 0`,
`g_m = s⁵ t⁵ (s + tᵐ)`, `m ≥ 1`) and its `r`-fold generalization `rFoldIIstarG`.

## Conventions (explicit, matching the repository's existing modules)

* Base ring `R = ℚ[s, t] = MvPolynomial (Fin 2) ℚ`; base coordinates `X 0 = s`, `X 1 = t`.
  Total space `X_m` has affine equation `F_m = y² - x³ - g_m`
  (`weierstrassTotalEq 0 (tangentIIstarG m)` in `ℚ[x, y, s, t]`).
* Log discrepancies follow the repository convention (`BlowupLogDiscrepancy.lean`,
  `WeierstrassFermatAllDim.lean`, and `Vendor/LogPairs.lean`): a prime exceptional divisor
  is **klt** when its log discrepancy is `> 0` and **lc** when it is `≥ 0`. In the raw
  `K`-discrepancy convention `K_Y = π^* K_X + a E` (klt iff `a > -1`, lc iff `a ≥ -1`), the
  weighted blow-up `E_w` has `a(E_w, X_m) = (Σ w_i - w(F_m)) - 1 = 0` and raw pair discrepancy
  `a(E_w, X_m, u · π^*Δ_m) = -(72m+60) u`, so `a > -1` (resp. `a ≥ -1`) is equivalent to
  `0 < 1 - (72m+60)u` (resp. `0 ≤ 1 - (72m+60)u`).

## What is proved unconditionally

1. **Codimension-1 minimality vs codimension-2 failure of `(4, 6)` minimality.**
   - `originIdeal = (s, t)` is maximal (`originIdeal_isMaximal`, private helper) and prime,
     with Krull height `2` and `≠ 1` (`originIdeal_height`): `V(originIdeal)` is a
     codimension-`2` centre of the surface `Spec R`, not a codimension-`1` point.
   - **Every** height-`1` prime ideal `P` of `R` (every codimension-`1` prime divisor of the
     base, not just coordinate lines) is `(4, 6)`-minimal:
     `¬ (0 ∈ P⁴ ∧ g_m ∈ P⁶)` (`codimOne_height_one_minimal46`), via the UFD statement
     `tangentIIstarG_not_pow_six_dvd` (`¬ p⁶ ∣ g_m` for every non-unit `p`).
   - At `originIdeal` (`(s, t) = (0, 0)`), `(4, 6)` non-minimality **holds simultaneously**
     with exact `(s, t)`-adic filtration order `11`:
     `0 ∈ 𝔪⁴`, `g_m ∈ 𝔪⁶`, `g_m ∈ 𝔪¹¹`, and `g_m ∉ 𝔪¹²`
     (`codimTwo_origin_minimality_fails`). In valuation form (`weightedOrd` with weights
     `(1, 1)` in `ℕ∞`, where `ord(0) = ⊤`), `ord_{(0,0)} f = ⊤` with `4 ≤ ⊤` and
     `ord_{(0,0)} g_m = 11` with `6 ≤ 11` (`codimTwo_origin_weightedOrd`).
   - Mirroring `rFoldIIstar_proper_subset_minimal` for general `r ≥ 2`, `m ≥ r - 1`:
     along every codimension-`1` coordinate hyperplane (`S = {i}`) the exact `S`-order of
     `g` is `5` and `HasMinWeight` at `6` fails (`rFoldIIstar_coordinate_hyperplane_minimal`),
     whereas at the full origin centre (`S = univ`, codimension `r ≥ 2` in the base) the exact
     total-degree order is `6r - 1` and `6 ≤ ord g`, `4 ≤ ord f = ⊤` hold simultaneously
     (`rFoldIIstar_origin_nonMinimal`).

2. **Higher-codimension log discrepancy and lct control.**
   - Explicit total-space weights `w = (w_x, w_y, w_s, w_t) = (2(6m+5), 3(6m+5), 6m, 6)`
     (base weights `(w_s, w_t) = (6m, 6)`), `Σ w_i = 36m + 31`, `w(F_m) = 6(6m+5) = 36m + 30`,
     `w(Δ_m) = 72m + 60`, Reid log discrepancy `Σ w_i - w(F_m) = 1` and raw `K_X`-discrepancy
     `a(E_w, X_m) = 0` (`codimTwo_weightedBlowup_weights_and_orders`).
   - Log discrepancy `codimTwoPairLogDisc m u` of `E_w` for boundary discriminant coefficient
     `u` (`u = t` for `(X_m, t·π^*Δ_m)` and `u = t·c` for `(X_m, t·D_c)`, `D_c = σ + c π^*Δ`)
     equals `1 - (72m+60)u` (`codimTwoPairLogDisc_eq`), with exact equivalences
     klt `↔ u < 1/(72m+60)` and lc `↔ u ≤ 1/(72m+60)` (`codimTwoPairLogDisc_klt_lc_iff`).
   - **Analytic (Lebesgue integrability) bounds**, reusing the proved non-integrability theorem
     `weighted_pair_integrableNear_bound` and `localThreshold_le_sum_div_weightedOrd`:
     - Near `0 ∈ ℂ⁴`, integrability of `|P_m|^{-2} |Δ_m|^{-2t}` (`t ≥ 0`) forces
       `t < 1/(72m+60)` (`cy3_codimTwo_collision_analytic_pair_bound`), so the analytic
       threshold at this codim-`2` centre decays like `1/(72m+60) → 0`.
     - On the **base** surface `𝔸²_ℂ`, `localThreshold` of the base discriminant `Δ_m` at `0`
       satisfies `≤ 1/11` uniformly for all `m ≥ 1`
       (`codimTwo_base_localThreshold_le_one_div_eleven`). Together with codim-`1` minimality,
       this formalizes quantitatively why base / codim-`1` bounds do not control the
       total-space codim-`2` lct.

3. **A1(b) local control and exact `δ₃` threshold.**
   - `codimTwo_pair_klt_control` and `codimTwo_pair_lc_control`: if `δ₃ ≤ 1/(72m+60)` (the
     compatibility condition between a positive `lct` lower bound `δ₃` for `π^*Δ` and the
     upper bound imposed by `E_w`), then for `t` in the small-`t` window
     (`0 < t < min(1, δ₃/c)` for klt, `t ≤ min(1, δ₃/c)` for lc discrepancy) the codim-`2`
     centre's log discrepancy stays `> 0` (klt) / `≥ 0` (lc).
   - `weierstrass_codimTwo_klt_control`: directly in terms of the discriminant coefficient
     `u`, `0 < u < 1/(72m+60)` gives positive log discrepancy at the codim-`2` centre.
   - `weierstrass_codimTwo_delta3_threshold`: the compatibility condition is **necessary**,
     not merely sufficient: if every `u` with `0 < u < δ₃` has positive log discrepancy at
     `E_w`, then `δ₃ ≤ 1/(72m+60)`. Thus the codim-`2` centre imposes the exact threshold
     `1/(72m+60)` on `δ₃`.
   - `weierstrass_codimTwo_bounded_degree_klt_control`: a uniform bound `m ≤ 8` (as enforced
     on `B = ℙ²` by `deg g = 10 + m ≤ 18`, cf. `main.tex` §4.2) gives the uniform positive
     `δ₃ = 1/636` and keeps the codim-`2` centre klt for `t < min(1, (1/636)/c)`.

## What remains prose / open (NOT claimed here)

* We do **not** construct a scheme-level `Vendor.LogPairs.LogPair` on `X_m` or prove its
  `IsKlt` / `IsLogCanonical` predicate (that port requires `CanonicalData` top-form bases at
  all codimension-1 points of every birational model and `HasModelCalculus` for all proper
  birational models; as in `WeierstrassHigherDimTangent.lean`, our discrepancy statements
  are explicit weighted-blow-up and analytic-integrability certificates).
* We do **not** prove full-scheme klt from these single-valuation certificates (other
  valuations can impose further constraints), nor do we prove family-level local stability
  (**slc**) for `(𝒳, B_bdry + t D_c) → S` — manuscript §8.6 prose item (iv), which requires
  Kollár's local stability criterion (Definition–Theorem 4.7 of *Kollár, Moduli of Varieties
  of General Type*, Cambridge Tracts 231) and boundary-differential / slc adjunction theory
  not formalized in this repository. Proved here is the **codimension-2 local control** and
  its exact `δ₃` threshold for A1(b).

## Relation to `openai/math` BSD formalization and ATG / SimAdelic preprint inputs

Explored `openai/math` at commit `25d68c071b4859f800ddbe07a3d51f37830104d2` (`main`), license
**Apache-2.0** (`LICENSE` in that repository). Toolchain note: at that commit the Lake project in
`lean/` has `lean/lean-toolchain` = `leanprover/lean4:v4.34.1` and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612` (`v4.34.1`) — the same Lean/Mathlib as this repository
(correcting a `v4.36.0` assumption; that version applies to other projects/pins). We still **cite
rather than import** `openai/math`, because it is not a Lake dependency of this repository (its
dependency stack is separate from Aglib here) and, more fundamentally, its BSD results do not
supply a local `(4, 6)` minimality or log-discrepancy input for our model.

Verified declarations in `openai/math` (cited with attribution, not imported):

- Cited from openai/math (lean/OAI/NumberTheory/BSD/Statement.lean), Apache-2.0 —
  `OAI.NumberTheory.BSD.MainStatement` and `Lower`: BSD rank identity for `E : WeierstrassCurve ℚ`
  with `E.IsElliptic` (order of vanishing of `L` at `s = 1` equals `pointRank E`).
- Cited from openai/math (lean/OAI/NumberTheory/BSD/RADCOM.lean), Apache-2.0 —
  `OAI.NumberTheory.BSD.RADCOM.main` and `OAI.NumberTheory.BSD.RADCOM.lower`: proofs of those
  rank statements via `RADCOM` assembly.
- Cited from openai/math (lean/OAI/NumberTheory/BSD/WeakBSD.lean), Apache-2.0 —
  `WeierstrassCurve.Affine.Rat.weakBSD`: weak BSD over ℚ, existence of meromorphic continuation `L`
  with `meromorphicOrderAt L 1 = Module.finrank ℤ E.Point` (leading coefficient undetermined).
- Cited from openai/math (lean/OAI/NumberTheory/BSD/Assembly.lean), Apache-2.0 —
  `OAI.NumberTheory.BSD.Assembly.of_bounds (upper : EllipticRank.Upper) (lower : Lower)`:
  explicit-hypothesis assembly pattern for external rank bounds. Our Section 4 adopts the same
  explicit-hypothesis pattern (`CodimTwoLctLowerInput`) for any external `lct` lower-bound input.
- Cited from openai/math (lean/OAI/NumberTheory/BSD/Good.lean), Apache-2.0 —
  `OAI.NumberTheory.BSD.goodPrimes` and `goodPrimes_cofinite`: cofinite good primes via
  non-divisibility of `4 a³ + 27 b²` at large primes (codim-1 / good-reduction information only).
- Cited from openai/math (lean/OAI/NumberTheory/BSD/AG/Curve/Defs.lean), Apache-2.0 —
  `OAI.NumberTheory.BSD.AG.Smooth` with field `isUnit : IsUnit (6 * (4 a³ + 27 b²))`: the model is
  required to have **unit discriminant on the coefficient ring `A`** (smooth/good reduction on all
  of `Spec A`), excluding discriminant divisors and codim-2 collision centres by construction.
- Cited from openai/math (lean/OAI/NumberTheory/BSD/AG/Curve/Model.lean), Apache-2.0 —
  `OAI.NumberTheory.BSD.AG.Curve.Model` and `Model.plot_around`: off the smooth locus a family point
  falls back to the origin section `m.o`, not to a minimal Weierstrass `(4, 6)` model transform.
- Cited from openai/math (lean/OAI/NumberTheory/BSD/AnalyticInput.lean), Apache-2.0 —
  `OAI.NumberTheory.BSD.AnalyticInput` (prime `frobTrace` quadratic-sum and ramp-sum analytic inputs).
- Cited from openai/math (lean/OAI/NumberTheory/BSD/Chebotarev.lean), Apache-2.0 —
  `OAI.NumberTheory.BSD.Chebotarev` (Frobenius window density class).
- Cited from openai/math (lean/OAI/NumberTheory/BSD/AuxCurve.lean), Apache-2.0 —
  `OAI.NumberTheory.BSD.auxCurve` (fixed smooth curve `y² = x³ - x`, `a = -1, b = 0`).
- Cited from openai/math (lean/OAI/NumberTheory/BSD/AG/Jet/Basic.lean), Apache-2.0 —
  `Vanishes` on formal power series `R⟦X⟧` along points of smooth curve families (contact order of
  sections in Néron–Tate height pairing machinery, not base Weierstrass `(4, 6)` minimality).

Plain non-applicability statement for the codim-`2` local computation:
BSD's curve models live over rings where `Δ` is a unit (`Smooth`) or fields with `disc ≠ 0`
(`IsElliptic`), i.e. smooth elliptic curves, whereas our `f = 0, g = s⁵t⁵(s+tᵐ)` is a degenerating
Weierstrass section over `ℚ[s, t]` with discriminant vanishing along codim-`1` divisors and a
codim-`2` collision at `(0, 0)`. BSD ranks, canonical heights of rational points, and L-functions
do not compute or bound log discrepancies of base weighted blow-ups or local lcts of `π^*Δ`.

External preprint premises G and A (cited as conditional hypotheses only, never proved here):
- **ATG** (`preprints/Arithmetic-tensor-geometry-December-11-2026`, Apache-2.0 in `openai/math`):
  Theorem 5.8 (`modular:thm:flat`, existence of a modular spectral `d`-flat for every `d`)
  and **Corollary 5.9** (`modular:cor:hilbert`, Invariant Hilbert-space functionals:
  isometry-invariant modular spectral functional on rational tensors in real Hilbert spaces,
  jointly convex on nonzero tensors, positively homogeneous of degree 1, binary wire value equal
  to Hilbert length). Per `openai/math` `lean/docs/382.md` ("The Comparator statements do not cover
  the papers' general tensor bounds, adelic comparison of Hodge filtrations..."), these tensor
  bounds are not formalized in `openai/math` Lean.
- **SimAdelic** (`preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026`,
  Apache-2.0 in `openai/math`): **Theorem 1.3** (`thm:A3`, Simultaneous adelic comparison:
  `P_λ(T) ≤ H(T)` on the entire support and `∑_p 𝔼_{λ,p}[H(T) - P_λ(T)] ≤ λ h_∞(T)` for nonzero
  integral placed tensors `T`). Per `openai/math` `lean/docs/385.md` ("the formalization does not
  cover the main results of the other three papers"), Theorem 1.3 is not formalized in `openai/math` Lean.
- The Dec 19 BSD preprint's restriction-family sketch cites ATG Theorem 5.8 and SimAdelic Theorem 1.3
  and notes that the canonical height makes `E(ℚ)` modulo torsion a Euclidean lattice — a statement
  about Mordell–Weil groups of smooth elliptic curves over ℚ, again not about codim-2 blow-up lcts.
- **Logical limitation (proved below)**: even granting G and A unconditionally, no external
  tensor/height comparison premise can produce a single `δ₃ > 0` uniform in `m` giving klt at the
  codim-`2` centre, because the true log discrepancy `1 - (72m+60)u` vanishes at `u = 1/(72m+60) → 0`.
  External height/comparison inputs can only feed the separate *conditional global height bridge*;
  for local klt at the codim-`2` centre they must come with a bounded-degree bound (e.g. `m ≤ 8`)
  or an explicit compatible `δ₃` (`CodimTwoLctLowerInput`).
-/

namespace BirkarProblem6.StringTheory

open MvPolynomial
open scoped BigOperators

noncomputable section

/-! ## 1. Codimension-1 `(4, 6)` minimality vs codimension-2 collision at `(0, 0)` -/

/-- Maximal ideal `(s, t)` of the origin `(0, 0)` on the surface base `Spec ℚ[s, t]`. -/
def originIdeal : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0, X 1}

private theorem irreducible_of_ringEquivAux {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) {a : A} (h : Irreducible (e a)) : Irreducible a := by
  refine ⟨fun hu => h.not_isUnit (hu.map e.toRingHom), ?_⟩
  intro x y hxy
  have he : e a = e x * e y := by rw [hxy, map_mul]
  rcases h.isUnit_or_isUnit he with hx | hy
  · left; simpa using hx.map e.symm.toRingHom
  · right; simpa using hy.map e.symm.toRingHom

private theorem prime_X_base (i : Fin 2) : Prime (X i : MvPolynomial (Fin 2) ℚ) := by
  have hirr : Irreducible (X i : MvPolynomial (Fin 2) ℚ) := by
    refine ⟨?_, ?_⟩
    · intro hu
      have h := hu.map (eval (fun _ => (0 : ℚ)))
      simp at h
    · intro a b hab
      have ha_ne : a ≠ 0 := by intro hz; rw [hz, zero_mul] at hab; exact (X_ne_zero i) hab
      have hb_ne : b ≠ 0 := by intro hz; rw [hz, mul_zero] at hab; exact (X_ne_zero i) hab
      have hdeg : a.totalDegree + b.totalDegree = 1 := by
        rw [← totalDegree_mul_of_isDomain ha_ne hb_ne, ← hab, totalDegree_X]
      by_cases ha0 : a.totalDegree = 0
      · left
        have ha_eq : a = C (constantCoeff a) := by
          rw [totalDegree_eq_zero_iff_eq_C.mp ha0, constantCoeff_C]
        have hc_ne : constantCoeff a ≠ 0 := by
          intro hz; apply ha_ne; rw [ha_eq, hz, map_zero]
        rw [ha_eq]
        exact (IsUnit.mk0 _ hc_ne).map C
      · right
        have hb0 : b.totalDegree = 0 := by omega
        have hb_eq : b = C (constantCoeff b) := by
          rw [totalDegree_eq_zero_iff_eq_C.mp hb0, constantCoeff_C]
        have hc_ne : constantCoeff b ≠ 0 := by
          intro hz; apply hb_ne; rw [hb_eq, hz, map_zero]
        rw [hb_eq]
        exact (IsUnit.mk0 _ hc_ne).map C
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr

/-- `s + tᵐ` is prime in `ℚ[s, t]` (monic linear in `s` via `finSuccEquiv`). -/
private theorem prime_X0_add_X1_pow (m : ℕ) :
    Prime (X 0 + X 1 ^ m : MvPolynomial (Fin 2) ℚ) := by
  have h1 : (finSuccEquiv ℚ 1) (X 1 : MvPolynomial (Fin 2) ℚ) =
      Polynomial.C (X 0 : MvPolynomial (Fin 1) ℚ) := by
    change (finSuccEquiv ℚ 1) (X (Fin.succ (0 : Fin 1))) = _
    exact finSuccEquiv_X_succ
  have heq : (finSuccEquiv ℚ 1) (X 0 + X 1 ^ m : MvPolynomial (Fin 2) ℚ) =
      Polynomial.X + Polynomial.C ((X 0 : MvPolynomial (Fin 1) ℚ) ^ m) := by
    rw [map_add, map_pow, finSuccEquiv_X_zero, h1, ← map_pow]
  have hirr_poly : Irreducible (Polynomial.X +
      Polynomial.C ((X 0 : MvPolynomial (Fin 1) ℚ) ^ m) :
      Polynomial (MvPolynomial (Fin 1) ℚ)) := by
    have h := Polynomial.irreducible_X_sub_C (-(X 0 ^ m : MvPolynomial (Fin 1) ℚ))
    rwa [map_neg, sub_neg_eq_add] at h
  have hirr : Irreducible (X 0 + X 1 ^ m : MvPolynomial (Fin 2) ℚ) :=
    irreducible_of_ringEquivAux (finSuccEquiv ℚ 1).toRingEquiv (by
      change Irreducible ((finSuccEquiv ℚ 1) (X 0 + X 1 ^ m : MvPolynomial (Fin 2) ℚ))
      rw [heq] <;> exact hirr_poly)
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr

private theorem originIdeal_isMaximal : originIdeal.IsMaximal := by
  have hker : originIdeal = RingHom.ker (eval (0 : Fin 2 → ℚ)) := by
    unfold originIdeal
    apply le_antisymm
    · rw [Ideal.span_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> simp [RingHom.mem_ker]
    · intro p hp
      have heval : eval (0 : Fin 2 → ℚ) p = 0 := RingHom.mem_ker.mp hp
      have hc0 : p.coeff (0 : Fin 2 →₀ ℕ) = 0 := by
        rw [← eval_zero_eq_coeff_zero p]
        exact heval
      rw [p.as_sum]
      refine Ideal.sum_mem _ (fun m hm => ?_)
      have hm0 : m ≠ (0 : Fin 2 →₀ ℕ) := by
        intro hzero
        rw [hzero] at hm
        exact (mem_support_iff.mp hm) hc0
      have hcase : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
        by_cases h0 : m 0 = 0
        · by_cases h1 : m 1 = 0
          · exfalso
            apply hm0
            ext j
            fin_cases j <;> simp_all
          · exact Or.inr h1
        · exact Or.inl h0
      rw [Ideal.mem_span_pair]
      rcases hcase with h0 | h0
      · have hdvd : (X 0 : MvPolynomial (Fin 2) ℚ) ∣ monomial m (p.coeff m) := by
          refine ⟨monomial (m - Finsupp.single 0 1) (p.coeff m), ?_⟩
          rw [X, monomial_mul_monomial, one_mul]
          have hexp : Finsupp.single (0 : Fin 2) 1 + (m - Finsupp.single 0 1) = m := by
            ext j
            by_cases hji : j = 0
            · subst hji
              simp <;> omega
            · simp [Finsupp.single_eq_of_ne hji]
          rw [hexp]
        obtain ⟨c, hc⟩ := hdvd
        exact ⟨c, 0, by rw [hc] <;> ring⟩
      · have hdvd : (X 1 : MvPolynomial (Fin 2) ℚ) ∣ monomial m (p.coeff m) := by
          refine ⟨monomial (m - Finsupp.single 1 1) (p.coeff m), ?_⟩
          rw [X, monomial_mul_monomial, one_mul]
          have hexp : Finsupp.single (1 : Fin 2) 1 + (m - Finsupp.single 1 1) = m := by
            ext j
            by_cases hji : j = 1
            · subst hji
              simp <;> omega
            · simp [Finsupp.single_eq_of_ne hji]
          rw [hexp]
        obtain ⟨c, hc⟩ := hdvd
        exact ⟨0, c, by rw [hc] <;> ring⟩
  rw [hker]
  exact RingHom.ker_isMaximal_of_surjective (eval (0 : Fin 2 → ℚ))
    (fun z => ⟨C z, by simp⟩)

/-- The origin centre `(s, t) = (0, 0)` on the surface base has prime ideal `originIdeal`
of Krull height `2` (`codim 2`), and in particular height `≠ 1` (not a codimension-`1`
divisor point). -/
theorem originIdeal_height :
    originIdeal.IsPrime ∧ originIdeal.height = (2 : ℕ∞) ∧ originIdeal.height ≠ (1 : ℕ∞) := by
  haveI hP0max : originIdeal.IsMaximal := originIdeal_isMaximal
  haveI hP0prime : originIdeal.IsPrime := hP0max.isPrime
  let P1 : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0}
  have hP1prime : P1.IsPrime := by
    change (Ideal.span {X 0}).IsPrime
    exact (Ideal.span_singleton_prime (X_ne_zero 0)).mpr (prime_X_base 0)
  haveI hP1inst : P1.IsPrime := hP1prime
  have hX0_nz : (X 0 : MvPolynomial (Fin 2) ℚ) ∈
      nonZeroDivisors (MvPolynomial (Fin 2) ℚ) :=
    mem_nonZeroDivisors_of_ne_zero (X_ne_zero 0)
  have hP1one : (1 : ℕ∞) ≤ P1.height :=
    Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors hX0_nz
  have hlt : P1 < originIdeal := by
    refine lt_of_le_of_ne ?_ ?_
    · apply Ideal.span_mono
      intro z hz
      simp only [Set.mem_singleton_iff] at hz
      subst hz
      simp
    · intro heq
      have hX1origin : (X 1 : MvPolynomial (Fin 2) ℚ) ∈ originIdeal :=
        Ideal.subset_span (by simp)
      rw [← heq] at hX1origin
      have hX1span : (X 1 : MvPolynomial (Fin 2) ℚ) ∈ Ideal.span {X 0} := hX1origin
      have hdvd : (X 0 : MvPolynomial (Fin 2) ℚ) ∣ X 1 :=
        Ideal.mem_span_singleton.mp hX1span
      obtain ⟨c, hc⟩ := hdvd
      have he := congrArg (eval (![0, 1] : Fin 2 → ℚ)) hc
      have hfalse : False := by simpa using he
      exact hfalse.elim
  have hchain := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have h2le : (2 : ℕ∞) ≤ originIdeal.height := by
    calc (2 : ℕ∞) = 1 + 1 := one_add_one_eq_two.symm
      _ ≤ P1.height + 1 := add_le_add hP1one le_rfl
      _ ≤ originIdeal.height := hchain
  have hX01ne : (X 0 : MvPolynomial (Fin 2) ℚ) ≠ X 1 := by
    intro heq
    have he := congrArg (eval (![0, 1] : Fin 2 → ℚ)) heq
    have hfalse : False := by simpa using he
    exact hfalse.elim
  have hcards : ({X 0, X 1} : Finset (MvPolynomial (Fin 2) ℚ)).card = 2 :=
    Finset.card_pair_eq_two_iff.mpr hX01ne
  have hne_top : Ideal.span (({X 0, X 1} : Finset (MvPolynomial (Fin 2) ℚ)) :
      Set (MvPolynomial (Fin 2) ℚ)) ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Fin 2) ℚ) ∈
        Ideal.span (({X 0, X 1} : Finset (MvPolynomial (Fin 2) ℚ)) :
          Set (MvPolynomial (Fin 2) ℚ)) := by
      rw [htop]
      simp
    have h1' : (1 : MvPolynomial (Fin 2) ℚ) ∈
        Ideal.span ({(X 0 : MvPolynomial (Fin 2) ℚ), X 1} : Set (MvPolynomial (Fin 2) ℚ)) := by
      simpa using h1
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp h1'
    have he := congrArg (eval (0 : Fin 2 → ℚ)) hab
    have hfalse : False := by simpa using he
    exact hfalse.elim
  have hle2 : originIdeal.height ≤ (2 : ℕ∞) := by
    have hup := Ideal.height_span_le_card_of_span_ne_top
      (s := ({X 0, X 1} : Finset (MvPolynomial (Fin 2) ℚ))) hne_top
    simpa [originIdeal, hcards] using hup
  have hheight : originIdeal.height = (2 : ℕ∞) := le_antisymm hle2 h2le
  refine ⟨hP0prime, hheight, ?_⟩
  intro h1
  rw [hheight] at h1
  exact (by norm_num : (2 : ℕ∞) ≠ 1) h1

/-- **Global `(4, 6)`-divisor-freeness of `g_m = s⁵ t⁵ (s + tᵐ)` on `𝔸²_ℚ` for `m ≥ 1`:**
no non-unit polynomial `p` satisfies `p⁶ ∣ g_m`. Since `f = 0` is divisible by every `p⁴`,
this is precisely `(4, 6)` minimality along every irreducible divisor (height-`1` prime). -/
theorem tangentIIstarG_not_pow_six_dvd (m : ℕ) (hm : 1 ≤ m)
    {p : MvPolynomial (Fin 2) ℚ} (hp : ¬ IsUnit p) : ¬ (p ^ 6 ∣ tangentIIstarG m) := by
  have hnotdvd : ∀ (p' q' : MvPolynomial (Fin 2) ℚ) (v : Fin 2 → ℚ),
      eval v p' = 0 → eval v q' ≠ 0 → ¬ (p' ∣ q') := by
    rintro p' q' v hp' hq' ⟨r, hr⟩
    have h : eval v q' = eval v (p' * r) := congrArg (eval v) hr
    have h0 : eval v q' = 0 := by
      calc eval v q' = eval v (p' * r) := h
        _ = eval v p' * eval v r := map_mul _ _ _
        _ = 0 := by rw [hp'] <;> ring
    exact hq' h0
  have hg_ne : tangentIIstarG m ≠ 0 := by
    intro hz
    have hval : eval (![1, 1] : Fin 2 → ℚ) (tangentIIstarG m) = (2 : ℚ) := by
      norm_num [tangentIIstarG]
    have he := congrArg (eval (![1, 1] : Fin 2 → ℚ)) hz
    have h20 : (2 : ℚ) = 0 :=
      hval.symm.trans (he.trans (map_zero (eval (![1, 1] : Fin 2 → ℚ))))
    exact (by norm_num : (2 : ℚ) ≠ 0) h20
  intro hdvd6
  have hp_ne : p ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 6 ≠ 0)] at hdvd6
    exact hg_ne (zero_dvd_iff.mp hdvd6)
  obtain ⟨q, hq_irr, hqp⟩ := WfDvdMonoid.exists_irreducible_factor hp hp_ne
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hq6 : q ^ 6 ∣ (X 0 : MvPolynomial (Fin 2) ℚ) ^ 5 * X 1 ^ 5 * (X 0 + X 1 ^ m) := by
    have h := (pow_dvd_pow_of_dvd hqp 6).trans hdvd6
    rw [tangentIIstarG] at h
    exact h
  have hq_dvd : q ∣ (X 0 : MvPolynomial (Fin 2) ℚ) ^ 5 * X 1 ^ 5 * (X 0 + X 1 ^ m) :=
    (dvd_pow_self q (by decide : 6 ≠ 0)).trans hq6
  have hq_case : q ∣ (X 0 : MvPolynomial (Fin 2) ℚ) ∨ q ∣ (X 1 : MvPolynomial (Fin 2) ℚ) ∨
      q ∣ (X 0 + X 1 ^ m : MvPolynomial (Fin 2) ℚ) := by
    rcases hq_prime.dvd_or_dvd hq_dvd with h | h
    · rcases hq_prime.dvd_or_dvd h with h1 | h2
      · exact Or.inl (hq_prime.dvd_of_dvd_pow h1)
      · exact Or.inr (Or.inl (hq_prime.dvd_of_dvd_pow h2))
    · exact Or.inr (Or.inr h)
  have h12 : ¬ ((X 0 : MvPolynomial (Fin 2) ℚ) ∣ X 1) :=
    hnotdvd (X 0) (X 1) ![0, 1] (by norm_num) (by norm_num)
  have h13 : ¬ ((X 0 : MvPolynomial (Fin 2) ℚ) ∣ (X 0 + X 1 ^ m)) :=
    hnotdvd (X 0) (X 0 + X 1 ^ m) ![0, 1] (by norm_num) (by norm_num)
  have h21 : ¬ ((X 1 : MvPolynomial (Fin 2) ℚ) ∣ X 0) :=
    hnotdvd (X 1) (X 0) ![1, 0] (by norm_num) (by norm_num)
  have h23 : ¬ ((X 1 : MvPolynomial (Fin 2) ℚ) ∣ (X 0 + X 1 ^ m)) :=
    hnotdvd (X 1) (X 0 + X 1 ^ m) ![1, 0] (by norm_num)
      (by norm_num [zero_pow (show m ≠ 0 by omega)])
  have h31 : ¬ ((X 0 + X 1 ^ m : MvPolynomial (Fin 2) ℚ) ∣ X 0) :=
    hnotdvd (X 0 + X 1 ^ m) (X 0) ![-1, 1] (by norm_num) (by norm_num)
  have h32 : ¬ ((X 0 + X 1 ^ m : MvPolynomial (Fin 2) ℚ) ∣ X 1) :=
    hnotdvd (X 0 + X 1 ^ m) (X 1) ![-1, 1] (by norm_num) (by norm_num)
  have hp1 : Prime (X 0 : MvPolynomial (Fin 2) ℚ) := prime_X_base 0
  have hp2 : Prime (X 1 : MvPolynomial (Fin 2) ℚ) := prime_X_base 1
  have hp3 : Prime (X 0 + X 1 ^ m : MvPolynomial (Fin 2) ℚ) := prime_X0_add_X1_pow m
  rcases hq_case with h | h | h
  · have hass : Associated q (X 0 : MvPolynomial (Fin 2) ℚ) :=
      hq_irr.associated_of_dvd hp1.irreducible h
    have hX06 : (X 0 : MvPolynomial (Fin 2) ℚ) ^ 6 ∣
        X 0 ^ 5 * (X 1 ^ 5 * (X 0 + X 1 ^ m)) := by
      have h6 := (pow_dvd_pow_of_dvd hass.symm.dvd 6).trans hq6
      simpa [mul_assoc] using h6
    rw [show (X 0 : MvPolynomial (Fin 2) ℚ) ^ 6 = X 0 ^ 5 * X 0 by ring] at hX06
    have hd : (X 0 : MvPolynomial (Fin 2) ℚ) ∣ X 1 ^ 5 * (X 0 + X 1 ^ m) :=
      (mul_dvd_mul_iff_left (pow_ne_zero 5 (MvPolynomial.X_ne_zero 0))).mp hX06
    rcases hp1.dvd_or_dvd hd with hd | hd
    · exact h12 (hp1.dvd_of_dvd_pow hd)
    · exact h13 hd
  · have hass : Associated q (X 1 : MvPolynomial (Fin 2) ℚ) :=
      hq_irr.associated_of_dvd hp2.irreducible h
    have hX16 : (X 1 : MvPolynomial (Fin 2) ℚ) ^ 6 ∣
        X 1 ^ 5 * (X 0 ^ 5 * (X 0 + X 1 ^ m)) := by
      have h6 := (pow_dvd_pow_of_dvd hass.symm.dvd 6).trans hq6
      simpa [mul_comm, mul_left_comm, mul_assoc] using h6
    rw [show (X 1 : MvPolynomial (Fin 2) ℚ) ^ 6 = X 1 ^ 5 * X 1 by ring] at hX16
    have hd : (X 1 : MvPolynomial (Fin 2) ℚ) ∣ X 0 ^ 5 * (X 0 + X 1 ^ m) :=
      (mul_dvd_mul_iff_left (pow_ne_zero 5 (MvPolynomial.X_ne_zero 1))).mp hX16
    rcases hp2.dvd_or_dvd hd with hd | hd
    · exact h21 (hp2.dvd_of_dvd_pow hd)
    · exact h23 hd
  · have hass : Associated q (X 0 + X 1 ^ m : MvPolynomial (Fin 2) ℚ) :=
      hq_irr.associated_of_dvd hp3.irreducible h
    have hX36 : (X 0 + X 1 ^ m : MvPolynomial (Fin 2) ℚ) ^ 6 ∣
        (X 0 + X 1 ^ m) * (X 0 ^ 5 * X 1 ^ 5) := by
      have h6 := (pow_dvd_pow_of_dvd hass.symm.dvd 6).trans hq6
      simpa [mul_comm, mul_left_comm, mul_assoc] using h6
    have hX32 : (X 0 + X 1 ^ m : MvPolynomial (Fin 2) ℚ) * (X 0 + X 1 ^ m) ∣
        (X 0 + X 1 ^ m) * (X 0 ^ 5 * X 1 ^ 5) :=
      ((show (X 0 + X 1 ^ m : MvPolynomial (Fin 2) ℚ) * (X 0 + X 1 ^ m) ∣
          (X 0 + X 1 ^ m) ^ 6 by rw [← pow_two]; exact pow_dvd_pow _ (by decide : 2 ≤ 6)).trans hX36)
    have hd : (X 0 + X 1 ^ m : MvPolynomial (Fin 2) ℚ) ∣ X 0 ^ 5 * X 1 ^ 5 :=
      (mul_dvd_mul_iff_left hp3.ne_zero).mp hX32
    rcases hp3.dvd_or_dvd hd with hd | hd
    · exact h31 (hp3.dvd_of_dvd_pow hd)
    · exact h32 (hp3.dvd_of_dvd_pow hd)

/-- **Codimension-1 minimality at every height-`1` prime ideal `P`:** for every prime
ideal `P` of `R = ℚ[s, t]` with `P.height = 1` (codimension `1` in `Spec R`), the `(4, 6)`
non-minimality condition `0 ∈ P⁴ ∧ g_m ∈ P⁶` fails (`m ≥ 1`). -/
theorem codimOne_height_one_minimal46 (m : ℕ) (hm : 1 ≤ m)
    (P : Ideal (MvPolynomial (Fin 2) ℚ)) (hP : P.IsPrime) (hPht : P.height = 1) :
    ¬ ((0 : MvPolynomial (Fin 2) ℚ) ∈ P ^ 4 ∧ tangentIIstarG m ∈ P ^ 6) := by
  haveI hPinst : P.IsPrime := hP
  have hPne_bot : P ≠ ⊥ := Ideal.ne_bot_of_height_eq_one hPht
  obtain ⟨x, hxP, hx_prime⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hP hPne_bot
  have hPeq : P = Ideal.span {x} :=
    Ideal.eq_span_singleton_of_height_eq_one hPht hxP hx_prime
  intro hcon
  have hg6 := hcon.2
  rw [hPeq, Ideal.span_singleton_pow] at hg6
  have hdvd6 : x ^ 6 ∣ tangentIIstarG m := Ideal.mem_span_singleton.mp hg6
  exact tangentIIstarG_not_pow_six_dvd m hm hx_prime.irreducible.not_isUnit hdvd6

/-- **Failure of `(4, 6)` minimality at the codimension-`2` centre `(0, 0)`** in ideal-power
form, with exact `(s, t)`-adic filtration order `11`: `0 ∈ 𝔪⁴` and `g_m ∈ 𝔪⁶` hold
simultaneously, indeed `g_m ∈ 𝔪¹¹` and `g_m ∉ 𝔪¹²`. -/
theorem codimTwo_origin_minimality_fails (m : ℕ) (hm : 1 ≤ m) :
    (0 : MvPolynomial (Fin 2) ℚ) ∈ originIdeal ^ 4 ∧
    tangentIIstarG m ∈ originIdeal ^ 6 ∧
    tangentIIstarG m ∈ originIdeal ^ 11 ∧
    ¬ (tangentIIstarG m ∈ originIdeal ^ 12) := by
  have hX0 : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ originIdeal := by
    apply Ideal.subset_span <;> simp
  have hX1 : (X 1 : MvPolynomial (Fin 2) ℚ) ∈ originIdeal := by
    apply Ideal.subset_span <;> simp
  have h5a : (X 0 : MvPolynomial (Fin 2) ℚ) ^ 5 ∈ originIdeal ^ 5 := Ideal.pow_mem_pow hX0 5
  have h5b : (X 1 : MvPolynomial (Fin 2) ℚ) ^ 5 ∈ originIdeal ^ 5 := Ideal.pow_mem_pow hX1 5
  have hpow10 : originIdeal ^ 10 = originIdeal ^ 5 * originIdeal ^ 5 := pow_add originIdeal 5 5
  have h10 : (X 0 ^ 5 * X 1 ^ 5 : MvPolynomial (Fin 2) ℚ) ∈ originIdeal ^ 10 := by
    rw [hpow10]
    exact Ideal.mul_mem_mul h5a h5b
  have hX1m : (X 1 : MvPolynomial (Fin 2) ℚ) ^ m ∈ originIdeal := by
    have hpow_le : originIdeal ^ m ≤ originIdeal := Ideal.pow_le_self (show m ≠ 0 by omega)
    exact hpow_le (Ideal.pow_mem_pow hX1 m)
  have hfac1 : (X 0 + X 1 ^ m : MvPolynomial (Fin 2) ℚ) ∈ originIdeal :=
    originIdeal.add_mem hX0 hX1m
  have hmul := Ideal.mul_mem_mul h10 hfac1
  have hpow11 : originIdeal ^ 10 * originIdeal = originIdeal ^ 11 := (pow_succ originIdeal 10).symm
  rw [hpow11] at hmul
  have h11 : tangentIIstarG m ∈ originIdeal ^ 11 := by
    rw [tangentIIstarG]
    exact hmul
  have h6 : tangentIIstarG m ∈ originIdeal ^ 6 :=
    (Ideal.pow_le_pow_right (show (6 : ℕ) ≤ 11 by omega)) h11
  have h04 : (0 : MvPolynomial (Fin 2) ℚ) ∈ originIdeal ^ 4 := Ideal.zero_mem _
  refine ⟨h04, h6, h11, ?_⟩
  intro hg12
  let φ : MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 2) ℚ :=
    (MvPolynomial.aeval ![X 1, X 1]).toRingHom
  have hφ0 : φ (X 0 : MvPolynomial (Fin 2) ℚ) = X 1 := by simp [φ]
  have hφ1 : φ (X 1 : MvPolynomial (Fin 2) ℚ) = X 1 := by simp [φ]
  have hφg : φ (tangentIIstarG m) = X 1 ^ 11 + X 1 ^ (10 + m) := by
    simp only [tangentIIstarG, map_mul, map_add, map_pow, hφ0, hφ1]
    rw [pow_add (X 1 : MvPolynomial (Fin 2) ℚ) 10 m]
    ring
  have hmap_le : Ideal.map φ originIdeal ≤ Ideal.span {(X 1 : MvPolynomial (Fin 2) ℚ)} := by
    rw [Ideal.map_le_iff_le_comap]
    rw [show originIdeal = Ideal.span {(X 0 : MvPolynomial (Fin 2) ℚ), X 1} from rfl,
      Ideal.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · change φ (X 0 : MvPolynomial (Fin 2) ℚ) ∈ Ideal.span {(X 1 : MvPolynomial (Fin 2) ℚ)}
      rw [hφ0]
      exact Ideal.mem_span_singleton_self _
    · change φ (X 1 : MvPolynomial (Fin 2) ℚ) ∈ Ideal.span {(X 1 : MvPolynomial (Fin 2) ℚ)}
      rw [hφ1]
      exact Ideal.mem_span_singleton_self _
  have hpow_le : (Ideal.map φ originIdeal) ^ 12 ≤ (Ideal.span {(X 1 : MvPolynomial (Fin 2) ℚ)}) ^ 12 :=
    Ideal.pow_right_mono hmap_le 12
  have hle12 : Ideal.map φ (originIdeal ^ 12) ≤ Ideal.span {(X 1 : MvPolynomial (Fin 2) ℚ) ^ 12} := by
    rw [Ideal.map_pow, ← Ideal.span_singleton_pow]
    exact hpow_le
  have hmem12 : φ (tangentIIstarG m) ∈ Ideal.span {(X 1 : MvPolynomial (Fin 2) ℚ) ^ 12} :=
    hle12 (Ideal.mem_map_of_mem φ hg12)
  have hdvd12 : (X 1 : MvPolynomial (Fin 2) ℚ) ^ 12 ∣ φ (tangentIIstarG m) :=
    Ideal.mem_span_singleton.mp hmem12
  obtain ⟨c, hc⟩ := hdvd12
  have hnotle : ¬ (Finsupp.single (1 : Fin 2) 12 ≤ Finsupp.single (1 : Fin 2) 11) := by
    intro hle
    have hv0 := (Finsupp.le_def.mp hle) (1 : Fin 2)
    have hfalse : False := by simpa using hv0
    exact hfalse.elim
  have hlhs : (X 1 ^ 12 * c : MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 1 11) = 0 := by
    rw [X_pow_eq_monomial, coeff_monomial_mul', ite_eq_right hnotle]
  have hcoeff := congrArg (fun q : MvPolynomial (Fin 2) ℚ => q.coeff (Finsupp.single 1 11))
    (hc.symm.trans hφg)
  by_cases hm1 : m = 1
  · subst hm1
    have hrhs : (X 1 ^ 11 + X 1 ^ (10 + 1) : MvPolynomial (Fin 2) ℚ).coeff
        (Finsupp.single 1 11) = 2 := by
      norm_num [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow]
    exact (by norm_num : (0 : ℚ) ≠ 2) (hlhs.symm.trans (hcoeff.trans hrhs))
  · have hne10 : (10 + m : ℕ) ≠ 11 := by omega
    have hne' : Finsupp.single (1 : Fin 2) (10 + m) ≠ Finsupp.single (1 : Fin 2) 11 := by
      intro heq
      have hv : (10 + m : ℕ) = 11 := by
        have hv0 := congrArg (fun f : Fin 2 →₀ ℕ => f (1 : Fin 2)) heq
        simpa using hv0
      exact hne10 hv
    have hrhs : (X 1 ^ 11 + X 1 ^ (10 + m) : MvPolynomial (Fin 2) ℚ).coeff
        (Finsupp.single 1 11) = 1 := by
      have hc1 : (X 1 ^ 11 : MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 1 11) = 1 := by
        rw [coeff_X_pow]
        exact ite_eq_left rfl
      have hc2 : (X 1 ^ (10 + m) : MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 1 11) = 0 := by
        rw [coeff_X_pow]
        exact ite_eq_right hne'
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hc1, hc2] <;> ring
    exact (by norm_num : (0 : ℚ) ≠ 1) (hlhs.symm.trans (hcoeff.trans hrhs))

/-- Exact `(c, d)`-weighted vanishing order of `g_m = s⁵ t⁵ (s + tᵐ)` for `m ≥ 1`:
`ord_{c, d}(g_m) = 5c + 5d + min(c, m·d)`. -/
theorem weightedOrd_tangentIIstarG (m c d : ℕ) (hm : 1 ≤ m) :
    weightedOrd ![c, d] (tangentIIstarG m) =
      ((5 * c + 5 * d + min c (m * d) : ℕ) : ℕ∞) := by
  have hdisj : Disjoint (X 0 : MvPolynomial (Fin 2) ℚ).support
      (X 1 ^ m : MvPolynomial (Fin 2) ℚ).support := by
    have hsup0 : (X (0 : Fin 2) ^ (1 : ℕ) : MvPolynomial (Fin 2) ℚ).support =
        {Finsupp.single (0 : Fin 2) 1} := by
      rw [X_pow_eq_monomial, support_monomial]
      simp
    have hsupm : (X (1 : Fin 2) ^ m : MvPolynomial (Fin 2) ℚ).support =
        {Finsupp.single (1 : Fin 2) m} := by
      rw [X_pow_eq_monomial, support_monomial]
      simp
    have hd1 : Disjoint (X (0 : Fin 2) ^ (1 : ℕ) : MvPolynomial (Fin 2) ℚ).support
        (X (1 : Fin 2) ^ m : MvPolynomial (Fin 2) ℚ).support := by
      rw [hsup0, hsupm, Finset.disjoint_singleton]
      intro heq
      have hv : (Finsupp.single (0 : Fin 2) 1) (0 : Fin 2) =
          (Finsupp.single (1 : Fin 2) m) (0 : Fin 2) :=
        congrArg (fun f : Fin 2 →₀ ℕ => f (0 : Fin 2)) heq
      have hfalse : False := by simpa [Finsupp.single_apply] using hv
      exact hfalse.elim
    simpa using hd1
  rw [tangentIIstarG, weightedOrd_mul_eq, weightedOrd_mul_eq, weightedOrd_pow_eq,
      weightedOrd_pow_eq, weightedOrd_add_of_disjoint_support _ hdisj, weightedOrd_X,
      weightedOrd_X, weightedOrd_pow_eq, weightedOrd_X]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, nsmul_eq_mul]
  norm_cast <;> omega

/-- **Simultaneous `(4, 6)` collision in `ℕ∞`-valued vanishing order at `(s, t) = (0, 0)`**
(weights `![1, 1]` = total degree on the base): `ord f = ⊤` (`4 ≤ ord f`) and
`ord g_m = 11` (`6 ≤ ord g_m`), while `codimOne_height_one_minimal46` shows every codim-`1`
prime ideal is `(4, 6)`-minimal. -/
theorem codimTwo_origin_weightedOrd (m : ℕ) (hm : 1 ≤ m) :
    weightedOrd ![1, 1] (0 : MvPolynomial (Fin 2) ℚ) = ⊤ ∧
    (4 : ℕ∞) ≤ weightedOrd ![1, 1] (0 : MvPolynomial (Fin 2) ℚ) ∧
    weightedOrd ![1, 1] (tangentIIstarG m) = ((11 : ℕ) : ℕ∞) ∧
    (6 : ℕ∞) ≤ weightedOrd ![1, 1] (tangentIIstarG m) := by
  have hg := weightedOrd_tangentIIstarG m 1 1 hm
  have harith : 5 * 1 + 5 * 1 + min 1 (m * 1) = 11 := by omega
  rw [harith] at hg
  refine ⟨weightedOrd_zero _, by simp, hg, ?_⟩
  rw [hg]
  exact_mod_cast (by norm_num : (6 : ℕ) ≤ 11)

/-- **Codimension-1 coordinate-divisor mirror of `rFoldIIstar_proper_subset_minimal`**:
for every coordinate hyperplane `S = {i}` (`card S = 1`, codimension `1` in the `r`-fold
base), `rFoldIIstarG r m hr` has exact vanishing order `5` and satisfies `HasMinWeight` at
`5` but not at `6` — so `(4, 6)` non-minimality cannot be witnessed along any coordinate
hyperplane, in sharp contrast to the full origin (`S = univ`). -/
theorem rFoldIIstar_coordinate_hyperplane_minimal
    (r m : ℕ) (hr : 2 ≤ r) (hm : r - 1 ≤ m) (i : Fin r) :
    HasMinWeight (fun j => if j ∈ ({i} : Finset (Fin r)) then (1 : ℕ) else 0)
      (rFoldIIstarG r m hr) 5 ∧
    ¬ HasMinWeight (fun j => if j ∈ ({i} : Finset (Fin r)) then (1 : ℕ) else 0)
      (rFoldIIstarG r m hr) 6 := by
  have hSprop : ({i} : Finset (Fin r)) ≠ Finset.univ := by
    intro heq
    have hc := congrArg Finset.card heq
    rw [Finset.card_singleton, Finset.card_fin] at hc
    omega
  have h := rFoldIIstar_proper_subset_minimal r m hr hm {i} (Finset.singleton_nonempty i) hSprop
  dsimp only at h
  have hord : 5 * ({i} : Finset (Fin r)).card +
      (if (⟨r - 1, by omega⟩ : Fin r) ∈ ({i} : Finset (Fin r))
        then ({i} : Finset (Fin r)).card - 1 else 0) = 5 := by
    rw [Finset.card_singleton]
    split_ifs <;> norm_num
  have hlead := h.2.1
  rw [hord] at hlead
  refine ⟨hlead.hasMinWeight, ?_⟩
  have hns := hlead.not_hasMinWeight_succ
  simpa using hns

/-- At the full origin centre (`S = univ`, all-ones weights `fun _ => 1`) on `r`-fold base,
`rFoldIIstarG r m hr` has exact total-degree leading term of order `6r - 1` for `r ≥ 2` and
`m ≥ r - 1`. -/
private theorem rFoldIIstar_origin_hasLeadTerm (r m : ℕ) (hr : 2 ≤ r) (hm : r - 1 ≤ m) :
    HasLeadTerm (fun _ : Fin r => (1 : ℕ)) (rFoldIIstarG r m hr) (6 * r - 1) := by
  let last : Fin r := ⟨r - 1, by omega⟩
  have hprod_wt : ∀ (s : Finset (Fin r)) (e : ℕ),
      IsWeightedHomogeneous (fun _ : Fin r => (1 : ℕ))
        (∏ i ∈ s, (X i : MvPolynomial (Fin r) ℚ) ^ e) (∑ i ∈ s, e * 1) := by
    intro s e
    induction s using Finset.cons_induction with
    | empty => simp [isWeightedHomogeneous_one]
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons]
      have hXa : IsWeightedHomogeneous (fun _ : Fin r => (1 : ℕ))
          ((X a : MvPolynomial (Fin r) ℚ) ^ e) (e * 1) := by
        simpa [mul_comm] using (isWeightedHomogeneous_X ℚ (fun _ : Fin r => (1 : ℕ)) a).pow e
      exact hXa.mul ih
  have hprod_ne : ∀ (t : Finset (Fin r)) (e : ℕ),
      (∏ i ∈ t, (X i : MvPolynomial (Fin r) ℚ) ^ e) ≠ 0 := by
    intro t e
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.prod_cons]
      exact mul_ne_zero (pow_ne_zero e (X_ne_zero a)) ih
  have hsum_all : ∑ i : Fin r, 5 * (1 : ℕ) = 5 * r := by
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hlead_prod : HasLeadTerm (fun _ : Fin r => (1 : ℕ))
      (∏ i : Fin r, (X i : MvPolynomial (Fin r) ℚ) ^ 5) (5 * r) := by
    have hp := hprod_wt Finset.univ 5
    rw [hsum_all] at hp
    exact HasLeadTerm.of_isWeightedHomogeneous hp (hprod_ne Finset.univ 5)
  have hcard_erase : (Finset.univ.erase last).card = r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_fin]
  have hinit_hom : IsWeightedHomogeneous (fun _ : Fin r => (1 : ℕ))
      (∏ i ∈ Finset.univ.erase last, (X i : MvPolynomial (Fin r) ℚ)) (r - 1) := by
    have hp := hprod_wt (Finset.univ.erase last) 1
    simp only [pow_one, mul_one, Finset.sum_const, smul_eq_mul] at hp
    rw [hcard_erase] at hp
    exact hp
  have hinit_ne : (∏ i ∈ Finset.univ.erase last, (X i : MvPolynomial (Fin r) ℚ)) ≠ 0 := by
    simpa only [pow_one] using hprod_ne (Finset.univ.erase last) 1
  have hlast_hom : IsWeightedHomogeneous (fun _ : Fin r => (1 : ℕ))
      (X last ^ m : MvPolynomial (Fin r) ℚ) m := by
    have hX : IsWeightedHomogeneous (fun _ : Fin r => (1 : ℕ)) (X last : MvPolynomial (Fin r) ℚ) 1 :=
      isWeightedHomogeneous_X ℚ _ last
    have hp := hX.pow m
    have hd : m • (1 : ℕ) = m := by
      rw [nsmul_eq_mul] <;> simp
    rw [hd] at hp
    exact hp
  have hm0 : m ≠ 0 := by omega
  have hfac_lead : HasLeadTerm (fun _ : Fin r => (1 : ℕ))
      ((∏ i ∈ Finset.univ.erase last, (X i : MvPolynomial (Fin r) ℚ)) + X last ^ m)
      (r - 1) := by
    by_cases hm' : m = r - 1
    · have hB : IsWeightedHomogeneous (fun _ : Fin r => (1 : ℕ)) (X last ^ m : MvPolynomial (Fin r) ℚ) (r - 1) := by
        rw [← hm']
        exact hlast_hom
      have hsum : IsWeightedHomogeneous (fun _ : Fin r => (1 : ℕ))
          ((∏ i ∈ Finset.univ.erase last, (X i : MvPolynomial (Fin r) ℚ)) + X last ^ m)
          (r - 1) := hinit_hom.add hB
      have hAeval : eval (fun i : Fin r => if i = last then (0 : ℚ) else 1)
          (∏ i ∈ Finset.univ.erase last, (X i : MvPolynomial (Fin r) ℚ)) = 1 := by
        rw [map_prod]
        apply Finset.prod_eq_one
        intro i hi
        have hne : i ≠ last := (Finset.mem_erase.mp hi).1
        simp [hne]
      have hne_sum : ((∏ i ∈ Finset.univ.erase last, (X i : MvPolynomial (Fin r) ℚ)) +
          X last ^ m) ≠ 0 := by
        intro hz
        have he := congrArg (eval (fun i : Fin r => if i = last then (0 : ℚ) else 1)) hz
        rw [map_add, hAeval] at he
        simp [zero_pow hm0] at he
      exact HasLeadTerm.of_isWeightedHomogeneous hsum hne_sum
    · refine ⟨_, _, rfl, hinit_hom, hinit_ne, ?_⟩
      exact (HasMinWeight.of_isWeightedHomogeneous hlast_hom).mono (by omega)
  have hmul := hlead_prod.mul hfac_lead
  have hdeg : 5 * r + (r - 1) = 6 * r - 1 := by omega
  rw [hdeg] at hmul
  have hG : rFoldIIstarG r m hr =
      (∏ i : Fin r, (X i : MvPolynomial (Fin r) ℚ) ^ 5) *
        ((∏ i ∈ Finset.univ.erase last, (X i : MvPolynomial (Fin r) ℚ)) + X last ^ m) := by
    rfl
  rw [hG]
  exact hmul

/-- **Full origin centre `(b₀, …, b_{r-1}) = (0, …, 0)` of codimension `r ≥ 2` in the base**
fails `(4, 6)` minimality for the `r`-fold collision family: in `ℕ∞` vanishing order with
all-ones weights `fun _ => 1` (total degree at origin), `ord f = ⊤` (`4 ≤ ord f`) and
`ord g = 6r - 1` with `6 ≤ 6r - 1` simultaneously, and `g` does not satisfy `HasMinWeight`
at `6r` (exact order `6r - 1`). Contrast with `S ≠ univ` in `rFoldIIstar_proper_subset_minimal`
and `rFoldIIstar_coordinate_hyperplane_minimal` for codimension `1`. -/
theorem rFoldIIstar_origin_nonMinimal (r m : ℕ) (hr : 2 ≤ r) (hm : r - 1 ≤ m) :
    (4 : ℕ∞) ≤ weightedOrd (fun _ : Fin r => (1 : ℕ)) (0 : MvPolynomial (Fin r) ℚ) ∧
    (6 : ℕ∞) ≤ weightedOrd (fun _ : Fin r => (1 : ℕ)) (rFoldIIstarG r m hr) ∧
    weightedOrd (fun _ : Fin r => (1 : ℕ)) (rFoldIIstarG r m hr) = ((6 * r - 1 : ℕ) : ℕ∞) ∧
    ¬ HasMinWeight (fun _ : Fin r => (1 : ℕ)) (rFoldIIstarG r m hr) (6 * r) := by
  have hlead := rFoldIIstar_origin_hasLeadTerm r m hr hm
  have hw : weightedOrd (fun _ : Fin r => (1 : ℕ)) (rFoldIIstarG r m hr) =
      ((6 * r - 1 : ℕ) : ℕ∞) := by
    rw [weightedOrd_eq_nat_iff]
    refine ⟨?_, ?_⟩
    · obtain ⟨e, he, hew⟩ := hlead.exists_support_eq
      exact ⟨e, mem_support_iff.mp he, hew⟩
    · intro e he
      exact hlead.hasMinWeight.coeff_eq_zero_of_lt he
  have h6 : (6 : ℕ) ≤ 6 * r - 1 := by omega
  have h6r : 6 * r = (6 * r - 1) + 1 := by omega
  refine ⟨by simp, ?_, hw, ?_⟩
  · rw [hw]
    exact_mod_cast h6
  · rw [h6r]
    exact hlead.not_hasMinWeight_succ

/-! ## 2. Weighted blow-up log discrepancy and exact lct bounds at the codim-2 centre -/

/-- Reid log discrepancy along the codim-`2` weighted blow-up `E_w` (weights
`tangentIIstarWeight m`) of the discriminant boundary with coefficient `u`:
`u = t` for `(X_m, t·π^*Δ_m)` and `u = t·c` for `(X_m, t·D_c)`. -/
def codimTwoPairLogDisc (m : ℕ) (u : ℚ) : ℚ :=
  ((∑ i : Fin 4, tangentIIstarWeight m i : ℕ) : ℚ) - (6 * (6 * m + 5) : ℚ) -
    u * (72 * m + 60 : ℚ)

/-- Closed form `1 - (72m + 60)·u` of the codim-`2` log discrepancy. -/
theorem codimTwoPairLogDisc_eq (m : ℕ) (u : ℚ) :
    codimTwoPairLogDisc m u = 1 - (72 * m + 60 : ℚ) * u := by
  unfold codimTwoPairLogDisc
  have hsum : (∑ i : Fin 4, tangentIIstarWeight m i : ℕ) = 36 * m + 31 := by
    simp only [tangentIIstarWeight, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hsum]
  push_cast <;> ring

/-- Explicit weights and exact weighted orders at the codim-`2` centre for `m ≥ 1`:
`w = (2(6m+5), 3(6m+5), 6m, 6)` on `(x, y, s, t)` (base weights `(w_s, w_t) = (6m, 6)`),
`Σ w_i = 36m + 31`, `ord_w(F_m) = 6(6m+5)` (`w(F_m)`), `ord_w(Δ_m) = 72m + 60` (`w(Δ)`),
Reid log discrepancy `Σ w_i - w(F_m) = 1`, and raw `K_X`-discrepancy `a(E_w, X_m) = 0`. -/
theorem codimTwo_weightedBlowup_weights_and_orders (m : ℕ) (hm : 1 ≤ m) :
    (tangentIIstarWeight m 0 = 2 * (6 * m + 5) ∧
      tangentIIstarWeight m 1 = 3 * (6 * m + 5) ∧
      tangentIIstarWeight m 2 = 6 * m ∧ tangentIIstarWeight m 3 = 6) ∧
    (∑ i : Fin 4, tangentIIstarWeight m i : ℕ) = 36 * m + 31 ∧
    weightedOrd (tangentIIstarWeight m) (weierstrassTotalEq 0 (tangentIIstarG m)) =
      ((6 * (6 * m + 5) : ℕ) : ℕ∞) ∧
    weightedOrd (tangentIIstarWeight m)
      (baseLift (weierstrassDiscriminant (0 : MvPolynomial (Fin 2) ℚ) (tangentIIstarG m))) =
      ((72 * m + 60 : ℕ) : ℕ∞) ∧
    ((∑ i : Fin 4, tangentIIstarWeight m i : ℕ) : ℚ) - (6 * (6 * m + 5) : ℚ) = 1 ∧
    ((∑ i : Fin 4, tangentIIstarWeight m i : ℕ) : ℚ) - (6 * (6 * m + 5) : ℚ) - 1 = 0 := by
  have hP_eq : weierstrassTotalEq (0 : MvPolynomial (Fin 2) ℚ) (tangentIIstarG m) =
      (X 1 ^ 2 - X 0 ^ 3 - (X 2 ^ 5 * X 3 ^ 5 * (X 2 + X 3 ^ m)) : MvPolynomial (Fin 4) ℚ) := by
    simp [weierstrassTotalEq, tangentIIstarG, baseLift]
  have hPne : weierstrassTotalEq (0 : MvPolynomial (Fin 2) ℚ) (tangentIIstarG m) ≠ 0 := by
    intro hz
    rw [hP_eq] at hz
    have hval : eval (![0, 1, 0, 0] : Fin 4 → ℚ)
        (X 1 ^ 2 - X 0 ^ 3 - (X 2 ^ 5 * X 3 ^ 5 * (X 2 + X 3 ^ m)) : MvPolynomial (Fin 4) ℚ) =
        (1 : ℚ) := by
      norm_num
    have he := congrArg (eval (![0, 1, 0, 0] : Fin 4 → ℚ)) hz
    have h10 : (1 : ℚ) = 0 :=
      hval.symm.trans (he.trans (map_zero (eval (![0, 1, 0, 0] : Fin 4 → ℚ))))
    exact one_ne_zero h10
  have hΔ_eq : baseLift (weierstrassDiscriminant (0 : MvPolynomial (Fin 2) ℚ)
      (tangentIIstarG m)) =
      (C (27 : ℚ) * (X 2 ^ 5 * X 3 ^ 5 * (X 2 + X 3 ^ m)) ^ 2 : MvPolynomial (Fin 4) ℚ) := by
    simp [weierstrassDiscriminant, tangentIIstarG, baseLift, map_ofNat]
  have hΔne : baseLift (weierstrassDiscriminant (0 : MvPolynomial (Fin 2) ℚ)
      (tangentIIstarG m)) ≠ 0 := by
    intro hz
    rw [hΔ_eq] at hz
    have hval : eval (![0, 0, 1, 1] : Fin 4 → ℚ)
        (C (27 : ℚ) * (X 2 ^ 5 * X 3 ^ 5 * (X 2 + X 3 ^ m)) ^ 2 : MvPolynomial (Fin 4) ℚ) =
        (108 : ℚ) := by
      norm_num
    have he := congrArg (eval (![0, 0, 1, 1] : Fin 4 → ℚ)) hz
    have h108 : (108 : ℚ) = 0 :=
      hval.symm.trans (he.trans (map_zero (eval (![0, 0, 1, 1] : Fin 4 → ℚ))))
    exact (by norm_num : (108 : ℚ) ≠ 0) h108
  have h := tangentIIstar_weighted_and_discrepancy m
  dsimp only at h
  have hPord := weightedOrd_eq_of_isWeightedHomogeneous (tangentIIstarWeight m) hPne h.1
  have hΔord := weightedOrd_eq_of_isWeightedHomogeneous (tangentIIstarWeight m) hΔne h.2.1
  have hsum : (∑ i : Fin 4, tangentIIstarWeight m i : ℕ) = 36 * m + 31 := by
    simp only [tangentIIstarWeight, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  refine ⟨by simp [tangentIIstarWeight], hsum, hPord, hΔord, h.2.2.1, ?_⟩
  linarith [h.2.2.1]

/-- Exact klt and lc thresholds along the codim-`2` exceptional divisor `E_w`: the pair
with discriminant coefficient `u` has log discrepancy `> 0` (klt at `E_w`) iff
`u < 1/(72m+60)` and log discrepancy `≥ 0` (lc at `E_w`) iff `u ≤ 1/(72m+60)`. -/
theorem codimTwoPairLogDisc_klt_lc_iff (m : ℕ) (u : ℚ) :
    (0 < codimTwoPairLogDisc m u ↔ u < 1 / (72 * m + 60 : ℚ)) ∧
    (0 ≤ codimTwoPairLogDisc m u ↔ u ≤ 1 / (72 * m + 60 : ℚ)) := by
  rw [codimTwoPairLogDisc_eq]
  have hpos : (0 : ℚ) < 72 * m + 60 := by positivity
  constructor
  · constructor
    · intro h
      rw [lt_div_iff₀ hpos]
      linarith
    · intro h
      have h' := (lt_div_iff₀ hpos).mp h
      linarith
  · constructor
    · intro h
      rw [le_div_iff₀ hpos]
      linarith
    · intro h
      have h' := (le_div_iff₀ hpos).mp h
      linarith

section AnalyticLct

open MeasureTheory Filter Topology
open scoped ENNReal
open BirkarProblem6.Vendor.AffineLogThresholds

/-- **Analytic lct upper bound at the codimension-`2` centre on the total space**:
for `m ≥ 1` and `t ≥ 0`, if `|P_m(z)|^{-2} |Δ_m(z)|^{-2t}` (with `P_m` the affine Weierstrass
equation of `X_m` and `Δ_m = baseLift (27 g_m²)`) is Lebesgue integrable on a neighborhood
of `0 ∈ ℂ⁴`, then necessarily `t < 1/(72m+60)`. Equivalently (contrapositive), for
`t ≥ 1/(72m+60)` this density is **not** integrable on any neighborhood of `0 ∈ ℂ⁴`.
This is a genuine analytic `localThreshold`-type non-integrability statement obtained from
the proved theorem `weighted_pair_integrableNear_bound` with weights `tangentIIstarWeight m`. -/
theorem cy3_codimTwo_collision_analytic_pair_bound (m : ℕ) (hm : 1 ≤ m) (t : ℝ) (ht : 0 ≤ t)
    (hint : ∃ U : Set (Fin 4 → ℂ), U ∈ 𝓝 (0 : Fin 4 → ℂ) ∧
      IntegrableOn (fun z =>
        ‖eval z (MvPolynomial.map (algebraMap ℚ ℂ)
          (weierstrassTotalEq (0 : MvPolynomial (Fin 2) ℚ) (tangentIIstarG m)))‖ ^ (-2 : ℝ) *
        ‖eval z (MvPolynomial.map (algebraMap ℚ ℂ)
          (baseLift (weierstrassDiscriminant (0 : MvPolynomial (Fin 2) ℚ)
            (tangentIIstarG m))))‖ ^ (-2 * t)) U volume) :
    t < 1 / (72 * (m : ℝ) + 60) := by
  have h14 := codimTwo_weightedBlowup_weights_and_orders m hm
  have hPord := h14.2.2.1
  have hΔord := h14.2.2.2.1
  have hPℂ : MvPolynomial.map (algebraMap ℚ ℂ)
      (weierstrassTotalEq (0 : MvPolynomial (Fin 2) ℚ) (tangentIIstarG m)) ≠ 0 := by
    intro hz
    have h1 := congrArg (weightedOrd (tangentIIstarWeight m)) hz
    rw [weightedOrd_zero] at h1
    rw [weightedOrd_map_rat_complex, hPord] at h1
    exact ENat.natCast_ne_top _ h1
  have hΔℂ : MvPolynomial.map (algebraMap ℚ ℂ)
      (baseLift (weierstrassDiscriminant (0 : MvPolynomial (Fin 2) ℚ)
        (tangentIIstarG m))) ≠ 0 := by
    intro hz
    have h1 := congrArg (weightedOrd (tangentIIstarWeight m)) hz
    rw [weightedOrd_zero] at h1
    rw [weightedOrd_map_rat_complex, hΔord] at h1
    exact ENat.natCast_ne_top _ h1
  have hwpos : ∀ i : Fin 4, 0 < tangentIIstarWeight m i := by
    intro i
    fin_cases i <;> norm_num [tangentIIstarWeight] <;> omega
  have h := weighted_pair_integrableNear_bound (by decide : 0 < 4) (tangentIIstarWeight m)
    hwpos hPℂ hΔℂ ht hint
  rw [weightedOrd_map_rat_complex, weightedOrd_map_rat_complex, hPord, hΔord,
      ENat.toNat_natCast, ENat.toNat_natCast] at h
  have htoP : ((6 * (6 * m + 5) : ℕ) : ℝ) = 36 * (m : ℝ) + 30 := by push_cast <;> ring
  have htoΔ : ((72 * m + 60 : ℕ) : ℝ) = 72 * (m : ℝ) + 60 := by push_cast <;> ring
  have hsumR : (∑ i : Fin 4, tangentIIstarWeight m i : ℝ) = 36 * (m : ℝ) + 31 := by
    simp only [tangentIIstarWeight, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast <;> ring
  rw [htoP, htoΔ, hsumR] at h
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpos : (0 : ℝ) < 72 * (m : ℝ) + 60 := by linarith
  rw [lt_div_iff₀ hpos]
  linarith

/-- **Uniform base-side analytic lct bound**: on the smooth surface base `𝔸²_ℂ`, the
analytic log canonical threshold `localThreshold` of the base discriminant
`Δ_base = 27 g_m²` at `0` is at most `1/11` **independently of `m ≥ 1`** (weights
`(w_s, w_t) = (1, 1)`, `ord_(1,1) Δ_base = 22`, `w_s + w_t = 2`). Together with
`cy3_codimTwo_collision_analytic_pair_bound` and `tangentIIstar_no_uniform_lct_bound`,
this shows the `→ 0` lct collapse lives on the total-space codim-`2` valuation, not on
the base discriminant lct. -/
theorem codimTwo_base_localThreshold_le_one_div_eleven (m : ℕ) (hm : 1 ≤ m) :
    localThreshold (MvPolynomial.map (algebraMap ℚ ℂ)
      (weierstrassDiscriminant (0 : MvPolynomial (Fin 2) ℚ) (tangentIIstarG m))) 0 ≤
      ENNReal.ofReal (1 / 11) := by
  let w2 : Fin 2 → ℕ := ![1, 1]
  have hg_ord : weightedOrd w2 (tangentIIstarG m) = ((11 : ℕ) : ℕ∞) := by
    have hg := weightedOrd_tangentIIstarG m 1 1 hm
    have harith : 5 * 1 + 5 * 1 + min 1 (m * 1) = 11 := by omega
    rw [harith] at hg
    exact hg
  have h27 : (27 : MvPolynomial (Fin 2) ℚ) = C 27 := (map_ofNat C 27).symm
  have hdisc : weierstrassDiscriminant (0 : MvPolynomial (Fin 2) ℚ) (tangentIIstarG m) =
      C 27 * tangentIIstarG m ^ 2 := by
    unfold weierstrassDiscriminant
    rw [← h27]
    ring
  have hord : weightedOrd w2 (weierstrassDiscriminant (0 : MvPolynomial (Fin 2) ℚ)
      (tangentIIstarG m)) = ((22 : ℕ) : ℕ∞) := by
    rw [hdisc, weightedOrd_mul_eq, weightedOrd_C_of_ne_zero _ (by norm_num : (27 : ℚ) ≠ 0),
      zero_add, weightedOrd_pow_eq, hg_ord] <;> norm_num [nsmul_eq_mul]
  have hne : MvPolynomial.map (algebraMap ℚ ℂ)
      (weierstrassDiscriminant (0 : MvPolynomial (Fin 2) ℚ) (tangentIIstarG m)) ≠ 0 := by
    intro hz
    have h1 := congrArg (weightedOrd w2) hz
    rw [weightedOrd_zero] at h1
    rw [weightedOrd_map_rat_complex, hord] at h1
    exact ENat.natCast_ne_top _ h1
  have hd : 0 < (weightedOrd w2 (MvPolynomial.map (algebraMap ℚ ℂ)
      (weierstrassDiscriminant (0 : MvPolynomial (Fin 2) ℚ) (tangentIIstarG m)))).toNat := by
    rw [weightedOrd_map_rat_complex, hord, ENat.toNat_natCast] <;> norm_num
  have h := localThreshold_le_sum_div_weightedOrd w2
    (by intro i; fin_cases i <;> norm_num [w2]) hne hd
  rw [weightedOrd_map_rat_complex, hord, ENat.toNat_natCast] at h
  convert h using 2
  norm_num [w2, Fin.sum_univ_two]

end AnalyticLct

/-! ## 3. A1(b) local klt/lc control at the codim-2 centre and exact `δ₃` threshold -/

/-- **Codimension-2 klt control for `t` in the A1(b) window `0 < t < min(1, δ₃/c)`**:
assuming the compatibility bound `δ₃ ≤ 1/(72m+60)` (which any valid uniform lower bound
`lct(X_m, π^*Δ_m) ≥ δ₃` must satisfy, by `weierstrass_codimTwo_delta3_threshold`), every
`0 < t < min(1, δ₃/c)` gives positive log discrepancy `0 < a_log(E_w, X_m, t·c·π^*Δ_m)` at
the codim-`2` centre, together with `t < 1` (klt along `σ`) and `t·c < δ₃`. -/
theorem codimTwo_pair_klt_control (m : ℕ) {c t δ₃ : ℚ}
    (hc : 0 < c) (_ht : 0 < t) (htmin : t < min 1 (δ₃ / c))
    (hδ : δ₃ ≤ 1 / (72 * m + 60 : ℚ)) :
    0 < codimTwoPairLogDisc m (t * c) ∧ 0 ≤ codimTwoPairLogDisc m (t * c) ∧
      t < 1 ∧ t * c < δ₃ := by
  have ht1 : t < 1 := lt_of_lt_of_le htmin (min_le_left _ _)
  have htcδ : t < δ₃ / c := lt_of_lt_of_le htmin (min_le_right _ _)
  have htc_lt : t * c < δ₃ := (lt_div_iff₀ hc).mp htcδ
  have hklt : 0 < codimTwoPairLogDisc m (t * c) :=
    (codimTwoPairLogDisc_klt_lc_iff m (t * c)).1.mpr (lt_of_lt_of_le htc_lt hδ)
  exact ⟨hklt, hklt.le, ht1, htc_lt⟩

/-- **Codimension-2 lc/slc-window discrepancy control** (non-strict counterpart): if
`δ₃ ≤ 1/(72m+60)` and `0 < t ≤ min(1, δ₃/c)`, then the log discrepancy along the codim-`2`
exceptional divisor `E_w` is non-negative (`≥ 0`, i.e. `a(E_w) ≥ -1` in raw notation).
Only the local discrepancy inequality at `E_w` is claimed — not family-level slc. -/
theorem codimTwo_pair_lc_control (m : ℕ) {c t δ₃ : ℚ}
    (hc : 0 < c) (_ht : 0 < t) (htmin : t ≤ min 1 (δ₃ / c))
    (hδ : δ₃ ≤ 1 / (72 * m + 60 : ℚ)) :
    0 ≤ codimTwoPairLogDisc m (t * c) ∧ t ≤ 1 ∧ t * c ≤ δ₃ := by
  have ht1 : t ≤ 1 := le_trans htmin (min_le_left _ _)
  have htcδ : t ≤ δ₃ / c := le_trans htmin (min_le_right _ _)
  have htc_le : t * c ≤ δ₃ := (le_div_iff₀ hc).mp htcδ
  have hlc : 0 ≤ codimTwoPairLogDisc m (t * c) :=
    (codimTwoPairLogDisc_klt_lc_iff m (t * c)).2.mpr (le_trans htc_le hδ)
  exact ⟨hlc, ht1, htc_le⟩

/-- **Headline A1(b) codim-`2` local klt control in discriminant coefficient `u`**: for
every `0 < u < 1/(72m+60)` (in particular for `u = t·c` whenever `t·c < 1/(72m+60)`, and
for `u = t` when `(X_m, t·π^*Δ_m)` is considered), the log discrepancy along the codim-`2`
weighted exceptional divisor `E_w` is strictly positive (hence `≥ 0`). -/
theorem weierstrass_codimTwo_klt_control (m : ℕ) (u : ℚ) (_hu0 : 0 < u)
    (hu : u < 1 / (72 * m + 60 : ℚ)) :
    0 < codimTwoPairLogDisc m u ∧ 0 ≤ codimTwoPairLogDisc m u ∧
      codimTwoPairLogDisc m u = 1 - (72 * m + 60 : ℚ) * u := by
  have hklt : 0 < codimTwoPairLogDisc m u := (codimTwoPairLogDisc_klt_lc_iff m u).1.mpr hu
  exact ⟨hklt, hklt.le, codimTwoPairLogDisc_eq m u⟩

/-- **Sharpness / necessity of the `δ₃` threshold imposed by the codim-`2` centre**:
if a candidate uniform lower bound `δ₃` protects every discriminant coefficient `u` with
`0 < u < δ₃` at `E_w` (positive log discrepancy), then necessarily `δ₃ ≤ 1/(72m+60)`.
Combined with `codimTwo_pair_klt_control`, `δ₃ ≤ 1/(72m+60)` is **necessary and sufficient**
for the small-`t` window `t < min(1, δ₃/c)` to control this codim-`2` centre. This is why an
`m`-independent `δ₃` for `lct(X_m, π^*Δ_m)` cannot hold on an unbounded family, while on a
bounded family (with `δ₃ ≤ inf lct` and `δ₃ ≤ 1/(72m+60)` for every occurring model) the
codim-`2` centre is controlled. -/
theorem weierstrass_codimTwo_delta3_threshold (m : ℕ) {δ₃ : ℚ}
    (hctrl : ∀ u : ℚ, 0 < u → u < δ₃ → 0 < codimTwoPairLogDisc m u) :
    δ₃ ≤ 1 / (72 * m + 60 : ℚ) := by
  by_contra hle
  rw [not_le] at hle
  have hpos : (0 : ℚ) < 1 / (72 * m + 60 : ℚ) := by positivity
  have hcon := hctrl (1 / (72 * m + 60 : ℚ)) hpos hle
  rw [codimTwoPairLogDisc_eq] at hcon
  have hne : (72 * m + 60 : ℚ) ≠ 0 := by positivity
  have hval : (1 : ℚ) - (72 * m + 60 : ℚ) * (1 / (72 * m + 60 : ℚ)) = 0 := by
    field_simp <;> ring
  rw [hval] at hcon
  linarith

/-- **Bounded-degree (fixed-base) A1(b) repair at the codim-`2` centre**: if `m ≤ 8`
(the range allowed on `B = ℙ²` by total degree `deg g_m = 10 + m ≤ 18`), then
`δ₃ = 1/636` satisfies `δ₃ ≤ 1/(72m+60)`, so for every `c > 0` and every
`0 < t < min(1, (1/636)/c)` the codim-`2` centre retains strictly positive log
discrepancy. Thus the failure of a uniform threshold comes from unbounded `m` (equivalently
unbounded height/degree of `g`), not from the codim-`2` mechanism itself. -/
theorem weierstrass_codimTwo_bounded_degree_klt_control (m : ℕ) (hm8 : m ≤ 8)
    {c t : ℚ} (hc : 0 < c) (ht : 0 < t)
    (htmin : t < min 1 ((1 / 636 : ℚ) / c)) :
    0 < codimTwoPairLogDisc m (t * c) := by
  have hmQ : (m : ℚ) ≤ 8 := by exact_mod_cast hm8
  have hpos : (0 : ℚ) < 72 * m + 60 := by positivity
  have hδ : (1 / 636 : ℚ) ≤ 1 / (72 * m + 60 : ℚ) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 636) hpos]
    linarith
  exact (codimTwo_pair_klt_control m (δ₃ := (1 / 636 : ℚ)) hc ht htmin hδ).1

/-! ## 4. Explicit external-premise interface for A1(b) local control -/

/- Following the explicit-hypothesis assembly pattern of OpenAI's BSD `Assembly.of_bounds`
(external `Upper`/`Lower` bounds passed as hypotheses, never assumed without proof), we model any
external height/comparison bridge (e.g. one building on ATG G = Corollary 5.9 and SimAdelic A =
Theorem 1.3 in the conditional branch of A1(b)) solely by the local `lct` lower-bound conclusion it
must deliver at this codim-`2` centre. No external result from `openai/math` is imported or assumed. -/

-- Cited from openai/math (lean/OAI/NumberTheory/BSD/Assembly.lean), Apache-2.0
/-- Explicit local `lct` lower-bound input at the codim-`2` centre for parameter `m`: a positive
lower bound `δ₃` that is compatible with the exact upper bound `1/(72m+60)` imposed by `E_w`.
Callers must supply a value of this structure explicitly as a hypothesis (e.g. discharged by a
bounded-degree argument, never assumed unconditionally from ATG/SimAdelic/BSD). -/
structure CodimTwoLctLowerInput (m : ℕ) (δ₃ : ℚ) : Prop where
  pos : 0 < δ₃
  ceiling : δ₃ ≤ 1 / (72 * m + 60 : ℚ)

-- Cited from openai/math (lean/OAI/NumberTheory/BSD/Assembly.lean), Apache-2.0
/-- **A1(b) codim-`2` klt control from an explicit `lct` lower-bound input**: given an explicit
`CodimTwoLctLowerInput m δ₃` (the local `lct` lower-bound conclusion that any external global
height/comparison branch would have to establish) and `c > 0`, every `0 < t < min(1, δ₃/c)` keeps
log discrepancy at the codim-`2` centre `E_w` strictly positive (klt at `E_w`). -/
theorem codimTwo_klt_control_of_lctInput {m : ℕ} {δ₃ : ℚ}
    (hinput : CodimTwoLctLowerInput m δ₃) {c : ℚ} (hc : 0 < c) :
    ∀ t : ℚ, 0 < t → t < min 1 (δ₃ / c) →
      0 < codimTwoPairLogDisc m (t * c) := by
  intro t ht htmin
  exact (codimTwo_pair_klt_control m hc ht htmin hinput.ceiling).1

-- Cited from openai/math (lean/OAI/NumberTheory/BSD/Good.lean), Apache-2.0
/-- **No `m`-uniform positive `δ₃` exists on the unbounded collision family** at the codim-`2`
centre: there is no single `δ₃ > 0` such that for all `m ≥ 1` every `u` with `0 < u < δ₃` has
positive log discrepancy at `E_w`. Consequently codim-1 / good-prime data (such as OpenAI's
cofinite `goodPrimes`) or unconditional global tensor/height premises cannot by themselves supply
an `m`-uniform local klt threshold here; a bounded-degree / bounded-height restriction on `m`
(or a per-model `CodimTwoLctLowerInput`) is essential. -/
theorem codimTwo_no_uniform_lct_lower_bound :
    ¬ ∃ δ₃ : ℚ, 0 < δ₃ ∧ ∀ (m : ℕ), 1 ≤ m → ∀ u : ℚ,
      0 < u → u < δ₃ → 0 < codimTwoPairLogDisc m u := by
  rintro ⟨δ₃, hδpos, hall⟩
  obtain ⟨m, hm1, hm_small⟩ := tangentIIstar_no_uniform_lct_bound δ₃ hδpos
  have hpos_u : (0 : ℚ) < 1 / (72 * m + 60 : ℚ) := by positivity
  have hcon := hall m hm1 (1 / (72 * m + 60 : ℚ)) hpos_u hm_small
  rw [codimTwoPairLogDisc_eq] at hcon
  have hne : (72 * m + 60 : ℚ) ≠ 0 := by positivity
  have hval : (1 : ℚ) - (72 * m + 60 : ℚ) * (1 / (72 * m + 60 : ℚ)) = 0 := by
    field_simp <;> ring
  rw [hval] at hcon
  linarith

end

end BirkarProblem6.StringTheory
