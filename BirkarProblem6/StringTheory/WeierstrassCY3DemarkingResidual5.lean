import BirkarProblem6.StringTheory.WeierstrassCY3DemarkingResidual4
import BirkarProblem6.StringTheory.WeierstrassLineBundles
import BirkarProblem6.StringTheory.WeierstrassPushforwardIso

/-!
# T1-a third pass: the three remaining geometric `Prop` fields of `Residual4`

`WeierstrassCY3DemarkingResidual4` (PR #109) cut the 7 open `Prop` fields of
`WeierstrassCY3DemarkingResidual3` down to **3** (`hdeg`, `hsec'`, `hsecond`) on the real
Snapper–Kleiman lattice `ℤ² = N¹(X) × N₁(X)`, and PR #95/#109 proved all three are **independent**
(`residual4_hdeg_independent`, `residual4_hsec'_independent`, `residual4_hsecond_independent`), so
no field can be *deleted*. This module discharges everything that is still *derivable* about their
**geometric content**: each of the three fields is now a machine-checked statement about maps and
subsets, and the `hsecond`-existential (the `|rσ|`-member language) is eliminated entirely.

## 1. `hsecond` is *exactly* `σ' ⊆ σ` (the `h⁰` route, closed)

`hsecond` asks for a *second member* `E` of the linear system `|rσ|` with `σ' ⊆ supp E`, for every
`r ≥ 1`, whenever `σ' ≠ σ`. Two facts kill the linear-system language on this model:

* `residual5Sigma_nsmul` : `r • σd = r` in the `Div = ℕ` model (`σd = 1`), so
  `weierstrassLinearlyEquivalent E (r • σd)` (an `abbrev` for `E = r • σd`) **forces** `E = r`
  (`residual5LinearlyEquivalent_eq`). There is **no** second member: the unique member of `|rσ|` is
  `r • σd` itself. This is the exact `h⁰` chain of PR #98: `h⁰(X, 𝒪_X(rσ)) = 1`
  (`weierstrassH0_eq_one`, restated here as `residual5_h0_r_sigma_eq_one`) and
  `weierstrassSigmaH0_hlinSys_unique` say the same thing; the uniqueness step
  `E = r • σd` is `id` on this model.
* `residual5_hsupp_pos` : `supp (r • σd) = σ` for `1 ≤ r` (`weierstrass_hsupp_smul`,
  `weierstrass_hsupp_sigmaD`).

Hence `residual5_hsecond_iff_subset` : **`hsecond` ⟺ `σ' ⊆ σ`** (both directions, machine-checked),
and `residual5_no_second_member` : if `σ' ⊄ σ` then `hsecond` fails **at `r = 1` for every
candidate `E`**. The forward implication is the sharp form of
`demarkingCore_sigma_prime_subset` of `WeierstrassDemarkingCore`; the converse is new: `hsecond`
carries *no* information beyond `σ' ⊆ σ`, so it can be *replaced* (not deleted) by the subset
condition — which is what `WeierstrassCY3DemarkingResidual5` below does.

## 2. `hdeg` is *exactly* fibre-compatibility; `hdeg + hsec' + hsecond` force `σ' = σ`

On `ℤ²` the conclusion `3 ≤ I kB F'` of `hdeg` is `3 ≤ 0` (`residual4I_kB_fibre`), so `hdeg` says
precisely that `π` is constant on `π'`-fibres: `residual5_hdeg_iff_fibre_compat`
(`π' x = π' y → π x = π y`, an *iff*, unconditional).

From `hsec'`, `hdeg` and `hsecond` (via the subset form) we then derive, directly and without the
`Residual3` / `DemarkingCore` detour:

* `residual4_sigma_eq_of_subset` / `residual4_sigma_eq` : **`σ' = σ`** — the first half of
  de-marking, with the honest geometric input isolated (`hsecond ⟹ σ' ⊆ σ`, then
  `hsec' + hdeg + σ' ⊆ σ ⟹ σ' = σ`); and `residual4_sigma_ne_impossible` : `σ' ≠ σ` is
  **unsatisfiable** on the `Residual4` package, the `Residual4`-level counterpart of
  `demarkingInput_sigma_ne_impossible`.
* `residual4_pi_factor` : `π' = α ∘ π` with `α : B → B'` **bijective** (`α p = π' (σ p)`), and
  `residual4_demarking` : the full de-marking conclusion `σ' = σ ∧ ∃ α : B ≃ B', π' = α ∘ π` proved
  directly from the three fields (comparison: `weierstrass_cy3_demarking_of_residual4` reaches the
  same conclusion through `Residual3` + `DemarkingCore`).

## 3. `Residual5` and `Residual6`: the fields are now elementary, and `hsec'`'s injectivity half is free

* `WeierstrassCY3DemarkingResidual5` — 3 data (`π'`, `σ'`, `q`) + 3 `Prop`
  (`hdeg`, `hsec'`, `hsub' : σ' ⊆ σ`). It is **equivalent** to `Residual4` on the nose
  (`toResidual4` uses the converse of the equivalence, `toResidual5` its forward direction, and both
  round trips are `rfl`), so no hypothesis power is lost.
* `WeierstrassCY3DemarkingResidual6` — 3 data + 3 `Prop` (`hdeg`, `hsurj : π' '' σ' = univ`,
  `hsub' : σ' ⊆ σ`): the **injectivity conjunct of `hsec'` is discharged** by
  `residual6_InjOn_of_fibre_compat` (from `hdeg` + `σ' ⊆ σ` alone, because `π` is injective on its
  own section — `weierstrass_hsecP2`). `Residual6 → Residual5 → Residual4`, and the de-marking
  conclusion still follows (`residual6_demarking`).
* `weierstrass_cy3_demarking_self5` / `weierstrassDemarkingCoreFull5` : diagonal inhabitants of
  `Residual5` with **zero** open fields, feeding the full `DemarkingCore` in `ℤ²`.
* **Minimality** (additive over PR #95/#109): the three fields of `Residual5`
  (`residual5_hdeg_independent`, `residual5_hsec'_independent`, `residual5_hsub'_independent`) and of
  `Residual6` (`residual6_hdeg_independent`, `residual6_hsurj_independent`,
  `residual6_hsub'_independent`) are each **independent** — the certificates reuse PR #95's
  witnesses (`residual3BasePt`, `residual3AltBasePt`, `residual3_p0_ne_p1`, `residual3NonSigmaPt`)
  and, for `hsub'`, **transfer** PR #109's `residual4_hsecond_independent` through the equivalence
  `residual5_hsecond_iff_subset`. So the *count* of open `Prop` fields is unchanged (3), but the
  surviving fields carry strictly less: no `|rσ|`-existential, no injectivity conjunct.

## 4. `hA'` at the line-bundle level: `𝒪_X(A) = 𝒪_X(σ') ⊗ 𝒪_X(kB')^2^{⊗}` and its adjunction

The numerical identity `wPolar 2 = residual4SigCls q + 2 • residual4KB q` (`residual4_hA'`) is
lifted to the genuine line bundles of the glued threefold `X_{f,g}`:

* `weierstrassPicHom_residual4_hA'` : `𝒪_X(A) ≅ 𝒪_X(σ') ⊗ 𝒪_X(kB') ⊗ 𝒪_X(kB')` in
  `PicardGroup (weierstrassCY3 k hf hg)` (`weierstrassPicHom (wPolar 2) = weierstrassPicHom
  (residual4SigCls q) + weierstrassPicHom (residual4KB q) + weierstrassPicHom (residual4KB q)`);
* `weierstrassPicHom_numerical_unique` : the numerical class in the lattice `ℤ²` is **unique**
  (`weierstrassPicHom_injective`, PR #98);
* **the adjunction intersection facts** `σ^*𝒪_X(σ') = 𝒪(3 − 2q)`,
  `σ^*𝒪_X(kB') = 𝒪(q)`, `σ^*𝒪_X(A) = 𝒪(3)` and (at `q = 3`) `σ^*𝒪_X(σ) = 𝒪(−3)`
  (`weierstrassSigmaP2_pullback_residual4Sig`, `..._residual4KB`, `..._wPolar_two`,
  `residual4_sigma_self_intersection`), from the exact adjunction
  `σ^*𝒪_X(dσ + nH) = 𝒪(n − 3d)` of `WeierstrassLineBundles` (PR #97) — genuine Picard classes on
  `X_{f,g}` and `ℙ²_k`, not lattice data;
* `residual5_hA'_of_pic_retraction` : the exact missing input of `hA'`'s *genuine* form,
  isolated as a hypothesis: **given a retraction** `r : Pic(X) →+ ℤ²` of the line-bundle lattice
  (`r ∘ weierstrassPicHom = id`), any Picard classes with `[𝒪_X(A)] = L' + K' + K'` have numerical
  classes `wPolar 2 = r L' + (r K' + r K')`.

## 5. What is **not** claimed

* No field of `Residual4` (nor of `Residual3`, `Residual2`, the `ℤ²`/`ℤ³` lattices, or
  `WeierstrassSnapperNS`) is modified or deleted; this module only **adds**.
* The numerical classes of a **genuine second** fibration/section are still not constructed:
  `hA'` stays partially open. The exact obstruction, isolated in
  `residual5_hA'_of_pic_retraction`, is a retraction `Pic(X_{f,g}) →+ ℤ²` of `weierstrassPicHom`
  — equivalently a proof that `[𝒪_X(σ')]` and `[𝒪_X(kB')]` *lie in* the rank-2 lattice generated by
  `[𝒪_X(σ)]`, `[𝒪_X(H)]`; injectivity (`weierstrassPicHom_injective`) is proved, surjectivity onto
  `Pic(X_{f,g})` is not. Until then `sigCls' = (1, 6 − 2q)`, `kB' = (0, q)` remain *normalizations*
  (`residual4_normal_form`), and `hdeg`/`hsec'`/`hsecond` remain hypotheses: they are independent
  (certificates below), so nothing here proves them for a general `(π', σ')`.
* `hdeg`'s non-diagonal content is *not* proved: what is proved is that on `ℤ²` it is precisely
  fibre-compatibility of `π` with `π'` (`residual5_hdeg_iff_fibre_compat`).
* `H · F' ≥ 0` remains the extra nefness input of `residual4_normal_form`
  (`snapper_numeric_block_nef_free_witness`), untouched here.
* The `Div = ℕ` linear-equivalence model is unchanged: `weierstrassLinearlyEquivalent` is still
  syntactic equality of indices, so the `h⁰` uniqueness step is `id` here; the genuine sheaf
  `h⁰(X, 𝒪_X(rσ)) = 1` is only *restated* (`residual5_h0_r_sigma_eq_one`, from PR #98).

Everything below is proved with the standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.ProjectiveSpace
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.Invertible
open AlgebraicGeometry.Scheme.Cohomology
open BirkarProblem6.StringTheory.WeierstrassScheme
open BirkarProblem6.StringTheory.WeierstrassLineBundles
open MvPolynomial
open scoped BigOperators

namespace BirkarProblem6.StringTheory.WeierstrassScheme

/-! ## 1. `hsecond` is exactly `σ' ⊆ σ`: the `h⁰` route, closed -/

/-- `r • σd = r` in the `Div = ℕ` model (`σd = 1`): the `r`-th multiple of the zero section is the
index `r` itself. -/
theorem residual5Sigma_nsmul (r : ℕ) : r • weierstrassSigmaD = r := by
  simp [weierstrassSigmaD]

/-- **There is no second member of `|rσ|`**: `weierstrassLinearlyEquivalent E (r • σd)` (which is
`E = r • σd` by definition) forces `E = r`. So the existential in `hsecond` has exactly one
candidate, `E = r • σd` itself. -/
theorem residual5LinearlyEquivalent_eq (E r : ℕ)
    (hE : weierstrassLinearlyEquivalent E (r • weierstrassSigmaD)) : E = r := by
  change E = r • weierstrassSigmaD at hE
  rw [residual5Sigma_nsmul r] at hE
  exact hE

/-- Support of a positive multiple of `σd` is the zero-section range
(`weierstrass_hsupp_smul`, `weierstrass_hsupp_sigmaD`). -/
theorem residual5_hsupp_pos (k : Type) [Field k] {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) (r : ℕ) (hr : 1 ≤ r) :
    weierstrassSigmaSupp k hf hg (r • weierstrassSigmaD) =
      Set.range (weierstrassSigmaP2 k 3 hf hg).base := by
  rw [weierstrass_hsupp_smul k hf hg r hr, weierstrass_hsupp_sigmaD k hf hg]

/-- `supp σd = σ` (the `r = 1` case). -/
theorem residual5SigmaSupp_one (k : Type) [Field k] {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    weierstrassSigmaSupp k hf hg (1 : ℕ) = Set.range (weierstrassSigmaP2 k 3 hf hg).base := by
  have h := residual5_hsupp_pos k hf hg 1 le_rfl
  rw [residual5Sigma_nsmul 1] at h
  exact h

/-- **The `hsecond` field is exactly `σ' ⊆ σ`.** On the `Div = ℕ` model the `hsecond` condition
("a second member `E` of `|rσ|` containing `σ'`, for every `1 ≤ r`, whenever `σ' ≠ σ`") is
*equivalent* to the subset condition `σ' ⊆ σ`:

* (⟸) `E = r • σd` is the unique member of `|rσ|` and its support is `σ`;
* (⟹) at `r = 1` the antecedent `σ' ≠ σ` is either false (giving `σ' = σ ⊆ σ`) or true, in which
  case the only member is `1 • σd` with support `σ`, so `σ' ⊆ σ`.

Consequently `hsecond` carries no linear-system content at all: it cannot be satisfied by any
"second member", because there is none. -/
theorem residual5_hsecond_iff_subset {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18}
    (σ' : Set ↥(weierstrassCY3 k hf hg)) :
    (∀ r : ℕ, 1 ≤ r → σ' ≠ Set.range (weierstrassSigmaP2 k 3 hf hg).base →
      ∃ E : ℕ, weierstrassLinearlyEquivalent E (r • weierstrassSigmaD) ∧
        σ' ⊆ weierstrassSigmaSupp k hf hg E) ↔
    σ' ⊆ Set.range (weierstrassSigmaP2 k 3 hf hg).base := by
  constructor
  · intro h
    by_cases hne : σ' = Set.range (weierstrassSigmaP2 k 3 hf hg).base
    · rw [hne]
    · obtain ⟨E, hE, hsub⟩ := h 1 le_rfl hne
      have hE1 : E = 1 := residual5LinearlyEquivalent_eq E 1 hE
      have hsup : weierstrassSigmaSupp k hf hg E =
          Set.range (weierstrassSigmaP2 k 3 hf hg).base := by
        rw [hE1]
        exact residual5SigmaSupp_one k hf hg
      rw [hsup] at hsub
      exact hsub
  · intro hsub r hr _
    refine ⟨r • weierstrassSigmaD, rfl, ?_⟩
    rw [residual5_hsupp_pos k hf hg r hr]
    exact hsub

/-- **`hsecond ⟺ σ' ⊆ σ` for a `Residual4` datum**: the field-level form of
`residual5_hsecond_iff_subset` (its left-hand side is literally `R.hsecond`). -/
theorem residual4_hsecond_iff_subset {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18} {B' : Type}
    (R : WeierstrassCY3DemarkingResidual4 k hf hg B') :
    (∀ r : ℕ, 1 ≤ r → R.σ' ≠ Set.range (weierstrassSigmaP2 k 3 hf hg).base →
      ∃ E : ℕ, weierstrassLinearlyEquivalent E (r • weierstrassSigmaD) ∧
        R.σ' ⊆ weierstrassSigmaSupp k hf hg E) ↔
    R.σ' ⊆ Set.range (weierstrassSigmaP2 k 3 hf hg).base :=
  residual5_hsecond_iff_subset R.σ'

/-- **`hsecond` gives `σ' ⊆ σ`**: the `Residual4`-level form of the subset derivation already used
inside `DemarkingCore` (`demarkingCore_sigma_prime_subset`). -/
theorem residual4_hsecond_subset {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18} {B' : Type}
    (R : WeierstrassCY3DemarkingResidual4 k hf hg B') :
    R.σ' ⊆ Set.range (weierstrassSigmaP2 k 3 hf hg).base :=
  (residual4_hsecond_iff_subset R).mp R.hsecond

/-- **`σ' ⊆ σ` gives `hsecond`**: the converse direction — no linear-system input is needed, the
witness is always `E = r • σd`. -/
theorem residual4_hsecond_of_subset {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18} {B' : Type}
    (R : WeierstrassCY3DemarkingResidual4 k hf hg B')
    (hsub : R.σ' ⊆ Set.range (weierstrassSigmaP2 k 3 hf hg).base) :
    ∀ r : ℕ, 1 ≤ r → R.σ' ≠ Set.range (weierstrassSigmaP2 k 3 hf hg).base →
      ∃ E : ℕ, weierstrassLinearlyEquivalent E (r • weierstrassSigmaD) ∧
        R.σ' ⊆ weierstrassSigmaSupp k hf hg E :=
  (residual4_hsecond_iff_subset R).mpr hsub

/-- **`hsecond` fails outright off `σ`**: if `σ' ⊄ σ` then at `r = 1` *every* candidate `E` is
refuted (`E` would have to be `1`, whose support is `σ`). So there is no second member of `|rσ|`
at all. -/
theorem residual5_no_second_member {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18}
    (σ' : Set ↥(weierstrassCY3 k hf hg))
    (hnot : ¬ σ' ⊆ Set.range (weierstrassSigmaP2 k 3 hf hg).base) :
    ∃ r : ℕ, 1 ≤ r ∧ σ' ≠ Set.range (weierstrassSigmaP2 k 3 hf hg).base ∧
      ∀ E : ℕ, ¬ (weierstrassLinearlyEquivalent E (r • weierstrassSigmaD) ∧
        σ' ⊆ weierstrassSigmaSupp k hf hg E) := by
  refine ⟨1, le_rfl, ?_, ?_⟩
  · intro h
    exact hnot (le_of_eq h)
  · intro E hE
    obtain ⟨hE1, hsub⟩ := hE
    have hEeq : E = 1 := residual5LinearlyEquivalent_eq E 1 hE1
    rw [hEeq, residual5SigmaSupp_one k hf hg] at hsub
    exact hnot hsub

/-! ## 2. `hdeg` is fibre-compatibility; `hsec' + hdeg + σ' ⊆ σ` force `σ' = σ` -/

/-- The scheme zero section composed with the scheme fibration is the identity, at the level of
points (`weierstrassSigmaP2_comp_piP2`). -/
theorem residual5_pi_sigma (k : Type) [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18}
    (p : ↥(ProjectiveSpace k (Fin 3))) :
    (weierstrassPiP2 k 3 hf hg).base ((weierstrassSigmaP2 k 3 hf hg).base p) = p := by
  change (weierstrassSigmaP2 k 3 hf hg ≫ weierstrassPiP2 k 3 hf hg).base p = p
  rw [weierstrassSigmaP2_comp_piP2]
  rfl

/-- **`hdeg` is exactly fibre-compatibility of `π` with `π'`**: since the `ℤ²` lattice refutes the
degree conclusion (`residual4I_kB_fibre` : `I kB F = 0`), the degree bound of `hdeg` is
`3 ≤ 0`, and `hdeg` is equivalent — unconditionally, for any candidate `π'` — to
`π' x = π' y → π x = π y`. -/
theorem residual5_hdeg_iff_fibre_compat {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18} {B' : Type}
    (π' : ↥(weierstrassCY3 k hf hg) → B') :
    (∀ b' : B', Set.Nontrivial ((weierstrassPiP2 k 3 hf hg).base '' (π' ⁻¹' {b'})) →
        3 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wKB
          residual4FibreClass) ↔
      (∀ x y : ↥(weierstrassCY3 k hf hg), π' x = π' y →
        (weierstrassPiP2 k 3 hf hg).base x = (weierstrassPiP2 k 3 hf hg).base y) := by
  constructor
  · intro h x y hxy
    have hnc : ¬ Set.Nontrivial
        ((weierstrassPiP2 k 3 hf hg).base '' (π' ⁻¹' {π' x})) := by
      intro hnt
      have h3 := h (π' x) hnt
      rw [residual4I_kB_fibre k] at h3
      omega
    have hss := Set.not_nontrivial_iff.mp hnc
    exact hss ⟨x, by simp [Set.mem_preimage], rfl⟩
      ⟨y, by simp [Set.mem_preimage, hxy], rfl⟩
  · intro h b' hnt
    rcases hnt with ⟨a, ⟨x, hx, rfl⟩, c, ⟨y, hy, rfl⟩, hac⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx hy
    exact absurd (h x y (hx.trans hy.symm)) hac

/-- **`hdeg` of `Residual4` is fibre-compatibility**: the field-level form of
`residual5_hdeg_iff_fibre_compat` (`π'` is `R.π'`). -/
theorem residual4_hdeg_iff_fibre_compat {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18} {B' : Type}
    (R : WeierstrassCY3DemarkingResidual4 k hf hg B') :
    (∀ b' : B', Set.Nontrivial ((weierstrassPiP2 k 3 hf hg).base '' (R.π' ⁻¹' {b'})) →
        3 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wKB
          residual4FibreClass) ↔
      (∀ x y : ↥(weierstrassCY3 k hf hg), R.π' x = R.π' y →
        (weierstrassPiP2 k 3 hf hg).base x = (weierstrassPiP2 k 3 hf hg).base y) :=
  residual5_hdeg_iff_fibre_compat R.π'

/-- **`hsec'`, `hdeg` (fibre-compatibility) and `σ' ⊆ σ` force `σ' = σ`**: for `x ∈ σ` write
`b' = π' x`; `hsec'.1` gives `y ∈ σ'` with `π' y = b'`, fibre-compatibility gives `π x = π y`,
and `hsec.2` (injectivity of `π` on `σ`) gives `x = y ∈ σ'`. Only the two inclusion directions of
`σ' = σ` and the *non-curve* content of `hdeg` are used. -/
theorem residual4_sigma_eq_of_subset {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18} {B' : Type}
    (R : WeierstrassCY3DemarkingResidual4 k hf hg B')
    (hsub : R.σ' ⊆ Set.range (weierstrassSigmaP2 k 3 hf hg).base) :
    R.σ' = Set.range (weierstrassSigmaP2 k 3 hf hg).base := by
  refine Set.Subset.antisymm hsub ?_
  have hcompat : ∀ x y : ↥(weierstrassCY3 k hf hg), R.π' x = R.π' y →
      (weierstrassPiP2 k 3 hf hg).base x = (weierstrassPiP2 k 3 hf hg).base y :=
    (residual5_hdeg_iff_fibre_compat R.π').mp R.hdeg
  intro x hx
  obtain ⟨p, rfl⟩ := hx
  have hmem : R.π' ((weierstrassSigmaP2 k 3 hf hg).base p) ∈ R.π' '' R.σ' := by
    rw [R.hsec'.1]
    exact Set.mem_univ _
  obtain ⟨y, hyσ', hyπ⟩ := hmem
  have hpi : (weierstrassPiP2 k 3 hf hg).base ((weierstrassSigmaP2 k 3 hf hg).base p) =
      (weierstrassPiP2 k 3 hf hg).base y :=
    hcompat _ _ hyπ.symm
  rw [residual5_pi_sigma k p] at hpi
  obtain ⟨q, hq⟩ := hsub hyσ'
  have hpq : p = q := by
    rw [hpi, ← hq]
    exact residual5_pi_sigma k q
  rw [hpq]
  rwa [← hq] at hyσ'

/-- **`hsecond` forces `σ' = σ`** on the `Residual4` package: the first half of de-marking, from
the three `Prop` fields alone (`hsecond ⟹ σ' ⊆ σ` by `residual4_hsecond_subset`, then the
geometric argument `residual4_sigma_eq_of_subset`). -/
theorem residual4_sigma_eq {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18} {B' : Type}
    (R : WeierstrassCY3DemarkingResidual4 k hf hg B') :
    R.σ' = Set.range (weierstrassSigmaP2 k 3 hf hg).base :=
  residual4_sigma_eq_of_subset R (residual4_hsecond_subset R)

/-- **`σ' ≠ σ` is unsatisfiable** on the `Residual4` package: the `Residual4`-level counterpart of
`demarkingInput_sigma_ne_impossible`. -/
theorem residual4_sigma_ne_impossible {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18} {B' : Type}
    (R : WeierstrassCY3DemarkingResidual4 k hf hg B') :
    ¬ (R.σ' ≠ Set.range (weierstrassSigmaP2 k 3 hf hg).base) :=
  fun h => h (residual4_sigma_eq R)

/-- **`π'` factors through `π` with a bijective `α`**: under `hsec'`, `hdeg` and `hsecond` the
candidate fibration is `π' = α ∘ π` for `α p = π' (σ p)`, which is bijective. This is the second
half of de-marking, proved directly (no `Residual3` / `DemarkingCore` detour). -/
theorem residual4_pi_factor {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18} {B' : Type}
    (R : WeierstrassCY3DemarkingResidual4 k hf hg B') :
    ∃ α : ↥(ProjectiveSpace k (Fin 3)) → B',
      R.π' = α ∘ (weierstrassPiP2 k 3 hf hg).base ∧ Function.Bijective α := by
  have hcompat : ∀ x y : ↥(weierstrassCY3 k hf hg), R.π' x = R.π' y →
      (weierstrassPiP2 k 3 hf hg).base x = (weierstrassPiP2 k 3 hf hg).base y :=
    (residual5_hdeg_iff_fibre_compat R.π').mp R.hdeg
  have hsub : R.σ' ⊆ Set.range (weierstrassSigmaP2 k 3 hf hg).base :=
    residual4_hsecond_subset R
  refine ⟨fun p => R.π' ((weierstrassSigmaP2 k 3 hf hg).base p), ?_, ?_⟩
  · funext x
    have hmem : R.π' x ∈ R.π' '' R.σ' := by
      rw [R.hsec'.1]
      exact Set.mem_univ _
    obtain ⟨y, hyσ', hyπ⟩ := hmem
    obtain ⟨q, hq⟩ := hsub hyσ'
    have hpiy : (weierstrassPiP2 k 3 hf hg).base y = q := by
      rw [← hq]
      exact residual5_pi_sigma k q
    have hpix : (weierstrassPiP2 k 3 hf hg).base x = (weierstrassPiP2 k 3 hf hg).base y :=
      hcompat x y hyπ.symm
    have hqx : q = (weierstrassPiP2 k 3 hf hg).base x := hpiy.symm.trans hpix.symm
    have hy_eq : y =
        (weierstrassSigmaP2 k 3 hf hg).base ((weierstrassPiP2 k 3 hf hg).base x) := by
      rw [← hq, hqx]
    calc R.π' x = R.π' y := hyπ.symm
      _ = R.π' ((weierstrassSigmaP2 k 3 hf hg).base
            ((weierstrassPiP2 k 3 hf hg).base x)) := by rw [hy_eq]
  · constructor
    · intro p₁ p₂ hp
      have h := hcompat ((weierstrassSigmaP2 k 3 hf hg).base p₁)
        ((weierstrassSigmaP2 k 3 hf hg).base p₂) hp
      rwa [residual5_pi_sigma k p₁, residual5_pi_sigma k p₂] at h
    · intro b'
      have hmem : b' ∈ R.π' '' R.σ' := by
        rw [R.hsec'.1]
        exact Set.mem_univ _
      obtain ⟨y, hyσ', hyπ⟩ := hmem
      obtain ⟨q, hq⟩ := hsub hyσ'
      refine ⟨q, ?_⟩
      change R.π' ((weierstrassSigmaP2 k 3 hf hg).base q) = b'
      rw [hq]
      exact hyπ

/-- **Direct de-marking from the three `Prop` fields of `Residual4`**: `σ' = σ` and
`π' = α ∘ π` for a bijection `α : B ≃ B'`. Same conclusion as
`weierstrass_cy3_demarking_of_residual4`, with the geometric argument exposed. -/
theorem residual4_demarking {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18} {B' : Type}
    (R : WeierstrassCY3DemarkingResidual4 k hf hg B') :
    R.σ' = Set.range (weierstrassSigmaP2 k 3 hf hg).base ∧
      ∃ α : ↥(ProjectiveSpace k (Fin 3)) ≃ B',
        R.π' = (α : ↥(ProjectiveSpace k (Fin 3)) → B') ∘ (weierstrassPiP2 k 3 hf hg).base := by
  obtain ⟨α, hα, hbij⟩ := residual4_pi_factor R
  refine ⟨residual4_sigma_eq R, Equiv.ofBijective α hbij, ?_⟩
  exact hα

/-! ## 3. `WeierstrassCY3DemarkingResidual5`: `hsecond` replaced by the equivalent `σ' ⊆ σ` -/

/-- **`WeierstrassCY3DemarkingResidual5`**: the scheme-level residual on
`X = weierstrassCY3 k hf hg` in the Snapper–Kleiman lattice `ℤ²`, with `Residual4`'s `hsecond`
replaced by its **equivalent** geometric form `hsub' : σ' ⊆ σ` (`residual5_hsecond_iff_subset`).

Data fields (3): `π'`, `σ'`, `q : ℤ` (the `kB'`-coefficient of the normal form
`residual4_normal_form`). `Prop` fields (3): `hdeg` (equivalently: `π` is constant on `π'`-fibres,
`residual5_hdeg_iff_fibre_compat`), `hsec'` (`σ'` is a section of `π'`) and
`hsub' : σ' ⊆ σ` — the honest content of `hsecond`, which is *not* a linear-system condition on this
model (`residual5_no_second_member`).

`Residual5` is equivalent to `Residual4` (`toResidual4`, `toResidual5`, both round trips `rfl`), so
nothing is lost: it is the same hypothesis package with the three fields in their weakest
equivalent shapes. -/
structure WeierstrassCY3DemarkingResidual5 (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (B' : Type) where
  /-- Candidate second fibration `π' : X_{f,g} → B'`. -/
  π' : ↥(weierstrassCY3 k hf hg) → B'
  /-- Candidate second section `σ' ⊆ X_{f,g}`. -/
  σ' : Set ↥(weierstrassCY3 k hf hg)
  /-- The `kB'`-coefficient `q` of the `Residual4` normal form. -/
  q : ℤ
  /-- Degree bound on two-point fibre images (`Residual4`'s `hdeg`). On `ℤ²` its conclusion is
  `3 ≤ 0` and is refuted, so it is *equivalent* to `π` being constant on `π'`-fibres
  (`residual5_hdeg_iff_fibre_compat`). -/
  hdeg : ∀ b' : B', Set.Nontrivial ((weierstrassPiP2 k 3 hf hg).base '' (π' ⁻¹' {b'})) →
    3 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wKB residual4FibreClass
  /-- `σ'` is a section of `π'`. -/
  hsec' : π' '' σ' = Set.univ ∧ Set.InjOn π' σ'
  /-- The geometric content of `Residual4`'s `hsecond`: `σ'` lies in the zero section.
  Equivalent to `hsecond` (`residual5_hsecond_iff_subset`), and — unlike `hsecond` — a single
  subset inclusion. -/
  hsub' : σ' ⊆ Set.range (weierstrassSigmaP2 k 3 hf hg).base

/-- **`Residual5 → Residual4`**: `hsecond` is recovered from `hsub'` by the converse of
`residual5_hsecond_iff_subset`. -/
def WeierstrassCY3DemarkingResidual5.toResidual4 {k : Type} [Field k]
    {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18}
    {B' : Type}
    (R : WeierstrassCY3DemarkingResidual5 k hf hg B') :
    WeierstrassCY3DemarkingResidual4 k hf hg B' where
  π' := R.π'
  σ' := R.σ'
  q := R.q
  hdeg := R.hdeg
  hsec' := R.hsec'
  hsecond := (residual5_hsecond_iff_subset R.σ').mpr R.hsub'

/-- **`Residual4 → Residual5`**: `hsecond` yields `hsub'` by the forward direction of
`residual5_hsecond_iff_subset`. -/
def WeierstrassCY3DemarkingResidual4.toResidual5 {k : Type} [Field k]
    {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18}
    {B' : Type}
    (R : WeierstrassCY3DemarkingResidual4 k hf hg B') :
    WeierstrassCY3DemarkingResidual5 k hf hg B' where
  π' := R.π'
  σ' := R.σ'
  q := R.q
  hdeg := R.hdeg
  hsec' := R.hsec'
  hsub' := (residual5_hsecond_iff_subset R.σ').mp R.hsecond

/-- The two transports `Residual5 → Residual4 → Residual5` are the identity (definitionally: the
data agree and the remaining fields are proofs). -/
theorem WeierstrassCY3DemarkingResidual5.toResidual4_toResidual5 {k : Type} [Field k]
    {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18}
    {B' : Type}
    (R : WeierstrassCY3DemarkingResidual5 k hf hg B') :
    R.toResidual4.toResidual5 = R := rfl

/-- `Residual4 → Residual5 → Residual4` is the identity. -/
theorem WeierstrassCY3DemarkingResidual4.toResidual5_toResidual4 {k : Type} [Field k]
    {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18}
    {B' : Type}
    (R : WeierstrassCY3DemarkingResidual4 k hf hg B') :
    R.toResidual5.toResidual4 = R := rfl

/-- **De-marking from `Residual5`**: `σ' = σ` and `π' = α ∘ π` for a bijection `α : B ≃ B'`. -/
theorem residual5_demarking {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18} {B' : Type}
    (R : WeierstrassCY3DemarkingResidual5 k hf hg B') :
    R.σ' = Set.range (weierstrassSigmaP2 k 3 hf hg).base ∧
      ∃ α : ↥(ProjectiveSpace k (Fin 3)) ≃ B',
        R.π' = (α : ↥(ProjectiveSpace k (Fin 3)) → B') ∘ (weierstrassPiP2 k 3 hf hg).base :=
  residual4_demarking R.toResidual4

/-! ## 4. `WeierstrassCY3DemarkingResidual6`: the injectivity half of `hsec'` is a theorem -/

/-- **The injectivity conjunct of `hsec'` is free** given fibre-compatibility and `σ' ⊆ σ`: if
`x, y ∈ σ'` and `π' x = π' y`, then `π x = π y` (`hdeg`) and `π` is injective on its own section
(`weierstrass_hsecP2`), so `x = y`. -/
theorem residual6_InjOn_of_fibre_compat {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18} {B' : Type}
    (π' : ↥(weierstrassCY3 k hf hg) → B') (σ' : Set ↥(weierstrassCY3 k hf hg))
    (hcompat : ∀ x y : ↥(weierstrassCY3 k hf hg), π' x = π' y →
      (weierstrassPiP2 k 3 hf hg).base x = (weierstrassPiP2 k 3 hf hg).base y)
    (hsub : σ' ⊆ Set.range (weierstrassSigmaP2 k 3 hf hg).base) :
    Set.InjOn π' σ' := by
  intro x hx y hy hxy
  exact (weierstrass_hsecP2 k 3 hf hg).2 (hsub hx) (hsub hy) (hcompat x y hxy)

/-- **`hsec'` follows from its surjectivity half** on the `Residual5` data. -/
theorem residual5_hsec'_of_surj {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18} {B' : Type}
    (R : WeierstrassCY3DemarkingResidual5 k hf hg B')
    (hsurj : R.π' '' R.σ' = Set.univ) :
    R.π' '' R.σ' = Set.univ ∧ Set.InjOn R.π' R.σ' :=
  ⟨hsurj, residual6_InjOn_of_fibre_compat R.π' R.σ'
    ((residual5_hdeg_iff_fibre_compat R.π').mp R.hdeg) R.hsub'⟩

/-- **`WeierstrassCY3DemarkingResidual6`**: the weakest shape of the residual reached here —
3 data (`π'`, `σ'`, `q`) and 3 `Prop` fields `hdeg` (fibre-compatibility), `hsurj`
(`π' '' σ' = Set.univ`: every fibre of `π'` meets the candidate section) and `hsub'` (`σ' ⊆ σ`).

The **injectivity conjunct of `hsec'` is no longer a hypothesis**: it is the theorem
`residual6_InjOn_of_fibre_compat` (`Residual6 → Residual5`), and the de-marking conclusion still
follows (`residual6_demarking`). The three fields are each independent
(`residual6_hdeg_independent`, `residual6_hsurj_independent`, `residual6_hsub'_independent`), so
`Residual6` is sharp. -/
structure WeierstrassCY3DemarkingResidual6 (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (B' : Type) where
  /-- Candidate second fibration `π' : X_{f,g} → B'`. -/
  π' : ↥(weierstrassCY3 k hf hg) → B'
  /-- Candidate second section `σ' ⊆ X_{f,g}`. -/
  σ' : Set ↥(weierstrassCY3 k hf hg)
  /-- The `kB'`-coefficient `q` of the `Residual4` normal form. -/
  q : ℤ
  /-- Degree bound on two-point fibre images (`Residual4`'s `hdeg`). -/
  hdeg : ∀ b' : B', Set.Nontrivial ((weierstrassPiP2 k 3 hf hg).base '' (π' ⁻¹' {b'})) →
    3 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wKB residual4FibreClass
  /-- Every `π'`-fibre meets `σ'` (the surjectivity half of `hsec'`). -/
  hsurj : π' '' σ' = Set.univ
  /-- `σ'` lies in the zero section (the content of `hsecond`). -/
  hsub' : σ' ⊆ Set.range (weierstrassSigmaP2 k 3 hf hg).base

/-- **`Residual6 → Residual5`**: the injectivity conjunct of `hsec'` is supplied by
`residual6_InjOn_of_fibre_compat`. -/
def WeierstrassCY3DemarkingResidual6.toResidual5 {k : Type} [Field k]
    {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18}
    {B' : Type}
    (R : WeierstrassCY3DemarkingResidual6 k hf hg B') :
    WeierstrassCY3DemarkingResidual5 k hf hg B' where
  π' := R.π'
  σ' := R.σ'
  q := R.q
  hdeg := R.hdeg
  hsec' := ⟨R.hsurj, residual6_InjOn_of_fibre_compat R.π' R.σ'
    ((residual5_hdeg_iff_fibre_compat R.π').mp R.hdeg) R.hsub'⟩
  hsub' := R.hsub'

/-- **`Residual5 → Residual6`**: keep the surjectivity half of `hsec'`. -/
def WeierstrassCY3DemarkingResidual5.toResidual6 {k : Type} [Field k]
    {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18}
    {B' : Type}
    (R : WeierstrassCY3DemarkingResidual5 k hf hg B') :
    WeierstrassCY3DemarkingResidual6 k hf hg B' where
  π' := R.π'
  σ' := R.σ'
  q := R.q
  hdeg := R.hdeg
  hsurj := R.hsec'.1
  hsub' := R.hsub'

/-- `Residual6 → Residual5 → Residual6` is the identity. -/
theorem WeierstrassCY3DemarkingResidual6.toResidual5_toResidual6 {k : Type} [Field k]
    {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18}
    {B' : Type}
    (R : WeierstrassCY3DemarkingResidual6 k hf hg B') :
    R.toResidual5.toResidual6 = R := rfl

/-- **De-marking from `Residual6`**: the weakest package reached here still yields
`σ' = σ ∧ ∃ α : B ≃ B', π' = α ∘ π`. -/
theorem residual6_demarking {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18} {B' : Type}
    (R : WeierstrassCY3DemarkingResidual6 k hf hg B') :
    R.σ' = Set.range (weierstrassSigmaP2 k 3 hf hg).base ∧
      ∃ α : ↥(ProjectiveSpace k (Fin 3)) ≃ B',
        R.π' = (α : ↥(ProjectiveSpace k (Fin 3)) → B') ∘ (weierstrassPiP2 k 3 hf hg).base :=
  residual5_demarking R.toResidual5

/-- **`σ' ≠ σ` is unsatisfiable** already on `Residual5`/`Residual6`. -/
theorem residual5_sigma_ne_impossible {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18} {B' : Type}
    (R : WeierstrassCY3DemarkingResidual5 k hf hg B') :
    ¬ (R.σ' ≠ Set.range (weierstrassSigmaP2 k 3 hf hg).base) :=
  fun h => h (residual5_demarking R).1

/-! ## 5. Diagonal inhabitants (zero open `Prop` fields) and the full `DemarkingCore` in `ℤ²` -/

/-- **Diagonal inhabitant of `Residual5`**: `B' = B`, `π' = π`, `σ' = σ`, `q = 3`. `hdeg` is
vacuous (`selfModel_not_isCurveB_image`), `hsec'` is `weierstrass_hsecP2`, `hsub'` is `σ ⊆ σ`. -/
def weierstrassCY3DemarkingResidual5Self (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    WeierstrassCY3DemarkingResidual5 k hf hg ↥(ProjectiveSpace k (Fin 3)) where
  π' := (weierstrassPiP2 k 3 hf hg).base
  σ' := Set.range (weierstrassSigmaP2 k 3 hf hg).base
  q := 3
  hdeg b' hC := absurd hC (selfModel_not_isCurveB_image k hf hg b')
  hsec' := weierstrass_hsecP2 k 3 hf hg
  hsub' := fun _ hx => hx

/-- **Diagonal inhabitant of `Residual6`**: the same data with only the surjectivity half of
`hsec'` recorded. -/
def weierstrassCY3DemarkingResidual6Self (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    WeierstrassCY3DemarkingResidual6 k hf hg ↥(ProjectiveSpace k (Fin 3)) where
  π' := (weierstrassPiP2 k 3 hf hg).base
  σ' := Set.range (weierstrassSigmaP2 k 3 hf hg).base
  q := 3
  hdeg b' hC := absurd hC (selfModel_not_isCurveB_image k hf hg b')
  hsurj := (weierstrass_hsecP2 k 3 hf hg).1
  hsub' := fun _ hx => hx

/-- Complete `DemarkingCore` in the Snapper–Kleiman `ℤ²` lattice from the diagonal `Residual5`
inhabitant (all 22 `Prop` fields proved by theorems; the `hsecond` field is supplied through the
equivalence `residual5_hsecond_iff_subset`). -/
def weierstrassDemarkingCoreFull5 (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    BirkarProblem6.StringTheory.DemarkingCore
      ↥(weierstrassCY3 k hf hg) ↥(ProjectiveSpace k (Fin 3)) ↥(ProjectiveSpace k (Fin 3))
      (ℤ × ℤ) ℕ :=
  (weierstrassCY3DemarkingResidual5Self k hf hg).toResidual4.toDemarkingCore

/-- **Unconditional de-marking at the `Residual5` level** for the diagonal self-fibration data. -/
theorem weierstrass_cy3_demarking_self5 (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    Set.range (weierstrassSigmaP2 k 3 hf hg).base =
        Set.range (weierstrassSigmaP2 k 3 hf hg).base ∧
      ∃ α : ↥(ProjectiveSpace k (Fin 3)) ≃ ↥(ProjectiveSpace k (Fin 3)),
        (weierstrassPiP2 k 3 hf hg).base =
          (α : ↥(ProjectiveSpace k (Fin 3)) → ↥(ProjectiveSpace k (Fin 3))) ∘
            (weierstrassPiP2 k 3 hf hg).base :=
  BirkarProblem6.StringTheory.weierstrass_cy3_demarking_core
    (weierstrassDemarkingCoreFull5 k hf hg)

/-! ## 6. Minimality of `Residual5` and `Residual6` (independent of the `Residual4` certificates) -/

/-- **Minimality at `hdeg` inside `Residual5`**: PR #109's witness (`π'` agrees with `π` off the
point `x₁ ∉ σ`, which is sent to `residual3BasePt`) with `σ' = σ`. `hsec'` and `hsub'` hold, `hdeg`
fails. -/
theorem residual5_hdeg_independent (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    ∃ π' : ↥(weierstrassCY3 k hf hg) → ↥(ProjectiveSpace k (Fin 3)),
      (π' '' residual3SelfSigma k hf hg = Set.univ ∧
        Set.InjOn π' (residual3SelfSigma k hf hg)) ∧
      (residual3SelfSigma k hf hg ⊆ Set.range (weierstrassSigmaP2 k 3 hf hg).base) ∧
      ¬ (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
          Set.Nontrivial (residual3SelfPi k hf hg '' (π' ⁻¹' {b'})) →
            3 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wKB
              residual4FibreClass) := by
  obtain ⟨π', hsec, hsecond, hndeg⟩ := residual4_hdeg_independent k hf hg
  exact ⟨π', hsec, (residual5_hsecond_iff_subset (residual3SelfSigma k hf hg)).mp hsecond, hndeg⟩

/-- **Minimality at `hsec'` inside `Residual5`**: `π' = π` and `σ' = {σ(p₀)}`, a **proper** subset
of `σ` (witness `p₁ ≠ p₀`). `hdeg` holds (`π' = π`, fibre images are singletons) and `hsub'` holds,
while `π' '' σ' = {p₀} ≠ Set.univ`, so `hsec'` fails — even with the subset condition assumed. -/
theorem residual5_hsec'_independent (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
        Set.Nontrivial (residual3SelfPi k hf hg '' (residual3SelfPi k hf hg ⁻¹' {b'})) →
          3 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wKB
            residual4FibreClass) ∧
      (({(weierstrassSigmaP2 k 3 hf hg).base (residual3BasePt k)} :
          Set ↥(weierstrassCY3 k hf hg)) ⊆ Set.range (weierstrassSigmaP2 k 3 hf hg).base) ∧
      ¬ (residual3SelfPi k hf hg ''
            ({(weierstrassSigmaP2 k 3 hf hg).base (residual3BasePt k)} :
              Set ↥(weierstrassCY3 k hf hg)) = Set.univ ∧
          Set.InjOn (residual3SelfPi k hf hg)
            ({(weierstrassSigmaP2 k 3 hf hg).base (residual3BasePt k)} :
              Set ↥(weierstrassCY3 k hf hg))) := by
  refine ⟨fun b' hC => absurd hC (selfModel_not_isCurveB_image k hf hg b'), ?_, ?_⟩
  · rw [Set.singleton_subset_iff]
    exact ⟨residual3BasePt k, rfl⟩
  · rintro ⟨huniv, -⟩
    have hmem : residual3AltBasePt k ∈ residual3SelfPi k hf hg ''
        ({(weierstrassSigmaP2 k 3 hf hg).base (residual3BasePt k)} :
          Set ↥(weierstrassCY3 k hf hg)) := by
      rw [huniv]
      exact Set.mem_univ _
    obtain ⟨x, hx, hpx⟩ := hmem
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have hcomp : residual3SelfPi k hf hg
        ((weierstrassSigmaP2 k 3 hf hg).base (residual3BasePt k)) = residual3BasePt k :=
      residual5_pi_sigma k (residual3BasePt k)
    rw [hcomp] at hpx
    exact residual3_p0_ne_p1 k hpx

/-- **Minimality at `hsub'` inside `Residual5`**: PR #109's `hsecond`-witness (`B' = Option B`,
`σ' = σ ∪ {x₁}` with `x₁ ∉ σ`) **transferred through the equivalence**
`residual5_hsecond_iff_subset`. `hdeg` and `hsec'` hold while `x₁ ∈ σ'` is outside `σ`. -/
theorem residual5_hsub'_independent (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    ∃ (π' : ↥(weierstrassCY3 k hf hg) → Option ↥(ProjectiveSpace k (Fin 3)))
      (σ' : Set ↥(weierstrassCY3 k hf hg)),
      (∀ b' : Option ↥(ProjectiveSpace k (Fin 3)),
          Set.Nontrivial (residual3SelfPi k hf hg '' (π' ⁻¹' {b'})) →
            3 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wKB
              residual4FibreClass) ∧
      (π' '' σ' = Set.univ ∧ Set.InjOn π' σ') ∧
      ¬ (σ' ⊆ Set.range (weierstrassSigmaP2 k 3 hf hg).base) := by
  obtain ⟨π', σ', hdeg, hsec, hsecond⟩ := residual4_hsecond_independent k hf hg
  refine ⟨π', σ', hdeg, hsec, fun hsub => hsecond ?_⟩
  exact (residual5_hsecond_iff_subset σ').mpr hsub

/-- **Minimality at `hdeg` inside `Residual6`**: the `Residual5` witness records `hsurj`
(`hsec'.1`) instead of `hsec'`. -/
theorem residual6_hdeg_independent (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    ∃ π' : ↥(weierstrassCY3 k hf hg) → ↥(ProjectiveSpace k (Fin 3)),
      (π' '' residual3SelfSigma k hf hg = Set.univ) ∧
      (residual3SelfSigma k hf hg ⊆ Set.range (weierstrassSigmaP2 k 3 hf hg).base) ∧
      ¬ (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
          Set.Nontrivial (residual3SelfPi k hf hg '' (π' ⁻¹' {b'})) →
            3 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wKB
              residual4FibreClass) := by
  obtain ⟨π', hsec, hsub, hndeg⟩ := residual5_hdeg_independent k hf hg
  exact ⟨π', hsec.1, hsub, hndeg⟩

/-- **Minimality at `hsurj` inside `Residual6`**: `π' = π` with `σ' = ∅`. `hdeg` holds (fibre
images are singletons) and `hsub'` is empty, while `π' '' ∅ = ∅ ≠ Set.univ` (using
`residual3BasePt k ∈ Set.univ`). -/
theorem residual6_hsurj_independent (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
        Set.Nontrivial (residual3SelfPi k hf hg '' (residual3SelfPi k hf hg ⁻¹' {b'})) →
          3 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wKB
            residual4FibreClass) ∧
      ((∅ : Set ↥(weierstrassCY3 k hf hg)) ⊆ Set.range (weierstrassSigmaP2 k 3 hf hg).base) ∧
      ¬ (residual3SelfPi k hf hg '' (∅ : Set ↥(weierstrassCY3 k hf hg)) = Set.univ) := by
  refine ⟨fun b' hC => absurd hC (selfModel_not_isCurveB_image k hf hg b'),
    Set.empty_subset _, ?_⟩
  intro huniv
  rw [Set.image_empty] at huniv
  have hmem : residual3BasePt k ∈ (∅ : Set ↥(ProjectiveSpace k (Fin 3))) := by
    rw [huniv]
    exact Set.mem_univ _
  exact hmem.elim

/-- **Minimality at `hsub'` inside `Residual6`**: PR #109's `hsecond`-witness again, keeping only
the surjectivity half of `hsec'`. -/
theorem residual6_hsub'_independent (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    ∃ (π' : ↥(weierstrassCY3 k hf hg) → Option ↥(ProjectiveSpace k (Fin 3)))
      (σ' : Set ↥(weierstrassCY3 k hf hg)),
      (∀ b' : Option ↥(ProjectiveSpace k (Fin 3)),
          Set.Nontrivial (residual3SelfPi k hf hg '' (π' ⁻¹' {b'})) →
            3 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wKB
              residual4FibreClass) ∧
      (π' '' σ' = Set.univ) ∧
      ¬ (σ' ⊆ Set.range (weierstrassSigmaP2 k 3 hf hg).base) := by
  obtain ⟨π', σ', hdeg, hsec, hsecond⟩ := residual4_hsecond_independent k hf hg
  refine ⟨π', σ', hdeg, hsec.1, fun hsub => hsecond ?_⟩
  exact (residual5_hsecond_iff_subset σ').mpr hsub

/-! ## 7. `hA'` at the line-bundle level: `PicardGroup` forms and the adjunction facts -/

/-- **The Picard-group form of `hA'`**: on the genuine line bundles of `X = weierstrassCY3 k hf hg`,
the polarisation class `A = wPolar 2` equals `σ' + 2 • kB'` for the `Residual4` numerical data —
i.e. `𝒪_X(A) ≅ 𝒪_X(σ') ⊗ 𝒪_X(kB') ⊗ 𝒪_X(kB')` in `PicardGroup X`, the lift of the lattice identity
`residual4_hA'` to actual line bundles. -/
theorem weierstrassPicHom_residual4_hA' (k : Type) [Field k] {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) (q : ℤ) :
    weierstrassPicHom k hf hg (WeierstrassSnapperNS.wPolar 2) =
      weierstrassPicHom k hf hg (residual4SigCls q) +
        (weierstrassPicHom k hf hg (residual4KB q) +
          weierstrassPicHom k hf hg (residual4KB q)) := by
  have h2 : (2 : ℤ) • residual4KB q = residual4KB q + residual4KB q := by
    apply Prod.ext
    · simp only [residual4KB, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      ring
    · simp only [residual4KB, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      ring
  have hA := residual4_hA' q
  rw [h2] at hA
  rw [hA, map_add, map_add]

/-- **Numerical classes in the line-bundle lattice are unique**: `weierstrassPicHom` is injective
(PR #98), so a Picard class lying in the lattice `ℤ·[𝒪_X(σ)] + ℤ·[𝒪_X(H)]` has a *unique*
numerical class. This is the half of the T2-a/T3-a link that is proved; the other half
(surjectivity: that `[𝒪_X(σ')]` and `[𝒪_X(kB')]` lie in the lattice) is not. -/
theorem weierstrassPicHom_numerical_unique (k : Type) [Field k] {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) {p p' : ℤ × ℤ}
    (h : weierstrassPicHom k hf hg p = weierstrassPicHom k hf hg p') : p = p' :=
  WeierstrassPushforward.weierstrassPicHom_injective k hf hg h

/-- **Adjunction intersection `σ · σ' = 3 − 2q`**: pulling the `Residual4` `σ'`-class
`(1, 6 − 2q)` back along the zero section `σ ≅ ℙ²_k` gives `𝒪(3 − 2q)`, by the exact adjunction
`σ^*𝒪_X(dσ + nH) = 𝒪(n − 3d)`. -/
theorem weierstrassSigmaP2_pullback_residual4Sig (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) (q : ℤ) :
    pullbackClass (weierstrassSigmaP2 k 3 hf hg) (weierstrassPicHom k hf hg (residual4SigCls q)) =
      ProjectiveSpace.twistClassHom k (Fin 3) (3 - 2 * q) := by
  have h := weierstrassSigmaP2_pullback_picHom k hf hg 1 (6 - 2 * q)
  have hsig : residual4SigCls q = ((1 : ℤ), 6 - 2 * q) := rfl
  rw [hsig, h]
  rw [show (6 - 2 * q) - 3 * 1 = 3 - 2 * q by ring]

/-- **Adjunction intersection `σ · kB' = q`**: pulling the `Residual4` `kB'`-class `(0, q)` back
along `σ` gives `𝒪(q)`. -/
theorem weierstrassSigmaP2_pullback_residual4KB (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) (q : ℤ) :
    pullbackClass (weierstrassSigmaP2 k 3 hf hg) (weierstrassPicHom k hf hg (residual4KB q)) =
      ProjectiveSpace.twistClassHom k (Fin 3) q := by
  have h := weierstrassSigmaP2_pullback_picHom k hf hg 0 q
  have hkb : residual4KB q = ((0 : ℤ), q) := rfl
  rw [hkb, h]
  rw [show q - 3 * 0 = q by ring]

/-- **Adjunction intersection `σ · A = 3`**: pulling the polarisation class
`A = wPolar 2 = (1, 6)` back along `σ` gives `𝒪(3)`. -/
theorem weierstrassSigmaP2_pullback_wPolar_two (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    pullbackClass (weierstrassSigmaP2 k 3 hf hg)
        (weierstrassPicHom k hf hg (WeierstrassSnapperNS.wPolar 2)) =
      ProjectiveSpace.twistClassHom k (Fin 3) 3 := by
  have hpolar : WeierstrassSnapperNS.wPolar 2 = ((1 : ℤ), (6 : ℤ)) := by
    apply Prod.ext <;> decide
  have h := weierstrassSigmaP2_pullback_picHom k hf hg 1 6
  rw [hpolar, h]
  rw [show (6 : ℤ) - 3 * 1 = 3 by ring]

/-- **Adjunction at the diagonal class**: `σ^*𝒪_X(σ) = 𝒪(−3) = ω_{ℙ²}` — the `q = 3` case of
`weierstrassSigmaP2_pullback_residual4Sig` (`residual4SigCls 3 = wSig`), matching
`weierstrassSigmaP2_pullback_sigma`. -/
theorem residual4_sigma_self_intersection (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    pullbackClass (weierstrassSigmaP2 k 3 hf hg) (weierstrassPicHom k hf hg (residual4SigCls 3)) =
      ProjectiveSpace.twistClassHom k (Fin 3) (-3) := by
  have h := weierstrassSigmaP2_pullback_residual4Sig k hf hg 3
  rw [h]
  rw [show (3 : ℤ) - 2 * 3 = -3 by ring]

/-- **The exact missing input of `hA'`'s genuine form, isolated.** If `r : Pic(X_{f,g}) →+ ℤ²`
retracts the line-bundle lattice (`r ∘ weierstrassPicHom = id`), then for any Picard classes
`L'`, `K'` with `[𝒪_X(A)] = L' + K' + K'` in `Pic(X_{f,g})`, the numerical classes `r L'`,
`r K'` satisfy the `Residual4` numerical identity `wPolar 2 = r L' + (r K' + r K')`. Since
`weierstrassPicHom` is injective but *not* proved surjective onto `Pic(X_{f,g})`, no such `r` is
constructed here: this conditional is exactly the open T2-a/T3-a step. -/
theorem residual5_hA'_of_pic_retraction (k : Type) [Field k] {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (r : PicardGroup (weierstrassCY3 k hf hg) →+ ℤ × ℤ)
    (hr : ∀ p : ℤ × ℤ, r (weierstrassPicHom k hf hg p) = p)
    {L' K' : PicardGroup (weierstrassCY3 k hf hg)}
    (h : weierstrassPicHom k hf hg (WeierstrassSnapperNS.wPolar 2) = L' + (K' + K')) :
    WeierstrassSnapperNS.wPolar 2 = r L' + (r K' + r K') := by
  have hh := congrArg r h
  rw [map_add, map_add, hr (WeierstrassSnapperNS.wPolar 2)] at hh
  exact hh

/-! ## 8. The genuine `h⁰` side of the `hsecond` route (restated for the record) -/

/-- **Genuine `h⁰(X_{f,g}, 𝒪_X(rσ)) = 1`** (PR #98's `weierstrassH0_eq_one`), recorded next to the
`hsecond` reduction: the sheaf-cohomological `h⁰` of every positive section multiple is `1`, so the
uniqueness step `E = r • σd` of the `hsecond` route is true at the geometric level as well. On the
`Div = ℕ` model of `Residual4` that step is even simpler: `weierstrassLinearlyEquivalent` is
syntactic equality, so the uniqueness is `id` (`residual5LinearlyEquivalent_eq`). -/
theorem residual5_h0_r_sigma_eq_one (k : Type) [Field k] {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) (r : ℕ) :
    letI := moduleCohomologyModuleOfHom (weierstrassCY3 k hf hg)
      (WeierstrassPushforward.weierstrassConstants k hf hg)
      (weierstrassDivLineBundle k hf hg (r : ℤ) 0).val 0
    Module.finrank k (Sheaf.H (moduleAddSheaf (weierstrassCY3 k hf hg)
      (weierstrassDivLineBundle k hf hg (r : ℤ) 0).val) 0) = 1 :=
  WeierstrassPushforward.weierstrassH0_eq_one k hf hg r

end BirkarProblem6.StringTheory.WeierstrassScheme

end
