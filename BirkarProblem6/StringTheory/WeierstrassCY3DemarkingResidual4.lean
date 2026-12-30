import BirkarProblem6.StringTheory.WeierstrassCY3DemarkingResidual3
import BirkarProblem6.StringTheory.WeierstrassSnapperNS
import BirkarProblem6.StringTheory.WeierstrassResidual3Minimality

/-!
# T1-a retry (task B6): discharging the numerical `Prop` fields of `Residual3` on the
Snapper–Kleiman `ℤ²` lattice — `Residual4` (7 → 3 open `Prop` fields)

`WeierstrassCY3DemarkingResidual3` left **7** open `Prop` fields (`hA'`, `hsigF`, `hkBF'`,
`hnef`, `hdeg`, `hsec'`, `hsecond`) for a general candidate second fibration/section `(π', σ')`,
on the *model* lattice `N = weierstrassNSLattice = ℤ³` with the hyperbolic anti-diagonal pairing
`I = weierstrassNSPairing`. PR #95 (`WeierstrassResidual3Minimality.lean`) proved all 7 are
independent, so **no field can be deleted inside `Residual3` as it stands**. The same PR #95,
however, proved something new about the *real* numerical lattice of PR #94
(`WeierstrassSnapperNS.lean`): on the Snapper–Kleiman `ℤ² = N¹(X) × N₁(X)` pairing
`I = weierstrassCurvePairing k` (Gram matrix `[[1, -3], [0, 1]]`, `det = 1`, derived from the
actual `projectiveEulerChar` on `ℙ²_k`), the numerical block **forces** the numerical data
(`snapper_forced_fibre_eq`, `snapper_forced_kB_and_sig_eq`).

This module retries the discharge of the numerical fields on that `ℤ²` lattice, and gets a
genuinely smaller package: **`WeierstrassCY3DemarkingResidual4` has 3 data + 3 `Prop` fields**
(`hdeg`, `hsec'`, `hsecond`). The four numerical fields `hA'`, `hsigF`, `hkBF'`, `hnef` are
**theorems** (`residual4_hA'`, `residual4_hsigF`, `residual4_hkBF'`, `residual4_hnef`), because
the three free numerical data of `Residual3` (`sigCls'`, `kB'`, `fibreClass : B' → N`) are
*definitions* here:

* `sigCls' = residual4SigCls q = (1, 6 - 2q)`,
* `kB' = residual4KB q = (0, q)`,
* `fibreClass = fun _ => residual4FibreClass = (1, 0) = F = H²`,

with a **single** free integer `q : ℤ` (the `kB'`-coefficient).

## 1. Why the numerics can be *defined* here (normal form, `residual4_normal_form`)

On the `ℤ²` lattice with `A = wPolar 2 = (1, 6)`, `Dnef = wDnef = (1, 3)`, `kB = wKB = (0, 3)`,
`H = wH = (0, 1)` and `I (D, C) = D₁ C₁ + (D₂ - 3 D₁) C₂`:

* `I A C = C₁ + 3 C₂`, `I Dnef C = C₁`, `I kB C = 3 C₂`, `I H C = C₂` (`snapperI_polar_two`,
  `snapperI_dnef`, `snapperI_kB`, `snapperI_H`);
* the numerical block `A = s + 2 • k'`, `s · C = 1`, `k' · C = 0` gives `I A C = 1`, i.e.
  `C₁ + 3 C₂ = 1`; nefness `hnef : 0 ≤ Dnef · C = C₁` and `H · C ≥ 0` then force
  `C₂ = 0`, `C₁ = 1`, i.e. **`C = (1, 0) = F`**; then `k' · F = k'₁ = 0` gives `k' = (0, q)`
  and `s = A - 2 k' = (1, 6 - 2q)`. That is `residual4_normal_form`: the pinned data is a
  *normalization* of the numerical block, not a strengthening of it.

**Honest boundary (explicit witness `snapper_numeric_block_nef_free_witness`)**: the input
`H · C ≥ 0` is genuinely extra — the numerical block alone admits `k' = (1, 7)`,
`sigCls' = (-1, -8)`, `fibreClass = (4, -1)` (all four numerical fields hold, `H · F' = -1 < 0`).
`Residual4` therefore covers exactly the *nef fibre-class branch* of the `ℤ²` numerical block;
the non-nef branch is not covered and is exhibited.

## 2. The two numerical fields that become *equivalent* restatements

`snapper_numeric_block_not_three_le` shows that **on `ℤ²` the numerical block itself refutes the
degree bound of `hdeg`**: from `A = s + 2 • k'`, `s · C = 1`, `k' · C = 0` and `0 ≤ Dnef · C` one
gets `¬ (3 ≤ kB · C)` (`kB · C = 3 C₂ ≤ 0`). Consequently, in `Residual4`, `hdeg` (kept in exactly
the `Residual3` shape) is *literally* the non-curve statement `∀ b', ¬ Set.Nontrivial (π '' (π' ⁻¹'
{b'}))` (`residual4_hdeg_iff_nonCurveB`) — no `hdeg` had to be assumed to reach the contradiction,
whereas in `Residual3` the degree bound `3 ≤ kB · F'` was still satisfiable and the equivalence
`residual3_hdeg_iff_nonCurveB` went through `hdeg` itself.

## 3. What is delivered

* `WeierstrassCY3DemarkingResidual4` — 3 data (`π'`, `σ'`, `q`) + **3 `Prop`** fields (`hdeg`,
  `hsec'`, `hsecond`); the numerical `Prop` fields of `Residual3` are theorems.
* `Residual4.toResidual3` — any `Residual4` datum yields a `Residual3` datum (with the canonical
  `ℤ³` numerical data `(1,0,0)`, `(0,1,0)`, `(0,0,1)`; `hdeg` of `Residual3` follows from
  `residual4I_kB_fibre`, i.e. from `R.hdeg`), and
  `weierstrass_cy3_demarking_of_residual4` is its de-marking corollary.
* `Residual4.toDemarkingCore` — the full `DemarkingCore` on `weierstrassCY3 k hf hg` in the
  **Snapper–Kleiman `ℤ²` lattice** (`N = ℤ × ℤ`, `I = weierstrassCurvePairing k`, `A = wPolar 2`,
  `b = 2`, `degC = 0`), 22 `Prop` fields of which 13 are model theorems, `hproj` is
  `weierstrassCurvePairing_kB_F`, `himage_point` is `weierstrassResidual3_himage_point` of the
  `toResidual3` datum, `hdeg` comes from `R.hdeg` and only `hsec'`, `hsecond` are hypotheses.
* `weierstrassCY3DemarkingResidual4Self` (`q = 3`, `π' = π`, `σ' = σ`) — an inhabitant with zero
  open fields, `weierstrassDemarkingCoreFull4` and `weierstrass_cy3_demarking_self4`.
* **Minimality of `Residual4`** (§9): the three remaining fields are independent —
  `residual4_hdeg_independent` (`π'` modified away from `σ` at a point `x₁ ∉ σ`),
  `residual4_hsec'_independent` (`σ' = ∅` with `π' = π`), and `residual4_hsecond_independent`
  (`B' = Option B`, `σ' = σ ∪ {x₁}`), using PR #95's witnesses `residual3NonSigmaPt`,
  `residual3_p0_ne_p1`. So `Residual4` is itself sharp: 4 numerical fields are theorems, the
  other 3 cannot be dropped.

## 4. What is *not* claimed

* Nothing of `WeierstrassCY3DemarkingResidual3`, `WeierstrassSnapperNS` or
  `WeierstrassSchemeDemarkingModel` is modified; this module only adds.
* `hsec'` and `hsecond` are **not** discharged (they are geometric hypotheses on the candidate
  `(π', σ')`); `hdeg` is not discharged either, but it is now *literally* the non-curve-image
  statement (`residual4_hdeg_iff_nonCurveB`), not a disguised degree bound.
* The numerical data are *normalized*, not derived from geometry: the link from a genuine second
  fibration `(π', σ')` to its numerical classes `sigCls'`, `kB'`, `fibreClass` in `N¹(X) × N₁(X)`
  is still the two-step T2-a/T3-a gap (a scheme-level `Pic(X_{f,g}) →+ ℤ²`, and the actual
  intersection numbers computed from `π'`, `σ'`). What is proved here is the *numerical* part:
  once the block holds on the real `ℤ²` lattice (with `H · F' ≥ 0`), the data are forced to the
  `Residual4` normal form and four of the seven `Prop` fields of `Residual3` become theorems.
* The `ℤ²` lattice and the `ℤ³` model of `Residual3` are not unified: `Residual4 → Residual3`
  changes the numerical data (the canonical `ℤ³` data), not the geometry `(π', σ')`.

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

/-! ## 1. Numerical data of `Residual4` in the Snapper–Kleiman `ℤ²` lattice -/

/-- Numerical class of `σ'` in the Snapper–Kleiman lattice `ℤ² = N¹(X)`: the normal-form solution
`σ' = A - 2 kB' = (1, 6 - 2q)` of `residual4_normal_form`. -/
def residual4SigCls (q : ℤ) : ℤ × ℤ := (1, 6 - 2 * q)

/-- Numerical class of `kB' = π'^*(-K_{B'})` in `ℤ²`: `(0, q)`; the single integer `q` is the
only numerical datum left free by the normal form `residual4_normal_form`. -/
def residual4KB (q : ℤ) : ℤ × ℤ := (0, q)

/-- Fibre class in `N₁(X) = ℤ²` of a `Residual4` candidate: the elliptic fibre class
`F = H² = (1, 0)`. -/
abbrev residual4FibreClass : ℤ × ℤ := (1, 0)

/-- Degree functional `degC : B' → ℤ` of a `Residual4` candidate: identically `0`, since on the
Snapper–Kleiman `ℤ²` lattice `I kB (1, 0) = 0` (`residual4I_kB_fibre`). -/
def weierstrassResidual4DegC (B' : Type) : B' → ℤ := fun _ => 0

/-! ## 2. Evaluation of the `ℤ²` pairing on the four labelled classes -/

/-- `I (wPolar 2) C = C₁ + 3 C₂` on the Snapper–Kleiman `ℤ²` lattice (`A = wPolar 2 = (1, 6)`). -/
theorem snapperI_polar_two (k : Type) [Field k] (C : ℤ × ℤ) :
    WeierstrassSnapperNS.weierstrassCurvePairing k (WeierstrassSnapperNS.wPolar 2) C =
      C.1 + 3 * C.2 := by
  rw [WeierstrassSnapperNS.weierstrassCurvePairing_apply]
  simp only [WeierstrassSnapperNS.wPolar, WeierstrassSnapperNS.wSig, WeierstrassSnapperNS.wKB,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- `I wDnef C = C₁` on the Snapper–Kleiman `ℤ²` lattice (`Dnef = wDnef = (1, 3)`). -/
theorem snapperI_dnef (k : Type) [Field k] (C : ℤ × ℤ) :
    WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wDnef C = C.1 := by
  rw [WeierstrassSnapperNS.weierstrassCurvePairing_apply]
  simp only [WeierstrassSnapperNS.wDnef]
  ring

/-- `I wKB C = 3 C₂` on the Snapper–Kleiman `ℤ²` lattice (`kB = wKB = (0, 3)`). -/
theorem snapperI_kB (k : Type) [Field k] (C : ℤ × ℤ) :
    WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wKB C = 3 * C.2 := by
  rw [WeierstrassSnapperNS.weierstrassCurvePairing_apply]
  simp only [WeierstrassSnapperNS.wKB]
  ring

/-- `I wH C = C₂` on the Snapper–Kleiman `ℤ²` lattice (`H = wH = (0, 1)`). -/
theorem snapperI_H (k : Type) [Field k] (C : ℤ × ℤ) :
    WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wH C = C.2 := by
  rw [WeierstrassSnapperNS.weierstrassCurvePairing_apply]
  simp only [WeierstrassSnapperNS.wH]
  ring

/-! ## 3. The four numerical `Prop` fields of `Residual3` are theorems on `ℤ²` -/

/-- **`hA'` discharged**: `A = wPolar 2 = (1, 6) = residual4SigCls q + 2 • residual4KB q` for every
`q : ℤ`. -/
theorem residual4_hA' (q : ℤ) :
    WeierstrassSnapperNS.wPolar 2 =
      residual4SigCls q + (2 : ℤ) • residual4KB q := by
  apply Prod.ext
  · simp only [WeierstrassSnapperNS.wPolar, WeierstrassSnapperNS.wSig, WeierstrassSnapperNS.wKB,
      residual4SigCls, residual4KB, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  · simp only [WeierstrassSnapperNS.wPolar, WeierstrassSnapperNS.wSig, WeierstrassSnapperNS.wKB,
      residual4SigCls, residual4KB, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring

/-- **`hsigF` discharged**: `σ' · F' = I (residual4SigCls q) (1, 0) = 1` for every `q : ℤ`. -/
theorem residual4_hsigF (k : Type) [Field k] (q : ℤ) :
    WeierstrassSnapperNS.weierstrassCurvePairing k (residual4SigCls q) residual4FibreClass = 1 := by
  rw [WeierstrassSnapperNS.weierstrassCurvePairing_apply]
  simp only [residual4SigCls]
  ring

/-- **`hkBF'` discharged**: `kB' · F' = I (residual4KB q) (1, 0) = 0` for every `q : ℤ`. -/
theorem residual4_hkBF' (k : Type) [Field k] (q : ℤ) :
    WeierstrassSnapperNS.weierstrassCurvePairing k (residual4KB q) residual4FibreClass = 0 := by
  rw [WeierstrassSnapperNS.weierstrassCurvePairing_apply]
  simp only [residual4KB]
  ring

/-- **`hnef` discharged**: `Dnef · F' = I wDnef (1, 0) = 1 ≥ 0`. -/
theorem residual4_hnef (k : Type) [Field k] :
    0 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wDnef
      residual4FibreClass := by
  rw [WeierstrassSnapperNS.weierstrassCurvePairing_apply]
  simp only [WeierstrassSnapperNS.wDnef]
  norm_num

/-- `I wKB (1, 0) = 0`: the projection-formula value of the `Residual4` fibre class
(`weierstrassCurvePairing_kB_F` of PR #94). -/
theorem residual4I_kB_fibre (k : Type) [Field k] :
    WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wKB
      residual4FibreClass = 0 :=
  WeierstrassSnapperNS.weierstrassCurvePairing_kB_F k

/-- Projection formula `I kB F' = degC b'` in `Residual4`: both sides are `0`. -/
theorem weierstrassResidual4_hproj (k : Type) [Field k] (B' : Type) :
    ∀ b' : B', WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wKB
      residual4FibreClass = weierstrassResidual4DegC B' b' :=
  fun _ => residual4I_kB_fibre k

/-- **The numerical block of `Residual4`, bundled**: for every `q : ℤ` the four numerical `Prop`
fields of `Residual3` hold for the definitional numerical data `residual4SigCls q`,
`residual4KB q`, `residual4FibreClass`. -/
theorem residual4_numeric_block (k : Type) [Field k] (q : ℤ) :
    WeierstrassSnapperNS.wPolar 2 = residual4SigCls q + (2 : ℤ) • residual4KB q ∧
      WeierstrassSnapperNS.weierstrassCurvePairing k (residual4SigCls q)
        residual4FibreClass = 1 ∧
      WeierstrassSnapperNS.weierstrassCurvePairing k (residual4KB q)
        residual4FibreClass = 0 ∧
      0 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wDnef
        residual4FibreClass :=
  ⟨residual4_hA' q, residual4_hsigF k q, residual4_hkBF' k q, residual4_hnef k⟩

/-! ## 4. The `hdeg` degree bound is refuted by the numerical block; the normal form -/

/-- **On the Snapper–Kleiman `ℤ²` lattice the numerical block itself refutes the degree bound of
`hdeg`.** For any `s = sigCls'`, `k' = kB'`, `C = fibreClass b'` in `ℤ²` with
`A = wPolar 2 = s + 2 • k'`, `s · C = 1`, `k' · C = 0` and `Dnef · C ≥ 0`, one has
`¬ (3 ≤ kB · C)`: the block gives `C₁ + 3 C₂ = 1` and `C₁ ≥ 0`, hence `C₂ ≤ 0` and
`kB · C = 3 C₂ ≤ 0`. So on `ℤ²` the conclusion `3 ≤ kB · F'` of `Residual3`'s `hdeg` field is
*unsatisfiable from the other three numerical fields alone*: `hdeg` carries no degree content at
all here, it **is** the non-curve statement `¬ Set.Nontrivial (π '' (π' ⁻¹' {b'}))`. -/
theorem snapper_numeric_block_not_three_le (k : Type) [Field k] {s k' C : ℤ × ℤ}
    (hA' : WeierstrassSnapperNS.wPolar 2 = s + (2 : ℤ) • k')
    (hsigF : WeierstrassSnapperNS.weierstrassCurvePairing k s C = 1)
    (hkBF' : WeierstrassSnapperNS.weierstrassCurvePairing k k' C = 0)
    (hnef : 0 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wDnef C) :
    ¬ ((3 : ℤ) ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wKB C) := by
  have hA1 : (1 : ℤ) = s.1 + 2 * k'.1 := by
    have h := congrArg Prod.fst hA'
    simpa [WeierstrassSnapperNS.wPolar, WeierstrassSnapperNS.wSig, WeierstrassSnapperNS.wKB,
      smul_eq_mul] using h
  have hA2 : (6 : ℤ) = s.2 + 2 * k'.2 := by
    have h := congrArg Prod.snd hA'
    simpa [WeierstrassSnapperNS.wPolar, WeierstrassSnapperNS.wSig, WeierstrassSnapperNS.wKB,
      smul_eq_mul] using h
  have hsigF' : s.1 * C.1 + (s.2 - 3 * s.1) * C.2 = 1 := by
    simpa [WeierstrassSnapperNS.weierstrassCurvePairing_apply] using hsigF
  have hkBF'' : k'.1 * C.1 + (k'.2 - 3 * k'.1) * C.2 = 0 := by
    simpa [WeierstrassSnapperNS.weierstrassCurvePairing_apply] using hkBF'
  have hnef' : 0 ≤ C.1 := by
    simpa [WeierstrassSnapperNS.weierstrassCurvePairing_apply, WeierstrassSnapperNS.wDnef]
      using hnef
  have hAf : C.1 + 3 * C.2 = 1 := by
    have hs1 : s.1 = 1 - 2 * k'.1 := by linarith
    have hs2 : s.2 = 6 - 2 * k'.2 := by linarith
    rw [hs1, hs2] at hsigF'
    linear_combination hsigF' + 2 * hkBF''
  rw [snapperI_kB k C]
  intro h3
  omega

/-- **Normal form of the `Residual3` numerical block on the Snapper–Kleiman `ℤ²` lattice.** Let
`s = sigCls'`, `k' = kB'`, `C = fibreClass b'` satisfy `A = wPolar 2 = s + 2 • k'`, `s · C = 1`,
`k' · C = 0`, `Dnef · C ≥ 0`, **and** the nefness input `H · C ≥ 0`. Then `C = (1, 0) = F`,
`k' = (0, q)` and `s = (1, 6 - 2q) = residual4SigCls q` with `q = k'₂`. Hence the three free
numerical data of `Residual3` collapse to the single integer `q` of `Residual4`: pinning them is a
*normalization* of the numerical block, not a strengthening of it. -/
theorem residual4_normal_form (k : Type) [Field k] {s k' C : ℤ × ℤ}
    (hA' : WeierstrassSnapperNS.wPolar 2 = s + (2 : ℤ) • k')
    (hsigF : WeierstrassSnapperNS.weierstrassCurvePairing k s C = 1)
    (hkBF' : WeierstrassSnapperNS.weierstrassCurvePairing k k' C = 0)
    (hnef : 0 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wDnef C)
    (hH : 0 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wH C) :
    C = residual4FibreClass ∧ k' = residual4KB k'.2 ∧ s = residual4SigCls k'.2 := by
  have hA1 : (1 : ℤ) = s.1 + 2 * k'.1 := by
    have h := congrArg Prod.fst hA'
    simpa [WeierstrassSnapperNS.wPolar, WeierstrassSnapperNS.wSig, WeierstrassSnapperNS.wKB,
      smul_eq_mul] using h
  have hA2 : (6 : ℤ) = s.2 + 2 * k'.2 := by
    have h := congrArg Prod.snd hA'
    simpa [WeierstrassSnapperNS.wPolar, WeierstrassSnapperNS.wSig, WeierstrassSnapperNS.wKB,
      smul_eq_mul] using h
  have hsigF' : s.1 * C.1 + (s.2 - 3 * s.1) * C.2 = 1 := by
    simpa [WeierstrassSnapperNS.weierstrassCurvePairing_apply] using hsigF
  have hkBF'' : k'.1 * C.1 + (k'.2 - 3 * k'.1) * C.2 = 0 := by
    simpa [WeierstrassSnapperNS.weierstrassCurvePairing_apply] using hkBF'
  have hnef' : 0 ≤ C.1 := by
    simpa [WeierstrassSnapperNS.weierstrassCurvePairing_apply, WeierstrassSnapperNS.wDnef]
      using hnef
  have hH' : 0 ≤ C.2 := by
    simpa [WeierstrassSnapperNS.weierstrassCurvePairing_apply, WeierstrassSnapperNS.wH]
      using hH
  have hAf : C.1 + 3 * C.2 = 1 := by
    have hs1 : s.1 = 1 - 2 * k'.1 := by linarith
    have hs2 : s.2 = 6 - 2 * k'.2 := by linarith
    rw [hs1, hs2] at hsigF'
    linear_combination hsigF' + 2 * hkBF''
  have hC2 : C.2 = 0 := by omega
  have hC1 : C.1 = 1 := by omega
  have hk1 : k'.1 = 0 := by
    rw [hC1, hC2] at hkBF''
    simpa using hkBF''
  have hs1 : s.1 = 1 := by linarith
  have hs2 : s.2 = 6 - 2 * k'.2 := by linarith
  exact ⟨Prod.ext hC1 hC2, Prod.ext hk1 rfl, Prod.ext hs1 hs2⟩

/-- **The excluded branch, exhibited: the nefness input `H · F' ≥ 0` of `residual4_normal_form` is
*not* implied by the numerical block.** On `ℤ²`, `k' = (1, 7)`, `sigCls' = (-1, -8)` and
`fibreClass = (4, -1)` satisfy all four numerical fields of `Residual3` (`A = sigCls' + 2 • kB'`,
`sigCls' · F' = 1`, `kB' · F' = 0`, `Dnef · F' = 4 ≥ 0`), while `H · F' = -1 < 0` — so `F' ≠ (1,0)`
and this branch is *not* covered by `WeierstrassCY3DemarkingResidual4`. -/
theorem snapper_numeric_block_nef_free_witness (k : Type) [Field k] :
    WeierstrassSnapperNS.wPolar 2 =
        (((-1 : ℤ), (-8 : ℤ)) : ℤ × ℤ) + (2 : ℤ) • (((1 : ℤ), (7 : ℤ)) : ℤ × ℤ) ∧
      WeierstrassSnapperNS.weierstrassCurvePairing k (((-1 : ℤ), (-8 : ℤ)) : ℤ × ℤ)
        (((4 : ℤ), (-1 : ℤ)) : ℤ × ℤ) = 1 ∧
      WeierstrassSnapperNS.weierstrassCurvePairing k (((1 : ℤ), (7 : ℤ)) : ℤ × ℤ)
        (((4 : ℤ), (-1 : ℤ)) : ℤ × ℤ) = 0 ∧
      0 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wDnef
        (((4 : ℤ), (-1 : ℤ)) : ℤ × ℤ) ∧
      WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wH
        (((4 : ℤ), (-1 : ℤ)) : ℤ × ℤ) < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Prod.ext
    · simp only [WeierstrassSnapperNS.wPolar, WeierstrassSnapperNS.wSig, WeierstrassSnapperNS.wKB,
        Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      norm_num
    · simp only [WeierstrassSnapperNS.wPolar, WeierstrassSnapperNS.wSig, WeierstrassSnapperNS.wKB,
        Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      norm_num
  · rw [WeierstrassSnapperNS.weierstrassCurvePairing_apply]; norm_num
  · rw [WeierstrassSnapperNS.weierstrassCurvePairing_apply]; norm_num
  · rw [snapperI_dnef]; norm_num
  · rw [snapperI_H]; norm_num

/-! ## 5. The reduced package `WeierstrassCY3DemarkingResidual4` (7 → 3 open `Prop` fields) -/

/-- **`WeierstrassCY3DemarkingResidual4`**: the scheme-level residual on the genuine threefold
`X = weierstrassCY3 k hf hg`, in the real Snapper–Kleiman numerical lattice `ℤ² = N¹(X) × N₁(X)`
of PR #94 (`I = weierstrassCurvePairing k`), with the open `Prop` count cut from `Residual3`'s
**7** to **3**: `hdeg`, `hsec'`, `hsecond`.

Data fields (3): the candidate second fibration `π'`, the candidate section `σ'`, and one integer
`q : ℤ`. The numerical data of `Residual3` are *definitions*:
`sigCls' = residual4SigCls q = (1, 6 - 2q)`, `kB' = residual4KB q = (0, q)`,
`fibreClass = fun _ => residual4FibreClass = (1, 0) = F = H²`. The four numerical `Prop` fields
`hA'`, `hsigF`, `hkBF'`, `hnef` of `Residual3` are therefore **theorems** here
(`residual4_hA'`, `residual4_hsigF`, `residual4_hkBF'`, `residual4_hnef`,
bundled as `residual4_numeric_block`), and `residual4_normal_form` shows the pinning is a
normalization of the `ℤ²` numerical block (up to the explicit nefness input `H · F' ≥ 0`, whose
excluded branch is `snapper_numeric_block_nef_free_witness`).

`hdeg` is kept in exactly the `Residual3` shape; by `snapper_numeric_block_not_three_le` its
degree conclusion `3 ≤ kB · F'` is refuted by the numerical block, so
`residual4_hdeg_iff_nonCurveB` shows it is *literally* `∀ b', ¬ Set.Nontrivial (π '' (π' ⁻¹'
{b'}))`. -/
structure WeierstrassCY3DemarkingResidual4 (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (B' : Type) where
  /-- Candidate second fibration `π' : X_{f,g} → B'`. -/
  π' : ↥(weierstrassCY3 k hf hg) → B'
  /-- Candidate second section `σ' ⊆ X_{f,g}`. -/
  σ' : Set ↥(weierstrassCY3 k hf hg)
  /-- The `kB'`-coefficient `kB' = (0, q)` of the normal form `residual4_normal_form`: the only
  numerical datum left free on the Snapper–Kleiman `ℤ²` lattice. -/
  q : ℤ
  /-- Degree bound on two-point fibre images (the `Residual3` field, rendered in `ℤ²`): if the
  image `π '' (π' ⁻¹' {b'})` has two distinct points then `3 ≤ I kB F'_{b'}`. On `ℤ²` the
  conclusion is `3 ≤ 0` and is refuted by the numerical block
  (`snapper_numeric_block_not_three_le`), so this field is equivalent to
  `∀ b', ¬ Set.Nontrivial (π '' (π' ⁻¹' {b'}))` (`residual4_hdeg_iff_nonCurveB`). -/
  hdeg : ∀ b' : B', Set.Nontrivial ((weierstrassPiP2 k 3 hf hg).base '' (π' ⁻¹' {b'})) →
    3 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wKB residual4FibreClass
  /-- `σ'` is a section of `π'`. -/
  hsec' : π' '' σ' = Set.univ ∧ Set.InjOn π' σ'
  /-- Second member of `|mσ|` containing `σ'` when `σ' ≠ σ`. -/
  hsecond : ∀ r : ℕ, 1 ≤ r → σ' ≠ Set.range (weierstrassSigmaP2 k 3 hf hg).base →
    ∃ E : ℕ, weierstrassLinearlyEquivalent E (r • weierstrassSigmaD) ∧
      σ' ⊆ weierstrassSigmaSupp k hf hg E

/-! ## 6. `hdeg` is literally the non-curve statement; `Residual4 → Residual3`; de-marking -/

/-- **`hdeg` of `Residual4` is literally the non-curve statement:** on the Snapper–Kleiman `ℤ²`
lattice the numerical block refutes the degree bound, so
`(∀ b', Nontrivial (π '' (π' ⁻¹' {b'})) → 3 ≤ I kB F') ↔ (∀ b', ¬ Nontrivial (π '' (π' ⁻¹' {b'})))`.
This is stronger than `Residual3`'s `residual3_hdeg_iff_nonCurveB`, where the degree bound
`3 ≤ I kB F'` was still satisfiable and the contradiction needed `hdeg` itself. -/
theorem residual4_hdeg_iff_nonCurveB {k : Type} [Field k]
    {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18}
    {B' : Type}
    (R : WeierstrassCY3DemarkingResidual4 k hf hg B') :
    (∀ b' : B', Set.Nontrivial ((weierstrassPiP2 k 3 hf hg).base '' (R.π' ⁻¹' {b'})) →
        3 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wKB
          residual4FibreClass) ↔
      (∀ b' : B', ¬ Set.Nontrivial
        ((weierstrassPiP2 k 3 hf hg).base '' (R.π' ⁻¹' {b'}))) := by
  constructor
  · intro h b' hC
    have h3 := h b' hC
    rw [residual4I_kB_fibre k] at h3
    omega
  · intro h b' hC
    exact absurd hC (h b')

/-- **`Residual4 → Residual3`**: any `Residual4` datum yields a `Residual3` datum with the same
geometry `(π', σ')` and the canonical `ℤ³` numerical data `sigCls' = (1,0,0)`,
`kB' = (0,1,0)`, `fibreClass = (0,0,1)`; `hdeg` of `Residual3` follows from `R.hdeg` because
`I₃ kB F = 0 < 3` (`residual4I_kB_fibre` / `weierstrass_I_kBF`). So the `Residual4` hypothesis
package feeds the `Residual3` de-marking theorem. -/
def WeierstrassCY3DemarkingResidual4.toResidual3 {k : Type} [Field k]
    {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18}
    {B' : Type}
    (R : WeierstrassCY3DemarkingResidual4 k hf hg B') :
    WeierstrassCY3DemarkingResidual3 k hf hg B' where
  π' := R.π'
  σ' := R.σ'
  sigCls' := weierstrassSigClsVec
  kB' := weierstrassKBVec
  fibreClass := fun _ => weierstrassFibreVec
  hA' := rfl
  hsigF _ := weierstrass_I_sigF
  hkBF' _ := weierstrass_I_kBF
  hnef _ := weierstrass_hnef_zero_le
  hdeg b' hC := by
    have h3 : (3 : ℤ) ≤ WeierstrassSnapperNS.weierstrassCurvePairing k
        WeierstrassSnapperNS.wKB residual4FibreClass := R.hdeg b' hC
    rw [residual4I_kB_fibre k] at h3
    rw [weierstrass_I_kBF]
    omega
  hsec' := R.hsec'
  hsecond := R.hsecond

/-- **De-marking theorem with 3 `Prop` fields (Snapper–Kleiman `ℤ²` level):** assuming only
`R : WeierstrassCY3DemarkingResidual4 k hf hg B'`, the second section equals the scheme zero
section range and `π'` factors through a bijection `α : B ≃ B'` with the scheme fibration
`weierstrassPiP2`. Obtained from `weierstrass_cy3_demarking_of_residual3` applied to
`R.toResidual3`. -/
theorem weierstrass_cy3_demarking_of_residual4 {k : Type} [Field k]
    {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18}
    {B' : Type}
    (R : WeierstrassCY3DemarkingResidual4 k hf hg B') :
    R.σ' = Set.range (weierstrassSigmaP2 k 3 hf hg).base ∧
      ∃ α : ↥(ProjectiveSpace k (Fin 3)) ≃ B',
        R.π' = (α : ↥(ProjectiveSpace k (Fin 3)) → B') ∘ (weierstrassPiP2 k 3 hf hg).base :=
  weierstrass_cy3_demarking_of_residual3 R.toResidual3

/-! ## 7. Full `DemarkingCore` in the Snapper–Kleiman `ℤ²` lattice -/

/-- Assemble `DemarkingCore` on the genuine scheme threefold `weierstrassCY3 k hf hg` over
`B = ProjectiveSpace k (Fin 3)` in the **Snapper–Kleiman `ℤ²` lattice** (`N = ℤ × ℤ`,
`I = weierstrassCurvePairing k`, `A = wPolar 2 = (1, 6)`, `sigCls = wSig = (1, 0)`,
`kB = wKB = (0, 3)`, `Dnef = wDnef = (1, 3)`, `b = 2`, `degC = 0`): 13 model `Prop` fields are
supplied by the proved model theorems, `hA` is `rfl`, `hDnef_def` is `decide`, the four numerical
fields are `residual4_hA'`, `residual4_hsigF`, `residual4_hkBF'`, `residual4_hnef`, `hproj` is
`residual4I_kB_fibre`, `himage_point` is `weierstrassResidual3_himage_point` of the
`toResidual3` datum, `hdeg` follows from `R.hdeg`, and only `hsec'`, `hsecond` come from `R`. -/
def WeierstrassCY3DemarkingResidual4.toDemarkingCore {k : Type} [Field k]
    {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18}
    {B' : Type}
    (R : WeierstrassCY3DemarkingResidual4 k hf hg B') :
    BirkarProblem6.StringTheory.DemarkingCore
      ↥(weierstrassCY3 k hf hg) ↥(ProjectiveSpace k (Fin 3)) B'
      (ℤ × ℤ) ℕ where
  π := (weierstrassPiP2 k 3 hf hg).base
  π' := R.π'
  σ := Set.range (weierstrassSigmaP2 k 3 hf hg).base
  σ' := R.σ'
  I := WeierstrassSnapperNS.weierstrassCurvePairing k
  A := WeierstrassSnapperNS.wPolar 2
  sigCls := WeierstrassSnapperNS.wSig
  sigCls' := residual4SigCls R.q
  kB := WeierstrassSnapperNS.wKB
  kB' := residual4KB R.q
  Dnef := WeierstrassSnapperNS.wDnef
  b := 2
  fibreClass := fun _ => residual4FibreClass
  degC := weierstrassResidual4DegC B'
  IsCurveB := Set.Nontrivial
  IsCurveX := weierstrassIsCurveX k hf hg
  h0 := weierstrassSigmaH0 k
  h0ω := BirkarProblem6.Ports.p2H0ω k
  σd := weierstrassSigmaD
  supp := weierstrassSigmaSupp k hf hg
  LinearlyEquivalent := weierstrassLinearlyEquivalent
  hb := le_rfl
  hA := rfl
  hA' := residual4_hA' R.q
  hDnef_def := by decide
  hsigF _ := residual4_hsigF k R.q
  hkBF' _ := residual4_hkBF' k R.q
  hnef _ := residual4_hnef k
  hproj _ := residual4I_kB_fibre k
  hdeg b' hC := by
    have h3 := R.hdeg b' hC
    rw [residual4I_kB_fibre k] at h3
    exact h3
  hF_curve := weierstrass_hF_curve k hf hg
  hcurve_antisym := weierstrass_hcurve_antisym k hf hg
  himage_point := fun b' => weierstrassResidual3_himage_point R.toResidual3 b'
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

/-! ## 8. Diagonal inhabitant (zero open `Prop` fields) and the `ℤ²` self de-marking -/

/-- **Diagonal self-candidate inhabitant of `WeierstrassCY3DemarkingResidual4`**: `B' = B`,
`π' = π`, `σ' = σ`, and `q = 3` — for `q = 3` the normal-form numerical data are exactly the
diagonal ones (`residual4SigCls 3 = (1,0) = wSig`, `residual4KB 3 = (0,3) = wKB`,
`residual4FibreClass = (1,0) = F`). All three `Prop` fields are proved: `hdeg` is vacuous because
the fibre image `{b'}` is a singleton, `hsec'` is `weierstrass_hsecP2` and `hsecond` is
`weierstrass_hsecond_self`. -/
def weierstrassCY3DemarkingResidual4Self (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    WeierstrassCY3DemarkingResidual4 k hf hg ↥(ProjectiveSpace k (Fin 3)) where
  π' := (weierstrassPiP2 k 3 hf hg).base
  σ' := Set.range (weierstrassSigmaP2 k 3 hf hg).base
  q := 3
  hdeg b' hC := absurd hC (selfModel_not_isCurveB_image k hf hg b')
  hsec' := weierstrass_hsecP2 k 3 hf hg
  hsecond := weierstrass_hsecond_self k hf hg

/-- For `q = 3` the normal-form numerical data are the diagonal classes: `residual4SigCls 3 = wSig`
and `residual4KB 3 = wKB`. -/
theorem residual4Self_sigCls :
    residual4SigCls 3 = WeierstrassSnapperNS.wSig ∧
      residual4KB 3 = WeierstrassSnapperNS.wKB := by
  constructor <;> (apply Prod.ext <;> decide)

/-- Complete `DemarkingCore` on the genuine scheme threefold in the Snapper–Kleiman `ℤ²` lattice
obtained from the diagonal `Residual4` inhabitant (all 22 `Prop` fields proved by theorems). -/
def weierstrassDemarkingCoreFull4 (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    BirkarProblem6.StringTheory.DemarkingCore
      ↥(weierstrassCY3 k hf hg) ↥(ProjectiveSpace k (Fin 3)) ↥(ProjectiveSpace k (Fin 3))
      (ℤ × ℤ) ℕ :=
  (weierstrassCY3DemarkingResidual4Self k hf hg).toDemarkingCore

/-- **Unconditional de-marking corollary on the Snapper–Kleiman `ℤ²` lattice** for the diagonal
self-fibration data, derived from the 3-`Prop`-field `Residual4` package with all fields proved. -/
theorem weierstrass_cy3_demarking_self4 (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    Set.range (weierstrassSigmaP2 k 3 hf hg).base =
        Set.range (weierstrassSigmaP2 k 3 hf hg).base ∧
      ∃ α : ↥(ProjectiveSpace k (Fin 3)) ≃ ↥(ProjectiveSpace k (Fin 3)),
        (weierstrassPiP2 k 3 hf hg).base =
          (α : ↥(ProjectiveSpace k (Fin 3)) → ↥(ProjectiveSpace k (Fin 3))) ∘
            (weierstrassPiP2 k 3 hf hg).base :=
  BirkarProblem6.StringTheory.weierstrass_cy3_demarking_core
    (weierstrassDemarkingCoreFull4 k hf hg)

/-! ## 9. Minimality of `Residual4`: the three remaining `Prop` fields are independent -/

/-- **Minimality at `hdeg` inside `Residual4`**: `B' = B`, `σ' = σ`, and `π'` agrees with `π`
except at the point `x₁ ∉ σ`, which is sent to `p₀` (`residual3NonSigmaPt`, `residual3BasePt`).
`hsec'` holds (`x₁ ∉ σ` leaves `π' = π` on `σ`) and `hsecond` is vacuous (`σ' = σ`), while
`π '' (π' ⁻¹' {p₀})` contains both `p₀` and `p₁ ≠ p₀` (`residual3_p0_ne_p1`), so it is
`Set.Nontrivial` and `hdeg`'s conclusion `3 ≤ I wKB residual4FibreClass` (which is `3 ≤ 0`) fails.
Hence `hdeg` cannot be dropped from `Residual4`. -/
theorem residual4_hdeg_independent (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    ∃ π' : ↥(weierstrassCY3 k hf hg) → ↥(ProjectiveSpace k (Fin 3)),
      (π' '' residual3SelfSigma k hf hg = Set.univ ∧
        Set.InjOn π' (residual3SelfSigma k hf hg)) ∧
      (∀ r : ℕ, 1 ≤ r → residual3SelfSigma k hf hg ≠ residual3SelfSigma k hf hg →
        ∃ E : ℕ, weierstrassLinearlyEquivalent E (r • weierstrassSigmaD) ∧
          residual3SelfSigma k hf hg ⊆ weierstrassSigmaSupp k hf hg E) ∧
      ¬ (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
          Set.Nontrivial (residual3SelfPi k hf hg '' (π' ⁻¹' {b'})) →
            3 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wKB
              residual4FibreClass) := by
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
  refine ⟨π', ?_, weierstrass_hsecond_self k hf hg, ?_⟩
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
    rw [residual4I_kB_fibre k] at h3
    omega

/-- **Minimality at `hsec'` inside `Residual4`**: take `σ' = ∅` and diagonal `π' = π`. `hdeg` holds
because every fibre image `π '' (π ⁻¹' {b'}) = {b'}` is a singleton, and `hsecond` holds trivially
(`E = r • σd`), while `π' '' ∅ = ∅ ≠ Set.univ`. Hence `hsec'` cannot be dropped from
`Residual4`. -/
theorem residual4_hsec'_independent (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    (∀ b' : ↥(ProjectiveSpace k (Fin 3)),
        Set.Nontrivial (residual3SelfPi k hf hg '' ((residual3SelfPi k hf hg) ⁻¹' {b'})) →
          3 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wKB
            residual4FibreClass) ∧
      (∀ r : ℕ, 1 ≤ r → (∅ : Set ↥(weierstrassCY3 k hf hg)) ≠ residual3SelfSigma k hf hg →
        ∃ E : ℕ, weierstrassLinearlyEquivalent E (r • weierstrassSigmaD) ∧
          (∅ : Set ↥(weierstrassCY3 k hf hg)) ⊆ weierstrassSigmaSupp k hf hg E) ∧
      ¬ (residual3SelfPi k hf hg '' (∅ : Set ↥(weierstrassCY3 k hf hg)) = Set.univ ∧
          Set.InjOn (residual3SelfPi k hf hg) (∅ : Set ↥(weierstrassCY3 k hf hg))) := by
  refine ⟨fun b' hC => absurd hC (selfModel_not_isCurveB_image k hf hg b'),
    fun r _ _ => ⟨r • weierstrassSigmaD, rfl, Set.empty_subset _⟩, ?_⟩
  rintro ⟨huniv, _⟩
  rw [Set.image_empty] at huniv
  have hmem : residual3BasePt k ∈ (∅ : Set ↥(ProjectiveSpace k (Fin 3))) := by
    rw [huniv]; exact Set.mem_univ _
  exact hmem.elim

/-- **Minimality at `hsecond` inside `Residual4`**: take `B' = Option B`,
`σ' = σ ∪ {x₁}` (with `x₁ ∉ σ`) and `π' x = if x = x₁ then none else some (π x)`. `hdeg` holds
because every `π'`-fibre image under `π` is a singleton (`x₁ ↦ ∅`, `some p ↦ {p}`), `hsec'` holds
(`x₁ ↦ none`, `σ(p) ↦ some p`), while `hsecond` fails at `r = 1`: `weierstrassLinearlyEquivalent E 1`
forces `E = 1` and `supp (1 • σd) = σ` does not contain `x₁`. Hence `hsecond` cannot be dropped
from `Residual4`. -/
theorem residual4_hsecond_independent (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    ∃ (π' : ↥(weierstrassCY3 k hf hg) → Option ↥(ProjectiveSpace k (Fin 3)))
      (σ' : Set ↥(weierstrassCY3 k hf hg)),
      (∀ b' : Option ↥(ProjectiveSpace k (Fin 3)),
          Set.Nontrivial (residual3SelfPi k hf hg '' (π' ⁻¹' {b'})) →
            3 ≤ WeierstrassSnapperNS.weierstrassCurvePairing k WeierstrassSnapperNS.wKB
              residual4FibreClass) ∧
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
  refine ⟨π', σ', ?_, ?_, ?_⟩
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

end BirkarProblem6.StringTheory.WeierstrassScheme

end
