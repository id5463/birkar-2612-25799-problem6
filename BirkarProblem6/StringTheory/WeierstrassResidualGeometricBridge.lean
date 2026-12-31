import BirkarProblem6.StringTheory.WeierstrassCY3DemarkingResidual5

/-!
# T1-a third pass, follow-up: the adjunction pullback *is* the Snapper–Kleiman triple intersection

Two small additions to `WeierstrassCY3DemarkingResidual5.lean` (PR #115), both additive:

1. **`Residual6` reaches the same level as `Residual5`**: the weakest package of PR #115
   (`WeierstrassCY3DemarkingResidual6`: `hdeg`, `hsurj`, `hsub'`; the injectivity conjunct of `hsec'`
   is the theorem `residual6_InjOn_of_fibre_compat`) now also gets its transport to `Residual4`
   (`WeierstrassCY3DemarkingResidual6.toResidual4`), the full `DemarkingCore` in the `ℤ²`
   lattice from its diagonal inhabitant (`weierstrassDemarkingCoreFull6`) and the unconditional
   de-marking corollary (`weierstrass_cy3_demarking_self6`), plus
   `residual6_sigma_ne_impossible` (`σ' ≠ σ` unsatisfiable already on `Residual6`).

2. **The bridge between PR #97 (`WeierstrassLineBundles`) and PR #94 (`WeierstrassSnapperNS`)**:
   the adjunction pullback `σ^*𝒪_X(dσ + nH) = 𝒪_{ℙ²}(n − 3d)` **is** the Snapper–Kleiman triple
   intersection with the zero section,

   * `residual5_snapperTriple_sig_H` : `σ · (dσ + nH) · H = n − 3d` on `X_{f,g}` (from the closed
     form `weierstrassSnapperTriple_eq`, PR #94);
   * `residual5_pullback_picHom_eq_triple` : therefore
     `twistClassHom (σ · (dσ + nH) · H) = σ^* 𝒪_X(dσ + nH)` in `PicardGroup (ℙ²_k)` — the
     Snapper–Kleiman triple intersection with `σ` and `H` equals the degree of the pulled-back line
     bundle;
   * `residual5_hA'_triple_degrees` : the `Residual4` polarisation identity
     `wPolar 2 = σ' + 2 • kB'` in its **intersection-number** form
     `σ·A·H = σ·σ'·H + (σ·kB'·H + σ·kB'·H)`, i.e. `3 = (3 − 2q) + 2q`.

   This is the "needed intersection facts" half of `hA'` that is available from the two PRs' data
   (the classes are the *diagonal* / normalized ones); the numerical classes of a **genuine second**
   fibration `(π', σ')` still require the retraction `Pic(X_{f,g}) →+ ℤ²` isolated in
   `residual5_hA'_of_pic_retraction` (PR #115) — injectivity of `weierstrassPicHom` is PR #98,
   surjectivity onto `Pic(X_{f,g})` is not proved (T2-a/T3-a).

## What is *not* claimed

* Nothing already merged is modified; this module only adds.
* No new geometric input is assumed or discharged: the count of open `Prop` fields of the residual
  stays **3** (`hdeg`, `hsurj`, `hsub'` in `Residual6`; all three independent), and the genuine
  `(π', σ')` numerical classes remain open.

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

/-! ## 1. `Residual6` reaches the level of `Residual5`: transport, core, de-marking -/

/-- **`σ' ≠ σ` is unsatisfiable** already on `Residual6` (the weakest residual package). -/
theorem residual6_sigma_ne_impossible {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18} {B' : Type}
    (R : WeierstrassCY3DemarkingResidual6 k hf hg B') :
    ¬ (R.σ' ≠ Set.range (weierstrassSigmaP2 k 3 hf hg).base) :=
  fun h => h (residual6_demarking R).1

/-- **`Residual6 → Residual4`**: the two transports of PR #115 composed
(`Residual6 → Residual5 → Residual4`). -/
def WeierstrassCY3DemarkingResidual6.toResidual4 {k : Type} [Field k]
    {f g : MvPolynomial (Fin 3) k}
    {hf : f.IsHomogeneous 12} {hg : g.IsHomogeneous 18}
    {B' : Type}
    (R : WeierstrassCY3DemarkingResidual6 k hf hg B') :
    WeierstrassCY3DemarkingResidual4 k hf hg B' :=
  R.toResidual5.toResidual4

/-- Complete `DemarkingCore` in the Snapper–Kleiman `ℤ²` lattice from the diagonal `Residual6`
inhabitant (all 22 `Prop` fields proved by theorems): the weakest package of PR #115 feeds the core
through `Residual6 → Residual5 → Residual4`, where `hsecond` is supplied by
`residual5_hsecond_iff_subset` and the injectivity conjunct of `hsec'` by
`residual6_InjOn_of_fibre_compat`. -/
def weierstrassDemarkingCoreFull6 (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    BirkarProblem6.StringTheory.DemarkingCore
      ↥(weierstrassCY3 k hf hg) ↥(ProjectiveSpace k (Fin 3)) ↥(ProjectiveSpace k (Fin 3))
      (ℤ × ℤ) ℕ :=
  (weierstrassCY3DemarkingResidual6Self k hf hg).toResidual4.toDemarkingCore

/-- **Unconditional de-marking at the `Residual6` level** for the diagonal self-fibration data. -/
theorem weierstrass_cy3_demarking_self6 (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    Set.range (weierstrassSigmaP2 k 3 hf hg).base =
        Set.range (weierstrassSigmaP2 k 3 hf hg).base ∧
      ∃ α : ↥(ProjectiveSpace k (Fin 3)) ≃ ↥(ProjectiveSpace k (Fin 3)),
        (weierstrassPiP2 k 3 hf hg).base =
          (α : ↥(ProjectiveSpace k (Fin 3)) → ↥(ProjectiveSpace k (Fin 3))) ∘
            (weierstrassPiP2 k 3 hf hg).base :=
  BirkarProblem6.StringTheory.weierstrass_cy3_demarking_core
    (weierstrassDemarkingCoreFull6 k hf hg)

/-! ## 2. The adjunction pullback is the Snapper–Kleiman triple intersection with `σ` and `H` -/

/-- **Snapper–Kleiman triple intersection with the zero section and the base hyperplane**:
`σ · (dσ + nH) · H = n − 3d` on `X_{f,g}` (closed form `weierstrassSnapperTriple_eq`, PR #94).
Equivalently, in terms of the PR #94 basis values `σ³ = 9`, `σ²H = −3`, `σH² = 1`
(`weierstrassSnapper_sig_sq_H`, `weierstrassSnapper_sig_H_sq`), it is `−3d + n`. -/
theorem residual5_snapperTriple_sig_H (k : Type) [Field k] (d n : ℤ) :
    WeierstrassSnapperNS.weierstrassSnapperTriple k WeierstrassSnapperNS.wSig
        ((d, n) : ℤ × ℤ) WeierstrassSnapperNS.wH = n - 3 * d := by
  rw [WeierstrassSnapperNS.weierstrassSnapperTriple_eq]
  simp only [WeierstrassSnapperNS.wSig, WeierstrassSnapperNS.wH]
  ring

/-- **The bridge PR #97 ↔ PR #94**: the Snapper–Kleiman triple intersection
`σ · (dσ + nH) · H` equals the degree of the adjunction pullback
`σ^*𝒪_X(dσ + nH) = 𝒪_{ℙ²}(n − 3d)`,
i.e. `twistClassHom (σ · (dσ + nH) · H) = pullbackClass σ (weierstrassPicHom (d, n))` in
`PicardGroup (ℙ²_k)`. So the exact adjunction of `WeierstrassLineBundles` computes the triple
intersection with `σ` and `H`, and conversely the lattice triple form of `WeierstrassSnapperNS`
computes the pulled-back line bundle's degree. -/
theorem residual5_pullback_picHom_eq_triple (k : Type) [Field k] {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) (d n : ℤ) :
    ProjectiveSpace.twistClassHom k (Fin 3)
        (WeierstrassSnapperNS.weierstrassSnapperTriple k WeierstrassSnapperNS.wSig
          ((d, n) : ℤ × ℤ) WeierstrassSnapperNS.wH) =
      pullbackClass (weierstrassSigmaP2 k 3 hf hg) (weierstrassPicHom k hf hg (d, n)) := by
  rw [residual5_snapperTriple_sig_H k d n, weierstrassSigmaP2_pullback_picHom k hf hg d n]

/-- **The `Residual4` polarisation identity in intersection-number form**: for the normalized
`Residual4` data (`residual4SigCls q = (1, 6 − 2q)`, `residual4KB q = (0, q)`,
`wPolar 2 = (1, 6)`), the triple intersections with `σ` and `H` satisfy
`σ·A·H = σ·σ'·H + (σ·kB'·H + σ·kB'·H)`, i.e. `3 = (3 − 2q) + 2q`. This is `hA'` read through
`residual5_snapperTriple_sig_H` / `residual5_pullback_picHom_eq_triple` (equivalently through the
adjunction pullbacks `σ^*𝒪_X(σ') = 𝒪(3 − 2q)`, `σ^*𝒪_X(kB') = 𝒪(q)`,
`σ^*𝒪_X(A) = 𝒪(3)` of PR #115). -/
theorem residual5_hA'_triple_degrees (k : Type) [Field k] (q : ℤ) :
    WeierstrassSnapperNS.weierstrassSnapperTriple k WeierstrassSnapperNS.wSig
        (WeierstrassSnapperNS.wPolar 2) WeierstrassSnapperNS.wH =
      WeierstrassSnapperNS.weierstrassSnapperTriple k WeierstrassSnapperNS.wSig
          (residual4SigCls q) WeierstrassSnapperNS.wH +
        (WeierstrassSnapperNS.weierstrassSnapperTriple k WeierstrassSnapperNS.wSig
            (residual4KB q) WeierstrassSnapperNS.wH +
          WeierstrassSnapperNS.weierstrassSnapperTriple k WeierstrassSnapperNS.wSig
            (residual4KB q) WeierstrassSnapperNS.wH) := by
  have h1 : WeierstrassSnapperNS.wPolar 2 = ((1 : ℤ), (6 : ℤ)) := by
    apply Prod.ext <;> decide
  have h2 : residual4SigCls q = ((1 : ℤ), 6 - 2 * q) := rfl
  have h3 : residual4KB q = ((0 : ℤ), q) := rfl
  rw [h1, h2, h3, residual5_snapperTriple_sig_H k 1 6,
    residual5_snapperTriple_sig_H k 1 (6 - 2 * q),
    residual5_snapperTriple_sig_H k 0 q]
  ring

end BirkarProblem6.StringTheory.WeierstrassScheme

end
