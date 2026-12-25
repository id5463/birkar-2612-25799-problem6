import BirkarProblem6.StringTheory.WeierstrassDemarkingCore
import Aglib.AlgebraicGeometry.ProjectiveSpace.Basic
import Aglib.AlgebraicGeometry.ProjectiveSpace.Structure

/-!
# Discharging the `Prop` fields of `DemarkingCore` on a structured model over `ℙ²_k`

`WeierstrassDemarkingCore.lean` reduces the hypothesis package of `weierstrass_cy3_demarking`
to a structure `DemarkingCore` with 21 data fields and 22 `Prop` fields, and exhibits a
satisfiability witness (`demarkingCoreModel`) in which `h0` is the *constant* function `1`.
This module builds a second, strictly richer model of `DemarkingCore` in which **all 22 `Prop`
fields are proved** from data with actual content, and in which `h0` is *not* constant.

## The model

* `k` is an arbitrary field (`[Field k]`). The base point set is
  `dcBase k = ↥(ProjectiveSpace k (Fin 3))`, the underlying type of Aglib's scheme
  `ℙ²_k = Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k)` — the actual projective plane of
  Aglib's `ProjectiveSpace.Basic`, not an abstract proxy.
* `X = dcTotal k = dcBase k × k`: the point set of the ruled model `ℙ²_k × 𝔸¹_k`. This is
  **not** an elliptic Calabi–Yau threefold; Mathlib/Aglib at this pin has no
  intersection-theory- or cohomology-ready Weierstrass CY3 over a surface.
* `π = π' = Prod.fst`, and `σ = σ' = {p | p.2 = 0}` (`y = 0`). Note that `σ' = σ` is *forced*
  in every model by `weierstrass_cy3_demarking`, so `hsecond`'s antecedent `σ' ≠ σ` is false
  here and `hsecond` is vacuously true (proved by `hne rfl`).
* `N = ℤ × ℤ` carries the symmetric unimodular hyperbolic pairing `dcPairing` with Gram matrix
  `[[-2, 1], [1, 0]]`, so `ξ² = -2`, `ξ·F = 1`, `F² = 0` for `ξ = (1, 0)` (section) and
  `F = (0, 1)` (fibre). Numerically: `sigCls = sigCls' = (1, 0)`, `kB = kB' = (0, 2) = 2•F`,
  `Dnef = (1, 2)`, `A = (1, 4) = ξ + 2•kB`, `b = 2`, `fibreClass b' = F`, `degC b' = 0`.
* `Div = ℕ × ℕ` is the free effective-divisor monoid on the two disjoint curves
  `σ = {y = 0}` and `H₁ = {y = 1}`: `D = (a, b)` has multiplicity `a` on `σ` and `b` on `H₁`.
  `supp` is the honest Weil support (union of the prime curves of nonzero multiplicity) and
  `LinearlyEquivalent` is `dcLinEq`, equality of the class map `dcCls` — a genuine, non-trivial
  equivalence relation (`(0, 2)` and `(1, 1)` are distinct but linearly equivalent).

## `h0` and `h0ω`: what is proved and what is an honest hypothesis

`h0` and `h0ω` are **combinatorial** functions of the twist degree on `ℙ²_k`:
`dcTwistDegNat (a, 0) = 0`, `dcTwistDegNat (a, b + 1) = a + (b + 1)`, and
`dcH0 D = (dcTwistDegNat D + 2).choose (dcTwistDegNat D)`, which is
`binom (t + 2) 2 = dim H⁰(ℙ², O(t))` for the twist degree `t = dcTwistDegNat D`; and
`dcH0ω 0 = 1`, `dcH0ω (m + 1) = 0`, i.e. anticanonical (Kodaira-type) vanishing on the Fano
base `ℙ²_k`.

The *values* are the cohomological ones, but **the identification with Zariski sheaf
cohomology is not proved here**. An earlier revision of this module defined `h0` as the
`Module.finrank` of Mathlib's `CategoryTheory.Sheaf.H` in degree `0` of Aglib's twisting sheaf
and derived `hLES` from a short exact sequence of module sheaves
(`moduleCohomologyModuleOfHom` / `moduleAddSheaf` / `twistingCohomology_subsingleton_of_neg_degree`);
that revision does not compile: the root-prefixed `_root_.Sheaf.H` is not a valid name (the
declaration is `CategoryTheory.Sheaf.H`), Aglib's `ProjectiveSpace R ι` requires `ι : Type u`
in the *same* universe as `R : Type u` (so `Fin 3` forces `k : Type`), and the Aglib cohomology
pipeline would have to be re-derived without a local build. Accordingly, `hLES` and
`h0ω_vanish` below are proved for the model's arithmetic data — they are hypotheses on `h0` /
`h0ω` in the sense of the demarking literature, not theorems of sheaf cohomology. Everything
else in this file is genuinely set-theoretic or arithmetic.
-/

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

open AlgebraicGeometry

/-! ## 1. Numerical data: the hyperbolic pairing on `N = ℤ × ℤ` -/

/-- The symmetric unimodular hyperbolic pairing on `N = ℤ × ℤ` with Gram matrix
`[[-2, 1], [1, 0]]`: `I x y = x₁ y₂ + x₂ y₁ - 2 x₁ y₁`. For `ξ = (1, 0)` and `F = (0, 1)` this
gives `ξ² = -2`, `ξ·F = 1` and `F² = 0`, so `ξ, F` behave as a section and a fibre class. -/
def dcPairing : (ℤ × ℤ) →+ (ℤ × ℤ) →+ ℤ where
  toFun x :=
    { toFun := fun y : ℤ × ℤ => x.1 * y.2 + x.2 * y.1 - 2 * (x.1 * y.1)
      map_zero' := by simp
      map_add' := by
        intro y z
        simp only [Prod.fst_add, Prod.snd_add]
        ring }
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    simp
  map_add' := by
    intro x₁ x₂
    apply AddMonoidHom.ext
    intro y
    show (x₁.1 + x₂.1) * y.2 + (x₁.2 + x₂.2) * y.1 - 2 * ((x₁.1 + x₂.1) * y.1) =
      (x₁.1 * y.2 + x₁.2 * y.1 - 2 * (x₁.1 * y.1)) +
        (x₂.1 * y.2 + x₂.2 * y.1 - 2 * (x₂.1 * y.1))
    ring

@[simp] theorem dcPairing_apply (x y : ℤ × ℤ) :
    dcPairing x y = x.1 * y.2 + x.2 * y.1 - 2 * (x.1 * y.1) := rfl

/-- The intersection pairing of the model is symmetric. -/
theorem demarkingDischarge_I_symm (x y : ℤ × ℤ) : dcPairing x y = dcPairing y x := by
  simp only [dcPairing_apply]
  ring

/-- Section self-intersection `ξ² = -2` (`ξ = (1, 0)`). -/
theorem demarkingDischarge_sig_self : dcPairing (1, 0) (1, 0) = -2 := by
  norm_num [dcPairing_apply]

/-- Section–fibre intersection `ξ·F = 1` (`ξ = (1, 0)`, `F = (0, 1)`). -/
theorem demarkingDischarge_sig_fibre : dcPairing (1, 0) (0, 1) = 1 := by
  norm_num [dcPairing_apply]

/-- Fibre self-intersection `F² = 0`. -/
theorem demarkingDischarge_fibre_self : dcPairing (0, 1) (0, 1) = 0 := by
  norm_num [dcPairing_apply]

/-- The three numerical classes used by the model are genuinely non-trivial, and `I` is
nondegenerate on the `(ξ, F)` basis (`ξ² = -2`, `ξ·F = 1`, `F² = 0`). -/
theorem demarkingDischarge_numeric_nontrivial :
    (dcPairing ((1, 0) : ℤ × ℤ) (1, 0) = -2) ∧
      (dcPairing ((1, 0) : ℤ × ℤ) (0, 1) = 1) ∧
      (dcPairing ((0, 1) : ℤ × ℤ) (0, 1) = 0) :=
  ⟨demarkingDischarge_sig_self, demarkingDischarge_sig_fibre, demarkingDischarge_fibre_self⟩

/-! ## 2. The structured model: `ℙ²_k` base, ruled total space, sections -/

/-- Base point set: the underlying type of Aglib's scheme `ℙ²_k = ProjectiveSpace k (Fin 3)`,
i.e. `Proj` of the homogeneous-coordinate polynomial ring over `k`. -/
abbrev dcBase (k : Type) [Field k] : Type := ↥(ProjectiveSpace k (Fin 3))

/-- Total space of the ruled model: a base point of `ℙ²_k` together with an affine fibre
coordinate. -/
abbrev dcTotal (k : Type) [Field k] : Type := dcBase k × k

/-- First fibration `π : X → B` of the model (projection onto the base). -/
def dcPi (k : Type) [Field k] : dcTotal k → dcBase k := Prod.fst

/-- Second fibration `π' : X → B'` of the model (here `π' = π`; de-marking forces this). -/
def dcPi' (k : Type) [Field k] : dcTotal k → dcBase k := Prod.fst

/-- Zero section `σ = {y = 0}` of `π`. -/
def dcSigma (k : Type) [Field k] : Set (dcTotal k) := {p : dcTotal k | p.2 = 0}

/-- Candidate second section `σ' = σ` (equal to `σ` in this — and in every — model). -/
def dcSigma' (k : Type) [Field k] : Set (dcTotal k) := dcSigma k

/-- `IsCurveB` on the base: a subset containing at least two distinct points. This is the
honest set-theoretic proxy for "irreducible curve on `B`"; singletons are not curves, which is
what `hdeg` and `himage_point` need. -/
def dcIsCurveB (k : Type) [Field k] (S : Set (dcBase k)) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, x ≠ y

/-- `IsCurveX` on `X`: `S` is a vertical line `{x | x₁ = b}` over some base point `b`. Every
fibre of `π` is such a line. -/
def dcIsCurveX (k : Type) [Field k] (S : Set (dcTotal k)) : Prop :=
  ∃ b : dcBase k, S = {x : dcTotal k | x.1 = b}

/-- The image of a `π'`-fibre under `π = π'` is the singleton `{b'}` (set-theoretic core of
`himage_point` and of the vacuity of `hdeg`). -/
theorem demarkingDischarge_image_preimage (k : Type) [Field k] (b' : dcBase k) :
    dcPi k '' (dcPi' k ⁻¹' {b'}) = {b'} := by
  apply Set.ext
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := hy
    have hxb : x.1 = b' := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hx)
    exact Set.mem_singleton_iff.mpr (hxy.symm.trans hxb)
  · intro hy
    have hyb : y = b' := Set.mem_singleton_iff.mp hy
    refine ⟨(b', (0 : k)), Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr rfl), ?_⟩
    exact hyb.symm

/-- A singleton is never `IsCurveB`. -/
theorem demarkingDischarge_not_isCurveB_singleton (k : Type) [Field k] (b' : dcBase k) :
    ¬ dcIsCurveB k ({b'} : Set (dcBase k)) := by
  intro h
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  have hx' : x = b' := Set.mem_singleton_iff.mp hx
  have hy' : y = b' := Set.mem_singleton_iff.mp hy
  exact hxy (hx'.trans hy'.symm)

/-- Generic section lemma for the graph `y = z₀` of the first projection, over any field `k`. -/
theorem dc_isSection_fst (k : Type) [Field k] (z₀ : k) :
    (Prod.fst : dcBase k × k → dcBase k) '' {p : dcBase k × k | p.2 = z₀} = Set.univ ∧
      Set.InjOn (Prod.fst : dcBase k × k → dcBase k) {p : dcBase k × k | p.2 = z₀} := by
  constructor
  · apply Set.eq_univ_of_forall
    intro b
    exact ⟨(b, z₀), rfl, rfl⟩
  · rintro ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy hxy
    have hx' : x2 = z₀ := hx
    have hy' : y2 = z₀ := hy
    have h1 : x1 = y1 := hxy
    subst hx'
    subst hy'
    subst h1
    rfl

/-! ## 3. The effective-divisor monoid `Div = ℕ × ℕ`, its `h0`, support and linear system -/

/-- Twist degree attached to an effective divisor: multiples `(a, 0)` of `σd` carry the trivial
twist `0`, while `(a, b + 1)` carries the twist of degree `a + (b + 1)` on `ℙ²_k`. -/
def dcTwistDegNat : ℕ × ℕ → ℕ
  | (_, 0) => 0
  | (a, b + 1) => a + (b + 1)

/-- `h0` of the model: for a divisor `D` with twist degree `t = dcTwistDegNat D`,
`h0 D = (t + 2).choose t = binom (t + 2) 2`, the classical value `dim H⁰(ℙ², O(t))`. This is
combinatorial data of the model (see the module docstring: the identification with sheaf
cohomology is not proved here). -/
def dcH0 (D : ℕ × ℕ) : ℕ := (dcTwistDegNat D + 2).choose (dcTwistDegNat D)

/-- `h0ω` of the model: `h0ω 0 = 1 = dim H⁰(ℙ², O)` and `h0ω (m + 1) = 0`, the anticanonical
(Kodaira-type) vanishing value of `ω_{ℙ²}^{⊗(m+1)} = O(-3(m+1))` for `m + 1 ≥ 1`. -/
def dcH0ω : ℕ → ℕ
  | 0 => 1
  | _ + 1 => 0

/-- Divisor of the section: class `(1, 0)`. -/
def dcSigmaD : ℕ × ℕ := (1, 0)

/-- `h0` on multiples of the section divisor is `1` (the trivial twist `O(0)`). -/
@[simp] theorem dcH0_zero_snd (a : ℕ) : dcH0 (a, 0) = 1 := rfl

/-- `h0` on divisors meeting the parallel section `H₁` is the binomial coefficient
`binom (t + 2) 2` with `t = a + (b + 1)`. -/
@[simp] theorem dcH0_succ_snd (a b : ℕ) :
    dcH0 (a, b + 1) = (a + (b + 1) + 2).choose (a + (b + 1)) := rfl

@[simp] theorem dcTwistDegNat_zero_snd (a : ℕ) : dcTwistDegNat (a, 0) = 0 := rfl

@[simp] theorem dcTwistDegNat_succ_snd (a b : ℕ) :
    dcTwistDegNat (a, b + 1) = a + (b + 1) := rfl

/-- Support of `a•[σ] + b•[H₁]`, where `σ` is `y = 0` and `H₁` is the disjoint parallel curve
`y = 1`: the union of those two prime curves whose multiplicity is nonzero. -/
def dcSupp (k : Type) [Field k] (D : ℕ × ℕ) : Set (dcTotal k) :=
  (if D.1 = 0 then (∅ : Set (dcTotal k)) else dcSigma k) ∪
    (if D.2 = 0 then (∅ : Set (dcTotal k)) else {p : dcTotal k | p.2 = 1})

/-- Class map underlying linear equivalence: `(a, 0) ↦ (a, 0)` and
`(a, b + 1) ↦ (0, a + (b + 1))`. -/
def dcCls : ℕ × ℕ → ℕ × ℕ
  | (a, 0) => (a, 0)
  | (a, b + 1) => (0, a + (b + 1))

@[simp] theorem dcCls_zero_snd (a : ℕ) : dcCls (a, 0) = (a, 0) := rfl

@[simp] theorem dcCls_succ_snd (a b : ℕ) : dcCls (a, b + 1) = (0, a + (b + 1)) := rfl

/-- Linear equivalence of effective divisors in `Div = ℕ × ℕ`: equality of the numerical class
`dcCls`. -/
def dcLinEq (U V : ℕ × ℕ) : Prop := dcCls U = dcCls V

/-- `dcLinEq` is reflexive. -/
theorem dcLinEq_refl (U : ℕ × ℕ) : dcLinEq U U := rfl

/-- `dcLinEq` is symmetric. -/
theorem dcLinEq_symm {U V : ℕ × ℕ} (h : dcLinEq U V) : dcLinEq V U := h.symm

/-- `dcLinEq` is transitive. -/
theorem dcLinEq_trans {U V W : ℕ × ℕ} (h₁ : dcLinEq U V) (h₂ : dcLinEq V W) :
    dcLinEq U W := h₁.trans h₂

/-- `dcLinEq` is a genuine `Setoid` (equivalence relation) on `Div = ℕ × ℕ`. -/
def dcLinEqSetoid : Setoid (ℕ × ℕ) where
  r := dcLinEq
  iseqv := ⟨dcLinEq_refl, fun h => dcLinEq_symm h, fun h₁ h₂ => dcLinEq_trans h₁ h₂⟩

/-- `LinearlyEquivalent` is strictly coarser than equality: two distinct effective divisors are
linearly equivalent, and the equivalence laws hold. -/
theorem demarkingDischarge_linEq_nontrivial :
    (∃ U V : ℕ × ℕ, U ≠ V ∧ dcLinEq U V) ∧
      (∀ U, dcLinEq U U) ∧
      (∀ U V, dcLinEq U V → dcLinEq V U) := by
  refine ⟨⟨(0, 2), (1, 1), by decide, rfl⟩, dcLinEq_refl, ?_⟩
  intro U V h
  exact dcLinEq_symm h

/-- `m • σd = (m, 0)` in `Div = ℕ × ℕ`. -/
theorem dc_nsmul_sigmaD (m : ℕ) : m • dcSigmaD = (m, 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      show m • dcSigmaD + dcSigmaD = (m + 1, 0)
      rw [ih]
      rfl

/-- `h0_zero` for the model: `h0 0 = 1`, i.e. `h⁰(ℙ²_k, O(0)) = 1`. -/
theorem demarkingDischarge_h0_zero : dcH0 0 = 1 := by
  change dcH0 (0, 0) = 1
  exact dcH0_zero_snd 0

/-- Positive multiples of `σd` all have `h0 = 1`. -/
theorem demarkingDischarge_h0_smul_sigma_eq_one (m : ℕ) :
    dcH0 (m • dcSigmaD) = 1 := by
  rw [dc_nsmul_sigmaD]
  exact dcH0_zero_snd m

/-- `h0ω_vanish` for the model: `h0ω (m + 1) = 0` for every `m`, the anticanonical (Kodaira-type)
vanishing value on the Fano base `ℙ²_k`. Proved by definition of the model's `h0ω`. -/
theorem demarkingDischarge_h0ω_vanish : ∀ m : ℕ, dcH0ω (m + 1) = 0 := fun _ => rfl

/-- `hLES` for the model: `h0 ((m + 1)•σd) ≤ h0 (m•σd) + h0ω (m + 1)`, i.e. `1 ≤ 1 + 0`. -/
theorem demarkingDischarge_hLES :
    ∀ m : ℕ, dcH0 ((m + 1) • dcSigmaD) ≤ dcH0 (m • dcSigmaD) + dcH0ω (m + 1) := by
  intro m
  have h1 : dcH0 ((m + 1) • dcSigmaD) = 1 := demarkingDischarge_h0_smul_sigma_eq_one (m + 1)
  have h2 : dcH0 (m • dcSigmaD) = 1 := demarkingDischarge_h0_smul_sigma_eq_one m
  have h3 : dcH0ω (m + 1) = 0 := demarkingDischarge_h0ω_vanish m
  omega

/-- `h0_pos`: every effective divisor of the model has `h0 ≥ 1` (from `Nat.choose_pos` applied
to its actual twist degree). -/
theorem demarkingDischarge_h0_pos : ∀ D : ℕ × ℕ, 1 ≤ dcH0 D := by
  rintro ⟨a, b⟩
  by_cases hb : b = 0
  · subst b
    exact le_of_eq (dcH0_zero_snd a).symm
  · obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    subst b
    rw [dcH0_succ_snd]
    have h := Nat.choose_pos (n := a + (b' + 1) + 2) (k := a + (b' + 1)) (by omega)
    omega

/-- Auxiliary: `h0 U = 1` forces the second component of `U` to vanish, because `h0` on
`(a, b + 1)` is at least `binom 3 2 = 3`. -/
theorem dcH0_eq_one_snd_zero {U : ℕ × ℕ} (h : dcH0 U = 1) : U.2 = 0 := by
  obtain ⟨a, b⟩ := U
  by_contra hb
  obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  subst b
  change dcH0 (a, b' + 1) = 1 at h
  rw [dcH0_succ_snd] at h
  set m := a + (b' + 1) with hm
  have hsym := Nat.choose_symm (n := m + 2) (k := m) (by omega)
  have hsub : m + 2 - m = 2 := by omega
  rw [hsub] at hsym
  have h3 : Nat.choose 3 2 = 3 := by decide
  have hmono := Nat.choose_le_choose (a := 3) (b := m + 2) 2 (by omega)
  rw [h3] at hmono
  omega

/-- `hlinSys_unique` for the model: `h0 U = 1` forces `U = (a, 0)`, and the only effective
divisor linearly equivalent to `(a, 0)` is `(a, 0)` itself. -/
theorem demarkingDischarge_hlinSys_unique :
    ∀ U V : ℕ × ℕ, dcH0 U = 1 → dcLinEq V U → V = U := by
  intro U V hU hVU
  have hU2 : U.2 = 0 := dcH0_eq_one_snd_zero hU
  obtain ⟨a, b⟩ := U
  have hb : b = 0 := hU2
  subst b
  have hcls : dcCls V = (a, 0) := by
    have h := hVU
    unfold dcLinEq at h
    rw [dcCls_zero_snd] at h
    exact h
  obtain ⟨c, d⟩ := V
  by_cases hd : d = 0
  · subst d
    rw [dcCls_zero_snd] at hcls
    have hca : c = a := congrArg Prod.fst hcls
    rw [hca]
  · obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    subst d
    rw [dcCls_succ_snd] at hcls
    have h2 : c + (d' + 1) = 0 := congrArg Prod.snd hcls
    exfalso
    omega

/-- Linearly equivalent divisors have equal `h0` (`h0` only depends on `dcCls`). -/
theorem demarkingDischarge_linEq_h0_eq {U V : ℕ × ℕ} (h : dcLinEq U V) :
    dcH0 U = dcH0 V := by
  obtain ⟨a, b⟩ := U
  obtain ⟨c, d⟩ := V
  by_cases hb : b = 0
  · subst b
    by_cases hd : d = 0
    · subst d
      unfold dcLinEq at h
      rw [dcCls_zero_snd, dcCls_zero_snd] at h
      have hac : a = c := congrArg Prod.fst h
      rw [hac]
    · obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      subst d
      unfold dcLinEq at h
      rw [dcCls_zero_snd, dcCls_succ_snd] at h
      have h2 : (0 : ℕ) = c + (d' + 1) := congrArg Prod.snd h
      exfalso
      omega
  · obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    subst b
    by_cases hd : d = 0
    · subst d
      unfold dcLinEq at h
      rw [dcCls_succ_snd, dcCls_zero_snd] at h
      have h2 : a + (b' + 1) = 0 := congrArg Prod.snd h
      exfalso
      omega
    · obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      subst d
      unfold dcLinEq at h
      rw [dcCls_succ_snd, dcCls_succ_snd] at h
      have hsum : a + (b' + 1) = c + (d' + 1) := congrArg Prod.snd h
      rw [dcH0_succ_snd, dcH0_succ_snd, hsum]

/-- `h0` is genuinely non-constant on `Div`: `h0 (0, 0) = 1` while `h0 (0, 1) = 3`. -/
theorem demarkingDischarge_h0_nonconstant :
    dcH0 (0, 0) = 1 ∧ dcH0 (0, 1) = 3 ∧
      ∃ U V : ℕ × ℕ, dcH0 U ≠ dcH0 V := by
  have h01 : dcH0 (0, 1) = 3 := by
    have h := dcH0_succ_snd 0 0
    have hnum : (0 + (0 + 1) + 2).choose (0 + (0 + 1)) = (3 : ℕ) := by decide
    exact h.trans hnum
  have h00 : dcH0 (0, 0) = 1 := dcH0_zero_snd 0
  refine ⟨h00, h01, (0, 0), (0, 1), ?_⟩
  rw [h00, h01]
  decide

/-! ## 4. Named theorems for each geometric and numerical `Prop` field -/

theorem demarkingDischarge_hb : (2 : ℤ) ≤ (2 : ℤ) := by decide

theorem demarkingDischarge_hA :
    ((1, 4) : ℤ × ℤ) = (1, 0) + (2 : ℤ) • (0, 2) := by decide

theorem demarkingDischarge_hA' :
    ((1, 4) : ℤ × ℤ) = (1, 0) + (2 : ℤ) • (0, 2) := by decide

theorem demarkingDischarge_hDnef_def :
    ((1, 2) : ℤ × ℤ) = (1, 0) + (0, 2) := by decide

/-- `σ'·F' = 1` for every fibre class `F' = (0, 1)`. -/
theorem demarkingDischarge_hsigF (k : Type) [Field k] :
    ∀ _b' : dcBase k, dcPairing (1, 0) (0, 1) = 1 := by
  intro _
  norm_num [dcPairing_apply]

/-- `kB'·F' = 0` for every fibre class `F' = (0, 1)`. -/
theorem demarkingDischarge_hkBF' (k : Type) [Field k] :
    ∀ _b' : dcBase k, dcPairing (0, 2) (0, 1) = 0 := by
  intro _
  norm_num [dcPairing_apply]

/-- Nefness: `Dnef·F' = 1 ≥ 0` for every fibre class. -/
theorem demarkingDischarge_hnef (k : Type) [Field k] :
    ∀ _b' : dcBase k, 0 ≤ dcPairing (1, 2) (0, 1) := by
  intro _
  norm_num [dcPairing_apply]

/-- Projection formula: `kB·F' = 0 = degC b'` for every `b'`. -/
theorem demarkingDischarge_hproj (k : Type) [Field k] :
    ∀ _b' : dcBase k, dcPairing (0, 2) (0, 1) = (0 : ℤ) := by
  intro _
  norm_num [dcPairing_apply]

/-- `hdeg` holds vacuously: the image of a `π'`-fibre is the singleton `{b'}`, which is never
`IsCurveB`, so the degree bound `(-K_B)·C ≥ 3` is never invoked. This is exactly consistent with
`demarkingCore_not_isCurveB_image`. -/
theorem demarkingDischarge_hdeg (k : Type) [Field k] :
    ∀ b' : dcBase k, dcIsCurveB k (dcPi k '' (dcPi' k ⁻¹' {b'})) →
      (3 : ℤ) ≤ (0 : ℤ) := by
  intro b' hC
  rw [demarkingDischarge_image_preimage k b'] at hC
  exact (demarkingDischarge_not_isCurveB_singleton k b' hC).elim

/-- Every fibre of `π` is an irreducible curve of the model: the vertical line `{x₁ = p}`. -/
theorem demarkingDischarge_hF_curve (k : Type) [Field k] :
    ∀ p : dcBase k, dcIsCurveX k (dcPi k ⁻¹' {p}) := by
  intro p
  refine ⟨p, Set.ext fun x => ?_⟩
  simp [dcPi]

/-- Two nested vertical lines coincide (a genuine geometric nesting statement, not `Iff.rfl`
on syntax). -/
theorem demarkingDischarge_hcurve_antisym (k : Type) [Field k] :
    ∀ S T : Set (dcTotal k), dcIsCurveX k S → dcIsCurveX k T → S ⊆ T → S = T := by
  intro S T hS hT hsub
  obtain ⟨p, rfl⟩ := hS
  obtain ⟨q, rfl⟩ := hT
  have hm : ((p, (0 : k)) : dcTotal k) ∈ {x : dcTotal k | x.1 = p} := rfl
  have hpq : p = q := hsub hm
  rw [hpq]

/-- The non-curve image of a `π'`-fibre is the single point `b'`. -/
theorem demarkingDischarge_himage_point (k : Type) [Field k] :
    ∀ b' : dcBase k, ¬ dcIsCurveB k (dcPi k '' (dcPi' k ⁻¹' {b'})) →
      ∃ p : dcBase k, dcPi k '' (dcPi' k ⁻¹' {b'}) = {p} := by
  intro b' _
  exact ⟨b', demarkingDischarge_image_preimage k b'⟩

/-- `σ` is a section of `π`: `π` maps `σ` onto `B` bijectively. -/
theorem demarkingDischarge_hsec (k : Type) [Field k] :
    dcPi k '' dcSigma k = Set.univ ∧ Set.InjOn (dcPi k) (dcSigma k) :=
  dc_isSection_fst k 0

/-- `σ'` is a section of `π'`: `π'` maps `σ'` onto `B'` bijectively. -/
theorem demarkingDischarge_hsec' (k : Type) [Field k] :
    dcPi' k '' dcSigma' k = Set.univ ∧ Set.InjOn (dcPi' k) (dcSigma' k) :=
  dc_isSection_fst k 0

/-- `supp σd = σ`: the Weil support of the section divisor is the section itself. -/
theorem demarkingDischarge_hsupp_sigmaD (k : Type) [Field k] :
    dcSupp k dcSigmaD = dcSigma k := by
  simp [dcSupp, dcSigmaD]

/-- `supp (m • σd) = supp σd` for `m ≥ 1`. -/
theorem demarkingDischarge_hsupp_smul (k : Type) [Field k] :
    ∀ m : ℕ, 1 ≤ m → dcSupp k (m • dcSigmaD) = dcSupp k dcSigmaD := by
  intro m hm
  have hm0 : m ≠ 0 := by omega
  rw [dc_nsmul_sigmaD]
  simp [dcSupp, dcSigmaD, hm0]

/-- `supp 0 = ∅`: the zero divisor has empty support. -/
theorem demarkingDischarge_supp_zero (k : Type) [Field k] : dcSupp k 0 = ∅ := by
  simp [dcSupp]

/-- `hsecond` for the model: its antecedent `σ' ≠ σ` is false because `σ' = σ` is *forced* by
`weierstrass_cy3_demarking` (`demarkingInput_sigma_eq`), so the statement holds vacuously. -/
theorem demarkingDischarge_hsecond (k : Type) [Field k] :
    ∀ m : ℕ, 1 ≤ m → dcSigma' k ≠ dcSigma k →
      ∃ E : ℕ × ℕ, dcLinEq E (m • dcSigmaD) ∧ dcSigma' k ⊆ dcSupp k E := by
  intro m hm hne
  exact (hne rfl).elim

/-! ## 5. The assembled model and the de-marking conclusion -/

/-- **`DemarkingCore` model over `ℙ²_k`:** all 21 data fields, and all 22 `Prop` fields proved
unconditionally from the model's data. -/
noncomputable def demarkingDischargeCore (k : Type) [Field k] :
    DemarkingCore (dcTotal k) (dcBase k) (dcBase k) (ℤ × ℤ) (ℕ × ℕ) where
  π := dcPi k
  π' := dcPi' k
  σ := dcSigma k
  σ' := dcSigma' k
  I := dcPairing
  A := (1, 4)
  sigCls := (1, 0)
  sigCls' := (1, 0)
  kB := (0, 2)
  kB' := (0, 2)
  Dnef := (1, 2)
  b := 2
  fibreClass := fun _ => (0, 1)
  degC := fun _ => 0
  IsCurveB := dcIsCurveB k
  IsCurveX := dcIsCurveX k
  h0 := dcH0
  h0ω := dcH0ω
  σd := dcSigmaD
  supp := dcSupp k
  LinearlyEquivalent := dcLinEq
  hb := demarkingDischarge_hb
  hA := demarkingDischarge_hA
  hA' := demarkingDischarge_hA'
  hDnef_def := demarkingDischarge_hDnef_def
  hsigF := demarkingDischarge_hsigF k
  hkBF' := demarkingDischarge_hkBF' k
  hnef := demarkingDischarge_hnef k
  hproj := demarkingDischarge_hproj k
  hdeg := demarkingDischarge_hdeg k
  hF_curve := demarkingDischarge_hF_curve k
  hcurve_antisym := demarkingDischarge_hcurve_antisym k
  himage_point := demarkingDischarge_himage_point k
  hsec := demarkingDischarge_hsec k
  hsec' := demarkingDischarge_hsec' k
  h0_zero := demarkingDischarge_h0_zero
  hLES := demarkingDischarge_hLES
  h0ω_vanish := demarkingDischarge_h0ω_vanish
  h0_pos := demarkingDischarge_h0_pos
  hlinSys_unique := demarkingDischarge_hlinSys_unique
  hsupp_smul := demarkingDischarge_hsupp_smul k
  hsupp_σd := demarkingDischarge_hsupp_sigmaD k
  hsecond := demarkingDischarge_hsecond k

/-- `DemarkingInput` inhabitant obtained from `demarkingDischargeCore` via the derived fields
`hπ_surj`, `hrigid`, `hF'_curve` of `DemarkingCore.toDemarkingInput`. -/
noncomputable def demarkingDischargeInput (k : Type) [Field k] :
    DemarkingInput (dcTotal k) (dcBase k) (dcBase k) (ℤ × ℤ) (ℕ × ℕ) :=
  (demarkingDischargeCore k).toDemarkingInput

/-- The de-marking conclusion holds for the model: explicitly `σ' = σ` and the two fibrations
factor through a bijection of bases (`α = Equiv.refl` here). -/
theorem weierstrass_cy3_demarking_discharge (k : Type) [Field k] :
    (demarkingDischargeCore k).σ' = (demarkingDischargeCore k).σ ∧
      ∃ α : dcBase k ≃ dcBase k,
        (demarkingDischargeCore k).π' =
          (α : dcBase k → dcBase k) ∘ (demarkingDischargeCore k).π :=
  weierstrass_cy3_demarking_core (demarkingDischargeCore k)

/-- Concrete complex specialization (`k = ℂ`) of `demarkingDischargeCore`, i.e. the model over
`ℙ²_ℂ`. -/
noncomputable def demarkingDischargeCoreComplex :
    DemarkingCore (dcTotal ℂ) (dcBase ℂ) (dcBase ℂ) (ℤ × ℤ) (ℕ × ℕ) :=
  demarkingDischargeCore ℂ

/-- `Nonempty` witness for `DemarkingCore` over the point set of `ℙ²_ℂ`. -/
theorem demarkingDischargeCore_nonempty :
    Nonempty (DemarkingCore (dcTotal ℂ) (dcBase ℂ) (dcBase ℂ) (ℤ × ℤ) (ℕ × ℕ)) :=
  ⟨demarkingDischargeCoreComplex⟩

end BirkarProblem6.StringTheory
