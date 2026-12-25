import BirkarProblem6.StringTheory.WeierstrassDemarking

/-!
# Shrinking the hypothesis package for de-marking: `DemarkingCore`

This module refines `DemarkingInput` from `WeierstrassDemarking.lean` (kept unchanged)
by dropping `Prop` fields that can be **proved** from the remaining fields, and by
exhibiting a concrete model showing satisfiability.

## 1. Dropped fields and how they are derived (`DemarkingCore → DemarkingInput`)

`DemarkingCore` keeps all 21 data fields of `DemarkingInput` unchanged and keeps 22 of
its 25 `Prop` fields. Exactly **three** `Prop` fields are dropped:

1. **`hπ_surj` (`Function.Surjective π`)** — follows from `hsec.1 : π '' σ = Set.univ`:
   every `b : B` lies in `π '' σ`, so `∃ x, π x = b` (`demarkingCore_surj`).
2. **`hrigid`** (`∀ α, (∀ x, α (π x) = π' x) → Function.Bijective α`) — **not needed as
   an axiom**. The numerical chain (`hb, hA, hA', hDnef_def, hsigF, hkBF', hnef, hproj`)
   together with `hdeg` and `curve_pullback_is_point` gives
   `¬ IsCurveB (π '' (π' ⁻¹' {b'}))`; `himage_point` then gives
   `π '' (π' ⁻¹' {b'}) = {p}` for some `p`. Consequently `π` is constant on every
   `π'`-fibre (`π' x = π' y → π x = π y`). Since `π'` is surjective (`hsec'.1`),
   `exists_comp_of_fibre_compat` produces a reverse factorization `β : B' → B` with
   `β (π' x) = π x` for all `x`. Any `α : B → B'` with `α (π x) = π' x` is then mutually
   inverse to `β`: `β (α b) = b` (by surjectivity of `π`) and `α (β b') = b'` (by
   surjectivity of `π'`). Hence `α` is bijective (`demarkingCore_bijective_of_comp`).
   Geometrically: `himage_point` already forces the two fibrations to have comparable
   fibres in both directions once `hsec`/`hsec'` give surjectivity, so Fano rigidity is
   automatic inside this hypothesis package.
3. **`hF'_curve` (`∀ b', IsCurveX (π' ⁻¹' {b'})`)** — derived in
   `demarkingCore_isCurveX_preimage` from `hF_curve` and the kept fields:
   besides the reverse factorization `β (π' x) = π x` above, the `h0`/`hsecond` block
   (via `h0 (m • σd) = 1` from `h0_zero, hLES, h0ω_vanish, h0_pos`, then `hlinSys_unique`,
   `hsecond` at `m = 1`, `hsupp_smul`, `hsupp_σd`) yields `σ' ⊆ σ`
   (`demarkingCore_sigma_prime_subset`). Together with `hsec.2` (`InjOn π σ`) and
   `hsec'.1` this proves `β` injective; since `π x = β (π' x)`, we get
   `π' ⁻¹' {b'} = π ⁻¹' {β b'}`, and `hF_curve (β b')` applies.

All other 22 `Prop` fields are kept. They are **not** derivable from the remaining ones:
each of them is individually non-redundant, witnessed by explicit countermodels in the
minimality section below (`demarkingCore_minimal_*`).

## 2. Satisfiability (concrete model) — satisfiability, not geometric content

`demarkingInputModel` is an explicit inhabitant of `DemarkingInput (ℤ × ℤ) ℤ ℤ ℤ ℕ`
(and `demarkingCoreModel` of `DemarkingCore (ℤ × ℤ) ℤ ℤ ℤ ℕ`). **This is a consistency /
satisfiability witness for the axiom package, not geometric content**: `X = ℤ × ℤ` is a
discrete set, `π = π' = Prod.fst` is coordinate projection, not an elliptic threefold.

Choice of `σ` and `σ'`: necessarily `σ' = σ` in the model. Indeed
`weierstrass_cy3_demarking` proves `D.σ' = D.σ` for **every** `D : DemarkingInput`, so a
model with `σ' ≠ σ` is logically impossible (`demarkingInput_sigma_eq` /
`demarkingInput_sigma_ne_impossible`). Consequently `hsecond`'s antecedent `σ' ≠ σ` is
false in every model of `DemarkingInput`; in our model `hsecond` is proved by `hne rfl`.
The model is otherwise non-degenerate in its data: `b = 2`, `I` is multiplication on `ℤ`,
`A = 1`, `sigCls = 3`, `kB = -1`, `Dnef = 2`, `IsCurveB` is the predicate of having two
distinct points (so `himage_point` and `hdeg` are proved from the genuine singleton image
`π '' π'⁻¹ {b'} = {b'}`), and `hrigid` is proved via `α = id` using surjectivity of `π`.
-/

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

universe uX uB uB' uN uD

/-! ## 1. The reduced core structure -/

/-- **`DemarkingCore`:** reduced hypothesis package for de-marking, with the same 21 data
fields as `DemarkingInput` and 22 `Prop` fields (dropping `hπ_surj`, `hrigid`, `hF'_curve`,
which are derived in `DemarkingCore.toDemarkingInput`). -/
structure DemarkingCore (X : Type uX) (B : Type uB) (B' : Type uB') (N : Type uN)
    [AddCommGroup N] (Div : Type uD) [AddCommMonoid Div] where
  /-- First fibration `π : X → B`. -/
  π : X → B
  /-- Second fibration `π' : X → B'`. -/
  π' : X → B'
  /-- Zero section of `π` as a subset of `X`. -/
  σ : Set X
  /-- Candidate second section of `π'` as a subset of `X`. -/
  σ' : Set X
  /-- Intersection pairing `D · C` (additive in each argument). -/
  I : N →+ N →+ ℤ
  /-- The `(1, b)`-polarised divisor class `A`. -/
  A : N
  /-- Numerical class of `σ`. -/
  sigCls : N
  /-- Numerical class of `σ'`. -/
  sigCls' : N
  /-- `kB = π^*(-K_B)`. -/
  kB : N
  /-- `kB' = π'^*(-K_{B'})`. -/
  kB' : N
  /-- `D_{1/12} = σ + π^*(-K_B)`. -/
  Dnef : N
  /-- Integer polarization coefficient `b`. -/
  b : ℤ
  /-- Numerical curve class of the fibre `π'⁻¹ {b'}`. -/
  fibreClass : B' → N
  /-- Degree of the image curve/cycle `(-K_B)·π_*(F')`. -/
  degC : B' → ℤ
  /-- Predicate for a subset of `B` being a curve. -/
  IsCurveB : Set B → Prop
  /-- Predicate for a subset of `X` being an irreducible curve. -/
  IsCurveX : Set X → Prop
  /-- Dimension `h⁰(X, O_X(D))` for effective divisor `D`. -/
  h0 : Div → ℕ
  /-- Dimension `h⁰(B, ω_B^m)`. -/
  h0ω : ℕ → ℕ
  /-- Effective Cartier divisor corresponding to `σ`. -/
  σd : Div
  /-- Support of an effective divisor. -/
  supp : Div → Set X
  /-- Linear equivalence of effective divisors. -/
  LinearlyEquivalent : Div → Div → Prop
  /-- Polarization bound `b ≥ 2`. -/
  hb : 2 ≤ b
  /-- `A = sigCls + b • kB`. -/
  hA : A = sigCls + b • kB
  /-- `A = sigCls' + b • kB'`. -/
  hA' : A = sigCls' + b • kB'
  /-- `Dnef = sigCls + kB`. -/
  hDnef_def : Dnef = sigCls + kB
  /-- `σ'·F' = 1`. -/
  hsigF : ∀ b' : B', I sigCls' (fibreClass b') = 1
  /-- `kB'·F' = 0`. -/
  hkBF' : ∀ b' : B', I kB' (fibreClass b') = 0
  /-- Nefness of `Dnef` on `F'`. -/
  hnef : ∀ b' : B', 0 ≤ I Dnef (fibreClass b')
  /-- Projection formula `I kB f' = degC b'`. -/
  hproj : ∀ b' : B', I kB (fibreClass b') = degC b'
  /-- Degree bound `(-K_B)·C ≥ 3` for image curves. -/
  hdeg : ∀ b' : B', IsCurveB (π '' (π' ⁻¹' {b'})) → 3 ≤ degC b'
  /-- Every fibre of `π` is an irreducible curve. -/
  hF_curve : ∀ p : B, IsCurveX (π ⁻¹' {p})
  /-- Two nested irreducible curves coincide. -/
  hcurve_antisym : ∀ S T : Set X, IsCurveX S → IsCurveX T → S ⊆ T → S = T
  /-- Non-curve image of a `π'`-fibre is a single point. -/
  himage_point : ∀ b' : B', ¬ IsCurveB (π '' (π' ⁻¹' {b'})) →
    ∃ p : B, π '' (π' ⁻¹' {b'}) = {p}
  /-- `σ` is a section of `π`. -/
  hsec : π '' σ = Set.univ ∧ Set.InjOn π σ
  /-- `σ'` is a section of `π'`. -/
  hsec' : π' '' σ' = Set.univ ∧ Set.InjOn π' σ'
  /-- `h⁰(X, O_X) = 1`. -/
  h0_zero : h0 0 = 1
  /-- Long exact sequence inequality. -/
  hLES : ∀ m : ℕ, h0 ((m + 1) • σd) ≤ h0 (m • σd) + h0ω (m + 1)
  /-- Kodaira vanishing on the Fano base. -/
  h0ω_vanish : ∀ m : ℕ, h0ω (m + 1) = 0
  /-- Effectivity gives `h⁰ ≥ 1`. -/
  h0_pos : ∀ D : Div, 1 ≤ h0 D
  /-- Uniqueness of effective member when `h⁰ = 1`. -/
  hlinSys_unique : ∀ U V : Div, h0 U = 1 → LinearlyEquivalent V U → V = U
  /-- Support of positive multiples of `σd`. -/
  hsupp_smul : ∀ (m : ℕ), 1 ≤ m → supp (m • σd) = supp σd
  /-- Support of `σd` is `σ`. -/
  hsupp_σd : supp σd = σ
  /-- Second member of `|mσ|` containing `σ'` when `σ' ≠ σ`. -/
  hsecond : ∀ m : ℕ, 1 ≤ m → σ' ≠ σ →
    ∃ E : Div, LinearlyEquivalent E (m • σd) ∧ σ' ⊆ supp E

section CoreDerivations

variable {X : Type uX} {B : Type uB} {B' : Type uB'} {N : Type uN} [AddCommGroup N]
  {Div : Type uD} [AddCommMonoid Div]

/-- `π` is surjective: derived from `hsec.1`. -/
theorem demarkingCore_surj (C : DemarkingCore X B B' N Div) : Function.Surjective C.π := by
  intro b
  have hb : b ∈ C.π '' C.σ := by rw [C.hsec.1]; exact Set.mem_univ b
  obtain ⟨x, _, hx⟩ := hb
  exact ⟨x, hx⟩

/-- `π'` is surjective: derived from `hsec'.1` (auxiliary). -/
theorem demarkingCore_surj_second (C : DemarkingCore X B B' N Div) :
    Function.Surjective C.π' := by
  intro b
  have hb : b ∈ C.π' '' C.σ' := by rw [C.hsec'.1]; exact Set.mem_univ b
  obtain ⟨x, _, hx⟩ := hb
  exact ⟨x, hx⟩

/-- From the kept numerical fields and `hdeg`, the image `π(F'_{b'})` is not a curve. -/
theorem demarkingCore_not_isCurveB_image (C : DemarkingCore X B B' N Div) (b' : B') :
    ¬ C.IsCurveB (C.π '' (C.π' ⁻¹' {b'})) := by
  refine curve_pullback_is_point C.IsCurveB (C.π '' (C.π' ⁻¹' {b'})) C.b
    (C.I C.Dnef (C.fibreClass b')) (C.degC b') C.hb ?_ (C.hnef b') (C.hdeg b')
  rw [← C.hproj b']
  have h1 : C.I C.A (C.fibreClass b') = 1 :=
    inter_polarized_eq_one C.I C.A C.sigCls' C.kB' (C.fibreClass b') C.b
      C.hA' (C.hsigF b') (C.hkBF' b')
  have hdecomp : C.A = C.Dnef + (C.b - 1) • C.kB := by
    rw [C.hA, C.hDnef_def, sub_zsmul, one_zsmul]
    abel
  have h2 : C.I C.A (C.fibreClass b') =
      C.I C.Dnef (C.fibreClass b') + (C.b - 1) * C.I C.kB (C.fibreClass b') :=
    inter_decomp_eq C.I C.A C.Dnef C.kB (C.fibreClass b') C.b hdecomp
  linarith

/-- The image of a `π'`-fibre under `π` is a singleton (without using `IsCurveX`). -/
theorem demarkingCore_image_eq_singleton (C : DemarkingCore X B B' N Div) (b' : B') :
    ∃ p : B, C.π '' (C.π' ⁻¹' {b'}) = {p} :=
  C.himage_point b' (demarkingCore_not_isCurveB_image C b')

/-- `π` is constant on `π'`-fibres: `π' x = π' y → π x = π y`. -/
theorem demarkingCore_pi_eq_of_pi'_eq (C : DemarkingCore X B B' N Div) {x y : X}
    (hxy : C.π' x = C.π' y) : C.π x = C.π y := by
  obtain ⟨p, hp⟩ := demarkingCore_image_eq_singleton C (C.π' x)
  have hx : C.π x ∈ C.π '' (C.π' ⁻¹' ({C.π' x} : Set B')) :=
    ⟨x, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr rfl), rfl⟩
  have hy : C.π y ∈ C.π '' (C.π' ⁻¹' ({C.π' x} : Set B')) :=
    ⟨y, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hxy.symm), rfl⟩
  rw [hp] at hx hy
  exact (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm

/-- Reverse factorization: `π` factors through `π'`. -/
theorem demarkingCore_exists_beta (C : DemarkingCore X B B' N Div) :
    ∃ β : B' → B, ∀ x : X, β (C.π' x) = C.π x :=
  exists_comp_of_fibre_compat (demarkingCore_surj_second C)
    (fun _ _ h => demarkingCore_pi_eq_of_pi'_eq C h)

/-- **`hrigid` derived:** any map `α` factoring `π'` through `π` pointwise is bijective. -/
theorem demarkingCore_bijective_of_comp (C : DemarkingCore X B B' N Div) (α : B → B')
    (hα : ∀ x : X, α (C.π x) = C.π' x) : Function.Bijective α := by
  obtain ⟨β, hβ⟩ := demarkingCore_exists_beta C
  have hπsurj : Function.Surjective C.π := demarkingCore_surj C
  have hπ'surj : Function.Surjective C.π' := demarkingCore_surj_second C
  have hβα : ∀ b : B, β (α b) = b := by
    intro b
    obtain ⟨x, hx⟩ := hπsurj b
    calc β (α b) = β (α (C.π x)) := by rw [hx]
      _ = β (C.π' x) := by rw [hα x]
      _ = C.π x := hβ x
      _ = b := hx
  have hαβ : ∀ b' : B', α (β b') = b' := by
    intro b'
    obtain ⟨x, hx⟩ := hπ'surj b'
    calc α (β b') = α (β (C.π' x)) := by rw [hx]
      _ = α (C.π x) := by rw [hβ x]
      _ = C.π' x := hα x
      _ = b' := hx
  constructor
  · intro b₁ b₂ hbb
    calc b₁ = β (α b₁) := (hβα b₁).symm
      _ = β (α b₂) := by rw [hbb]
      _ = b₂ := hβα b₂
  · intro b'
    exact ⟨β b', hαβ b'⟩

/-- `h⁰(mσ) = 1` induction from the kept `h0` fields. -/
theorem demarkingCore_h0_smul_eq_one (C : DemarkingCore X B B' N Div) :
    ∀ m : ℕ, C.h0 (m • C.σd) = 1 := by
  intro m
  induction m with
  | zero => simpa using C.h0_zero
  | succ m ih =>
      show C.h0 ((m + 1) • C.σd) = 1
      have h1 := C.hLES m
      have h2 := C.h0ω_vanish m
      have h3 := C.h0_pos ((m + 1) • C.σd)
      omega

/-- From the kept `h0`/linear-system fields, `σ' ⊆ σ` (no section or fibration input). -/
theorem demarkingCore_sigma_prime_subset (C : DemarkingCore X B B' N Div) :
    C.σ' ⊆ C.σ := by
  by_cases hne : C.σ' = C.σ
  · rw [hne]
  · obtain ⟨E, hElin, hEsub⟩ := C.hsecond 1 (by decide) hne
    have hE_eq : E = (1 : ℕ) • C.σd :=
      C.hlinSys_unique ((1 : ℕ) • C.σd) E (demarkingCore_h0_smul_eq_one C 1) hElin
    rw [hE_eq] at hEsub
    rw [C.hsupp_smul 1 (by decide), C.hsupp_σd] at hEsub
    exact hEsub

/-- **`hF'_curve` derived:** every fibre of `π'` is an irreducible curve in `X`. -/
theorem demarkingCore_isCurveX_preimage (C : DemarkingCore X B B' N Div) (b' : B') :
    C.IsCurveX (C.π' ⁻¹' {b'}) := by
  obtain ⟨β, hβ⟩ := demarkingCore_exists_beta C
  have hβinj : Function.Injective β := by
    intro b'₁ b'₂ hbb
    have hb1 : b'₁ ∈ C.π' '' C.σ' := by rw [C.hsec'.1]; exact Set.mem_univ b'₁
    have hb2 : b'₂ ∈ C.π' '' C.σ' := by rw [C.hsec'.1]; exact Set.mem_univ b'₂
    obtain ⟨x₁, hx₁σ', hx₁π⟩ := hb1
    obtain ⟨x₂, hx₂σ', hx₂π⟩ := hb2
    have hx₁σ : x₁ ∈ C.σ := demarkingCore_sigma_prime_subset C hx₁σ'
    have hx₂σ : x₂ ∈ C.σ := demarkingCore_sigma_prime_subset C hx₂σ'
    have hπx : C.π x₁ = C.π x₂ := by
      calc C.π x₁ = β (C.π' x₁) := (hβ x₁).symm
        _ = β b'₁ := by rw [hx₁π]
        _ = β b'₂ := by rw [hbb]
        _ = β (C.π' x₂) := by rw [hx₂π]
        _ = C.π x₂ := hβ x₂
    have hxx : x₁ = x₂ := C.hsec.2 hx₁σ hx₂σ hπx
    calc b'₁ = C.π' x₁ := hx₁π.symm
      _ = C.π' x₂ := by rw [hxx]
      _ = b'₂ := hx₂π
  have hpre : C.π' ⁻¹' ({b'} : Set B') = C.π ⁻¹' ({β b'} : Set B) := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      have hx' : C.π' x = b' := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hx)
      apply Set.mem_preimage.mpr
      apply Set.mem_singleton_iff.mpr
      calc C.π x = β (C.π' x) := (hβ x).symm
        _ = β b' := by rw [hx']
    · intro hx
      have hx' : C.π x = β b' := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hx)
      apply Set.mem_preimage.mpr
      apply Set.mem_singleton_iff.mpr
      apply hβinj
      rw [hβ x, hx']
  rw [hpre]
  exact C.hF_curve (β b')

/-- **`DemarkingCore → DemarkingInput`:** fill all fields, deriving `hπ_surj`, `hrigid`,
and `hF'_curve` from the kept `DemarkingCore` fields. -/
def DemarkingCore.toDemarkingInput (C : DemarkingCore X B B' N Div) :
    DemarkingInput X B B' N Div where
  π := C.π
  π' := C.π'
  σ := C.σ
  σ' := C.σ'
  I := C.I
  A := C.A
  sigCls := C.sigCls
  sigCls' := C.sigCls'
  kB := C.kB
  kB' := C.kB'
  Dnef := C.Dnef
  b := C.b
  hb := C.hb
  hA := C.hA
  hA' := C.hA'
  hDnef_def := C.hDnef_def
  fibreClass := C.fibreClass
  hsigF := C.hsigF
  hkBF' := C.hkBF'
  hnef := C.hnef
  degC := C.degC
  hproj := C.hproj
  IsCurveB := C.IsCurveB
  IsCurveX := C.IsCurveX
  hdeg := C.hdeg
  hπ_surj := demarkingCore_surj C
  hF'_curve := fun b' => demarkingCore_isCurveX_preimage C b'
  hF_curve := C.hF_curve
  hcurve_antisym := C.hcurve_antisym
  himage_point := C.himage_point
  hsec := C.hsec
  hsec' := C.hsec'
  hrigid := fun α hα => demarkingCore_bijective_of_comp C α hα
  h0 := C.h0
  h0ω := C.h0ω
  σd := C.σd
  supp := C.supp
  LinearlyEquivalent := C.LinearlyEquivalent
  h0_zero := C.h0_zero
  hLES := C.hLES
  h0ω_vanish := C.h0ω_vanish
  h0_pos := C.h0_pos
  hlinSys_unique := C.hlinSys_unique
  hsupp_smul := C.hsupp_smul
  hsupp_σd := C.hsupp_σd
  hsecond := C.hsecond

/-- `DemarkingInput` gives `DemarkingCore` by forgetting the three derived fields. -/
def DemarkingCore.ofDemarkingInput (D : DemarkingInput X B B' N Div) :
    DemarkingCore X B B' N Div where
  π := D.π
  π' := D.π'
  σ := D.σ
  σ' := D.σ'
  I := D.I
  A := D.A
  sigCls := D.sigCls
  sigCls' := D.sigCls'
  kB := D.kB
  kB' := D.kB'
  Dnef := D.Dnef
  b := D.b
  fibreClass := D.fibreClass
  degC := D.degC
  IsCurveB := D.IsCurveB
  IsCurveX := D.IsCurveX
  h0 := D.h0
  h0ω := D.h0ω
  σd := D.σd
  supp := D.supp
  LinearlyEquivalent := D.LinearlyEquivalent
  hb := D.hb
  hA := D.hA
  hA' := D.hA'
  hDnef_def := D.hDnef_def
  hsigF := D.hsigF
  hkBF' := D.hkBF'
  hnef := D.hnef
  hproj := D.hproj
  hdeg := D.hdeg
  hF_curve := D.hF_curve
  hcurve_antisym := D.hcurve_antisym
  himage_point := D.himage_point
  hsec := D.hsec
  hsec' := D.hsec'
  h0_zero := D.h0_zero
  hLES := D.hLES
  h0ω_vanish := D.h0ω_vanish
  h0_pos := D.h0_pos
  hlinSys_unique := D.hlinSys_unique
  hsupp_smul := D.hsupp_smul
  hsupp_σd := D.hsupp_σd
  hsecond := D.hsecond

/-- **De-marking theorem from `DemarkingCore`:**
`σ' = σ ∧ ∃ α : B ≃ B', π' = ⇑α ∘ π` without assuming `hπ_surj`, `hrigid`, `hF'_curve`. -/
theorem weierstrass_cy3_demarking_core (C : DemarkingCore X B B' N Div) :
    C.σ' = C.σ ∧ ∃ α : B ≃ B', C.π' = (α : B → B') ∘ C.π :=
  weierstrass_cy3_demarking C.toDemarkingInput

/-- In any `DemarkingInput` model the conclusion `σ' = σ` holds (so `σ' ≠ σ` is
unsatisfiable for the full package). -/
theorem demarkingInput_sigma_eq (D : DemarkingInput X B B' N Div) : D.σ' = D.σ :=
  (weierstrass_cy3_demarking D).1

/-- `σ' ≠ σ` is impossible in any model of `DemarkingInput`. -/
theorem demarkingInput_sigma_ne_impossible (D : DemarkingInput X B B' N Div) :
    ¬ (D.σ' ≠ D.σ) := fun h => h (demarkingInput_sigma_eq D)

end CoreDerivations

/-! ## 2. Concrete satisfiability model (satisfiability, not geometric content) -/

/-- Multiplication on `ℤ` packaged as a bilinear additive pairing `ℤ →+ ℤ →+ ℤ`. -/
def mulPairing : ℤ →+ ℤ →+ ℤ where
  toFun x := {
    toFun := fun y => x * y
    map_zero' := by show x * (0 : ℤ) = 0; exact mul_zero x
    map_add' := by
      intro y z
      show x * (y + z) = x * y + x * z
      exact mul_add x y z }
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    show (0 : ℤ) * y = 0
    exact zero_mul y
  map_add' := by
    intro x₁ x₂
    apply AddMonoidHom.ext
    intro y
    show (x₁ + x₂) * y = x₁ * y + x₂ * y
    exact add_mul x₁ x₂ y

@[simp] theorem mulPairing_apply (x y : ℤ) : mulPairing x y = x * y := rfl

/-- Coordinate projection `Prod.fst` is surjective. -/
theorem prodFst_surjective : Function.Surjective (Prod.fst : ℤ × ℤ → ℤ) :=
  fun b => ⟨(b, (0 : ℤ)), rfl⟩

/-- `Prod.fst` maps `{p | p.2 = z₀}` bijectively onto `ℤ` (for any `z₀`). -/
theorem isSection_prod_fst (z₀ : ℤ) :
    (Prod.fst : ℤ × ℤ → ℤ) '' {p : ℤ × ℤ | p.2 = z₀} = Set.univ ∧
      Set.InjOn (Prod.fst : ℤ × ℤ → ℤ) {p : ℤ × ℤ | p.2 = z₀} := by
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

/-- `Prod.snd` maps `{p | p.1 = z₀}` bijectively onto `ℤ` (for any `z₀`). -/
theorem isSection_prod_snd (z₀ : ℤ) :
    (Prod.snd : ℤ × ℤ → ℤ) '' {p : ℤ × ℤ | p.1 = z₀} = Set.univ ∧
      Set.InjOn (Prod.snd : ℤ × ℤ → ℤ) {p : ℤ × ℤ | p.1 = z₀} := by
  constructor
  · apply Set.eq_univ_of_forall
    intro b
    exact ⟨(z₀, b), rfl, rfl⟩
  · rintro ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy hxy
    have hx' : x1 = z₀ := hx
    have hy' : y1 = z₀ := hy
    have h2 : x2 = y2 := hxy
    subst hx'
    subst hy'
    subst h2
    rfl

/-- `Prod.fst` maps its own preimage fibre `{b}` to `{b}`. -/
theorem image_preimage_fst (b : ℤ) :
    (Prod.fst : ℤ × ℤ → ℤ) '' ((Prod.fst : ℤ × ℤ → ℤ) ⁻¹' ({b} : Set ℤ)) = {b} := by
  apply Set.ext
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := hy
    have hxb : x.1 = b := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hx)
    exact Set.mem_singleton_iff.mpr (hxy.symm.trans hxb)
  · intro hy
    have hyb : y = b := Set.mem_singleton_iff.mp hy
    refine ⟨(b, (0 : ℤ)), Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr rfl), ?_⟩
    exact hyb.symm

/-- `Prod.snd` maps its own preimage fibre `{b}` to `{b}`. -/
theorem image_preimage_snd (b : ℤ) :
    (Prod.snd : ℤ × ℤ → ℤ) '' ((Prod.snd : ℤ × ℤ → ℤ) ⁻¹' ({b} : Set ℤ)) = {b} := by
  apply Set.ext
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := hy
    have hxb : x.2 = b := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hx)
    exact Set.mem_singleton_iff.mpr (hxy.symm.trans hxb)
  · intro hy
    have hyb : y = b := Set.mem_singleton_iff.mp hy
    refine ⟨((0 : ℤ), b), Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr rfl), ?_⟩
    exact hyb.symm

/-- Two-point predicate on `Set ℤ` (true on subsets with at least two distinct points,
false on singletons). Used as `IsCurveB` proxy so that `hdeg`/`himage_point` use the
genuine singleton image `π '' π'⁻¹ {b'} = {b'}`. -/
def isCurveBTwoPoints : Set ℤ → Prop :=
  fun S => ∃ x y : ℤ, x ∈ S ∧ y ∈ S ∧ x ≠ y

/-- Fibres of `Prod.fst` as `IsCurveX` proxy on `Set (ℤ × ℤ)`. -/
def isCurveXFstFibres : Set (ℤ × ℤ) → Prop :=
  fun S => ∃ p : ℤ, S = (Prod.fst : ℤ × ℤ → ℤ) ⁻¹' ({p} : Set ℤ)

/-- Not `isCurveBTwoPoints` for a singleton `{b}`: helper for `hdeg`/`himage_point`. -/
theorem not_isCurveBTwoPoints_singleton (b : ℤ) : ¬ isCurveBTwoPoints ({b} : Set ℤ) := by
  intro h
  obtain ⟨x, y, hx, hy, hxy⟩ := h
  have hxb : x = b := Set.mem_singleton_iff.mp hx
  have hyb : y = b := Set.mem_singleton_iff.mp hy
  exact hxy (hxb.trans hyb.symm)

/-- `hdeg` for `π = π' = Prod.fst` and `IsCurveB = isCurveBTwoPoints` (from singleton image). -/
theorem hdeg_fst_singleton (degC : ℤ → ℤ) :
    ∀ b' : ℤ, isCurveBTwoPoints
      ((Prod.fst : ℤ × ℤ → ℤ) '' ((Prod.fst : ℤ × ℤ → ℤ) ⁻¹' ({b'} : Set ℤ))) →
      3 ≤ degC b' := by
  intro b' hC
  rw [image_preimage_fst b'] at hC
  exact (not_isCurveBTwoPoints_singleton b' hC).elim

/-- `himage_point` for `π = π' = Prod.fst`. -/
theorem himage_point_fst (b' : ℤ) :
    ∃ p : ℤ, (Prod.fst : ℤ × ℤ → ℤ) '' ((Prod.fst : ℤ × ℤ → ℤ) ⁻¹' ({b'} : Set ℤ)) = {p} :=
  ⟨b', image_preimage_fst b'⟩

/-- `hcurve_antisym` for `IsCurveX = isCurveXFstFibres`. -/
theorem hcurve_antisym_fstFibres : ∀ S T : Set (ℤ × ℤ),
    isCurveXFstFibres S → isCurveXFstFibres T → S ⊆ T → S = T := by
  intro S T hS hT hsub
  obtain ⟨p, rfl⟩ := hS
  obtain ⟨q, rfl⟩ := hT
  have hm : ((p, (0 : ℤ)) : ℤ × ℤ) ∈ (Prod.fst : ℤ × ℤ → ℤ) ⁻¹' ({p} : Set ℤ) :=
    Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr rfl)
  have hmT := hsub hm
  have hpq : p = q := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hmT)
  rw [hpq]

/-- **`DemarkingInput` concrete satisfiability model** on `(ℤ × ℤ, ℤ, ℤ, ℤ, ℕ)`.

Satisfiability witness only — not a geometric Weierstrass model. Has `b = 2`,
`I` multiplication on `ℤ`, `A = 1`, `sigCls = 3`, `kB = -1`, `Dnef = 2`, `π = π' = Prod.fst`,
`σ = σ' = {p | p.2 = 0}` (`σ' = σ` is forced by `weierstrass_cy3_demarking`). -/
def demarkingInputModel : DemarkingInput (ℤ × ℤ) ℤ ℤ ℤ ℕ where
  π := Prod.fst
  π' := Prod.fst
  σ := {p : ℤ × ℤ | p.2 = 0}
  σ' := {p : ℤ × ℤ | p.2 = 0}
  I := mulPairing
  A := 1
  sigCls := 3
  sigCls' := 1
  kB := -1
  kB' := 0
  Dnef := 2
  b := 2
  hb := by decide
  hA := by decide
  hA' := by decide
  hDnef_def := by decide
  fibreClass := fun _ : ℤ => (1 : ℤ)
  hsigF := by intro b'; simp
  hkBF' := by intro b'; simp
  hnef := by intro b'; simp
  degC := fun _ : ℤ => (-1 : ℤ)
  hproj := by intro b'; simp
  IsCurveB := isCurveBTwoPoints
  IsCurveX := isCurveXFstFibres
  hdeg := hdeg_fst_singleton _
  hπ_surj := prodFst_surjective
  hF'_curve := fun b' => ⟨b', rfl⟩
  hF_curve := fun p => ⟨p, rfl⟩
  hcurve_antisym := hcurve_antisym_fstFibres
  himage_point := fun b' _ => himage_point_fst b'
  hsec := isSection_prod_fst 0
  hsec' := isSection_prod_fst 0
  hrigid := by
    intro α hα
    have hαid : α = id := funext fun b => hα (b, (0 : ℤ))
    rw [hαid]
    exact Function.bijective_id
  h0 := fun _ : ℕ => (1 : ℕ)
  h0ω := fun _ : ℕ => (0 : ℕ)
  σd := (1 : ℕ)
  supp := fun _ => {p : ℤ × ℤ | p.2 = 0}
  LinearlyEquivalent := fun U V : ℕ => U = V
  h0_zero := rfl
  hLES := by intro m; change (1 : ℕ) ≤ 1 + 0; omega
  h0ω_vanish := by intro m; rfl
  h0_pos := by intro D; exact Nat.le_refl 1
  hlinSys_unique := by intro U V _ hVU; exact hVU
  hsupp_smul := by intro m _; rfl
  hsupp_σd := rfl
  hsecond := by intro m _ hne; exact (hne rfl).elim

/-- `DemarkingInput (ℤ × ℤ) ℤ ℤ ℤ ℕ` is inhabited (satisfiability of the full package). -/
theorem demarkingInputModel_nonempty : Nonempty (DemarkingInput (ℤ × ℤ) ℤ ℤ ℤ ℕ) :=
  ⟨demarkingInputModel⟩

/-- `DemarkingCore` concrete model obtained from `demarkingInputModel`. -/
def demarkingCoreModel : DemarkingCore (ℤ × ℤ) ℤ ℤ ℤ ℕ :=
  DemarkingCore.ofDemarkingInput demarkingInputModel

/-- `DemarkingCore (ℤ × ℤ) ℤ ℤ ℤ ℕ` is inhabited (satisfiability of the core package). -/
theorem demarkingCoreModel_nonempty : Nonempty (DemarkingCore (ℤ × ℤ) ℤ ℤ ℤ ℕ) :=
  ⟨demarkingCoreModel⟩

/-- The main de-marking conclusion holds for the concrete model. -/
theorem demarkingInputModel_demarking :
    demarkingInputModel.σ' = demarkingInputModel.σ ∧
      ∃ α : ℤ ≃ ℤ, demarkingInputModel.π' = (α : ℤ → ℤ) ∘ demarkingInputModel.π :=
  weierstrass_cy3_demarking demarkingInputModel


/-! ## 3. Minimality certificates for the 22 kept `Prop` fields

Each theorem `demarkingCore_minimal_*` exhibits concrete data on fixed types
(`X = ℤ × ℤ`, `B = B' = ℤ`, `N = ℤ`, `Div = ℕ`, `I` multiplication) such that the other
21 `Prop` fields of `DemarkingCore` **all hold** (proved explicitly in the `have` steps)
and the remaining field `P` is **false**. Consequently `P` cannot be dropped from
`DemarkingCore` while retaining `DemarkingCore → DemarkingInput` (since `P` is itself a
field of `DemarkingInput` for those data). Together with `toDemarkingInput` this shows
that the 22-field `Prop` package of `DemarkingCore` is minimal with respect to
`DemarkingInput` on these data fields.
-/

private def mcPi : ℤ × ℤ → ℤ := Prod.fst

private def mcPiP : ℤ × ℤ → ℤ := Prod.snd

private def mcSigma : Set (ℤ × ℤ) := {p : ℤ × ℤ | p.2 = 0}

private def mcSigma1 : Set (ℤ × ℤ) := {p : ℤ × ℤ | p.2 = 1}

private def mcSigmaDiag : Set (ℤ × ℤ) := {p : ℤ × ℤ | p.1 = p.2}

private def mcVert : Set (ℤ × ℤ) := {p : ℤ × ℤ | p.1 = 0}

private def isCurveBEmpty : Set ℤ → Prop := fun S => S = (∅ : Set ℤ)

private def isCurveBZeroEq : Set ℤ → Prop := fun S => S = ({0} : Set ℤ)

private def isCurveXFstNoZero : Set (ℤ × ℤ) → Prop :=
  fun S => ∃ q : ℤ, q ≠ 0 ∧ S = mcPi ⁻¹' ({q} : Set ℤ)

private def isCurveXAll : Set (ℤ × ℤ) → Prop := fun _ => True

private def isCurveXBoth : Set (ℤ × ℤ) → Prop :=
  fun S => (∃ p : ℤ, S = mcPi ⁻¹' ({p} : Set ℤ)) ∨ (∃ q : ℤ, S = mcPiP ⁻¹' ({q} : Set ℤ))

private def isCurveXPrimeFibres : Set (ℤ × ℤ) → Prop :=
  fun S => ∃ p : ℤ, S = mcPiP ⁻¹' ({p} : Set ℤ)

private def h0One : ℕ → ℕ := fun _ => 1

private def h0Two : ℕ → ℕ := fun _ => 2

private def h0wZero : ℕ → ℕ := fun _ => 0

private def h0wFive : ℕ → ℕ := fun _ => 5

private def h0ZeroAway : ℕ → ℕ := fun D : ℕ => if D = 0 then 1 else 0

private def h0Jump : ℕ → ℕ := fun D : ℕ => if D = 0 then 1 else D + 5

private def linEq : ℕ → ℕ → Prop := fun U V => U = V

private def linTrue : ℕ → ℕ → Prop := fun _ _ => True

private def suppSigma : ℕ → Set (ℤ × ℤ) := fun _ => mcSigma

private def suppSigmaDiag : ℕ → Set (ℤ × ℤ) := fun _ => mcSigmaDiag

private def suppUniv : ℕ → Set (ℤ × ℤ) := fun _ => (Set.univ : Set (ℤ × ℤ))

private def suppEmpty : ℕ → Set (ℤ × ℤ) := fun _ => (∅ : Set (ℤ × ℤ))

private def suppOnlyOne : ℕ → Set (ℤ × ℤ) := fun D : ℕ => if D = 1 then mcSigma else ∅

private def suppVert : ℕ → Set (ℤ × ℤ) := fun _ => mcVert

private theorem mem_mcPi (x : ℤ × ℤ) (p : ℤ) :
    x ∈ mcPi ⁻¹' ({p} : Set ℤ) ↔ x.1 = p :=
  Set.mem_preimage.trans Set.mem_singleton_iff

private theorem mem_mcPiP (x : ℤ × ℤ) (q : ℤ) :
    x ∈ mcPiP ⁻¹' ({q} : Set ℤ) ↔ x.2 = q :=
  Set.mem_preimage.trans Set.mem_singleton_iff

private theorem mc_image_fst (c : ℤ) : mcPi '' (mcPi ⁻¹' ({c} : Set ℤ)) = {c} :=
  image_preimage_fst c

private theorem mc_image_snd (c : ℤ) : mcPiP '' (mcPiP ⁻¹' ({c} : Set ℤ)) = {c} :=
  image_preimage_snd c

private theorem mc_image_cross (c : ℤ) : mcPi '' (mcPiP ⁻¹' ({c} : Set ℤ)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro b
  exact ⟨(b, c), Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr rfl), rfl⟩

private theorem mc_hsec_base : mcPi '' mcSigma = Set.univ ∧ Set.InjOn mcPi mcSigma :=
  isSection_prod_fst 0

private theorem mc_hsec_sigma1 : mcPi '' mcSigma1 = Set.univ ∧ Set.InjOn mcPi mcSigma1 :=
  isSection_prod_fst 1

private theorem mc_hsec_vert_snd : mcPiP '' mcVert = Set.univ ∧ Set.InjOn mcPiP mcVert :=
  isSection_prod_snd 0

private theorem mc_hsec_diag_fst :
    mcPi '' mcSigmaDiag = Set.univ ∧ Set.InjOn mcPi mcSigmaDiag := by
  constructor
  · apply Set.eq_univ_of_forall
    intro b
    exact ⟨(b, b), rfl, rfl⟩
  · rintro ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy hxy
    have hx' : x1 = x2 := hx
    have hy' : y1 = y2 := hy
    have h1 : x1 = y1 := hxy
    subst hx'
    subst hy'
    subst h1
    rfl

private theorem mc_hsec_diag_snd :
    mcPiP '' mcSigmaDiag = Set.univ ∧ Set.InjOn mcPiP mcSigmaDiag := by
  constructor
  · apply Set.eq_univ_of_forall
    intro b
    exact ⟨(b, b), rfl, rfl⟩
  · rintro ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy hxy
    have hx' : x1 = x2 := hx
    have hy' : y1 = y2 := hy
    have h2 : x2 = y2 := hxy
    subst hx'
    subst hy'
    subst h2
    rfl

private theorem mc_hcurve_antisym_noZero : ∀ S T : Set (ℤ × ℤ),
    isCurveXFstNoZero S → isCurveXFstNoZero T → S ⊆ T → S = T := by
  intro S T hS hT hsub
  dsimp only [isCurveXFstNoZero] at hS hT
  obtain ⟨p, _hp, hSp⟩ := hS
  obtain ⟨q, _hq, hTq⟩ := hT
  subst hSp
  subst hTq
  have hm : ((p, (0 : ℤ)) : ℤ × ℤ) ∈ mcPi ⁻¹' ({p} : Set ℤ) := (mem_mcPi _ _).mpr rfl
  have hpq : p = q := (mem_mcPi _ _).mp (hsub hm)
  rw [hpq]

private theorem mc_hcurve_antisym_prime : ∀ S T : Set (ℤ × ℤ),
    isCurveXPrimeFibres S → isCurveXPrimeFibres T → S ⊆ T → S = T := by
  intro S T hS hT hsub
  dsimp only [isCurveXPrimeFibres] at hS hT
  obtain ⟨p, hSp⟩ := hS
  obtain ⟨q, hTq⟩ := hT
  subst hSp
  subst hTq
  have hm : (((0 : ℤ), p) : ℤ × ℤ) ∈ mcPiP ⁻¹' ({p} : Set ℤ) := (mem_mcPiP _ _).mpr rfl
  have hpq : p = q := (mem_mcPiP _ _).mp (hsub hm)
  rw [hpq]

private theorem mc_hcurve_antisym_both : ∀ S T : Set (ℤ × ℤ),
    isCurveXBoth S → isCurveXBoth T → S ⊆ T → S = T := by
  intro S T hS hT hsub
  dsimp only [isCurveXBoth] at hS hT
  rcases hS with ⟨p, hSp⟩ | ⟨q, hSq⟩ <;> rcases hT with ⟨r, hTr⟩ | ⟨s, hTs⟩
  · subst hSp
    subst hTr
    have hm : ((p, (0 : ℤ)) : ℤ × ℤ) ∈ mcPi ⁻¹' ({p} : Set ℤ) := (mem_mcPi _ _).mpr rfl
    have hpr : p = r := (mem_mcPi _ _).mp (hsub hm)
    rw [hpr]
  · subst hSp
    subst hTs
    have hm0 : ((p, (0 : ℤ)) : ℤ × ℤ) ∈ mcPi ⁻¹' ({p} : Set ℤ) := (mem_mcPi _ _).mpr rfl
    have hm1 : ((p, (1 : ℤ)) : ℤ × ℤ) ∈ mcPi ⁻¹' ({p} : Set ℤ) := (mem_mcPi _ _).mpr rfl
    have hs0 : (0 : ℤ) = s := (mem_mcPiP _ _).mp (hsub hm0)
    have hs1 : (1 : ℤ) = s := (mem_mcPiP _ _).mp (hsub hm1)
    exact absurd (hs0.trans hs1.symm) (by decide)
  · subst hSq
    subst hTr
    have hm0 : (((0 : ℤ), q) : ℤ × ℤ) ∈ mcPiP ⁻¹' ({q} : Set ℤ) := (mem_mcPiP _ _).mpr rfl
    have hm1 : (((1 : ℤ), q) : ℤ × ℤ) ∈ mcPiP ⁻¹' ({q} : Set ℤ) := (mem_mcPiP _ _).mpr rfl
    have hr0 : (0 : ℤ) = r := (mem_mcPi _ _).mp (hsub hm0)
    have hr1 : (1 : ℤ) = r := (mem_mcPi _ _).mp (hsub hm1)
    exact absurd (hr0.trans hr1.symm) (by decide)
  · subst hSq
    subst hTs
    have hm : (((0 : ℤ), q) : ℤ × ℤ) ∈ mcPiP ⁻¹' ({q} : Set ℤ) := (mem_mcPiP _ _).mpr rfl
    have hqs : q = s := (mem_mcPiP _ _).mp (hsub hm)
    rw [hqs]


/-- Minimality at `hb`: the other 21 `Prop` fields of `DemarkingCore` hold
for the stated concrete data, while `hb` fails. -/
theorem demarkingCore_minimal_hb :
    (((1 : ℤ)) = ((1 : ℤ)) + ((1 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((1 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) ∧
    (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) ∧
    (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) ∧
    (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) ∧
    (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((h0One) (0 : ℕ) = 1) ∧
    (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) ∧
    (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) ∧
    (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) ∧
    (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) ∧
    ((suppSigma) ((0 : ℕ)) = (mcSigma)) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) ∧
    ¬ ((2 : ℤ) ≤ (1 : ℤ)) := by
  have h_1 : (((1 : ℤ)) = ((1 : ℤ)) + ((1 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_2 : (((1 : ℤ)) = ((1 : ℤ)) + ((1 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_3 : (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) := by
    decide
  have h_4 : (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_5 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_6 : (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_7 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_8 : (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro c hC
    rw [mc_image_fst c] at hC
    exact (not_isCurveBTwoPoints_singleton c hC).elim
  have h_9 : (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) := by
    intro p
    exact ⟨p, rfl⟩
  have h_10 : (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) := by
    exact hcurve_antisym_fstFibres
  have h_11 : (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) := by
    intro c _
    exact ⟨c, mc_image_fst c⟩
  have h_12 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_13 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_14 : ((h0One) (0 : ℕ) = 1) := by
    rfl
  have h_15 : (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) := by
    intro _m
    change (1 : ℕ) ≤ 1 + 0
    omega
  have h_16 : (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) := by
    intro _m
    rfl
  have h_17 : (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) := by
    intro _D
    exact Nat.le_refl 1
  have h_18 : (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) := by
    intro _U _V _ hVU
    exact hVU
  have h_19 : (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) := by
    intro _m _
    rfl
  have h_20 : ((suppSigma) ((0 : ℕ)) = (mcSigma)) := by
    rfl
  have h_21 : (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) := by
    intro _m _ hne
    exact (hne rfl).elim
  have h_not : ¬ ((2 : ℤ) ≤ (1 : ℤ)) := by
    decide
  exact ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13, h_14, h_15, h_16, h_17, h_18, h_19, h_20, h_21, h_not⟩

/-- Minimality at `hA`: the other 21 `Prop` fields of `DemarkingCore` hold
for the stated concrete data, while `hA` fails. -/
theorem demarkingCore_minimal_hA :
    ((2 : ℤ) ≤ (2 : ℤ)) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((0 : ℤ)) + ((1 : ℤ))) ∧
    (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) ∧
    (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) ∧
    (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (1 : ℤ))) c) ∧
    (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (1 : ℤ))) c) ∧
    (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) ∧
    (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) ∧
    (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((h0One) (0 : ℕ) = 1) ∧
    (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) ∧
    (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) ∧
    (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) ∧
    (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) ∧
    ((suppSigma) ((0 : ℕ)) = (mcSigma)) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) ∧
    ¬ (((1 : ℤ)) = ((0 : ℤ)) + ((2 : ℤ)) • ((1 : ℤ))) := by
  have h_1 : ((2 : ℤ) ≤ (2 : ℤ)) := by
    decide
  have h_2 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_3 : (((1 : ℤ)) = ((0 : ℤ)) + ((1 : ℤ))) := by
    decide
  have h_4 : (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_5 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_6 : (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_7 : (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (1 : ℤ))) c) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_8 : (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (1 : ℤ))) c) := by
    intro c hC
    rw [mc_image_fst c] at hC
    exact (not_isCurveBTwoPoints_singleton c hC).elim
  have h_9 : (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) := by
    intro p
    exact ⟨p, rfl⟩
  have h_10 : (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) := by
    exact hcurve_antisym_fstFibres
  have h_11 : (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) := by
    intro c _
    exact ⟨c, mc_image_fst c⟩
  have h_12 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_13 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_14 : ((h0One) (0 : ℕ) = 1) := by
    rfl
  have h_15 : (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) := by
    intro _m
    change (1 : ℕ) ≤ 1 + 0
    omega
  have h_16 : (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) := by
    intro _m
    rfl
  have h_17 : (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) := by
    intro _D
    exact Nat.le_refl 1
  have h_18 : (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) := by
    intro _U _V _ hVU
    exact hVU
  have h_19 : (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) := by
    intro _m _
    rfl
  have h_20 : ((suppSigma) ((0 : ℕ)) = (mcSigma)) := by
    rfl
  have h_21 : (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) := by
    intro _m _ hne
    exact (hne rfl).elim
  have h_not : ¬ (((1 : ℤ)) = ((0 : ℤ)) + ((2 : ℤ)) • ((1 : ℤ))) := by
    decide
  exact ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13, h_14, h_15, h_16, h_17, h_18, h_19, h_20, h_21, h_not⟩

/-- Minimality at `hA'`: the other 21 `Prop` fields of `DemarkingCore` hold
for the stated concrete data, while `hA'` fails. -/
theorem demarkingCore_minimal_hA_prime :
    ((2 : ℤ) ≤ (2 : ℤ)) ∧
    (((5 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((2 : ℤ))) ∧
    (((3 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ))) ∧
    (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) ∧
    (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((3 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) ∧
    (∀ c : ℤ, (mulPairing) ((2 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (2 : ℤ))) c) ∧
    (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (2 : ℤ))) c) ∧
    (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) ∧
    (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) ∧
    (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((h0One) (0 : ℕ) = 1) ∧
    (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) ∧
    (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) ∧
    (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) ∧
    (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) ∧
    ((suppSigma) ((0 : ℕ)) = (mcSigma)) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) ∧
    ¬ (((5 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
  have h_1 : ((2 : ℤ) ≤ (2 : ℤ)) := by
    decide
  have h_2 : (((5 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((2 : ℤ))) := by
    decide
  have h_3 : (((3 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ))) := by
    decide
  have h_4 : (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_5 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_6 : (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((3 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_7 : (∀ c : ℤ, (mulPairing) ((2 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (2 : ℤ))) c) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_8 : (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (2 : ℤ))) c) := by
    intro c hC
    rw [mc_image_fst c] at hC
    exact (not_isCurveBTwoPoints_singleton c hC).elim
  have h_9 : (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) := by
    intro p
    exact ⟨p, rfl⟩
  have h_10 : (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) := by
    exact hcurve_antisym_fstFibres
  have h_11 : (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) := by
    intro c _
    exact ⟨c, mc_image_fst c⟩
  have h_12 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_13 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_14 : ((h0One) (0 : ℕ) = 1) := by
    rfl
  have h_15 : (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) := by
    intro _m
    change (1 : ℕ) ≤ 1 + 0
    omega
  have h_16 : (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) := by
    intro _m
    rfl
  have h_17 : (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) := by
    intro _D
    exact Nat.le_refl 1
  have h_18 : (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) := by
    intro _U _V _ hVU
    exact hVU
  have h_19 : (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) := by
    intro _m _
    rfl
  have h_20 : ((suppSigma) ((0 : ℕ)) = (mcSigma)) := by
    rfl
  have h_21 : (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) := by
    intro _m _ hne
    exact (hne rfl).elim
  have h_not : ¬ (((5 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  exact ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13, h_14, h_15, h_16, h_17, h_18, h_19, h_20, h_21, h_not⟩

/-- Minimality at `hDnef_def`: the other 21 `Prop` fields of `DemarkingCore` hold
for the stated concrete data, while `hDnef_def` fails. -/
theorem demarkingCore_minimal_hDnef_def :
    ((2 : ℤ) ≤ (2 : ℤ)) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) ∧
    (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((2 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) ∧
    (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) ∧
    (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((h0One) (0 : ℕ) = 1) ∧
    (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) ∧
    (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) ∧
    (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) ∧
    (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) ∧
    ((suppSigma) ((0 : ℕ)) = (mcSigma)) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) ∧
    ¬ (((2 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) := by
  have h_1 : ((2 : ℤ) ≤ (2 : ℤ)) := by
    decide
  have h_2 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_3 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_4 : (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_5 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_6 : (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((2 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_7 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_8 : (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro c hC
    rw [mc_image_fst c] at hC
    exact (not_isCurveBTwoPoints_singleton c hC).elim
  have h_9 : (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) := by
    intro p
    exact ⟨p, rfl⟩
  have h_10 : (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) := by
    exact hcurve_antisym_fstFibres
  have h_11 : (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) := by
    intro c _
    exact ⟨c, mc_image_fst c⟩
  have h_12 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_13 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_14 : ((h0One) (0 : ℕ) = 1) := by
    rfl
  have h_15 : (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) := by
    intro _m
    change (1 : ℕ) ≤ 1 + 0
    omega
  have h_16 : (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) := by
    intro _m
    rfl
  have h_17 : (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) := by
    intro _D
    exact Nat.le_refl 1
  have h_18 : (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) := by
    intro _U _V _ hVU
    exact hVU
  have h_19 : (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) := by
    intro _m _
    rfl
  have h_20 : ((suppSigma) ((0 : ℕ)) = (mcSigma)) := by
    rfl
  have h_21 : (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) := by
    intro _m _ hne
    exact (hne rfl).elim
  have h_not : ¬ (((2 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) := by
    decide
  exact ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13, h_14, h_15, h_16, h_17, h_18, h_19, h_20, h_21, h_not⟩

/-- Minimality at `hsigF`: the other 21 `Prop` fields of `DemarkingCore` hold
for the stated concrete data, while `hsigF` fails. -/
theorem demarkingCore_minimal_hsigF :
    ((2 : ℤ) ≤ (2 : ℤ)) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (2 : ℤ))) c) = (0 : ℤ)) ∧
    (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (2 : ℤ))) c)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (2 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) ∧
    (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) ∧
    (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((h0One) (0 : ℕ) = 1) ∧
    (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) ∧
    (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) ∧
    (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) ∧
    (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) ∧
    ((suppSigma) ((0 : ℕ)) = (mcSigma)) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) ∧
    ¬ (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (2 : ℤ))) c) = (1 : ℤ)) := by
  have h_1 : ((2 : ℤ) ≤ (2 : ℤ)) := by
    decide
  have h_2 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_3 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_4 : (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) := by
    decide
  have h_5 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (2 : ℤ))) c) = (0 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_6 : (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (2 : ℤ))) c)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_7 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (2 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_8 : (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro c hC
    rw [mc_image_fst c] at hC
    exact (not_isCurveBTwoPoints_singleton c hC).elim
  have h_9 : (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) := by
    intro p
    exact ⟨p, rfl⟩
  have h_10 : (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) := by
    exact hcurve_antisym_fstFibres
  have h_11 : (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) := by
    intro c _
    exact ⟨c, mc_image_fst c⟩
  have h_12 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_13 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_14 : ((h0One) (0 : ℕ) = 1) := by
    rfl
  have h_15 : (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) := by
    intro _m
    change (1 : ℕ) ≤ 1 + 0
    omega
  have h_16 : (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) := by
    intro _m
    rfl
  have h_17 : (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) := by
    intro _D
    exact Nat.le_refl 1
  have h_18 : (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) := by
    intro _U _V _ hVU
    exact hVU
  have h_19 : (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) := by
    intro _m _
    rfl
  have h_20 : ((suppSigma) ((0 : ℕ)) = (mcSigma)) := by
    rfl
  have h_21 : (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) := by
    intro _m _ hne
    exact (hne rfl).elim
  have h_not : ¬ (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (2 : ℤ))) c) = (1 : ℤ)) := by
    intro hall
    exact absurd (hall 0) (by decide)
  exact ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13, h_14, h_15, h_16, h_17, h_18, h_19, h_20, h_21, h_not⟩

/-- Minimality at `hkBF'`: the other 21 `Prop` fields of `DemarkingCore` hold
for the stated concrete data, while `hkBF'` fails. -/
theorem demarkingCore_minimal_hkBF_prime :
    ((2 : ℤ) ≤ (2 : ℤ)) ∧
    (((3 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((1 : ℤ))) ∧
    (((3 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((1 : ℤ))) ∧
    (((2 : ℤ)) = ((1 : ℤ)) + ((1 : ℤ))) ∧
    (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) ∧
    (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((2 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) ∧
    (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (1 : ℤ))) c) ∧
    (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (1 : ℤ))) c) ∧
    (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) ∧
    (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) ∧
    (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((h0One) (0 : ℕ) = 1) ∧
    (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) ∧
    (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) ∧
    (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) ∧
    (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) ∧
    ((suppSigma) ((0 : ℕ)) = (mcSigma)) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) ∧
    ¬ (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) := by
  have h_1 : ((2 : ℤ) ≤ (2 : ℤ)) := by
    decide
  have h_2 : (((3 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((1 : ℤ))) := by
    decide
  have h_3 : (((3 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((1 : ℤ))) := by
    decide
  have h_4 : (((2 : ℤ)) = ((1 : ℤ)) + ((1 : ℤ))) := by
    decide
  have h_5 : (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_6 : (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((2 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_7 : (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (1 : ℤ))) c) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_8 : (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (1 : ℤ))) c) := by
    intro c hC
    rw [mc_image_fst c] at hC
    exact (not_isCurveBTwoPoints_singleton c hC).elim
  have h_9 : (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) := by
    intro p
    exact ⟨p, rfl⟩
  have h_10 : (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) := by
    exact hcurve_antisym_fstFibres
  have h_11 : (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) := by
    intro c _
    exact ⟨c, mc_image_fst c⟩
  have h_12 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_13 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_14 : ((h0One) (0 : ℕ) = 1) := by
    rfl
  have h_15 : (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) := by
    intro _m
    change (1 : ℕ) ≤ 1 + 0
    omega
  have h_16 : (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) := by
    intro _m
    rfl
  have h_17 : (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) := by
    intro _D
    exact Nat.le_refl 1
  have h_18 : (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) := by
    intro _U _V _ hVU
    exact hVU
  have h_19 : (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) := by
    intro _m _
    rfl
  have h_20 : ((suppSigma) ((0 : ℕ)) = (mcSigma)) := by
    rfl
  have h_21 : (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) := by
    intro _m _ hne
    exact (hne rfl).elim
  have h_not : ¬ (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) := by
    intro hall
    exact absurd (hall 0) (by decide)
  exact ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13, h_14, h_15, h_16, h_17, h_18, h_19, h_20, h_21, h_not⟩

/-- Minimality at `hnef`: the other 21 `Prop` fields of `DemarkingCore` hold
for the stated concrete data, while `hnef` fails. -/
theorem demarkingCore_minimal_hnef :
    ((2 : ℤ) ≤ (2 : ℤ)) ∧
    (((1 : ℤ)) = ((-3 : ℤ)) + ((2 : ℤ)) • ((2 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((-1 : ℤ)) = ((-3 : ℤ)) + ((2 : ℤ))) ∧
    (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) ∧
    (∀ c : ℤ, (mulPairing) ((2 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (2 : ℤ))) c) ∧
    (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (2 : ℤ))) c) ∧
    (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) ∧
    (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) ∧
    (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((h0One) (0 : ℕ) = 1) ∧
    (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) ∧
    (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) ∧
    (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) ∧
    (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) ∧
    ((suppSigma) ((0 : ℕ)) = (mcSigma)) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) ∧
    ¬ (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((-1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) := by
  have h_1 : ((2 : ℤ) ≤ (2 : ℤ)) := by
    decide
  have h_2 : (((1 : ℤ)) = ((-3 : ℤ)) + ((2 : ℤ)) • ((2 : ℤ))) := by
    decide
  have h_3 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_4 : (((-1 : ℤ)) = ((-3 : ℤ)) + ((2 : ℤ))) := by
    decide
  have h_5 : (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_6 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_7 : (∀ c : ℤ, (mulPairing) ((2 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (2 : ℤ))) c) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_8 : (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (2 : ℤ))) c) := by
    intro c hC
    rw [mc_image_fst c] at hC
    exact (not_isCurveBTwoPoints_singleton c hC).elim
  have h_9 : (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) := by
    intro p
    exact ⟨p, rfl⟩
  have h_10 : (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) := by
    exact hcurve_antisym_fstFibres
  have h_11 : (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) := by
    intro c _
    exact ⟨c, mc_image_fst c⟩
  have h_12 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_13 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_14 : ((h0One) (0 : ℕ) = 1) := by
    rfl
  have h_15 : (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) := by
    intro _m
    change (1 : ℕ) ≤ 1 + 0
    omega
  have h_16 : (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) := by
    intro _m
    rfl
  have h_17 : (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) := by
    intro _D
    exact Nat.le_refl 1
  have h_18 : (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) := by
    intro _U _V _ hVU
    exact hVU
  have h_19 : (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) := by
    intro _m _
    rfl
  have h_20 : ((suppSigma) ((0 : ℕ)) = (mcSigma)) := by
    rfl
  have h_21 : (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) := by
    intro _m _ hne
    exact (hne rfl).elim
  have h_not : ¬ (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((-1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) := by
    intro hall
    exact absurd (hall 0) (by decide)
  exact ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13, h_14, h_15, h_16, h_17, h_18, h_19, h_20, h_21, h_not⟩

/-- Minimality at `hproj`: the other 21 `Prop` fields of `DemarkingCore` hold
for the stated concrete data, while `hproj` fails. -/
theorem demarkingCore_minimal_hproj :
    ((2 : ℤ) ≤ (2 : ℤ)) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) ∧
    (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) ∧
    (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) ∧
    (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (5 : ℤ))) c) ∧
    (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) ∧
    (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) ∧
    (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((h0One) (0 : ℕ) = 1) ∧
    (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) ∧
    (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) ∧
    (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) ∧
    (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) ∧
    ((suppSigma) ((0 : ℕ)) = (mcSigma)) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) ∧
    ¬ (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (5 : ℤ))) c) := by
  have h_1 : ((2 : ℤ) ≤ (2 : ℤ)) := by
    decide
  have h_2 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_3 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_4 : (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) := by
    decide
  have h_5 : (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_6 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_7 : (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_8 : (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (5 : ℤ))) c) := by
    intro c hC
    rw [mc_image_fst c] at hC
    exact (not_isCurveBTwoPoints_singleton c hC).elim
  have h_9 : (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) := by
    intro p
    exact ⟨p, rfl⟩
  have h_10 : (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) := by
    exact hcurve_antisym_fstFibres
  have h_11 : (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) := by
    intro c _
    exact ⟨c, mc_image_fst c⟩
  have h_12 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_13 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_14 : ((h0One) (0 : ℕ) = 1) := by
    rfl
  have h_15 : (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) := by
    intro _m
    change (1 : ℕ) ≤ 1 + 0
    omega
  have h_16 : (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) := by
    intro _m
    rfl
  have h_17 : (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) := by
    intro _D
    exact Nat.le_refl 1
  have h_18 : (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) := by
    intro _U _V _ hVU
    exact hVU
  have h_19 : (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) := by
    intro _m _
    rfl
  have h_20 : ((suppSigma) ((0 : ℕ)) = (mcSigma)) := by
    rfl
  have h_21 : (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) := by
    intro _m _ hne
    exact (hne rfl).elim
  have h_not : ¬ (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (5 : ℤ))) c) := by
    intro hall
    exact absurd (hall 0) (by decide)
  exact ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13, h_14, h_15, h_16, h_17, h_18, h_19, h_20, h_21, h_not⟩

/-- Minimality at `hdeg`: the other 21 `Prop` fields of `DemarkingCore` hold
for the stated concrete data, while `hdeg` fails. -/
theorem demarkingCore_minimal_hdeg :
    ((2 : ℤ) ≤ (2 : ℤ)) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) ∧
    (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) ∧
    (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) ∧
    (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) ∧
    (∀ c : ℤ, ¬ (isCurveBZeroEq) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((h0One) (0 : ℕ) = 1) ∧
    (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) ∧
    (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) ∧
    (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) ∧
    (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) ∧
    ((suppSigma) ((0 : ℕ)) = (mcSigma)) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) ∧
    ¬ (∀ c : ℤ, (isCurveBZeroEq) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) := by
  have h_1 : ((2 : ℤ) ≤ (2 : ℤ)) := by
    decide
  have h_2 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_3 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_4 : (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) := by
    decide
  have h_5 : (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_6 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_7 : (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_8 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_9 : (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) := by
    intro p
    exact ⟨p, rfl⟩
  have h_10 : (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) := by
    exact hcurve_antisym_fstFibres
  have h_11 : (∀ c : ℤ, ¬ (isCurveBZeroEq) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) := by
    intro c _
    exact ⟨c, mc_image_fst c⟩
  have h_12 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_13 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_14 : ((h0One) (0 : ℕ) = 1) := by
    rfl
  have h_15 : (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) := by
    intro _m
    change (1 : ℕ) ≤ 1 + 0
    omega
  have h_16 : (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) := by
    intro _m
    rfl
  have h_17 : (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) := by
    intro _D
    exact Nat.le_refl 1
  have h_18 : (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) := by
    intro _U _V _ hVU
    exact hVU
  have h_19 : (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) := by
    intro _m _
    rfl
  have h_20 : ((suppSigma) ((0 : ℕ)) = (mcSigma)) := by
    rfl
  have h_21 : (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) := by
    intro _m _ hne
    exact (hne rfl).elim
  have h_not : ¬ (∀ c : ℤ, (isCurveBZeroEq) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro hall
    have h0c : isCurveBZeroEq (mcPi '' (mcPi ⁻¹' {(0 : ℤ)})) := by
      show mcPi '' (mcPi ⁻¹' {(0 : ℤ)}) = {(0 : ℤ)}
      exact mc_image_fst 0
    have hbad := hall 0 h0c
    have h30 : (3 : ℤ) ≤ (0 : ℤ) := hbad
    omega
  exact ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13, h_14, h_15, h_16, h_17, h_18, h_19, h_20, h_21, h_not⟩

/-- Minimality at `hF_curve`: the other 21 `Prop` fields of `DemarkingCore` hold
for the stated concrete data, while `hF_curve` fails. -/
theorem demarkingCore_minimal_hF_curve :
    ((2 : ℤ) ≤ (2 : ℤ)) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) ∧
    (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) ∧
    (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ S T : Set (ℤ × ℤ), (isCurveXFstNoZero) S → (isCurveXFstNoZero) T → S ⊆ T → S = T) ∧
    (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((h0One) (0 : ℕ) = 1) ∧
    (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) ∧
    (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) ∧
    (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) ∧
    (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) ∧
    ((suppSigma) ((0 : ℕ)) = (mcSigma)) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) ∧
    ¬ (∀ p : ℤ, (isCurveXFstNoZero) ((mcPi) ⁻¹' {p})) := by
  have h_1 : ((2 : ℤ) ≤ (2 : ℤ)) := by
    decide
  have h_2 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_3 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_4 : (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) := by
    decide
  have h_5 : (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_6 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_7 : (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_8 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_9 : (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro c hC
    rw [mc_image_fst c] at hC
    exact (not_isCurveBTwoPoints_singleton c hC).elim
  have h_10 : (∀ S T : Set (ℤ × ℤ), (isCurveXFstNoZero) S → (isCurveXFstNoZero) T → S ⊆ T → S = T) := by
    exact mc_hcurve_antisym_noZero
  have h_11 : (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) := by
    intro c _
    exact ⟨c, mc_image_fst c⟩
  have h_12 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_13 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_14 : ((h0One) (0 : ℕ) = 1) := by
    rfl
  have h_15 : (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) := by
    intro _m
    change (1 : ℕ) ≤ 1 + 0
    omega
  have h_16 : (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) := by
    intro _m
    rfl
  have h_17 : (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) := by
    intro _D
    exact Nat.le_refl 1
  have h_18 : (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) := by
    intro _U _V _ hVU
    exact hVU
  have h_19 : (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) := by
    intro _m _
    rfl
  have h_20 : ((suppSigma) ((0 : ℕ)) = (mcSigma)) := by
    rfl
  have h_21 : (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) := by
    intro _m _ hne
    exact (hne rfl).elim
  have h_not : ¬ (∀ p : ℤ, (isCurveXFstNoZero) ((mcPi) ⁻¹' {p})) := by
    intro hall
    have h0 := hall 0
    dsimp only [isCurveXFstNoZero] at h0
    obtain ⟨q, hq, heq⟩ := h0
    have hm : ((0, (0 : ℤ)) : ℤ × ℤ) ∈ mcPi ⁻¹' ({(0 : ℤ)} : Set ℤ) := (mem_mcPi _ _).mpr rfl
    rw [heq] at hm
    have h0q : (0 : ℤ) = q := (mem_mcPi _ _).mp hm
    exact hq h0q.symm
  exact ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13, h_14, h_15, h_16, h_17, h_18, h_19, h_20, h_21, h_not⟩

/-- Minimality at `hcurve_antisym`: the other 21 `Prop` fields of `DemarkingCore` hold
for the stated concrete data, while `hcurve_antisym` fails. -/
theorem demarkingCore_minimal_hcurve_antisym :
    ((2 : ℤ) ≤ (2 : ℤ)) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) ∧
    (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) ∧
    (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ p : ℤ, (isCurveXAll) ((mcPi) ⁻¹' {p})) ∧
    (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((h0One) (0 : ℕ) = 1) ∧
    (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) ∧
    (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) ∧
    (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) ∧
    (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) ∧
    ((suppSigma) ((0 : ℕ)) = (mcSigma)) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) ∧
    ¬ (∀ S T : Set (ℤ × ℤ), (isCurveXAll) S → (isCurveXAll) T → S ⊆ T → S = T) := by
  have h_1 : ((2 : ℤ) ≤ (2 : ℤ)) := by
    decide
  have h_2 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_3 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_4 : (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) := by
    decide
  have h_5 : (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_6 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_7 : (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_8 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_9 : (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro c hC
    rw [mc_image_fst c] at hC
    exact (not_isCurveBTwoPoints_singleton c hC).elim
  have h_10 : (∀ p : ℤ, (isCurveXAll) ((mcPi) ⁻¹' {p})) := by
    intro _p
    exact True.intro
  have h_11 : (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) := by
    intro c _
    exact ⟨c, mc_image_fst c⟩
  have h_12 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_13 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_14 : ((h0One) (0 : ℕ) = 1) := by
    rfl
  have h_15 : (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) := by
    intro _m
    change (1 : ℕ) ≤ 1 + 0
    omega
  have h_16 : (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) := by
    intro _m
    rfl
  have h_17 : (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) := by
    intro _D
    exact Nat.le_refl 1
  have h_18 : (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) := by
    intro _U _V _ hVU
    exact hVU
  have h_19 : (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) := by
    intro _m _
    rfl
  have h_20 : ((suppSigma) ((0 : ℕ)) = (mcSigma)) := by
    rfl
  have h_21 : (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) := by
    intro _m _ hne
    exact (hne rfl).elim
  have h_not : ¬ (∀ S T : Set (ℤ × ℤ), (isCurveXAll) S → (isCurveXAll) T → S ⊆ T → S = T) := by
    intro hall
    have h := hall (∅ : Set (ℤ × ℤ)) (Set.univ : Set (ℤ × ℤ)) True.intro True.intro (by intro _x hx; simp at hx)
    have hm : ((0, (0 : ℤ)) : ℤ × ℤ) ∈ (Set.univ : Set (ℤ × ℤ)) := Set.mem_univ _
    rw [← h] at hm
    simp at hm
  exact ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13, h_14, h_15, h_16, h_17, h_18, h_19, h_20, h_21, h_not⟩

/-- Minimality at `himage_point`: the other 21 `Prop` fields of `DemarkingCore` hold
for the stated concrete data, while `himage_point` fails. -/
theorem demarkingCore_minimal_himage_point :
    ((2 : ℤ) ≤ (2 : ℤ)) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) ∧
    (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) ∧
    (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ c : ℤ, (isCurveBEmpty) ((mcPi) '' ((mcPiP) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ p : ℤ, (isCurveXBoth) ((mcPi) ⁻¹' {p})) ∧
    (∀ S T : Set (ℤ × ℤ), (isCurveXBoth) S → (isCurveXBoth) T → S ⊆ T → S = T) ∧
    ((mcPi) '' (mcSigmaDiag) = Set.univ ∧ Set.InjOn (mcPi) (mcSigmaDiag)) ∧
    ((mcPiP) '' (mcSigmaDiag) = Set.univ ∧ Set.InjOn (mcPiP) (mcSigmaDiag)) ∧
    ((h0One) (0 : ℕ) = 1) ∧
    (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) ∧
    (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) ∧
    (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) ∧
    (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigmaDiag) (m • ((0 : ℕ))) = (suppSigmaDiag) ((0 : ℕ))) ∧
    ((suppSigmaDiag) ((0 : ℕ)) = (mcSigmaDiag)) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigmaDiag) ≠ (mcSigmaDiag) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigmaDiag) ⊆ (suppSigmaDiag) E) ∧
    ¬ (∀ c : ℤ, ¬ (isCurveBEmpty) ((mcPi) '' ((mcPiP) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPiP) ⁻¹' {c}) = {p}) := by
  have h_1 : ((2 : ℤ) ≤ (2 : ℤ)) := by
    decide
  have h_2 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_3 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_4 : (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) := by
    decide
  have h_5 : (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_6 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_7 : (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_8 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_9 : (∀ c : ℤ, (isCurveBEmpty) ((mcPi) '' ((mcPiP) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro c hC
    have he : mcPi '' (mcPiP ⁻¹' {c}) = (∅ : Set ℤ) := hC
    have hm : c ∈ mcPi '' (mcPiP ⁻¹' {c}) := by
      rw [mc_image_cross c]
      exact Set.mem_univ c
    rw [he] at hm
    simp at hm
  have h_10 : (∀ p : ℤ, (isCurveXBoth) ((mcPi) ⁻¹' {p})) := by
    intro _p
    dsimp only [isCurveXBoth]
    exact Or.inl ⟨_p, rfl⟩
  have h_11 : (∀ S T : Set (ℤ × ℤ), (isCurveXBoth) S → (isCurveXBoth) T → S ⊆ T → S = T) := by
    exact mc_hcurve_antisym_both
  have h_12 : ((mcPi) '' (mcSigmaDiag) = Set.univ ∧ Set.InjOn (mcPi) (mcSigmaDiag)) := by
    exact mc_hsec_diag_fst
  have h_13 : ((mcPiP) '' (mcSigmaDiag) = Set.univ ∧ Set.InjOn (mcPiP) (mcSigmaDiag)) := by
    exact mc_hsec_diag_snd
  have h_14 : ((h0One) (0 : ℕ) = 1) := by
    rfl
  have h_15 : (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) := by
    intro _m
    change (1 : ℕ) ≤ 1 + 0
    omega
  have h_16 : (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) := by
    intro _m
    rfl
  have h_17 : (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) := by
    intro _D
    exact Nat.le_refl 1
  have h_18 : (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) := by
    intro _U _V _ hVU
    exact hVU
  have h_19 : (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigmaDiag) (m • ((0 : ℕ))) = (suppSigmaDiag) ((0 : ℕ))) := by
    intro _m _
    rfl
  have h_20 : ((suppSigmaDiag) ((0 : ℕ)) = (mcSigmaDiag)) := by
    rfl
  have h_21 : (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigmaDiag) ≠ (mcSigmaDiag) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigmaDiag) ⊆ (suppSigmaDiag) E) := by
    intro _m _ hne
    exact (hne rfl).elim
  have h_not : ¬ (∀ c : ℤ, ¬ (isCurveBEmpty) ((mcPi) '' ((mcPiP) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPiP) ⁻¹' {c}) = {p}) := by
    intro hall
    have hnot : ¬ isCurveBEmpty (mcPi '' (mcPiP ⁻¹' {(0 : ℤ)})) := by
      intro he
      have he' : mcPi '' (mcPiP ⁻¹' {(0 : ℤ)}) = (∅ : Set ℤ) := he
      rw [mc_image_cross 0] at he'
      have hm : (0 : ℤ) ∈ (∅ : Set ℤ) := by
        rw [← he']
        exact Set.mem_univ 0
      simp at hm
    obtain ⟨p, hp⟩ := hall 0 hnot
    rw [mc_image_cross 0] at hp
    have hm0 : (0 : ℤ) ∈ ({p} : Set ℤ) := by
      rw [← hp]
      exact Set.mem_univ 0
    have hm1 : (1 : ℤ) ∈ ({p} : Set ℤ) := by
      rw [← hp]
      exact Set.mem_univ 1
    have e0 : (0 : ℤ) = p := Set.mem_singleton_iff.mp hm0
    have e1 : (1 : ℤ) = p := Set.mem_singleton_iff.mp hm1
    omega
  exact ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13, h_14, h_15, h_16, h_17, h_18, h_19, h_20, h_21, h_not⟩

/-- Minimality at `hsec`: the other 21 `Prop` fields of `DemarkingCore` hold
for the stated concrete data, while `hsec` fails. -/
theorem demarkingCore_minimal_hsec :
    ((2 : ℤ) ≤ (2 : ℤ)) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) ∧
    (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) ∧
    (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) ∧
    (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) ∧
    (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((h0One) (0 : ℕ) = 1) ∧
    (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) ∧
    (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) ∧
    (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) ∧
    (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (suppUniv) (m • ((0 : ℕ))) = (suppUniv) ((0 : ℕ))) ∧
    ((suppUniv) ((0 : ℕ)) = ((Set.univ : Set (ℤ × ℤ)))) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ ((Set.univ : Set (ℤ × ℤ))) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppUniv) E) ∧
    ¬ ((mcPi) '' ((Set.univ : Set (ℤ × ℤ))) = Set.univ ∧ Set.InjOn (mcPi) ((Set.univ : Set (ℤ × ℤ)))) := by
  have h_1 : ((2 : ℤ) ≤ (2 : ℤ)) := by
    decide
  have h_2 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_3 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_4 : (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) := by
    decide
  have h_5 : (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_6 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_7 : (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_8 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_9 : (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro c hC
    rw [mc_image_fst c] at hC
    exact (not_isCurveBTwoPoints_singleton c hC).elim
  have h_10 : (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) := by
    intro p
    exact ⟨p, rfl⟩
  have h_11 : (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) := by
    exact hcurve_antisym_fstFibres
  have h_12 : (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) := by
    intro c _
    exact ⟨c, mc_image_fst c⟩
  have h_13 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_14 : ((h0One) (0 : ℕ) = 1) := by
    rfl
  have h_15 : (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) := by
    intro _m
    change (1 : ℕ) ≤ 1 + 0
    omega
  have h_16 : (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) := by
    intro _m
    rfl
  have h_17 : (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) := by
    intro _D
    exact Nat.le_refl 1
  have h_18 : (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) := by
    intro _U _V _ hVU
    exact hVU
  have h_19 : (∀ m : ℕ, (1 : ℕ) ≤ m → (suppUniv) (m • ((0 : ℕ))) = (suppUniv) ((0 : ℕ))) := by
    intro _m _
    rfl
  have h_20 : ((suppUniv) ((0 : ℕ)) = ((Set.univ : Set (ℤ × ℤ)))) := by
    rfl
  have h_21 : (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ ((Set.univ : Set (ℤ × ℤ))) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppUniv) E) := by
    intro m _ _
    exact ⟨m • (0 : ℕ), rfl, by intro _x _hx; exact Set.mem_univ _⟩
  have h_not : ¬ ((mcPi) '' ((Set.univ : Set (ℤ × ℤ))) = Set.univ ∧ Set.InjOn (mcPi) ((Set.univ : Set (ℤ × ℤ)))) := by
    intro h
    have h01 : ((0, (0 : ℤ)) : ℤ × ℤ) = (0, (1 : ℤ)) :=
      h.2 (Set.mem_univ _) (Set.mem_univ _) rfl
    simp at h01
  exact ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13, h_14, h_15, h_16, h_17, h_18, h_19, h_20, h_21, h_not⟩

/-- Minimality at `hsec'`: the other 21 `Prop` fields of `DemarkingCore` hold
for the stated concrete data, while `hsec'` fails. -/
theorem demarkingCore_minimal_hsec_prime :
    ((2 : ℤ) ≤ (2 : ℤ)) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) ∧
    (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) ∧
    (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ c : ℤ, (isCurveBTwoPoints) ((mcPiP) '' ((mcPiP) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ p : ℤ, (isCurveXPrimeFibres) ((mcPiP) ⁻¹' {p})) ∧
    (∀ S T : Set (ℤ × ℤ), (isCurveXPrimeFibres) S → (isCurveXPrimeFibres) T → S ⊆ T → S = T) ∧
    (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPiP) '' ((mcPiP) ⁻¹' {c})) → ∃ p : ℤ, (mcPiP) '' ((mcPiP) ⁻¹' {c}) = {p}) ∧
    ((mcPiP) '' (mcVert) = Set.univ ∧ Set.InjOn (mcPiP) (mcVert)) ∧
    ((h0One) (0 : ℕ) = 1) ∧
    (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) ∧
    (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) ∧
    (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) ∧
    (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (suppVert) (m • ((0 : ℕ))) = (suppVert) ((0 : ℕ))) ∧
    ((suppVert) ((0 : ℕ)) = (mcVert)) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → ((∅ : Set (ℤ × ℤ))) ≠ (mcVert) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ ((∅ : Set (ℤ × ℤ))) ⊆ (suppVert) E) ∧
    ¬ ((mcPiP) '' ((∅ : Set (ℤ × ℤ))) = Set.univ ∧ Set.InjOn (mcPiP) ((∅ : Set (ℤ × ℤ)))) := by
  have h_1 : ((2 : ℤ) ≤ (2 : ℤ)) := by
    decide
  have h_2 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_3 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_4 : (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) := by
    decide
  have h_5 : (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_6 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_7 : (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_8 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_9 : (∀ c : ℤ, (isCurveBTwoPoints) ((mcPiP) '' ((mcPiP) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro c hC
    rw [mc_image_snd c] at hC
    exact (not_isCurveBTwoPoints_singleton c hC).elim
  have h_10 : (∀ p : ℤ, (isCurveXPrimeFibres) ((mcPiP) ⁻¹' {p})) := by
    intro p
    exact ⟨p, rfl⟩
  have h_11 : (∀ S T : Set (ℤ × ℤ), (isCurveXPrimeFibres) S → (isCurveXPrimeFibres) T → S ⊆ T → S = T) := by
    exact mc_hcurve_antisym_prime
  have h_12 : (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPiP) '' ((mcPiP) ⁻¹' {c})) → ∃ p : ℤ, (mcPiP) '' ((mcPiP) ⁻¹' {c}) = {p}) := by
    intro c _
    exact ⟨c, mc_image_snd c⟩
  have h_13 : ((mcPiP) '' (mcVert) = Set.univ ∧ Set.InjOn (mcPiP) (mcVert)) := by
    exact mc_hsec_vert_snd
  have h_14 : ((h0One) (0 : ℕ) = 1) := by
    rfl
  have h_15 : (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) := by
    intro _m
    change (1 : ℕ) ≤ 1 + 0
    omega
  have h_16 : (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) := by
    intro _m
    rfl
  have h_17 : (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) := by
    intro _D
    exact Nat.le_refl 1
  have h_18 : (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) := by
    intro _U _V _ hVU
    exact hVU
  have h_19 : (∀ m : ℕ, (1 : ℕ) ≤ m → (suppVert) (m • ((0 : ℕ))) = (suppVert) ((0 : ℕ))) := by
    intro _m _
    rfl
  have h_20 : ((suppVert) ((0 : ℕ)) = (mcVert)) := by
    rfl
  have h_21 : (∀ m : ℕ, (1 : ℕ) ≤ m → ((∅ : Set (ℤ × ℤ))) ≠ (mcVert) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ ((∅ : Set (ℤ × ℤ))) ⊆ (suppVert) E) := by
    intro m _ _
    exact ⟨m • (0 : ℕ), rfl, Set.empty_subset _⟩
  have h_not : ¬ ((mcPiP) '' ((∅ : Set (ℤ × ℤ))) = Set.univ ∧ Set.InjOn (mcPiP) ((∅ : Set (ℤ × ℤ)))) := by
    intro h
    have h1 : (1 : ℤ) ∈ mcPiP '' (∅ : Set (ℤ × ℤ)) := by
      rw [h.1]
      exact Set.mem_univ 1
    obtain ⟨_x, hx, _⟩ := h1
    simp at hx
  exact ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13, h_14, h_15, h_16, h_17, h_18, h_19, h_20, h_21, h_not⟩

/-- Minimality at `h0_zero`: the other 21 `Prop` fields of `DemarkingCore` hold
for the stated concrete data, while `h0_zero` fails. -/
theorem demarkingCore_minimal_h0_zero :
    ((2 : ℤ) ≤ (2 : ℤ)) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) ∧
    (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) ∧
    (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) ∧
    (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) ∧
    (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    (∀ m : ℕ, (h0Two) ((m + 1) • ((0 : ℕ))) ≤ (h0Two) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) ∧
    (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) ∧
    (∀ D : ℕ, (1 : ℕ) ≤ (h0Two) D) ∧
    (∀ U V : ℕ, (h0Two) U = 1 → (linEq) V U → V = U) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) ∧
    ((suppSigma) ((0 : ℕ)) = (mcSigma)) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) ∧
    ¬ ((h0Two) (0 : ℕ) = 1) := by
  have h_1 : ((2 : ℤ) ≤ (2 : ℤ)) := by
    decide
  have h_2 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_3 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_4 : (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) := by
    decide
  have h_5 : (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_6 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_7 : (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_8 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_9 : (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro c hC
    rw [mc_image_fst c] at hC
    exact (not_isCurveBTwoPoints_singleton c hC).elim
  have h_10 : (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) := by
    intro p
    exact ⟨p, rfl⟩
  have h_11 : (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) := by
    exact hcurve_antisym_fstFibres
  have h_12 : (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) := by
    intro c _
    exact ⟨c, mc_image_fst c⟩
  have h_13 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_14 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_15 : (∀ m : ℕ, (h0Two) ((m + 1) • ((0 : ℕ))) ≤ (h0Two) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) := by
    intro _m
    change (2 : ℕ) ≤ 2 + 0
    omega
  have h_16 : (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) := by
    intro _m
    rfl
  have h_17 : (∀ D : ℕ, (1 : ℕ) ≤ (h0Two) D) := by
    intro _D
    change (1 : ℕ) ≤ 2
    omega
  have h_18 : (∀ U V : ℕ, (h0Two) U = 1 → (linEq) V U → V = U) := by
    intro _U _V _ hVU
    exact hVU
  have h_19 : (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) := by
    intro _m _
    rfl
  have h_20 : ((suppSigma) ((0 : ℕ)) = (mcSigma)) := by
    rfl
  have h_21 : (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) := by
    intro _m _ hne
    exact (hne rfl).elim
  have h_not : ¬ ((h0Two) (0 : ℕ) = 1) := by
    decide
  exact ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13, h_14, h_15, h_16, h_17, h_18, h_19, h_20, h_21, h_not⟩

/-- Minimality at `hLES`: the other 21 `Prop` fields of `DemarkingCore` hold
for the stated concrete data, while `hLES` fails. -/
theorem demarkingCore_minimal_hLES :
    ((2 : ℤ) ≤ (2 : ℤ)) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) ∧
    (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) ∧
    (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) ∧
    (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) ∧
    (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((h0Jump) (0 : ℕ) = 1) ∧
    (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) ∧
    (∀ D : ℕ, (1 : ℕ) ≤ (h0Jump) D) ∧
    (∀ U V : ℕ, (h0Jump) U = 1 → (linEq) V U → V = U) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((1 : ℕ))) = (suppSigma) ((1 : ℕ))) ∧
    ((suppSigma) ((1 : ℕ)) = (mcSigma)) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((1 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) ∧
    ¬ (∀ m : ℕ, (h0Jump) ((m + 1) • ((1 : ℕ))) ≤ (h0Jump) (m • ((1 : ℕ))) + (h0wZero) (m + 1)) := by
  have h_1 : ((2 : ℤ) ≤ (2 : ℤ)) := by
    decide
  have h_2 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_3 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_4 : (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) := by
    decide
  have h_5 : (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_6 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_7 : (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_8 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_9 : (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro c hC
    rw [mc_image_fst c] at hC
    exact (not_isCurveBTwoPoints_singleton c hC).elim
  have h_10 : (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) := by
    intro p
    exact ⟨p, rfl⟩
  have h_11 : (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) := by
    exact hcurve_antisym_fstFibres
  have h_12 : (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) := by
    intro c _
    exact ⟨c, mc_image_fst c⟩
  have h_13 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_14 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_15 : ((h0Jump) (0 : ℕ) = 1) := by
    decide
  have h_16 : (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) := by
    intro _m
    rfl
  have h_17 : (∀ D : ℕ, (1 : ℕ) ≤ (h0Jump) D) := by
    intro D
    unfold h0Jump
    split <;> omega
  have h_18 : (∀ U V : ℕ, (h0Jump) U = 1 → (linEq) V U → V = U) := by
    intro _U _V _ hVU
    exact hVU
  have h_19 : (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((1 : ℕ))) = (suppSigma) ((1 : ℕ))) := by
    intro _m _
    rfl
  have h_20 : ((suppSigma) ((1 : ℕ)) = (mcSigma)) := by
    rfl
  have h_21 : (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((1 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) := by
    intro _m _ hne
    exact (hne rfl).elim
  have h_not : ¬ (∀ m : ℕ, (h0Jump) ((m + 1) • ((1 : ℕ))) ≤ (h0Jump) (m • ((1 : ℕ))) + (h0wZero) (m + 1)) := by
    intro hall
    have h := hall 0
    exact absurd h (by decide)
  exact ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13, h_14, h_15, h_16, h_17, h_18, h_19, h_20, h_21, h_not⟩

/-- Minimality at `h0ω_vanish`: the other 21 `Prop` fields of `DemarkingCore` hold
for the stated concrete data, while `h0ω_vanish` fails. -/
theorem demarkingCore_minimal_h0w_vanish :
    ((2 : ℤ) ≤ (2 : ℤ)) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) ∧
    (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) ∧
    (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) ∧
    (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) ∧
    (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((h0One) (0 : ℕ) = 1) ∧
    (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wFive) (m + 1)) ∧
    (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) ∧
    (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) ∧
    ((suppSigma) ((0 : ℕ)) = (mcSigma)) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) ∧
    ¬ (∀ m : ℕ, (h0wFive) (m + 1) = (0 : ℕ)) := by
  have h_1 : ((2 : ℤ) ≤ (2 : ℤ)) := by
    decide
  have h_2 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_3 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_4 : (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) := by
    decide
  have h_5 : (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_6 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_7 : (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_8 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_9 : (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro c hC
    rw [mc_image_fst c] at hC
    exact (not_isCurveBTwoPoints_singleton c hC).elim
  have h_10 : (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) := by
    intro p
    exact ⟨p, rfl⟩
  have h_11 : (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) := by
    exact hcurve_antisym_fstFibres
  have h_12 : (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) := by
    intro c _
    exact ⟨c, mc_image_fst c⟩
  have h_13 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_14 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_15 : ((h0One) (0 : ℕ) = 1) := by
    rfl
  have h_16 : (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wFive) (m + 1)) := by
    intro _m
    change (1 : ℕ) ≤ 1 + 5
    omega
  have h_17 : (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) := by
    intro _D
    exact Nat.le_refl 1
  have h_18 : (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) := by
    intro _U _V _ hVU
    exact hVU
  have h_19 : (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) := by
    intro _m _
    rfl
  have h_20 : ((suppSigma) ((0 : ℕ)) = (mcSigma)) := by
    rfl
  have h_21 : (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) := by
    intro _m _ hne
    exact (hne rfl).elim
  have h_not : ¬ (∀ m : ℕ, (h0wFive) (m + 1) = (0 : ℕ)) := by
    intro hall
    exact absurd (hall 0) (by decide)
  exact ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13, h_14, h_15, h_16, h_17, h_18, h_19, h_20, h_21, h_not⟩

/-- Minimality at `h0_pos`: the other 21 `Prop` fields of `DemarkingCore` hold
for the stated concrete data, while `h0_pos` fails. -/
theorem demarkingCore_minimal_h0_pos :
    ((2 : ℤ) ≤ (2 : ℤ)) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) ∧
    (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) ∧
    (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) ∧
    (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) ∧
    (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((h0ZeroAway) (0 : ℕ) = 1) ∧
    (∀ m : ℕ, (h0ZeroAway) ((m + 1) • ((0 : ℕ))) ≤ (h0ZeroAway) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) ∧
    (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) ∧
    (∀ U V : ℕ, (h0ZeroAway) U = 1 → (linEq) V U → V = U) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) ∧
    ((suppSigma) ((0 : ℕ)) = (mcSigma)) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) ∧
    ¬ (∀ D : ℕ, (1 : ℕ) ≤ (h0ZeroAway) D) := by
  have h_1 : ((2 : ℤ) ≤ (2 : ℤ)) := by
    decide
  have h_2 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_3 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_4 : (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) := by
    decide
  have h_5 : (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_6 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_7 : (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_8 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_9 : (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro c hC
    rw [mc_image_fst c] at hC
    exact (not_isCurveBTwoPoints_singleton c hC).elim
  have h_10 : (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) := by
    intro p
    exact ⟨p, rfl⟩
  have h_11 : (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) := by
    exact hcurve_antisym_fstFibres
  have h_12 : (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) := by
    intro c _
    exact ⟨c, mc_image_fst c⟩
  have h_13 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_14 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_15 : ((h0ZeroAway) (0 : ℕ) = 1) := by
    decide
  have h_16 : (∀ m : ℕ, (h0ZeroAway) ((m + 1) • ((0 : ℕ))) ≤ (h0ZeroAway) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) := by
    intro _m
    simp [h0ZeroAway, h0wZero]
  have h_17 : (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) := by
    intro _m
    rfl
  have h_18 : (∀ U V : ℕ, (h0ZeroAway) U = 1 → (linEq) V U → V = U) := by
    intro _U _V _ hVU
    exact hVU
  have h_19 : (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) := by
    intro _m _
    rfl
  have h_20 : ((suppSigma) ((0 : ℕ)) = (mcSigma)) := by
    rfl
  have h_21 : (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) := by
    intro _m _ hne
    exact (hne rfl).elim
  have h_not : ¬ (∀ D : ℕ, (1 : ℕ) ≤ (h0ZeroAway) D) := by
    intro hall
    exact absurd (hall 1) (by decide)
  exact ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13, h_14, h_15, h_16, h_17, h_18, h_19, h_20, h_21, h_not⟩

/-- Minimality at `hlinSys_unique`: the other 21 `Prop` fields of `DemarkingCore` hold
for the stated concrete data, while `hlinSys_unique` fails. -/
theorem demarkingCore_minimal_hlinSys_unique :
    ((2 : ℤ) ≤ (2 : ℤ)) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) ∧
    (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) ∧
    (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) ∧
    (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) ∧
    (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((h0One) (0 : ℕ) = 1) ∧
    (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) ∧
    (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) ∧
    (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) ∧
    ((suppSigma) ((0 : ℕ)) = (mcSigma)) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linTrue) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) ∧
    ¬ (∀ U V : ℕ, (h0One) U = 1 → (linTrue) V U → V = U) := by
  have h_1 : ((2 : ℤ) ≤ (2 : ℤ)) := by
    decide
  have h_2 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_3 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_4 : (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) := by
    decide
  have h_5 : (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_6 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_7 : (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_8 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_9 : (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro c hC
    rw [mc_image_fst c] at hC
    exact (not_isCurveBTwoPoints_singleton c hC).elim
  have h_10 : (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) := by
    intro p
    exact ⟨p, rfl⟩
  have h_11 : (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) := by
    exact hcurve_antisym_fstFibres
  have h_12 : (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) := by
    intro c _
    exact ⟨c, mc_image_fst c⟩
  have h_13 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_14 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_15 : ((h0One) (0 : ℕ) = 1) := by
    rfl
  have h_16 : (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) := by
    intro _m
    change (1 : ℕ) ≤ 1 + 0
    omega
  have h_17 : (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) := by
    intro _m
    rfl
  have h_18 : (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) := by
    intro _D
    exact Nat.le_refl 1
  have h_19 : (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) := by
    intro _m _
    rfl
  have h_20 : ((suppSigma) ((0 : ℕ)) = (mcSigma)) := by
    rfl
  have h_21 : (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linTrue) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppSigma) E) := by
    intro m _ _
    exact ⟨m • (0 : ℕ), True.intro, by intro _x hx; exact hx⟩
  have h_not : ¬ (∀ U V : ℕ, (h0One) U = 1 → (linTrue) V U → V = U) := by
    intro hall
    have h := hall 0 1 rfl True.intro
    omega
  exact ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13, h_14, h_15, h_16, h_17, h_18, h_19, h_20, h_21, h_not⟩

/-- Minimality at `hsupp_smul`: the other 21 `Prop` fields of `DemarkingCore` hold
for the stated concrete data, while `hsupp_smul` fails. -/
theorem demarkingCore_minimal_hsupp_smul :
    ((2 : ℤ) ≤ (2 : ℤ)) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) ∧
    (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) ∧
    (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) ∧
    (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) ∧
    (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((h0One) (0 : ℕ) = 1) ∧
    (∀ m : ℕ, (h0One) ((m + 1) • ((1 : ℕ))) ≤ (h0One) (m • ((1 : ℕ))) + (h0wZero) (m + 1)) ∧
    (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) ∧
    (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) ∧
    (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) ∧
    ((suppOnlyOne) ((1 : ℕ)) = (mcSigma)) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((1 : ℕ))) ∧ (mcSigma) ⊆ (suppOnlyOne) E) ∧
    ¬ (∀ m : ℕ, (1 : ℕ) ≤ m → (suppOnlyOne) (m • ((1 : ℕ))) = (suppOnlyOne) ((1 : ℕ))) := by
  have h_1 : ((2 : ℤ) ≤ (2 : ℤ)) := by
    decide
  have h_2 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_3 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_4 : (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) := by
    decide
  have h_5 : (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_6 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_7 : (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_8 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_9 : (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro c hC
    rw [mc_image_fst c] at hC
    exact (not_isCurveBTwoPoints_singleton c hC).elim
  have h_10 : (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) := by
    intro p
    exact ⟨p, rfl⟩
  have h_11 : (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) := by
    exact hcurve_antisym_fstFibres
  have h_12 : (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) := by
    intro c _
    exact ⟨c, mc_image_fst c⟩
  have h_13 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_14 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_15 : ((h0One) (0 : ℕ) = 1) := by
    rfl
  have h_16 : (∀ m : ℕ, (h0One) ((m + 1) • ((1 : ℕ))) ≤ (h0One) (m • ((1 : ℕ))) + (h0wZero) (m + 1)) := by
    intro _m
    change (1 : ℕ) ≤ 1 + 0
    omega
  have h_17 : (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) := by
    intro _m
    rfl
  have h_18 : (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) := by
    intro _D
    exact Nat.le_refl 1
  have h_19 : (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) := by
    intro _U _V _ hVU
    exact hVU
  have h_20 : ((suppOnlyOne) ((1 : ℕ)) = (mcSigma)) := by
    simp [suppOnlyOne]
  have h_21 : (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((1 : ℕ))) ∧ (mcSigma) ⊆ (suppOnlyOne) E) := by
    intro _m _ hne
    exact (hne rfl).elim
  have h_not : ¬ (∀ m : ℕ, (1 : ℕ) ≤ m → (suppOnlyOne) (m • ((1 : ℕ))) = (suppOnlyOne) ((1 : ℕ))) := by
    intro hall
    have h := hall 2 (by decide)
    have h1 : suppOnlyOne ((2 : ℕ) • (1 : ℕ)) = (∅ : Set (ℤ × ℤ)) := by
      simp [suppOnlyOne]
    have h2 : suppOnlyOne (1 : ℕ) = mcSigma := by
      simp [suppOnlyOne]
    rw [h1, h2] at h
    have hm : ((0, (0 : ℤ)) : ℤ × ℤ) ∈ mcSigma := rfl
    rw [← h] at hm
    simp at hm
  exact ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13, h_14, h_15, h_16, h_17, h_18, h_19, h_20, h_21, h_not⟩

/-- Minimality at `hsupp_σd`: the other 21 `Prop` fields of `DemarkingCore` hold
for the stated concrete data, while `hsupp_σd` fails. -/
theorem demarkingCore_minimal_hsupp_sigma_d :
    ((2 : ℤ) ≤ (2 : ℤ)) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) ∧
    (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) ∧
    (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) ∧
    (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) ∧
    (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((h0One) (0 : ℕ) = 1) ∧
    (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) ∧
    (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) ∧
    (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) ∧
    (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (suppEmpty) (m • ((0 : ℕ))) = (suppEmpty) ((0 : ℕ))) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppEmpty) E) ∧
    ¬ ((suppEmpty) ((0 : ℕ)) = (mcSigma)) := by
  have h_1 : ((2 : ℤ) ≤ (2 : ℤ)) := by
    decide
  have h_2 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_3 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_4 : (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) := by
    decide
  have h_5 : (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_6 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_7 : (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_8 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_9 : (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro c hC
    rw [mc_image_fst c] at hC
    exact (not_isCurveBTwoPoints_singleton c hC).elim
  have h_10 : (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) := by
    intro p
    exact ⟨p, rfl⟩
  have h_11 : (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) := by
    exact hcurve_antisym_fstFibres
  have h_12 : (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) := by
    intro c _
    exact ⟨c, mc_image_fst c⟩
  have h_13 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_14 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_15 : ((h0One) (0 : ℕ) = 1) := by
    rfl
  have h_16 : (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) := by
    intro _m
    change (1 : ℕ) ≤ 1 + 0
    omega
  have h_17 : (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) := by
    intro _m
    rfl
  have h_18 : (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) := by
    intro _D
    exact Nat.le_refl 1
  have h_19 : (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) := by
    intro _U _V _ hVU
    exact hVU
  have h_20 : (∀ m : ℕ, (1 : ℕ) ≤ m → (suppEmpty) (m • ((0 : ℕ))) = (suppEmpty) ((0 : ℕ))) := by
    intro _m _
    rfl
  have h_21 : (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma) ⊆ (suppEmpty) E) := by
    intro _m _ hne
    exact (hne rfl).elim
  have h_not : ¬ ((suppEmpty) ((0 : ℕ)) = (mcSigma)) := by
    intro h
    have hm : ((0, (0 : ℤ)) : ℤ × ℤ) ∈ mcSigma := rfl
    rw [← h] at hm
    simp [suppEmpty] at hm
  exact ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13, h_14, h_15, h_16, h_17, h_18, h_19, h_20, h_21, h_not⟩

/-- Minimality at `hsecond`: the other 21 `Prop` fields of `DemarkingCore` hold
for the stated concrete data, while `hsecond` fails. -/
theorem demarkingCore_minimal_hsecond :
    ((2 : ℤ) ≤ (2 : ℤ)) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) ∧
    (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) ∧
    (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) ∧
    (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) ∧
    (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) ∧
    (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) ∧
    (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) ∧
    (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) ∧
    ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) ∧
    ((mcPi) '' (mcSigma1) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma1)) ∧
    ((h0One) (0 : ℕ) = 1) ∧
    (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) ∧
    (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) ∧
    (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) ∧
    (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) ∧
    (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) ∧
    ((suppSigma) ((0 : ℕ)) = (mcSigma)) ∧
    ¬ (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma1) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma1) ⊆ (suppSigma) E) := by
  have h_1 : ((2 : ℤ) ≤ (2 : ℤ)) := by
    decide
  have h_2 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_3 : (((1 : ℤ)) = ((1 : ℤ)) + ((2 : ℤ)) • ((0 : ℤ))) := by
    decide
  have h_4 : (((1 : ℤ)) = ((1 : ℤ)) + ((0 : ℤ))) := by
    decide
  have h_5 : (∀ c : ℤ, (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (1 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_6 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = (0 : ℤ)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_7 : (∀ c : ℤ, (0 : ℤ) ≤ (mulPairing) ((1 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c)) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_8 : (∀ c : ℤ, (mulPairing) ((0 : ℤ)) (((fun _ : ℤ => (1 : ℤ))) c) = ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro _c
    simp only [mulPairing_apply]
    omega
  have h_9 : (∀ c : ℤ, (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → (3 : ℤ) ≤ ((fun _ : ℤ => (0 : ℤ))) c) := by
    intro c hC
    rw [mc_image_fst c] at hC
    exact (not_isCurveBTwoPoints_singleton c hC).elim
  have h_10 : (∀ p : ℤ, (isCurveXFstFibres) ((mcPi) ⁻¹' {p})) := by
    intro p
    exact ⟨p, rfl⟩
  have h_11 : (∀ S T : Set (ℤ × ℤ), (isCurveXFstFibres) S → (isCurveXFstFibres) T → S ⊆ T → S = T) := by
    exact hcurve_antisym_fstFibres
  have h_12 : (∀ c : ℤ, ¬ (isCurveBTwoPoints) ((mcPi) '' ((mcPi) ⁻¹' {c})) → ∃ p : ℤ, (mcPi) '' ((mcPi) ⁻¹' {c}) = {p}) := by
    intro c _
    exact ⟨c, mc_image_fst c⟩
  have h_13 : ((mcPi) '' (mcSigma) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma)) := by
    exact mc_hsec_base
  have h_14 : ((mcPi) '' (mcSigma1) = Set.univ ∧ Set.InjOn (mcPi) (mcSigma1)) := by
    exact mc_hsec_sigma1
  have h_15 : ((h0One) (0 : ℕ) = 1) := by
    rfl
  have h_16 : (∀ m : ℕ, (h0One) ((m + 1) • ((0 : ℕ))) ≤ (h0One) (m • ((0 : ℕ))) + (h0wZero) (m + 1)) := by
    intro _m
    change (1 : ℕ) ≤ 1 + 0
    omega
  have h_17 : (∀ m : ℕ, (h0wZero) (m + 1) = (0 : ℕ)) := by
    intro _m
    rfl
  have h_18 : (∀ D : ℕ, (1 : ℕ) ≤ (h0One) D) := by
    intro _D
    exact Nat.le_refl 1
  have h_19 : (∀ U V : ℕ, (h0One) U = 1 → (linEq) V U → V = U) := by
    intro _U _V _ hVU
    exact hVU
  have h_20 : (∀ m : ℕ, (1 : ℕ) ≤ m → (suppSigma) (m • ((0 : ℕ))) = (suppSigma) ((0 : ℕ))) := by
    intro _m _
    rfl
  have h_21 : ((suppSigma) ((0 : ℕ)) = (mcSigma)) := by
    rfl
  have h_not : ¬ (∀ m : ℕ, (1 : ℕ) ≤ m → (mcSigma1) ≠ (mcSigma) → ∃ E : ℕ, (linEq) E (m • ((0 : ℕ))) ∧ (mcSigma1) ⊆ (suppSigma) E) := by
    intro hall
    have hne : mcSigma1 ≠ mcSigma := by
      intro heq
      have hm : ((0, (1 : ℤ)) : ℤ × ℤ) ∈ mcSigma1 := rfl
      rw [heq] at hm
      have h10 : (1 : ℤ) = 0 := hm
      omega
    obtain ⟨_E, _, hEsub⟩ := hall 2 (by decide) hne
    have hsub : mcSigma1 ⊆ mcSigma := hEsub
    have hm : ((0, (1 : ℤ)) : ℤ × ℤ) ∈ mcSigma1 := rfl
    have hm' := hsub hm
    have h10' : (1 : ℤ) = 0 := hm'
    omega
  exact ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13, h_14, h_15, h_16, h_17, h_18, h_19, h_20, h_21, h_not⟩

end BirkarProblem6.StringTheory
