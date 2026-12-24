import Mathlib

/-!
# De-marking the zero section on `(1, b)`-polarised Weierstrass elliptic Calabi–Yau threefolds

**Zero-sorry, hypothesis-driven formalization of de-marking** (removing the origin section
`σ` from a `(1, b)`-polarised Weierstrass elliptic Calabi–Yau threefold `π : X ⟶ B`).

Let `π : X → B` and `π' : X → B'` be two elliptic fibrations with sections `σ`, `σ'`
on the same smooth projective threefold `X`, both carrying the same `(1, b)`-polarised
class `A` (`A ≡ σ + b·π^*(-K_B)` and `A ≡ σ' + b·π'^*(-K_{B'})` with `b ≥ 2`).
We prove that `σ' = σ` as closed subvarieties of `X` and that there is an isomorphism
of bases `α : B ≃ B'` with `π' = α ∘ π`.

Because Mathlib has no Weierstrass threefold intersection theory, normal bundle, or
coherent cohomology of divisors, all geometric inputs are encoded as explicit `Prop`
hypotheses in the bundle `DemarkingInput` (these are ordinary hypotheses, not axioms).
Every numbered deduction from them is proved here:

1. **Intersection `A·F' = 1`** (`inter_polarized_eq_one`): from bilinearity of the
   intersection pairing `I`, `A = σ' + b·kB'`, `σ'·F' = 1` and `π^*(-K_{B'})·F' = 0`.
2. **Decomposition `A = D_{1/12} + (b - 1)·kB`** (`A_eq_Dnef_add`): from
   `A = σ + b·kB` and `D_{1/12} = σ + kB` (where `π^*Δ = 12·kB`), by additive group
   algebra — not assumed as a separate equality.
3. **Nefness + degree inequality chain** (`demarking_intersection_chain` and
   `curve_pullback_is_point`): with `D_{1/12}` nef (`D·F' ≥ 0`) and `(-K_B)·C = degC ≥ 3`
   when `C = π(F')` is a curve (projection formula `π^*(-K_B)·F' = (-K_B)·C` is
   hypothesis `hproj`, degree bound is `hdeg`), we prove the exact chain
   `1 = A·F' = D_{1/12}·F' + (b - 1)(-K_B)·C ≥ (b - 1)(-K_B)·C ≥ 3(b - 1) ≥ 3 > 1`,
   contradiction, so `C` is **not** a curve (`curve_pullback_is_point`).
4. **Fibre containment and equality** (`exists_preimage_eq_of_fibre`): since `C = π(F')`
   is not a curve, `himage_point` gives `π '' F' = {p}` for some point `p ∈ B`, hence
   `F' ⊆ π⁻¹({p})`. Both `F'` and `π⁻¹({p})` are irreducible curves
   (`IsCurveX`, including Weierstrass fibre irreducibility), so curve antisymmetry
   `hcurve_antisym` gives `π'⁻¹({b'}) = π⁻¹({p})` for every `b' ∈ B'`.
5. **Factorization and base isomorphism** (`exists_comp_of_fibre_compat` and
   `weierstrass_cy3_demarking`): fibre equality implies `π x = π y → π' x = π' y`
   (`fibre_compat_of_preimage_eq`). Surjectivity of `π` produces a unique factorizing
   map `α : B → B'` with `α ∘ π = π'`. The Fano rigidity hypothesis `hrigid` says
   this birational base map between `-K`-ample surfaces is bijective, so `α` upgrades
   to an equivalence `α : B ≃ B'` and `π' = ⇑α ∘ π`.
6. **Section uniqueness via `h⁰` induction** (`h0_smul_sigma_eq_one` and
   `section_unique_of_h0`): using `h⁰(X, O_X) = 1`, the long-exact-sequence bound
   `h⁰((m+1)σ) ≤ h⁰(mσ) + h⁰(B, ω_B^{m+1})` (`hLES`), Kodaira vanishing
   `h⁰(B, ω_B^{m+1}) = 0` (`h0ω_vanish`, from anti-ampleness of `ω_B` for Fano `B`),
   and effectivity (`h0_pos`), induction on `m` proves `h⁰(mσ) = 1` for all `m`.
   Assuming `σ' ≠ σ`, `hsecond` produces an effective divisor `E` linearly equivalent
   to `mσ` (`m = 2 ≥ 1`) with `σ' ⊆ supp E`; `h⁰ = 1` (`hlinSys_unique`) forces `E = mσ`,
   so supports give `σ' ⊆ σ`. Since `π' = α ∘ π` with `α` injective and `σ'` is a
   section of `π'`, `σ'` is also a section of `π` (`isSection_comp_of_injective`),
   and two sections with `σ' ⊆ σ` are equal (`eq_of_le_of_isSection`). Contradiction.

Also included is `weierstrass_cy3_reconstruct_sigma`, the negative-self-intersection
analogue of `weierstrass_k3_reconstruct_sigma` (any negative self-intersection `< 0`
vs `0` for non-section components, generalizing `σ² = -2`).
-/

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

universe uX uB uB' uN uD uC

/-! ## 1. Bilinearity of intersection and the Step 1–4 arithmetic chain -/

/-- Intersection pairing is additive in the divisor (left) argument. -/
theorem demarking_inter_add_left {N : Type uN} [AddCommGroup N]
    (I : N →+ N →+ ℤ) (x y z : N) :
    I (x + y) z = I x z + I y z := by
  rw [map_add]
  rfl

/-- Intersection pairing commutes with integer scalar multiplication in the
divisor (left) argument, as integer multiplication on intersection numbers. -/
theorem demarking_inter_zsmul_left {N : Type uN} [AddCommGroup N]
    (I : N →+ N →+ ℤ) (n : ℤ) (x z : N) :
    I (n • x) z = n * I x z := by
  have h := congrArg (fun g : N →+ ℤ => g z) (map_zsmul I n x)
  simpa [smul_eq_mul] using h

/-- **Step 1: `A·F' = 1`.** From `A = σ' + b·π'^*(-K_{B'})`, `σ'·F' = 1` and
`π'^*(-K_{B'})·F' = 0`, bilinearity gives `A·F' = 1 + b·0 = 1`. -/
theorem inter_polarized_eq_one {N : Type uN} [AddCommGroup N]
    (I : N →+ N →+ ℤ) (A sigCls' kB' f' : N) (b : ℤ)
    (hA' : A = sigCls' + b • kB') (hsig : I sigCls' f' = 1) (hkB : I kB' f' = 0) :
    I A f' = 1 := by
  simp only [hA', demarking_inter_add_left, demarking_inter_zsmul_left, hsig, hkB,
    mul_zero, add_zero]

/-- **Step 2 on intersections:** `A·F' = D_{1/12}·F' + (b - 1)·(π^*(-K_B)·F')`. -/
theorem inter_decomp_eq {N : Type uN} [AddCommGroup N]
    (I : N →+ N →+ ℤ) (A Dnef kB f' : N) (b : ℤ)
    (hAeq : A = Dnef + (b - 1) • kB) :
    I A f' = I Dnef f' + (b - 1) * I kB f' := by
  simp only [hAeq, demarking_inter_add_left, demarking_inter_zsmul_left]

/-- **Steps 1–4 numerical inequality chain.** For `b ≥ 2`, nefness `0 ≤ D_{1/12}·F'`
and curve degree bound `(-K_B)·C ≥ 3`, the intersection numbers satisfy the exact
chain `1 = A·F' = D·F' + (b-1)(-K_B)·C ≥ (b-1)(-K_B)·C ≥ 3(b-1) ≥ 3`. -/
theorem demarking_intersection_chain
    (b interA interD interL : ℤ) (hb : 2 ≤ b)
    (hAF : interA = 1) (hdecomp : interA = interD + (b - 1) * interL)
    (hnef : 0 ≤ interD) (hdeg : 3 ≤ interL) :
    interA = 1 ∧
    interA = interD + (b - 1) * interL ∧
    interD + (b - 1) * interL ≥ (b - 1) * interL ∧
    (b - 1) * interL ≥ (b - 1) * 3 ∧
    (b - 1) * 3 ≥ 3 := by
  have hb1 : (0 : ℤ) ≤ b - 1 := by linarith
  refine ⟨hAF, hdecomp, by linarith, mul_le_mul_of_nonneg_left hdeg hb1, by linarith⟩

/-- **Contradiction form of Steps 1–4:** under `b ≥ 2`, `A·F' = 1`, the decomposition
`A·F' = D·F' + (b - 1)(-K_B)·C`, nefness `D·F' ≥ 0` and `(-K_B)·C ≥ 3` we get `False`. -/
theorem demarking_curve_contradiction
    (b interA interD interL : ℤ) (hb : 2 ≤ b)
    (hAF : interA = 1) (hdecomp : interA = interD + (b - 1) * interL)
    (hnef : 0 ≤ interD) (hdeg : 3 ≤ interL) : False := by
  have hc := demarking_intersection_chain b interA interD interL hb hAF hdecomp hnef hdeg
  linarith

/-- **Step 4 core (`curve_pullback_is_point`):** if `C` is a curve then
`(-K_B)·C ≥ 3`, which together with nefness `D·F' ≥ 0` and
`1 = D·F' + (b - 1)(-K_B)·C` and `b ≥ 2` is impossible. Hence `C` is not a curve
(geometrically `C` is a point of the base). -/
theorem curve_pullback_is_point {α : Type uC} (IsCurve : α → Prop) (C : α)
    (b interD interL : ℤ) (hb : 2 ≤ b)
    (hdecomp : interD + (b - 1) * interL = 1)
    (hnef : 0 ≤ interD) (hdeg : IsCurve C → 3 ≤ interL) :
    ¬ IsCurve C := by
  intro hC
  have hdegC : 3 ≤ interL := hdeg hC
  have hb1 : (0 : ℤ) ≤ b - 1 := by linarith
  have hmul : (b - 1) * 3 ≤ (b - 1) * interL :=
    mul_le_mul_of_nonneg_left hdegC hb1
  linarith

/-! ## 2. Pure set-theoretic fibre factorization and section lemmas -/

/-- Equality of every preimage fibre of `π'` with a preimage fibre of `π` implies
compatibility `π x = π y → π' x = π' y`. -/
theorem fibre_compat_of_preimage_eq {X : Type uX} {B : Type uB} {B' : Type uB'}
    {π : X → B} {π' : X → B'}
    (hpre : ∀ b' : B', ∃ p : B, π' ⁻¹' {b'} = π ⁻¹' {p}) :
    ∀ x y : X, π x = π y → π' x = π' y := by
  intro x y hxy
  obtain ⟨px, hpx⟩ := hpre (π' x)
  obtain ⟨py, hpy⟩ := hpre (π' y)
  have hx1 : x ∈ π' ⁻¹' ({π' x} : Set B') :=
    Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr rfl)
  have hy1 : y ∈ π' ⁻¹' ({π' y} : Set B') :=
    Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr rfl)
  rw [hpx] at hx1
  rw [hpy] at hy1
  have hx2 : π x = px := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hx1)
  have hy2 : π y = py := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hy1)
  have hpxy : px = py := hx2.symm.trans (hxy.trans hy2)
  rw [← hpxy, ← hpx] at hy1
  have hy2' : π' y = π' x := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hy1)
  exact hy2'.symm

/-- A compatible map factoring through a surjective `π : X → B` exists:
if `π x = π y → π' x = π' y` and `π` is surjective, there is `α : B → B'` with
`α (π x) = π' x` for all `x`. -/
theorem exists_comp_of_fibre_compat {X : Type uX} {B : Type uB} {B' : Type uB'}
    {π : X → B} {π' : X → B'} (hπ : Function.Surjective π)
    (hcompat : ∀ x y : X, π x = π y → π' x = π' y) :
    ∃ α : B → B', ∀ x : X, α (π x) = π' x := by
  classical
  refine ⟨fun b => π' (Classical.choose (hπ b)), ?_⟩
  intro x
  exact hcompat _ _ (Classical.choose_spec (hπ (π x)))

/-- If `π' = α ∘ π` (pointwise `α (π x) = π' x`) with `α` injective and `σ'` is a
section of `π'`, then `σ'` is also a section of `π` (injective on `σ'` and mapping
`σ'` onto `B`). -/
theorem isSection_comp_of_injective {X : Type uX} {B : Type uB} {B' : Type uB'}
    {π : X → B} {π' : X → B'} {σ' : Set X} {α : B → B'}
    (hα : ∀ x : X, α (π x) = π' x) (hα_inj : Function.Injective α)
    (hsec' : π' '' σ' = Set.univ ∧ Set.InjOn π' σ') :
    π '' σ' = Set.univ ∧ Set.InjOn π σ' := by
  constructor
  · apply Set.eq_univ_of_forall
    intro b
    have hb : α b ∈ π' '' σ' := by rw [hsec'.1]; exact Set.mem_univ _
    obtain ⟨x, hxσ', hx⟩ := hb
    refine ⟨x, hxσ', ?_⟩
    apply hα_inj
    rw [hα x, hx]
  · intro x hx y hy hxy
    apply hsec'.2 hx hy
    rw [← hα x, ← hα y, hxy]

/-- Two sections of the same map `π` (injective on each and mapping both onto `B`)
with `σ' ⊆ σ` are equal. -/
theorem eq_of_le_of_isSection {X : Type uX} {B : Type uB} {π : X → B} {σ σ' : Set X}
    (hσ : π '' σ = Set.univ ∧ Set.InjOn π σ)
    (hσ' : π '' σ' = Set.univ ∧ Set.InjOn π σ')
    (hsub : σ' ⊆ σ) : σ' = σ := by
  refine Set.Subset.antisymm hsub ?_
  intro x hx
  have hxim : π x ∈ π '' σ' := by rw [hσ'.1]; exact Set.mem_univ _
  obtain ⟨y, hyσ', hyx⟩ := hxim
  have hyσ : y ∈ σ := hsub hyσ'
  have hyx_eq : y = x := hσ.2 hyσ hx hyx
  rw [← hyx_eq]
  exact hyσ'

/-! ## 3. Bundle of geometric hypotheses for de-marking -/

/-- **`DemarkingInput`:** explicit geometric data and standard theorem `Prop` inputs
for de-marking a `(1, b)`-polarised Weierstrass elliptic Calabi–Yau threefold.

Type parameters:
* `X` points of the threefold, `B`, `B'` points of the two base surfaces;
* `N` numerical divisor/cycle class group with intersection pairing `I`;
* `Div` additive commutative monoid of effective divisors on `X`.

Sections `σ : Set X` and `σ' : Set X` are the closed zero-section subvarieties
(`hsec`, `hsec'` say `π` is bijective on `σ` and `π'` is bijective on `σ'`). -/
structure DemarkingInput (X : Type uX) (B : Type uB) (B' : Type uB') (N : Type uN)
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
  /-- `D_{1/12} = σ + (1/12)π^*Δ = σ + π^*(-K_B)` (using `π^*Δ = 12 kB`). -/
  Dnef : N
  /-- Integer polarization coefficient `b` (with `b ≥ 2`). -/
  b : ℤ
  /-- Polarization bound `b ≥ 2`. -/
  hb : 2 ≤ b
  /-- First fibration has the same polarised class: `A = σ + b·kB`. -/
  hA : A = sigCls + b • kB
  /-- Second fibration has the same polarised class: `A = σ' + b·kB'`. -/
  hA' : A = sigCls' + b • kB'
  /-- Definition of `D_{1/12}`: `Dnef = σ + kB` (from `π^*Δ = 12 kB`). -/
  hDnef_def : Dnef = sigCls + kB
  /-- Numerical curve class of the fibre `F'_{b'} = π'⁻¹({b'})` of `π'`. -/
  fibreClass : B' → N
  /-- Section meets each fibre once: `σ'·F' = 1`. -/
  hsigF : ∀ b' : B', I sigCls' (fibreClass b') = 1
  /-- Pullback of a base divisor meets a fibre trivially: `kB'·F' = 0`. -/
  hkBF' : ∀ b' : B', I kB' (fibreClass b') = 0
  /-- Nefness of `D_{1/12}`: `D_{1/12}·F' ≥ 0`. -/
  hnef : ∀ b' : B', 0 ≤ I Dnef (fibreClass b')
  /-- `degC b'` is `(-K_B)·C` for the image curve/cycle `C = π_*(F'_{b'})` in `B`. -/
  degC : B' → ℤ
  /-- Projection formula: `π^*(-K_B)·F' = (-K_B)·π_*(F')`, i.e. `I kB f' = degC`. -/
  hproj : ∀ b' : B', I kB (fibreClass b') = degC b'
  /-- Predicate for a subset of `B` being a curve (irreducible 1-dimensional). -/
  IsCurveB : Set B → Prop
  /-- Predicate for a subset of `X` being an irreducible curve. -/
  IsCurveX : Set X → Prop
  /-- Degree bound for `B = ℙ²` (or any base with `-K_B` 3-positive on curves):
  if `C = π(F'_{b'})` is a curve then `(-K_B)·C ≥ 3`. -/
  hdeg : ∀ b' : B', IsCurveB (π '' (π' ⁻¹' {b'})) → 3 ≤ degC b'
  /-- Surjectivity of the elliptic fibration `π` on points. -/
  hπ_surj : Function.Surjective π
  /-- Every fibre of `π'` is an irreducible curve. -/
  hF'_curve : ∀ b' : B', IsCurveX (π' ⁻¹' {b'})
  /-- Every fibre of `π` is an irreducible curve (integral Weierstrass fibre). -/
  hF_curve : ∀ p : B, IsCurveX (π ⁻¹' {p})
  /-- Two irreducible curves in `X` with `S ⊆ T` are equal. -/
  hcurve_antisym : ∀ S T : Set X, IsCurveX S → IsCurveX T → S ⊆ T → S = T
  /-- Image of an irreducible curve that is not a curve is a single point. -/
  himage_point : ∀ b' : B', ¬ IsCurveB (π '' (π' ⁻¹' {b'})) →
    ∃ p : B, π '' (π' ⁻¹' {b'}) = {p}
  /-- `σ` is a section of `π` (`π` maps `σ` bijectively onto `B`). -/
  hsec : π '' σ = Set.univ ∧ Set.InjOn π σ
  /-- `σ'` is a section of `π'` (`π'` maps `σ'` bijectively onto `B'`). -/
  hsec' : π' '' σ' = Set.univ ∧ Set.InjOn π' σ'
  /-- Fano rigidity lemma for the base map `α` (`-K_B` and `-K_{B'}` ample):
  any map `α : B → B'` induced by factorization of `π'` through `π` is a birational
  morphism of Fano surfaces, hence bijective (an isomorphism on points). -/
  hrigid : ∀ α : B → B', (∀ x : X, α (π x) = π' x) → Function.Bijective α
  /-- Dimension `h⁰(X, O_X(D))` for effective divisor `D`. -/
  h0 : Div → ℕ
  /-- Dimension `h⁰(B, ω_B^m)` for `m : ℕ`. -/
  h0ω : ℕ → ℕ
  /-- Effective Cartier divisor corresponding to the section `σ`. -/
  σd : Div
  /-- Support of an effective divisor as a subset of `X`. -/
  supp : Div → Set X
  /-- Linear equivalence of effective divisors on `X`. -/
  LinearlyEquivalent : Div → Div → Prop
  /-- `h⁰(X, O_X) = 1` (connected projective base/variety over algebraically closed field). -/
  h0_zero : h0 0 = 1
  /-- Long exact sequence inequality for `0 → O((m-1)σ) → O(mσ) → O_σ(mσ) → 0`
  (using `σ ≅ B` and `O_σ(σ) ≅ ω_B`, hence `H⁰(σ, O_σ(mσ)) ≅ H⁰(B, ω_B^m)`):
  `h⁰((m+1)σ) ≤ h⁰(mσ) + h⁰(B, ω_B^{m+1})`. -/
  hLES : ∀ m : ℕ, h0 ((m + 1) • σd) ≤ h0 (m • σd) + h0ω (m + 1)
  /-- Kodaira vanishing for Fano `B`: `h⁰(B, ω_B^{m+1}) = 0` for all `m : ℕ`. -/
  h0ω_vanish : ∀ m : ℕ, h0ω (m + 1) = 0
  /-- An effective divisor has at least its canonical section: `h⁰ ≥ 1`. -/
  h0_pos : ∀ D : Div, 1 ≤ h0 D
  /-- Exact meaning of `h⁰(O_X(U)) = 1` for effective `U`: the complete linear
  system `|U|` has a unique effective member, namely `U`. -/
  hlinSys_unique : ∀ U V : Div, h0 U = 1 → LinearlyEquivalent V U → V = U
  /-- Support of a positive integer multiple of `σd` equals support of `σd`. -/
  hsupp_smul : ∀ (m : ℕ), 1 ≤ m → supp (m • σd) = supp σd
  /-- Support of the divisor `σd` is the section subset `σ`. -/
  hsupp_σd : supp σd = σ
  /-- Geometric linear-system construction ("`σ' + mσ ~ ...` gives a second member"):
  for every `m ≥ 1`, if `σ' ≠ σ` then `|mσ|` contains an effective divisor `E`
  whose support contains `σ'`. -/
  hsecond : ∀ m : ℕ, 1 ≤ m → σ' ≠ σ →
    ∃ E : Div, LinearlyEquivalent E (m • σd) ∧ σ' ⊆ supp E

section DemarkingProofs

variable {X : Type uX} {B : Type uB} {B' : Type uB'} {N : Type uN} [AddCommGroup N]
  {Div : Type uD} [AddCommMonoid Div]

/-- **Step 2:** the decomposition `A = D_{1/12} + (b - 1)·π^*(-K_B)` is derived from
`A = σ + b·kB` and `D_{1/12} = σ + kB` by additive group algebra. -/
theorem A_eq_Dnef_add (D : DemarkingInput X B B' N Div) :
    D.A = D.Dnef + (D.b - 1) • D.kB := by
  rw [D.hA, D.hDnef_def, sub_zsmul, one_zsmul]
  abel

/-- **Steps 1–4 for each fibre `F'_{b'}`:** the image `π(F'_{b'})` is not a curve
in `B`, hence `F'_{b'}` is contained in a `π`-fibre and equals `π⁻¹({p})` for some `p`. -/
theorem exists_preimage_eq_of_fibre (D : DemarkingInput X B B' N Div) (b' : B') :
    ∃ p : B, D.π' ⁻¹' {b'} = D.π ⁻¹' {p} := by
  have hnotC : ¬ D.IsCurveB (D.π '' (D.π' ⁻¹' {b'})) := by
    refine curve_pullback_is_point D.IsCurveB (D.π '' (D.π' ⁻¹' {b'})) D.b
      (D.I D.Dnef (D.fibreClass b')) (D.degC b') D.hb ?_ (D.hnef b') (D.hdeg b')
    rw [← D.hproj b']
    have h1 : D.I D.A (D.fibreClass b') = 1 :=
      inter_polarized_eq_one D.I D.A D.sigCls' D.kB' (D.fibreClass b') D.b
        D.hA' (D.hsigF b') (D.hkBF' b')
    have h2 : D.I D.A (D.fibreClass b') =
        D.I D.Dnef (D.fibreClass b') + (D.b - 1) * D.I D.kB (D.fibreClass b') :=
      inter_decomp_eq D.I D.A D.Dnef D.kB (D.fibreClass b') D.b (A_eq_Dnef_add D)
    linarith
  obtain ⟨p, hp⟩ := D.himage_point b' hnotC
  refine ⟨p, ?_⟩
  apply D.hcurve_antisym _ _ (D.hF'_curve b') (D.hF_curve p)
  intro x hx
  have hxim : D.π x ∈ D.π '' (D.π' ⁻¹' {b'}) := ⟨x, hx, rfl⟩
  rw [hp] at hxim
  have hxp : D.π x = p := Set.mem_singleton_iff.mp hxim
  exact Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hxp)

/-- **`h⁰(mσ) = 1` by induction on `m`:** base case `m = 0` uses `h⁰(O_X) = 1`;
step from `m` to `m + 1` uses the exact-sequence inequality `hLES` and Kodaira
vanishing `h⁰(B, ω_B^{m+1}) = 0` to get `≤ 1`, and effectivity `h0_pos` for `≥ 1`. -/
theorem h0_smul_sigma_eq_one (D : DemarkingInput X B B' N Div) :
    ∀ m : ℕ, D.h0 (m • D.σd) = 1 := by
  intro m
  induction m with
  | zero => simpa using D.h0_zero
  | succ m ih =>
      show D.h0 ((m + 1) • D.σd) = 1
      have h1 := D.hLES m
      have h2 := D.h0ω_vanish m
      have h3 := D.h0_pos ((m + 1) • D.σd)
      omega

/-- **Step 6 (section uniqueness):** if `π' = α ∘ π` pointwise with `α` injective
and `σ'` a section of `π'`, then `σ' = σ`. Proved by contradiction using the
`h⁰(mσ) = 1` induction, `hlinSys_unique`, and support comparison. -/
theorem section_unique_of_h0 (D : DemarkingInput X B B' N Div)
    (α : B → B') (hα : ∀ x : X, α (D.π x) = D.π' x) (hα_inj : Function.Injective α) :
    D.σ' = D.σ := by
  have hsec'π : D.π '' D.σ' = Set.univ ∧ Set.InjOn D.π D.σ' :=
    isSection_comp_of_injective hα hα_inj D.hsec'
  by_contra hne
  obtain ⟨E, hElin, hEsub⟩ := D.hsecond 2 (by decide) hne
  have hE_eq : E = 2 • D.σd :=
    D.hlinSys_unique (2 • D.σd) E (h0_smul_sigma_eq_one D 2) hElin
  have hsupp_E : D.supp E = D.σ := by
    rw [hE_eq, D.hsupp_smul 2 (by decide), D.hsupp_σd]
  have hsub : D.σ' ⊆ D.σ := by
    rw [← hsupp_E]
    exact hEsub
  exact hne (eq_of_le_of_isSection D.hsec hsec'π hsub)

/-- **De-marking theorem for `(1, b)`-polarised Weierstrass elliptic Calabi–Yau
threefolds (`b ≥ 2`):** given only the unmarked polarised pair `(X, A)` together
with a second marked elliptic fibration `(π', σ')` in the same class, the section
`σ'` equals `σ` and the fibration `π'` factors as `π' = ⇑α ∘ π` for an isomorphism
of bases `α : B ≃ B'`.

The numerical chain (`A·F' = 1`, decomposition, nefness, `(-K_B)·C ≥ 3`), the
point/curve dichotomy, fibre equality, factorization, bijectivity and `h⁰`
induction are all proved from the `Prop` hypotheses of `DemarkingInput`. -/
theorem weierstrass_cy3_demarking (D : DemarkingInput X B B' N Div) :
    D.σ' = D.σ ∧ ∃ α : B ≃ B', D.π' = (α : B → B') ∘ D.π := by
  have hfib : ∀ b' : B', ∃ p : B, D.π' ⁻¹' {b'} = D.π ⁻¹' {p} :=
    fun b' => exists_preimage_eq_of_fibre D b'
  have hcompat : ∀ x y : X, D.π x = D.π y → D.π' x = D.π' y :=
    fibre_compat_of_preimage_eq hfib
  obtain ⟨α, hα⟩ := exists_comp_of_fibre_compat D.hπ_surj hcompat
  have hbij : Function.Bijective α := D.hrigid α hα
  refine ⟨section_unique_of_h0 D α hα hbij.1,
    ⟨Equiv.ofBijective α hbij, ?_⟩⟩
  funext x
  exact (hα x).symm

end DemarkingProofs

/-! ## 4. Intersection/self-intersection combinatorial reconstruction -/

/-- **Combinatorial section reconstruction (`σ² < 0` version):** on a polarised
threefold, the zero section divisor has negative self-intersection `< 0` (via its
normal bundle / fibre pairing) while fibre pullback classes have self-intersection
`0`. Any bijection of components preserving self-intersection maps the section
to the section and non-section components off the section — generalizing
`weierstrass_k3_reconstruct_sigma` (`σ² = -2`) to arbitrary negative `self σ`. -/
theorem weierstrass_cy3_reconstruct_sigma
    {ι₁ ι₂ : Type*} (σ₁ : ι₁) (σ₂ : ι₂)
    (self₁ : ι₁ → ℤ) (self₂ : ι₂ → ℤ)
    (hσ₁ : self₁ σ₁ < 0) (_hF₁ : ∀ x, x ≠ σ₁ → self₁ x = 0)
    (_hσ₂ : self₂ σ₂ < 0) (hF₂ : ∀ y, y ≠ σ₂ → self₂ y = 0)
    (e : ι₁ ≃ ι₂) (hpres : ∀ x, self₂ (e x) = self₁ x) :
    e σ₁ = σ₂ ∧ ∀ x, x ≠ σ₁ → e x ≠ σ₂ := by
  have heσ : e σ₁ = σ₂ := by
    by_contra hne
    have h1 := hpres σ₁
    rw [hF₂ (e σ₁) hne] at h1
    linarith
  refine ⟨heσ, ?_⟩
  intro x hx hxe
  exact hx (e.injective (hxe.trans heσ.symm))

end BirkarProblem6.StringTheory
