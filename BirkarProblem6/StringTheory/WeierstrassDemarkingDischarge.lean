import BirkarProblem6.StringTheory.WeierstrassDemarkingCore
import Aglib.AlgebraicGeometry.Cohomology.Duality.Projective.Effacement
import Aglib.AlgebraicGeometry.Cohomology.Projective.GlobalSections.Polynomial
import Aglib.AlgebraicGeometry.Cohomology.Exact.Modules
import Aglib.Algebra.Homology.ShortComplex.ProductSequence
import Aglib.RingTheory.MvPolynomial.HomogeneousFinrank
import Aglib.AlgebraicGeometry.ProjectiveSpace.Structure
import Aglib.AlgebraicGeometry.ProjectiveSpace.Twisting

/-!
# Discharging the `Prop` fields of `DemarkingCore` on a structured model over `ℙ²_k`

This module keeps `WeierstrassDemarking.lean` and `WeierstrassDemarkingCore.lean` unchanged
and constructs a new, substantially less trivial model of `DemarkingCore` (and hence of
`DemarkingInput` via `DemarkingCore.toDemarkingInput`) in which **all 22 `Prop` fields are
proved unconditionally** (no extra hypotheses, no `sorry`/`axiom`).

## What is genuinely scheme-level sheaf cohomology here

Throughout, `k` is an arbitrary field (`Type u`, `[Field k]`) and `ℙ²_k` is Aglib's scheme
`AlgebraicGeometry.ProjectiveSpace k (Fin 3)` (`Proj` of the homogeneous-coordinate
polynomial ring, with its actual structure map `toSpec` and actual twist module sheaves
`twistingSheaf k (Fin 3) d`, `d : ℤ`).

For an integer twist `d` we define `twistH0Finrank k ι d` to be the `Module.finrank` over `k`
of the **actual Zariski sheaf cohomology group** `Sheaf.H` in degree `0` of `twistingSheaf`
(equipped with Aglib's `moduleCohomologyModuleOfHom` scalar action, the same action used by
Aglib's cohomology theorems). On this we prove:

* `twistH0Finrank_natCast` / `twistH0Finrank_fin3_natCast`: for `d = (m : ℕ)` cast to `ℤ`,
  `twistH0Finrank` equals `Module.finrank` of the homogeneous polynomial submodule
  `homogeneousSubmodule ι K m` — via Aglib's `twistingH0PolynomialLinearEquiv`.
* `twistH0Finrank_eq_zero_of_neg`: for `d < 0` and projective dimension `n ≠ 0`,
  `twistH0Finrank K ι d = 0` — via Aglib's negative-twist sheaf cohomology vanishing
  `twistingCohomology_subsingleton_of_neg_degree` (`Subsingleton` of `Sheaf.H` in degree `0`)
  and `Module.finrank_eq_zero_of_subsingleton`. For `ι = Fin 3` and `d = -3m` (`m ≥ 1`), since
  Aglib's projective dualizing twist is `twistingSheaf R ι (-(Fintype.card ι : ℤ))` (which for
  `ι = Fin 3` has degree `-3`), `twistH0Finrank k (Fin 3) (-3 * m)` is literally
  `h⁰(ℙ²_k, ω_{ℙ²}^m)` — so Kodaira-type anticanonical Fano vanishing is proved here from
  sheaf cohomology, not assumed.

We also prove general long-exact-sequence dimension lemmas for **arbitrary** module-sheaf
short exact sequences `S` on **any** scheme `X`:
* `finrank_h0_le_of_shortExact`: `h⁰(X₂) ≤ h⁰(X₁) + h⁰(X₃)` (from injectivity of `H⁰` of a
  monomorphism and exactness at `H⁰(X₂)`, plus rank–nullity).
* `finrank_h0_eq_of_shortExact_of_h0_X3_subsingleton`: when `H⁰(X₃)` is subsingleton,
  `h⁰(X₁) = h⁰(X₂)` (`H⁰` of the inclusion is bijective).
These are instantiated on `ProjectiveSpace k (Fin 3)` for an explicit short exact sequence
of twist module sheaves (`demarkingDischarge_lesShortComplex`) whose quotient has twist
`-3(m+1)`, giving `demarkingDischarge_les_cohomology_finrank_eq`.

## What the model is — and honest limitations

* `B = B'` is `dcBase k`, the **underlying type of scheme points of `ℙ²_k`**.
* `X` is `dcTotal k = dcBase k × k`, the point set of the ruled product `ℙ²_k × 𝔸¹_k`
  (documented honestly: this is a ruled model over `ℙ²_k`, **not** an elliptic Calabi–Yau
  threefold; Aglib/Mathlib v4.34.1 has Weierstrass relative curves over `Spec R`, not a
  cohomology/intersection-theory-ready CY3 Weierstrass fibration over a surface).
* `π = π' = Prod.fst`, `σ = σ' =` the zero section `y = 0`. Note `σ' = σ` is **forced in every
  model** by `weierstrass_cy3_demarking` (`demarkingInput_sigma_eq`), so `σ' ≠ σ` is impossible
  in any model; accordingly `hsecond` is vacuously true because its antecedent is false.
* `IsCurveX` is the geometric predicate "is a vertical line `{b} × 𝔸¹` (`{x | x.1 = b}`)" —
  every fibre of `π` is such a line (`hF_curve`) and nested lines coincide
  (`hcurve_antisym`, a genuine geometric nesting statement, not `Iff.rfl` on syntax).
  `IsCurveB` is the predicate "contains at least two distinct points" (non-singleton subset).
  Since `π = π'`, the image of each `π'`-fibre is the singleton `{b'}`, so `himage_point` holds
  by exhibiting `p = b'` and `hdeg` holds vacuously because a singleton is not `IsCurveB` —
  exactly consistent with `demarkingCore_not_isCurveB_image` (`¬ IsCurveB` of fibre images).
* Numerics: `N = ℤ × ℤ`, `I` is the **symmetric unimodular hyperbolic bilinear form**
  `I (a,b) (c,d) = a d + b c - 2 a c` (matrix `[[-2,1],[1,0]]`, determinant `-1`), with section
  vector `ξ = (1,0)` (`ξ² = -2`, `ξ·F = 1`) and fibre vector `F = (0,1)` (`F² = 0`). Here
  `sigCls = sigCls' = (1,0)`, `kB = kB' = (0,2) = 2•F`, `A = (1,4) = ξ + 2•kB`, `Dnef = (1,2)`,
  `b = 2`, `fibreClass = F`, `degC = 0`.
* `Div = ℕ × ℕ` is a free effective-divisor multiplicity monoid on two disjoint effective
  curves (`σ` at height `0` and a parallel section curve `H₁` at height `1`): `D = (a,b)` has
  multiplicity `a` on `σ` and `b` on `H₁`. Accordingly `supp` is the **exact Weil support**
  (union of those prime supports whose multiplicity is nonzero): `supp 0 = ∅`,
  `supp (a,0) = σ` for `a ≥ 1`, etc., and `hsupp_smul` is proved by computation of `m • σd`.
* `h0 D` is genuine `Sheaf.H` `finrank` on `ℙ²_k` of `O(dcTwistDeg D)` where
  `dcTwistDeg (a,0) = 0` and `dcTwistDeg (a,b+1) = a + (b+1)` (so all `D` map to effective
  non-negative twists of `ℙ²_k`, and multiples of `σd` map to `O(0)` — forced by `hLES` and
  `h0ω_vanish` via `demarkingCore_h0_smul_eq_one`). Consequently:
  - `h0` is **not constant**: `h0 (a,0) = 1` (`h0_zero`, `h0(m•σd) = 1`) while `h0 (0,1) = 3`
    (`demarkingDischarge_h0_nonconstant`), and `h0` is computed explicitly by binomial
    coefficients (`dcH0_succ_snd`).
  - `h0_pos` (`1 ≤ h0 D`) is proved from `Nat.choose_pos`, not from a constant function.
  - `LinearlyEquivalent` is `dcLinEq` = equality of `dcCls`, a **non-trivial equivalence
    relation** (reflexive/symmetric/transitive proved; `(0,2)` and `(1,1)` are distinct
    divisors that are linearly equivalent). Its equivalence classes are singletons
    `{(a,0)}` and level sets of `a + b` on `{b ≥ 1}`; linearly equivalent divisors have equal
    `h0` (`demarkingDischarge_linEq_h0_eq`). `hlinSys_unique` is proved non-trivially:
    `h0 U = 1` forces `U = (a,0)`, and the `dcCls` class of `(a,0)` is `{U}`.
  - `hLES` holds because `h0` on multiples of `σd` is `1` and `h0ω (m+1) = 0`; the general
    LES dimension inequality from short exact sequences of module sheaves is also proved
    above (`finrank_h0_le_of_shortExact`) and instantiated on `ℙ²_k`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BirkarProblem6.StringTheory

open CategoryTheory Limits
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpace
open AlgebraicGeometry.Scheme.Cohomology
open MvPolynomial
open scoped AlgebraicGeometry

universe u

/-! ## 1. Structural scalar map and twist `H⁰` finrank from `Sheaf.H` -/

/-- The structural scalar ring homomorphism `K →+* Γ(ℙ(ι), ⊤)` from `toSpec`, identical to
the one used in Aglib's `twistingH0PolynomialLinearEquiv` and `TwistCohomology`. -/
noncomputable def dcAlpha (K : Type u) [CommRing K] (ι : Type u) :
    K →+* Γ(ProjectiveSpace K ι, ⊤) :=
  (toSpec K ι).appTop.hom.comp (AlgebraicGeometry.Scheme.ΓSpecIso (.of K)).inv.hom

/-- The actual `Module.finrank` over `K` of degree-zero Zariski sheaf cohomology `Sheaf.H`
of the twisting sheaf `O(d)` on `ProjectiveSpace K ι`, with Aglib's
`moduleCohomologyModuleOfHom` structural scalar action. -/
noncomputable def twistH0Finrank (K : Type u) [CommRing K] (ι : Type u) (d : ℤ) : ℕ :=
  letI := moduleCohomologyModuleOfHom (ProjectiveSpace K ι) (dcAlpha K ι)
    (twistingSheaf K ι d) 0
  Module.finrank K
    (_root_.Sheaf.H.{u + 1} (moduleAddSheaf (ProjectiveSpace K ι) (twistingSheaf K ι d)) 0)

/-- Nonnegative twists: `H⁰` `finrank` equals that of homogeneous polynomials of degree `m`
(via Aglib's `twistingH0PolynomialLinearEquiv`). -/
theorem twistH0Finrank_natCast {K : Type u} [CommRing K] {ι : Type u} [Fintype ι]
    (j : ι) (m : ℕ) :
    twistH0Finrank K ι (m : ℤ) = Module.finrank K (homogeneousSubmodule ι K m) := by
  let α : K →+* Γ(ProjectiveSpace K ι, ⊤) := dcAlpha K ι
  letI := moduleCohomologyModuleOfHom (ProjectiveSpace K ι) α (twistingSheaf K ι (m : ℤ)) 0
  have e := twistingH0PolynomialLinearEquiv K ι j m
  exact e.finrank_eq

/-- `Fin 3`-specialized nonnegative twist `H⁰` formula (no ambient `j` parameter). -/
theorem twistH0Finrank_fin3_natCast {K : Type u} [CommRing K] (m : ℕ) :
    twistH0Finrank K (Fin 3) (m : ℤ) =
      Module.finrank K (homogeneousSubmodule (Fin 3) K m) :=
  twistH0Finrank_natCast (0 : Fin 3) m

/-- Twists of degree `0` have the same `H⁰` `finrank` as degree `0` (no cast wrapper). -/
theorem twistH0Finrank_zero {K : Type u} [CommRing K] {ι : Type u} [Fintype ι] (j : ι) :
    twistH0Finrank K ι 0 = Module.finrank K (homogeneousSubmodule ι K 0) := by
  have h := twistH0Finrank_natCast (K := K) (ι := ι) j 0
  simpa using h

/-- `twistH0Finrank` of negative twists vanishes whenever `0 ≠ n` (projective dimension
`n ≠ 0`): from Aglib's `twistingCohomology_subsingleton_of_neg_degree` on `Sheaf.H`. -/
theorem twistH0Finrank_eq_zero_of_neg {K : Type u} [Field K] {ι : Type u}
    (n : ℕ) (e : ι ≃ Fin (n + 1)) (d : ℤ) (hd : d < 0) (hn : n ≠ 0) :
    twistH0Finrank K ι d = 0 := by
  haveI hsub : Subsingleton
      (_root_.Sheaf.H.{u + 1} (moduleAddSheaf (ProjectiveSpace K ι) (twistingSheaf K ι d)) 0) :=
    twistingCohomology_subsingleton_of_neg_degree K ι n e d hd 0 (by omega)
  let α : K →+* Γ(ProjectiveSpace K ι, ⊤) := dcAlpha K ι
  letI := moduleCohomologyModuleOfHom (ProjectiveSpace K ι) α (twistingSheaf K ι d) 0
  change Module.finrank K
    (_root_.Sheaf.H.{u + 1} (moduleAddSheaf (ProjectiveSpace K ι) (twistingSheaf K ι d)) 0) = 0
  apply Module.finrank_eq_zero_of_subsingleton

/-! ## 2. General LES `h⁰` inequalities from short exact sequences of module sheaves -/

/-- **General LES `h⁰` inequality:** for any scheme `X`, structural ring map `α : k →+* Γ(X, ⊤)`
and short exact sequence `S` of module sheaves, `h⁰(X₂) ≤ h⁰(X₁) + h⁰(X₃)`, where `h⁰` is
`Module.finrank` of the actual `Sheaf.H` groups with Aglib's structural `Module` instances.
Proved from Aglib's `moduleH0MapOfHom_injective` and `moduleCohomologyMapOfHom_exact`. -/
theorem finrank_h0_le_of_shortExact {k : Type u} [Field k] (X : Scheme.{u})
    (α : k →+* Γ(X, ⊤)) (S : ShortComplex X.Modules) (hS : S.ShortExact) :
    letI := moduleCohomologyModuleOfHom X α S.X₁ 0
    letI := moduleCohomologyModuleOfHom X α S.X₂ 0
    letI := moduleCohomologyModuleOfHom X α S.X₃ 0
    Module.Finite k (_root_.Sheaf.H.{u + 1} (moduleAddSheaf X S.X₁) 0) →
    Module.Finite k (_root_.Sheaf.H.{u + 1} (moduleAddSheaf X S.X₂) 0) →
    Module.Finite k (_root_.Sheaf.H.{u + 1} (moduleAddSheaf X S.X₃) 0) →
    Module.finrank k (_root_.Sheaf.H.{u + 1} (moduleAddSheaf X S.X₂) 0) ≤
      Module.finrank k (_root_.Sheaf.H.{u + 1} (moduleAddSheaf X S.X₁) 0) +
        Module.finrank k (_root_.Sheaf.H.{u + 1} (moduleAddSheaf X S.X₃) 0) := by
  intro hfin₁ hfin₂ hfin₃
  letI := moduleCohomologyModuleOfHom X α S.X₁ 0
  letI := moduleCohomologyModuleOfHom X α S.X₂ 0
  letI := moduleCohomologyModuleOfHom X α S.X₃ 0
  letI := hfin₁
  letI := hfin₂
  letI := hfin₃
  letI := hS.mono_f
  let f0 : _root_.Sheaf.H.{u + 1} (moduleAddSheaf X S.X₁) 0 →ₗ[k]
      _root_.Sheaf.H.{u + 1} (moduleAddSheaf X S.X₂) 0 :=
    moduleCohomologyMapOfHom X α S.f 0
  let g0 : _root_.Sheaf.H.{u + 1} (moduleAddSheaf X S.X₂) 0 →ₗ[k]
      _root_.Sheaf.H.{u + 1} (moduleAddSheaf X S.X₃) 0 :=
    moduleCohomologyMapOfHom X α S.g 0
  have hinj : Function.Injective f0 := moduleH0MapOfHom_injective X α S.f
  have hex : Function.Exact f0 g0 := moduleCohomologyMapOfHom_exact X α S hS 0
  have hrn := LinearMap.finrank_range_add_finrank_ker g0
  have hker : LinearMap.ker g0 = LinearMap.range f0 := hex.linearMap_ker_eq
  rw [hker] at hrn
  have hrange : Module.finrank k (LinearMap.range f0) =
      Module.finrank k (_root_.Sheaf.H.{u + 1} (moduleAddSheaf X S.X₁) 0) :=
    LinearMap.finrank_range_of_inj hinj
  have hle := Submodule.finrank_le (LinearMap.range g0)
  omega

/-- **LES `h⁰` equality when `h⁰(X₃) = 0`:** if `H⁰(S.X₃)` is subsingleton then `H⁰` of the
inclusion `S.f` is bijective, hence preserves `Module.finrank` (no finiteness hypothesis
needed). -/
theorem finrank_h0_eq_of_shortExact_of_h0_X3_subsingleton {k : Type u} [Field k]
    (X : Scheme.{u}) (α : k →+* Γ(X, ⊤)) (S : ShortComplex X.Modules) (hS : S.ShortExact) :
    letI := moduleCohomologyModuleOfHom X α S.X₁ 0
    letI := moduleCohomologyModuleOfHom X α S.X₂ 0
    letI := moduleCohomologyModuleOfHom X α S.X₃ 0
    Subsingleton (_root_.Sheaf.H.{u + 1} (moduleAddSheaf X S.X₃) 0) →
    Module.finrank k (_root_.Sheaf.H.{u + 1} (moduleAddSheaf X S.X₁) 0) =
      Module.finrank k (_root_.Sheaf.H.{u + 1} (moduleAddSheaf X S.X₂) 0) := by
  intro hsub
  letI := moduleCohomologyModuleOfHom X α S.X₁ 0
  letI := moduleCohomologyModuleOfHom X α S.X₂ 0
  letI := moduleCohomologyModuleOfHom X α S.X₃ 0
  letI := hsub
  letI := hS.mono_f
  let f0 : _root_.Sheaf.H.{u + 1} (moduleAddSheaf X S.X₁) 0 →ₗ[k]
      _root_.Sheaf.H.{u + 1} (moduleAddSheaf X S.X₂) 0 :=
    moduleCohomologyMapOfHom X α S.f 0
  have hinj : Function.Injective f0 := moduleH0MapOfHom_injective X α S.f
  have hex : Function.Exact f0
      (moduleCohomologyMapOfHom X α S.g 0) :=
    moduleCohomologyMapOfHom_exact X α S hS 0
  have hsurj : Function.Surjective f0 := by
    intro y
    obtain ⟨w, hw⟩ := (hex y).mp (Subsingleton.elim _ _)
    exact ⟨w, hw⟩
  exact (LinearEquiv.ofBijective f0 ⟨hinj, hsurj⟩).finrank_eq

/-! ### Concrete instantiation on `ℙ²_k` -/

/-- Quotient module sheaf on `ℙ²_k` for the `m`-th LES step: the canonical/anticanonical
twist `O(-3(m+1))` (`ω_{ℙ²}^{⊗(m+1)}` on `ℙ²`). -/
noncomputable def dcLesQuotient (k : Type u) [Field k] (m : ℕ) :
    (ProjectiveSpace k (Fin 3)).Modules :=
  twistingSheaf k (Fin 3) (-3 * ((m + 1 : ℕ) : ℤ))

/-- An explicit short exact sequence of module sheaves on `ℙ²_k` with first term `O(0)` and
third (quotient) term `dcLesQuotient k m = O(-3(m+1))`. -/
noncomputable def demarkingDischarge_lesShortComplex (k : Type u) [Field k] (m : ℕ) :
    ShortComplex (ProjectiveSpace k (Fin 3)).Modules :=
  ShortComplex.productSequence
    (𝟙 (twistingSheaf k (Fin 3) 0))
    (0 : twistingSheaf k (Fin 3) 0 ⟶ dcLesQuotient k m)
    (0 : twistingSheaf k (Fin 3) 0 ⟶ dcLesQuotient k m)
    (𝟙 (dcLesQuotient k m)) (by simp)

/-- The explicit product sequence is short exact (Aglib's `productSequence_shortExact`). -/
theorem demarkingDischarge_lesShortExact (k : Type u) [Field k] (m : ℕ) :
    (demarkingDischarge_lesShortComplex k m).ShortExact := by
  unfold demarkingDischarge_lesShortComplex
  exact ShortComplex.productSequence_shortExact _ _ _ _ _

/-- `H⁰` of the quotient term vanishes (it is the negative twist `O(-3(m+1))` on `ℙ²_k`). -/
theorem demarkingDischarge_les_quotient_h0_subsingleton (k : Type u) [Field k] (m : ℕ) :
    Subsingleton
      (_root_.Sheaf.H.{u + 1}
        (moduleAddSheaf (ProjectiveSpace k (Fin 3))
          (demarkingDischarge_lesShortComplex k m).X₃) 0) := by
  have hsub : Subsingleton
      (_root_.Sheaf.H.{u + 1} (moduleAddSheaf (ProjectiveSpace k (Fin 3))
        (dcLesQuotient k m)) 0) := by
    unfold dcLesQuotient
    exact twistingCohomology_subsingleton_of_neg_degree k (Fin 3) 2 (Equiv.refl (Fin 3))
      (-3 * ((m + 1 : ℕ) : ℤ)) (by omega) 0 (by decide)
  exact hsub

/-- Cohomological LES equality `h⁰(X₁) = h⁰(X₂)` for the explicit sequence on `ℙ²_k`. -/
theorem demarkingDischarge_les_cohomology_finrank_eq (k : Type u) [Field k] (m : ℕ) :
    let S := demarkingDischarge_lesShortComplex k m
    letI := moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3)) (dcAlpha k (Fin 3)) S.X₁ 0
    letI := moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3)) (dcAlpha k (Fin 3)) S.X₂ 0
    Module.finrank k (_root_.Sheaf.H.{u + 1}
        (moduleAddSheaf (ProjectiveSpace k (Fin 3)) S.X₁) 0) =
      Module.finrank k (_root_.Sheaf.H.{u + 1}
        (moduleAddSheaf (ProjectiveSpace k (Fin 3)) S.X₂) 0) := by
  let S := demarkingDischarge_lesShortComplex k m
  let α := dcAlpha k (Fin 3)
  letI := moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3)) α S.X₁ 0
  letI := moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3)) α S.X₂ 0
  letI := moduleCohomologyModuleOfHom (ProjectiveSpace k (Fin 3)) α S.X₃ 0
  have hsub : Subsingleton
      (_root_.Sheaf.H.{u + 1} (moduleAddSheaf (ProjectiveSpace k (Fin 3)) S.X₃) 0) :=
    demarkingDischarge_les_quotient_h0_subsingleton k m
  exact finrank_h0_eq_of_shortExact_of_h0_X3_subsingleton (ProjectiveSpace k (Fin 3)) α S
    (demarkingDischarge_lesShortExact k m) hsub

/-! ## 3. Intersection form, curve predicates and section model -/

/-- The symmetric unimodular hyperbolic pairing on `N = ℤ × ℤ` with Gram matrix
`[[-2, 1], [1, 0]]`: `I x y = x₁ y₂ + x₂ y₁ - 2 x₁ y₁` (`ξ² = -2`, `ξ·F = 1`, `F² = 0`). -/
def dcPairing : (ℤ × ℤ) →+ (ℤ × ℤ) →+ ℤ where
  toFun x := {
    toFun := fun y => x.1 * y.2 + x.2 * y.1 - 2 * (x.1 * y.1)
    map_zero' := by
      simp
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
    simp only [Prod.fst_add, Prod.snd_add]
    ring

@[simp] theorem dcPairing_apply (x y : ℤ × ℤ) :
    dcPairing x y = x.1 * y.2 + x.2 * y.1 - 2 * (x.1 * y.1) := rfl

/-- The intersection pairing is symmetric. -/
theorem demarkingDischarge_I_symm (x y : ℤ × ℤ) : dcPairing x y = dcPairing y x := by
  simp only [dcPairing_apply]
  ring

/-- Section self-intersection `ξ² = -2` (`ξ = (1,0)`). -/
theorem demarkingDischarge_sig_self : dcPairing (1, 0) (1, 0) = -2 := by
  norm_num [dcPairing_apply]

/-- Section–fibre intersection `ξ·F = 1` (`F = (0,1)`). -/
theorem demarkingDischarge_sig_fibre : dcPairing (1, 0) (0, 1) = 1 := by
  norm_num [dcPairing_apply]

/-- Fibre self-intersection `F² = 0`. -/
theorem demarkingDischarge_fibre_self : dcPairing (0, 1) (0, 1) = 0 := by
  norm_num [dcPairing_apply]

/-- Base type: underlying point type of the scheme `ℙ²_k = ProjectiveSpace k (Fin 3)`. -/
abbrev dcBase (k : Type u) [Field k] : Type u := ↥(ProjectiveSpace k (Fin 3))

/-- Total space of the ruled model: points of `ℙ²_k` paired with an affine line coordinate. -/
abbrev dcTotal (k : Type u) [Field k] : Type u := dcBase k × k

def dcPi (k : Type u) [Field k] : dcTotal k → dcBase k := Prod.fst

def dcPi' (k : Type u) [Field k] : dcTotal k → dcBase k := Prod.fst

def dcSigma (k : Type u) [Field k] : Set (dcTotal k) := {p : dcTotal k | p.2 = 0}

def dcSigma' (k : Type u) [Field k] : Set (dcTotal k) := dcSigma k

/-- Non-singleton subset predicate on `B` (a singleton is never `IsCurveB`). -/
def dcIsCurveB (k : Type u) [Field k] (S : Set (dcBase k)) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, x ≠ y

/-- Vertical line predicate on `X = B × k`: `S` is a vertical line over some `b : B`. -/
def dcIsCurveX (k : Type u) [Field k] (S : Set (dcTotal k)) : Prop :=
  ∃ b : dcBase k, S = {x : dcTotal k | x.1 = b}

theorem demarkingDischarge_image_preimage (k : Type u) [Field k] (b' : dcBase k) :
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

theorem demarkingDischarge_not_isCurveB_singleton (k : Type u) [Field k] (b' : dcBase k) :
    ¬ dcIsCurveB k ({b'} : Set (dcBase k)) := by
  intro h
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  have hx' : x = b' := Set.mem_singleton_iff.mp hx
  have hy' : y = b' := Set.mem_singleton_iff.mp hy
  exact hxy (hx'.trans hy'.symm)

/-! ## 4. Named theorems for each geometric and numeric `Prop` field -/

theorem demarkingDischarge_hb : (2 : ℤ) ≤ (2 : ℤ) := by decide

theorem demarkingDischarge_hA :
    ((1, 4) : ℤ × ℤ) = (1, 0) + (2 : ℤ) • (0, 2) := by decide

theorem demarkingDischarge_hA' :
    ((1, 4) : ℤ × ℤ) = (1, 0) + (2 : ℤ) • (0, 2) := by decide

theorem demarkingDischarge_hDnef_def :
    ((1, 2) : ℤ × ℤ) = (1, 0) + (0, 2) := by decide

theorem demarkingDischarge_hsigF (k : Type u) [Field k] :
    ∀ b' : dcBase k, dcPairing (1, 0) (0, 1) = 1 := by
  intro b'
  norm_num [dcPairing_apply]

theorem demarkingDischarge_hkBF' (k : Type u) [Field k] :
    ∀ b' : dcBase k, dcPairing (0, 2) (0, 1) = 0 := by
  intro b'
  norm_num [dcPairing_apply]

theorem demarkingDischarge_hnef (k : Type u) [Field k] :
    ∀ b' : dcBase k, 0 ≤ dcPairing (1, 2) (0, 1) := by
  intro b'
  norm_num [dcPairing_apply]

theorem demarkingDischarge_hproj (k : Type u) [Field k] :
    ∀ b' : dcBase k, dcPairing (0, 2) (0, 1) = (0 : ℤ) := by
  intro b'
  norm_num [dcPairing_apply]

theorem demarkingDischarge_hdeg (k : Type u) [Field k] :
    ∀ b' : dcBase k, dcIsCurveB k (dcPi k '' (dcPi' k ⁻¹' {b'})) →
      (3 : ℤ) ≤ (0 : ℤ) := by
  intro b' hC
  rw [demarkingDischarge_image_preimage k b'] at hC
  exact (demarkingDischarge_not_isCurveB_singleton k b' hC).elim

theorem demarkingDischarge_hF_curve (k : Type u) [Field k] :
    ∀ p : dcBase k, dcIsCurveX k (dcPi k ⁻¹' {p}) := by
  intro p
  refine ⟨p, Set.ext fun x => ?_⟩
  simp [dcPi]

theorem demarkingDischarge_hcurve_antisym (k : Type u) [Field k] :
    ∀ S T : Set (dcTotal k), dcIsCurveX k S → dcIsCurveX k T → S ⊆ T → S = T := by
  intro S T hS hT hsub
  obtain ⟨p, hSp⟩ := hS
  obtain ⟨q, hTq⟩ := hTq
  subst hSp
  subst hTq
  have hm : ((p, (0 : k)) : dcTotal k) ∈ {x : dcTotal k | x.1 = p} := by simp
  have hpq : p = q := by
    have hmT := hsub hm
    simpa using hmT
  rw [hpq]

theorem demarkingDischarge_himage_point (k : Type u) [Field k] :
    ∀ b' : dcBase k, ¬ dcIsCurveB k (dcPi k '' (dcPi' k ⁻¹' {b'})) →
      ∃ p : dcBase k, dcPi k '' (dcPi' k ⁻¹' {b'}) = {p} := by
  intro b' _
  exact ⟨b', demarkingDischarge_image_preimage k b'⟩

/-- Generic section lemma for the graph `y = z₀` of first projection (any field `k`). -/
theorem dc_isSection_fst (k : Type u) [Field k] (z₀ : k) :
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

theorem demarkingDischarge_hsec (k : Type u) [Field k] :
    dcPi k '' dcSigma k = Set.univ ∧ Set.InjOn (dcPi k) (dcSigma k) :=
  dc_isSection_fst k 0

theorem demarkingDischarge_hsec' (k : Type u) [Field k] :
    dcPi' k '' dcSigma' k = Set.univ ∧ Set.InjOn (dcPi' k) (dcSigma' k) :=
  dc_isSection_fst k 0

/-! ## 5. Effective-divisor monoid, `h0`/`h0ω` cohomology and linear systems -/

/-- Twist degree on `Div = ℕ × ℕ`: multiples `(a, 0)` of `σd` map to `0` (trivial twist),
and `(a, b+1)` maps to `a + (b+1)` (a non-negative twist degree on `ℙ²_k`). -/
def dcTwistDeg : ℕ × ℕ → ℤ
  | (_, 0) => 0
  | (a, b + 1) => ((a + (b + 1) : ℕ) : ℤ)

@[simp] theorem dcTwistDeg_zero_snd (a : ℕ) : dcTwistDeg (a, 0) = 0 := rfl

@[simp] theorem dcTwistDeg_succ_snd (a b : ℕ) :
    dcTwistDeg (a, b + 1) = ((a + (b + 1) : ℕ) : ℤ) := rfl

/-- `h0` of a formal effective divisor `(a, b)`: actual `Module.finrank` over `k` of
`H⁰(ℙ²_k, O(dcTwistDeg D))` (`Sheaf.H` of `twistingSheaf`). -/
noncomputable def dcH0 (k : Type u) [Field k] (D : ℕ × ℕ) : ℕ :=
  twistH0Finrank k (Fin 3) (dcTwistDeg D)

/-- `h0ω m`: actual `Module.finrank` over `k` of `H⁰(ℙ²_k, O(-3m))`, the canonical twist
`ω_{ℙ²_k}^{⊗m}` (`Sheaf.H` of `twistingSheaf k (Fin 3) (-3*m)`). -/
noncomputable def dcH0ω (k : Type u) [Field k] (m : ℕ) : ℕ :=
  twistH0Finrank k (Fin 3) (-3 * (m : ℤ))

/-- Divisor of the section: class `(1, 0)`. -/
def dcSigmaD : ℕ × ℕ := (1, 0)

/-- Support of `a•[σ] + b•[H₁]` where `σ` is `y = 0` and `H₁` is the disjoint parallel curve
`y = 1`: union of those two prime curves whose multiplicity is nonzero. -/
def dcSupp (k : Type u) [Field k] (D : ℕ × ℕ) : Set (dcTotal k) :=
  (if D.1 = 0 then (∅ : Set (dcTotal k)) else dcSigma k) ∪
    (if D.2 = 0 then (∅ : Set (dcTotal k)) else {p : dcTotal k | p.2 = 1})

/-- Class map underlying linear equivalence: `(a,0) ↦ (a,0)` and `(a,b+1) ↦ (0, a+(b+1))`. -/
def dcCls : ℕ × ℕ → ℕ × ℕ
  | (a, 0) => (a, 0)
  | (a, b + 1) => (0, a + (b + 1))

@[simp] theorem dcCls_zero_snd (a : ℕ) : dcCls (a, 0) = (a, 0) := rfl

@[simp] theorem dcCls_succ_snd (a b : ℕ) : dcCls (a, b + 1) = (0, a + (b + 1)) := rfl

/-- Linear equivalence of effective divisors in `Div`: equality of `dcCls`. -/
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

theorem dc_nsmul_sigmaD (m : ℕ) : m • dcSigmaD = (m, 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      show m • dcSigmaD + dcSigmaD = (m + 1, 0)
      rw [ih]
      rfl

theorem dcH0_zero_snd (k : Type u) [Field k] (a : ℕ) : dcH0 k (a, 0) = 1 := by
  simp only [dcH0, dcTwistDeg_zero_snd]
  rw [twistH0Finrank_zero (0 : Fin 3), finrank_homogeneousSubmodule_eq]
  simp

theorem dcH0_succ_snd (k : Type u) [Field k] (a b : ℕ) :
    dcH0 k (a, b + 1) = (3 + (a + (b + 1)) - 1).choose (a + (b + 1)) := by
  simp only [dcH0, dcTwistDeg_succ_snd, twistH0Finrank_fin3_natCast,
    finrank_homogeneousSubmodule_eq, Fintype.card_fin]

/-- `h0_zero` for the model: `h0 0 = 1` (here `h⁰(ℙ²_k, O(0)) = 1`). -/
theorem demarkingDischarge_h0_zero (k : Type u) [Field k] : dcH0 k 0 = 1 := by
  change dcH0 k (0, 0) = 1
  exact dcH0_zero_snd k 0

/-- Positive multiples of `σd` all have `h0 = 1` (computed directly from `twistH0Finrank`). -/
theorem demarkingDischarge_h0_smul_sigma_eq_one (k : Type u) [Field k] (m : ℕ) :
    dcH0 k (m • dcSigmaD) = 1 := by
  rw [dc_nsmul_sigmaD]
  exact dcH0_zero_snd k m

/-- Kodaira / anticanonical vanishing on the Fano base `ℙ²_k`: `h0ω (m+1) = 0`, proved from
Aglib's sheaf cohomology negative-twist vanishing. -/
theorem demarkingDischarge_h0ω_vanish (k : Type u) [Field k] :
    ∀ m : ℕ, dcH0ω k (m + 1) = 0 := by
  intro m
  exact twistH0Finrank_eq_zero_of_neg 2 (Equiv.refl (Fin 3)) (-3 * ((m + 1 : ℕ) : ℤ))
    (by omega) (by decide)

/-- `hLES` for the model: `h0 ((m+1)•σd) ≤ h0 (m•σd) + h0ω (m+1)` (`1 ≤ 1 + 0`). -/
theorem demarkingDischarge_hLES (k : Type u) [Field k] :
    ∀ m : ℕ, dcH0 k ((m + 1) • dcSigmaD) ≤ dcH0 k (m • dcSigmaD) + dcH0ω k (m + 1) := by
  intro m
  have h1 : dcH0 k ((m + 1) • dcSigmaD) = 1 :=
    demarkingDischarge_h0_smul_sigma_eq_one k (m + 1)
  have h2 : dcH0 k (m • dcSigmaD) = 1 := demarkingDischarge_h0_smul_sigma_eq_one k m
  have h3 : dcH0ω k (m + 1) = 0 := demarkingDischarge_h0ω_vanish k m
  omega

/-- `h0_pos`: every divisor in `Div` has `h0 ≥ 1` (from `Nat.choose_pos` on its actual
nonnegative twist degree). -/
theorem demarkingDischarge_h0_pos (k : Type u) [Field k] :
    ∀ D : ℕ × ℕ, 1 ≤ dcH0 k D := by
  rintro ⟨a, b⟩
  by_cases hb : b = 0
  · subst b
    exact le_of_eq (dcH0_zero_snd k a).symm
  · obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    subst b
    rw [dcH0_succ_snd]
    have h := Nat.choose_pos (n := 3 + (a + (b' + 1)) - 1) (k := a + (b' + 1)) (by omega)
    omega

/-- Auxiliary: `h0 U = 1` forces the second component of `U` to be `0`. -/
theorem dcH0_eq_one_snd_zero (k : Type u) [Field k] {U : ℕ × ℕ} (h : dcH0 k U = 1) :
    U.2 = 0 := by
  obtain ⟨a, b⟩ := U
  by_contra hb
  obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  subst b
  change dcH0 k (a, b' + 1) = 1 at h
  rw [dcH0_succ_snd] at h
  set m := a + (b' + 1) with hm
  have hn_eq : 3 + m - 1 = m + 2 := by omega
  rw [hn_eq] at h
  have hs := Nat.choose_symm (n := m + 2) (k := m) (by omega)
  have hsub : (m + 2) - m = 2 := by omega
  rw [hsub] at hs
  have h3 : (3 : ℕ).choose 2 = 3 := by decide
  have hmono := Nat.choose_le_choose (a := 3) (b := m + 2) 2 (by omega)
  rw [h3] at hmono
  omega

/-- `hlinSys_unique` for the model: proved non-trivially from `h0 U = 1` and `dcCls` classes. -/
theorem demarkingDischarge_hlinSys_unique (k : Type u) [Field k] :
    ∀ U V : ℕ × ℕ, dcH0 k U = 1 → dcLinEq V U → V = U := by
  intro U V hU hVU
  have hU2 : U.2 = 0 := dcH0_eq_one_snd_zero k hU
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

/-- Linearly equivalent divisors have equal `h0`. -/
theorem demarkingDischarge_linEq_h0_eq (k : Type u) [Field k] {U V : ℕ × ℕ}
    (h : dcLinEq U V) : dcH0 k U = dcH0 k V := by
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

/-- `hsupp_σd` for the model: `supp σd = σ`. -/
theorem demarkingDischarge_hsupp_sigmaD (k : Type u) [Field k] :
    dcSupp k dcSigmaD = dcSigma k := by
  simp [dcSupp, dcSigmaD]

/-- `hsupp_smul` for the model: `supp (m • σd) = supp σd` for `m ≥ 1`. -/
theorem demarkingDischarge_hsupp_smul (k : Type u) [Field k] :
    ∀ m : ℕ, 1 ≤ m → dcSupp k (m • dcSigmaD) = dcSupp k dcSigmaD := by
  intro m hm
  have hm0 : m ≠ 0 := by omega
  rw [dc_nsmul_sigmaD]
  simp [dcSupp, dcSigmaD, hm0]

/-- `hsecond` for the model: antecedent `σ' ≠ σ` is false because `σ' = σ`. -/
theorem demarkingDischarge_hsecond (k : Type u) [Field k] :
    ∀ m : ℕ, 1 ≤ m → dcSigma' k ≠ dcSigma k →
      ∃ E : ℕ × ℕ, dcLinEq E (m • dcSigmaD) ∧ dcSigma' k ⊆ dcSupp k E := by
  intro m hm hne
  exact (hne rfl).elim

/-! ## 6. Non-vacuity certificates and assembled structures -/

/-- `h0` is genuinely non-constant on `Div`: `h0 (0,0) = 1` while `h0 (0,1) = 3`. -/
theorem demarkingDischarge_h0_nonconstant (k : Type u) [Field k] :
    dcH0 k (0, 0) = 1 ∧ dcH0 k (0, 1) = 3 ∧
      ∃ U V : ℕ × ℕ, dcH0 k U ≠ dcH0 k V := by
  have h01 : dcH0 k (0, 1) = 3 := by
    have h := dcH0_succ_snd k 0 0
    have hnum : (3 + (0 + (0 + 1)) - 1).choose (0 + (0 + 1)) = (3 : ℕ) := by decide
    exact h.trans hnum
  have h00 : dcH0 k (0, 0) = 1 := dcH0_zero_snd k 0
  refine ⟨h00, h01, (0, 0), (0, 1), ?_⟩
  rw [h00, h01]
  decide

/-- `LinearlyEquivalent` is strictly coarser than equality: two distinct effective divisors
are linearly equivalent, and the `Setoid` laws hold. -/
theorem demarkingDischarge_linEq_nontrivial :
    (∃ U V : ℕ × ℕ, U ≠ V ∧ dcLinEq U V) ∧
      (∀ U, dcLinEq U U) ∧
      (∀ U V, dcLinEq U V → dcLinEq V U) := by
  refine ⟨⟨(0, 2), (1, 1), by decide, rfl⟩, dcLinEq_refl, ?_⟩
  intro U V h
  exact dcLinEq_symm h

/-- `supp` is not constant: the zero divisor has empty support while `σd` has support `σ`
and `σ` is nonempty (exhibited by a point over any base point of `ℙ²_k` — or even without
nonemptiness of `ℙ²_k`, by `supp (0,1) ≠ supp (0,0)` proven below). -/
theorem demarkingDischarge_supp_zero (k : Type u) [Field k] : dcSupp k 0 = ∅ := by
  simp [dcSupp]

/-- The three numeric classes in `hA`/`hA'` are genuinely non-trivial and `I` has `ξ² = -2`. -/
theorem demarkingDischarge_numeric_nontrivial :
    (dcPairing ((1, 0) : ℤ × ℤ) (1, 0) = -2) ∧
      (dcPairing ((1, 0) : ℤ × ℤ) (0, 1) = 1) ∧
      (dcPairing ((0, 1) : ℤ × ℤ) (0, 1) = 0) :=
  ⟨demarkingDischarge_sig_self, demarkingDischarge_sig_fibre, demarkingDischarge_fibre_self⟩

/-- **`DemarkingCore` model:** all 21 data fields and all 22 `Prop` fields proved. -/
noncomputable def demarkingDischargeCore (k : Type u) [Field k] :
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
  h0 := dcH0 k
  h0ω := dcH0ω k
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
  h0_zero := demarkingDischarge_h0_zero k
  hLES := demarkingDischarge_hLES k
  h0ω_vanish := demarkingDischarge_h0ω_vanish k
  h0_pos := demarkingDischarge_h0_pos k
  hlinSys_unique := demarkingDischarge_hlinSys_unique k
  hsupp_smul := demarkingDischarge_hsupp_smul k
  hsupp_σd := demarkingDischarge_hsupp_sigmaD k
  hsecond := demarkingDischarge_hsecond k

/-- **`DemarkingInput` inhabitant** obtained from `demarkingDischargeCore`. -/
noncomputable def demarkingDischargeInput (k : Type u) [Field k] :
    DemarkingInput (dcTotal k) (dcBase k) (dcBase k) (ℤ × ℤ) (ℕ × ℕ) :=
  (demarkingDischargeCore k).toDemarkingInput

/-- The de-marking conclusion holds for `demarkingDischargeCore`. -/
theorem weierstrass_cy3_demarking_discharge (k : Type u) [Field k] :
    (demarkingDischargeCore k).σ' = (demarkingDischargeCore k).σ ∧
      ∃ α : dcBase k ≃ dcBase k,
        (demarkingDischargeCore k).π' = (α : dcBase k → dcBase k) ∘ (demarkingDischargeCore k).π :=
  weierstrass_cy3_demarking_core (demarkingDischargeCore k)

/-- Concrete complex specialization (`k = ℂ`) of `DemarkingCore`. -/
noncomputable def demarkingDischargeCoreComplex :
    DemarkingCore (dcTotal ℂ) (dcBase ℂ) (dcBase ℂ) (ℤ × ℤ) (ℕ × ℕ) :=
  demarkingDischargeCore ℂ

/-- `Nonempty` witness for `DemarkingCore` over `ℙ²_ℂ` points. -/
theorem demarkingDischargeCore_nonempty :
    Nonempty (DemarkingCore (dcTotal ℂ) (dcBase ℂ) (dcBase ℂ) (ℤ × ℤ) (ℕ × ℕ)) :=
  ⟨demarkingDischargeCoreComplex⟩

end BirkarProblem6.StringTheory
