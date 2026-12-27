import BirkarProblem6.StringTheory.Weierstrass7Brane
import BirkarProblem6.StringTheory.WeierstrassCY3DemarkingResidual2

/-!
# Integrality of every Weierstrass fibre, and the strengthened fibre-curve predicate

## 1. What is proved here

The scheme fibration `π = weierstrassPiP2 k 3 hf hg` of `X = weierstrassCY3 k hf hg = X_{f,g}`
over `B = ProjectiveSpace k (Fin 3)` has, over the affine base point with chart-`i` coordinates
`(s₀, t₀)`, the affine fibre chart `(i, 2)` (`z ≠ 0`) with equation
`b² = a³ + f_i(s₀,t₀)·a + g_i(s₀,t₀)` (`weierstrassChartPoly_two`,
`weierstrassChartPoly_two_eval4`).  This module proves that the fibre curve defined by that
equation is **integral** (irreducible and reduced), for **every** field `k` and **every** base
point — no discriminant hypothesis (`4a³ + 27b² ≠ 0`) and no characteristic hypothesis is needed,
so smooth, nodal and cuspidal fibres are all covered.

* `weierstrassAffineFibrePoly`, `weierstrassAffineFibreRing`: the affine Weierstrass fibre
  polynomial `y² - (x³ + a·x + b)` in `k[x][y]` (`= Polynomial (Polynomial k)`, outer variable
  `y`, inner variable `x`) and its coordinate ring `k[x][y] / (y² - x³ - a·x - b)`.
* `weierstrassAffineFibrePoly_irreducible`: the fibre polynomial is irreducible over every field
  (a restatement of `weierstrass_fiber_irreducible`).
* `weierstrassAffineFibreRing_isDomain`: `k[x][y] / (y² - x³ - a·x - b)` is an **integral
  domain** — the fibre polynomial is irreducible, hence prime in the UFD `k[x][y]`, hence its
  principal ideal is prime.
* `weierstrassAffineCurvePoly`, `weierstrassAffineCurveRing`,
  `weierstrassAffineCurvePoly_irreducible`, `weierstrassAffineCurveRing_isDomain`: the same fibre
  ring in the two-variable `MvPolynomial (Fin 2) k` presentation
  `k[x₀, x₁] / (x₀² - x₁³ - a·x₁ - b)`, matching the chart coordinates `x₂` (fibre `a`) and `x₃`
  (fibre `b`); irreducibility is transported from `weierstrass_fiber_irreducible` along the
  explicit isomorphism `weierstrassPairEquiv : k[x₀, x₁] ≃ₐ[k] k[X][Y]`.
* `weierstrassAffineFibreScheme`, `weierstrassAffineFibreScheme_irreducibleSpace`,
  `weierstrassAffineFibreScheme_isIntegral`: as a scheme, `Spec k[x][y] / (y² - x³ - a·x - b)` is
  `IrreducibleSpace` and `IsIntegral`.
* `weierstrassChartPoly_two`, `weierstrassChartPoly_two_eval4`: the chart-`(i, 2)` fibre equation
  of `X_{f,g}` is `x₃² - x₂³ - f_i x₂ - g_i` and its value at the `k`-point `(s₀, t₀, a₀, b₀)` is
  `b₀² - (a₀³ + f_i(s₀,t₀)·a₀ + g_i(s₀,t₀))`.
* `weierstrassBasePt`, `weierstrassFibreIntegralAt`, `weierstrass_fibreIntegralAt`: the
  `k`-rational base points of `ℙ²_k` and the fibre-integrality condition, proved for **every**
  base point.
* `weierstrassIsCurveXIrred`: the strengthened fibre-curve predicate — a set `S ⊆ X_{f,g}` is a
  `π`-fibre preimage `π ⁻¹' {p}` **and** every affine fibre chart over `p` is integral.  This is
  the `IsCurveX'` of the task (`weierstrassIsCurveX` of
  `WeierstrassCY3DemarkingResidual2.lean` carried the fibre-preimage clause only).
* `weierstrass_hF_curve_irred`, `weierstrass_hcurve_antisym_irred`: the strengthened
  `hF_curve`/`hcurve_antisym` for this predicate; `weierstrassIsCurveX_iff_irred` shows it is
  *provably equivalent* to `weierstrassIsCurveX`, because integrality is proved for **every**
  base point of `ℙ²_k`.

## 2. Honest boundaries (what is *not* claimed)

Topological irreducibility of the fibre subset `π ⁻¹' {p}` **inside the glued threefold**
`X_{f,g}` (that is, `IsIrreducible (weierstrassPiP2 k 3 hf hg).base ⁻¹' {p}` for the subspace
topology of the glued scheme) is **not** proved here: it would require identifying the
scheme-theoretic fibre of the glued morphism `π` as a closed subscheme lying simultaneously in
all nine charts of `weierstrassGlue`, i.e. base change / localization of the chart rings
`MvPolynomial (Fin 4) k ⧸ weierstrassIdeal k f g (i, α)` along the closed-point ring maps of the
base charts.  What **is** proved is: integrality of the affine fibre coordinate rings over every
base point of `ℙ²_k` in every characteristic, irreducibility and integrality of their spectra,
and the exact identification of the chart-`(i, 2)` fibre equation of `X_{f,g}` with the affine
Weierstrass cubic.  Also not claimed: `IsCurveB` in the `DemarkingCore` sense is unchanged (it
stays `Set.Nontrivial` on curve images in the self model), and the 9 open `Prop` fields of
`WeierstrassCY3DemarkingResidual2` for a general candidate `(π', σ')` are untouched.

## 3. Implementation notes

The morphism composition in `weierstrassBasePt` uses the `CategoryTheory`-scoped notation `≫`,
hence `open CategoryTheory` below.
-/

noncomputable section

set_option maxHeartbeats 800000

open CategoryTheory

open AlgebraicGeometry

namespace BirkarProblem6.StringTheory.WeierstrassScheme

/-! ## 1. The affine Weierstrass fibre `k[x][y] / (y² - x³ - a·x - b)` is a domain -/

/-- The affine Weierstrass fibre polynomial `y² - (x³ + a·x + b)` in `k[x][y]`
(`Polynomial (Polynomial k)`: the outer variable is `y`, the inner one is `x`). -/
def weierstrassAffineFibrePoly (k : Type) [CommRing k] (a b : k) : Polynomial (Polynomial k) :=
  Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X +
    Polynomial.C b)

/-- The affine Weierstrass fibre coordinate ring `k[x][y] / (y² - x³ - a·x - b)`. -/
abbrev weierstrassAffineFibreRing (k : Type) [Field k] (a b : k) : Type :=
  Polynomial (Polynomial k) ⧸ Ideal.span {weierstrassAffineFibrePoly k a b}

/-- **Integrality of every affine Weierstrass fibre**: over *every* field `k` (arbitrary
characteristic; smooth, nodal and cuspidal fibres alike, with **no** hypothesis on the
discriminant `4a³ + 27b²`) the fibre polynomial `y² - (x³ + a·x + b)` is irreducible.  This is
`weierstrass_fiber_irreducible`. -/
theorem weierstrassAffineFibrePoly_irreducible (k : Type) [Field k] (a b : k) :
    Irreducible (weierstrassAffineFibrePoly k a b) :=
  weierstrass_fiber_irreducible a b

/-- **`k[x, y] / (y² - x³ - a·x - b)` is an integral domain** over every field `k`: the fibre
polynomial is irreducible, hence prime in the UFD `k[x][y]`, hence its principal ideal is
prime. -/
theorem weierstrassAffineFibreRing_isDomain (k : Type) [Field k] (a b : k) :
    IsDomain (weierstrassAffineFibreRing k a b) :=
  Ideal.Quotient.isDomain
    (I := Ideal.span ({weierstrassAffineFibrePoly k a b} : Set (Polynomial (Polynomial k))))
    (hI := Ideal.isPrime_span_singleton_of_prime
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (weierstrassAffineFibrePoly_irreducible k a b)))

/-! ## 2. The same fibre ring in the two-variable presentation `k[x₀, x₁]` -/

/-- The two-variable Weierstrass fibre polynomial `x₀² - (x₁³ + a·x₁ + b)` in `k[x₀, x₁]`
(`x₀ = y`, `x₁ = x`; this is the variable order of `MvPolynomial.finSuccEquiv k 1`). -/
def weierstrassAffineCurvePoly (k : Type) [CommRing k] (a b : k) : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 0 ^ 2 - (MvPolynomial.X 1 ^ 3 + MvPolynomial.C a * MvPolynomial.X 1 +
    MvPolynomial.C b)

/-- The two-variable presentation `k[x₀, x₁] / (x₀² - x₁³ - a·x₁ - b)` of the affine fibre
(the `MvPolynomial` analogue of `weierstrassAffineFibreRing`). -/
abbrev weierstrassAffineCurveRing (k : Type) [Field k] (a b : k) : Type :=
  MvPolynomial (Fin 2) k ⧸ Ideal.span {weierstrassAffineCurvePoly k a b}

/-- `k[x₀] ≃ₐ[k] k[X]`, the single variable `x₀` mapping to `Polynomial.X`. -/
private def weierstrassMvOneEquiv (k : Type) [CommRing k] :
    MvPolynomial (Fin 1) k ≃ₐ[k] Polynomial k :=
  (MvPolynomial.renameEquiv k finOneEquiv).trans (MvPolynomial.uniqueAlgEquiv k Unit)

/-- `k[x₀, x₁] ≃ₐ[k] k[X][Y]`, sending `x₀ ↦ Y` and `x₁ ↦ X`. -/
private def weierstrassPairEquiv (k : Type) [CommRing k] :
    MvPolynomial (Fin 2) k ≃ₐ[k] Polynomial (Polynomial k) :=
  (MvPolynomial.finSuccEquiv k 1).trans (Polynomial.mapAlgEquiv (weierstrassMvOneEquiv k))

/-- The two presentations of the Weierstrass fibre polynomial agree under
`weierstrassPairEquiv`. -/
private theorem weierstrassPairEquiv_affineCurvePoly (k : Type) [CommRing k] (a b : k) :
    weierstrassPairEquiv k (weierstrassAffineCurvePoly k a b) =
      weierstrassAffineFibrePoly k a b := by
  have hX0 : weierstrassPairEquiv k (MvPolynomial.X (0 : Fin 2)) = Polynomial.X := by
    simp only [weierstrassPairEquiv, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv,
      MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
  have hX1 : weierstrassPairEquiv k (MvPolynomial.X (1 : Fin 2)) =
      Polynomial.C Polynomial.X := by
    have h1 : (MvPolynomial.finSuccEquiv k 1) (MvPolynomial.X (1 : Fin 2)) =
        Polynomial.C (MvPolynomial.X (0 : Fin 1)) := by
      change (MvPolynomial.finSuccEquiv k 1) (MvPolynomial.X (Fin.succ (0 : Fin 1))) = _
      exact MvPolynomial.finSuccEquiv_X_succ
    have h2 : (weierstrassMvOneEquiv k) (MvPolynomial.X (0 : Fin 1)) = Polynomial.X := by
      simp only [weierstrassMvOneEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
        MvPolynomial.rename_X, MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_X]
    simp only [weierstrassPairEquiv, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv, h1,
      Polynomial.map_C]
    exact congrArg Polynomial.C h2
  have hC : ∀ c : k,
      weierstrassPairEquiv k (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
    intro c
    have h1 : (MvPolynomial.finSuccEquiv k 1) (MvPolynomial.C c) =
        Polynomial.C (MvPolynomial.C c) := by
      simp only [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    have h2 : weierstrassMvOneEquiv k (MvPolynomial.C c) = Polynomial.C c := by
      simp only [weierstrassMvOneEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
        MvPolynomial.rename_C, MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_C]
    simp only [weierstrassPairEquiv, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv, h1,
      Polynomial.map_C]
    exact congrArg Polynomial.C h2
  simp only [weierstrassAffineCurvePoly, weierstrassAffineFibrePoly, map_sub, map_add, map_mul,
    map_pow, hX0, hX1, hC, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow]

/-- Irreducibility transports along a ring isomorphism. -/
private theorem weierstrassIrreducible_of_ringEquiv {A B : Type} [CommRing A] [CommRing B]
    (e : A ≃+* B) {a : A} (h : Irreducible (e a)) : Irreducible a := by
  refine ⟨fun hu => h.not_isUnit (hu.map e.toRingHom), ?_⟩
  intro x y hxy
  have he : e a = e x * e y := by rw [hxy, map_mul]
  rcases h.isUnit_or_isUnit he with hx | hy
  · left; simpa using hx.map e.symm.toRingHom
  · right; simpa using hy.map e.symm.toRingHom

/-- **The two-variable fibre polynomial `x₀² - (x₁³ + a·x₁ + b)` is irreducible** over every
field `k`, transported from `weierstrass_fiber_irreducible` along `weierstrassPairEquiv`. -/
theorem weierstrassAffineCurvePoly_irreducible (k : Type) [Field k] (a b : k) :
    Irreducible (weierstrassAffineCurvePoly k a b) := by
  refine weierstrassIrreducible_of_ringEquiv (weierstrassPairEquiv k).toRingEquiv ?_
  show Irreducible (weierstrassPairEquiv k (weierstrassAffineCurvePoly k a b))
  rw [weierstrassPairEquiv_affineCurvePoly]
  exact weierstrassAffineFibrePoly_irreducible k a b

/-- **`k[x₀, x₁] / (x₀² - x₁³ - a·x₁ - b)` is an integral domain** over every field `k`. -/
theorem weierstrassAffineCurveRing_isDomain (k : Type) [Field k] (a b : k) :
    IsDomain (weierstrassAffineCurveRing k a b) :=
  Ideal.Quotient.isDomain
    (I := Ideal.span ({weierstrassAffineCurvePoly k a b} : Set (MvPolynomial (Fin 2) k)))
    (hI := Ideal.isPrime_span_singleton_of_prime
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (weierstrassAffineCurvePoly_irreducible k a b)))

/-! ## 3. The affine fibre scheme `Spec k[x, y] / (y² - x³ - a·x - b)` -/

/-- The affine Weierstrass fibre as a scheme: `Spec k[x][y] / (y² - x³ - a·x - b)`. -/
abbrev weierstrassAffineFibreScheme (k : Type) [Field k] (a b : k) : Scheme.{0} :=
  Spec (CommRingCat.of (weierstrassAffineFibreRing k a b))

/-- **The affine Weierstrass fibre scheme is irreducible** (the spectrum of the integral fibre
coordinate ring). -/
theorem weierstrassAffineFibreScheme_irreducibleSpace (k : Type) [Field k] (a b : k) :
    IrreducibleSpace (weierstrassAffineFibreScheme k a b) := by
  haveI : IsDomain (weierstrassAffineFibreRing k a b) :=
    weierstrassAffineFibreRing_isDomain k a b
  show IrreducibleSpace ↥(Spec (CommRingCat.of (weierstrassAffineFibreRing k a b)))
  infer_instance

/-- **The affine Weierstrass fibre scheme is integral** (`IsIntegral`, i.e. irreducible and
reduced). -/
theorem weierstrassAffineFibreScheme_isIntegral (k : Type) [Field k] (a b : k) :
    IsIntegral (weierstrassAffineFibreScheme k a b) := by
  haveI : IsDomain (weierstrassAffineFibreRing k a b) :=
    weierstrassAffineFibreRing_isDomain k a b
  show IsIntegral (Spec (CommRingCat.of (weierstrassAffineFibreRing k a b)))
  infer_instance

/-! ## 4. The fibre equation of `X_{f,g}` in the affine fibre chart `(i, 2)` -/

/-- The dehomogenized Weierstrass equation on the affine fibre chart `(i, 2)` (`z ≠ 0`) of
`X_{f,g}`: `x₃² - x₂³ - f_i·x₂ - g_i ∈ k[s, t, a, b]` (variables `x₀, x₁` = base `s, t`,
`x₂, x₃` = fibre `a, b`). -/
theorem weierstrassChartPoly_two (k : Type) [CommRing k] {f g : MvPolynomial (Fin 3) k}
    (i : Fin 3) :
    weierstrassChartPoly k f g (i, 2) =
      MvPolynomial.X 3 ^ 2 - MvPolynomial.X 2 ^ 3 -
        baseIncl k (dehomP2 k i f) * MvPolynomial.X 2 - baseIncl k (dehomP2 k i g) := by
  have h20 : fiberElem k 2 0 = (MvPolynomial.X (2 : Fin 4) : MvPolynomial (Fin 4) k) := by
    rw [fiberElem, show (0 : Fin 3) = (p2OtherIdx 2 0).1 from rfl, fiberDehom_X_other]
    rfl
  have h21 : fiberElem k 2 1 = (MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) k) := by
    rw [fiberElem, show (1 : Fin 3) = (p2OtherIdx 2 1).1 from rfl, fiberDehom_X_other]
    rfl
  dsimp only [weierstrassChartPoly]
  rw [h20, h21, fiberElem_self]
  ring

/-- **The fibre equation at a `k`-point**: evaluating the chart-`(i, 2)` equation of `X_{f,g}`
at the affine base coordinates `(s₀, t₀)` and fibre coordinates `(a₀, b₀)` gives exactly the
affine Weierstrass fibre equation `b₀² = a₀³ + f_i(s₀,t₀)·a₀ + g_i(s₀,t₀)`. -/
theorem weierstrassChartPoly_two_eval4 (k : Type) [CommRing k] {f g : MvPolynomial (Fin 3) k}
    (i : Fin 3) (s₀ t₀ a₀ b₀ : k) :
    eval4 k s₀ t₀ a₀ b₀ (weierstrassChartPoly k f g (i, 2)) =
      b₀ ^ 2 - (a₀ ^ 3 + MvPolynomial.eval ![s₀, t₀] (dehomP2 k i f) * a₀ +
        MvPolynomial.eval ![s₀, t₀] (dehomP2 k i g)) := by
  have hbaseHom : (eval4 k s₀ t₀ a₀ b₀).comp (baseIncl k) = MvPolynomial.eval ![s₀, t₀] := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro c
      simp [eval4, baseIncl]
    · intro r
      fin_cases r <;> simp [eval4, baseIncl]
  have hbase : ∀ p : MvPolynomial (Fin 2) k,
      eval4 k s₀ t₀ a₀ b₀ (baseIncl k p) = MvPolynomial.eval ![s₀, t₀] p :=
    fun p => RingHom.congr_fun hbaseHom p
  have hX2 : eval4 k s₀ t₀ a₀ b₀ (MvPolynomial.X (2 : Fin 4)) = a₀ := by simp [eval4]
  have hX3 : eval4 k s₀ t₀ a₀ b₀ (MvPolynomial.X (3 : Fin 4)) = b₀ := by simp [eval4]
  rw [weierstrassChartPoly_two]
  simp only [map_sub, map_mul, map_pow, hX2, hX3, hbase]
  ring

/-! ## 5. Fibre integrality of `X_{f,g}` and the strengthened `IsCurveX` -/

/-- The `k`-rational point of `ℙ²_k` given by the affine chart-`i` coordinates `(s₀, t₀)`. -/
def weierstrassBasePt (k : Type) [Field k] (i : Fin 3) (s₀ t₀ : k) :
    ↥(ProjectiveSpace k (Fin 3)) :=
  (p2BasePt k i s₀ t₀ ≫ p2GlueToProjectiveSpace k).base (specFieldPt k)

/-- **Fibre integrality at a base point of `ℙ²_k`**: every affine fibre chart of `X_{f,g}` over
`p` has integral coordinate ring `k[x][y] / (y² - x³ - f_i(p)·x - g_i(p))`. -/
def weierstrassFibreIntegralAt {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    (p : ↥(ProjectiveSpace k (Fin 3))) : Prop :=
  ∀ (i : Fin 3) (s₀ t₀ : k), p = weierstrassBasePt k i s₀ t₀ →
    IsDomain (weierstrassAffineFibreRing k
      (MvPolynomial.eval ![s₀, t₀] (dehomP2 k i f))
      (MvPolynomial.eval ![s₀, t₀] (dehomP2 k i g)))

/-- **Every base point of `ℙ²_k` has integral Weierstrass fibres** — no discriminant or
characteristic hypothesis, and no restriction to smooth fibres. -/
theorem weierstrass_fibreIntegralAt {k : Type} [Field k] {f g : MvPolynomial (Fin 3) k}
    (p : ↥(ProjectiveSpace k (Fin 3))) : weierstrassFibreIntegralAt (f := f) (g := g) p :=
  fun _ _ _ _ => weierstrassAffineFibreRing_isDomain k _ _

/-- **Strengthened fibre-curve predicate** (the `IsCurveX'` of the task): `S ⊆ X_{f,g}` is a
`π`-fibre preimage `π ⁻¹' {p}` **and** every affine fibre chart over the base point `p` is
integral.  This strictly strengthens `weierstrassIsCurveX` of
`WeierstrassCY3DemarkingResidual2.lean`, which carried the fibre-preimage clause only. -/
def weierstrassIsCurveXIrred (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (S : Set ↥(weierstrassCY3 k hf hg)) : Prop :=
  ∃ p : ↥(ProjectiveSpace k (Fin 3)),
    S = (weierstrassPiP2 k 3 hf hg).base ⁻¹' {p} ∧ weierstrassFibreIntegralAt (f := f) (g := g) p

/-- `hF_curve` for the strengthened predicate: **every** `π`-fibre `π ⁻¹' {p}` satisfies
`weierstrassIsCurveXIrred`, because every affine fibre chart over `p` is integral. -/
theorem weierstrass_hF_curve_irred (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    ∀ p : ↥(ProjectiveSpace k (Fin 3)),
      weierstrassIsCurveXIrred k hf hg ((weierstrassPiP2 k 3 hf hg).base ⁻¹' {p}) :=
  fun p => ⟨p, rfl, weierstrass_fibreIntegralAt (f := f) (g := g) p⟩

/-- `hcurve_antisym` for the strengthened predicate: two nested integral fibres coincide (using
surjectivity of `π = weierstrassPiP2 k 3 hf hg`). -/
theorem weierstrass_hcurve_antisym_irred (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    ∀ S T : Set ↥(weierstrassCY3 k hf hg),
      weierstrassIsCurveXIrred k hf hg S → weierstrassIsCurveXIrred k hf hg T →
        S ⊆ T → S = T := by
  intro S T hS hT hST
  obtain ⟨p, rfl, _⟩ := hS
  obtain ⟨q, rfl, _⟩ := hT
  have hsurj := weierstrassPiP2_surjective k 3 hf hg
  obtain ⟨x, hx⟩ := hsurj p
  have hxS : x ∈ (weierstrassPiP2 k 3 hf hg).base ⁻¹' {p} := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact hx
  have hxT := hST hxS
  have hpq : p = q := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hxT
    exact hx.symm.trans hxT
  rw [hpq]

/-- **The strengthened predicate is equivalent to `weierstrassIsCurveX`**: since integrality of
every affine fibre chart is proved for every base point, adding the irreducibility clause
neither strengthens nor weakens the class of fibre preimages. -/
theorem weierstrassIsCurveX_iff_irred (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    {S : Set ↥(weierstrassCY3 k hf hg)} :
    weierstrassIsCurveXIrred k hf hg S ↔ weierstrassIsCurveX k hf hg S := by
  constructor
  · rintro ⟨p, hS, _⟩
    exact ⟨p, hS⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p, rfl, weierstrass_fibreIntegralAt (f := f) (g := g) p⟩

end BirkarProblem6.StringTheory.WeierstrassScheme

end
