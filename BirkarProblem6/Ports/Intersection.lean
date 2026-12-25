/-
Copyright (c) 2026 OpenAI. All rights reserved.
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: OpenAI, Google DeepMind, BirkarProblem6 porting contributors
-/
import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Aglib.AlgebraicGeometry.Curves.RiemannRoch.EulerCharacteristic
import Aglib.AlgebraicGeometry.Modules.Invertible.Power.Pullback
import Aglib.AlgebraicGeometry.Modules.Invertible.Dual
import Aglib.AlgebraicGeometry.Modules.Invertible.Basic

/-!
# Intersection theory and Néron–Severi machinery port (Mathlib v4.34.1 + Aglib)

Ported/adapted under Apache-2.0 from:
1. `google-deepmind/formal-papers` (`da9b15ab8c9721efc19d9b9763e6ece65ddc7db7`),
   `PaperLib/AlgebraicGeometry/ProjectiveBundle/NeronSeveri.lean`
   (upstream SHA-256 of LF bytes: `c13ba260e1d9714e25873cb0465d3a17b1ee1226bb3b709dc0202d4600fdd658`,
   upstream license Apache-2.0; full text in `LICENSES/Apache-2.0.txt`, notices in `NOTICE`).
2. `openai/math` (`25d68c071b4859f800ddbe07a3d51f37830104d2`, Apache-2.0):
   - `lean/OAI/AlgebraicGeometry/FunctionFieldBSD/IntersectionTheory/Defs.lean`
     (SHA-256 `27a80f6a9cdf210adbe68051439d3b14427d5a212deb13a87d1ee99b3d2aee6c`),
     formulas `LineBundle.degree` and `LineBundle.inter`;
   - `lean/OAI/AlgebraicGeometry/FunctionFieldBSD/IntersectionTheory/Basic.lean`
     (SHA-256 `c660a27bf8604dcf8b703ce184263a2c9dfee9e6ab1255bd4e0346aeb82a6921`),
     bilinearity, commutativity, trivial-bundle identities and `interHom`/`degreeHom` packages.

## Ported vs weakened vs proved (honest status summary)

* **Ported (full port, self-contained)**: `IsHyperbolicSectionFibrePair`
  (`B(ξ,ξ) = d`, `B(ξ,F) = 1`, `B(F,F) = 0`), Gram matrix and determinant `-1`, linear
  independence, nonzero entries, degree shift `(ξ + l·F, F)`, orthogonal complement
  projection and `planeOrthogonalEquiv` splitting with bilinear expansion, Leray–Hirsch
  `projBundleDirectSumEquiv` and `projBundleNeronSeveriDirectSumEquiv` direct-sum
  equivalences, and numerical descent of bilinear forms to the left numerical quotient
  (`descendLeftNumericalBilin`, `descendLeftNumericalSelfIsometryEquiv`, nondegeneracy).
  The upstream dependency `TauCeti.leftRadical` / `TauCeti.LeftNumericalQuotient` is
  replaced by self-contained definitions `leftRadical b := LinearMap.ker b` and
  `LeftNumericalQuotient b := L ⧸ leftRadical b`; all proofs otherwise match upstream
  (only `grind` attributes dropped, and one `.toLinearEquiv.apply_symm_apply` step made explicit).
* **Ported formulas + weakened geometric derivation**: `lineDegree`/`lineInter` (on a
  commutative multiplicative group of line-bundle classes) and `picEulerDegree`/`picInter`
  (on an additive Picard group) reproduce OAI's exact Euler-characteristic formulas
  `deg L = χ(L) − χ(𝒪)` and `L·M = deg(L⊗M) − deg L − deg M = χ(L⊗M) − χ(L) − χ(M) + χ(𝒪)`.
  Unconditional identities (`inter_comm`, `inter_one`, `one_inter`, `degree_one`) are proved
  for arbitrary Euler-characteristic functions `e`, with zero hypotheses.
  On surfaces, OAI proves additivity `inter_mul` from `IsProper f`, `krullDim X ≤ 2` and
  `CoherentSheaves` `diff_mul_of_dimLT` (whose transitive import closure is **245 OAI
  modules**, including `OAI.NumberTheory.Transcendence.Geo.*` outside our Lake dependencies).
  That derivation is **weakened** to one explicit structure field
  `PicEulerSurface.inter_add_right` (the Euler-characteristic quadraticity / additivity
  property on numerical surface classes). From that single field we **prove** full
  bi-additivity, symmetry, negation/subtraction/`ℕ`- and `ℤ`-scaling rules and the bundled
  `picInterHom : P →+ P →+ ℤ` (and `picDegreeHom : P →+ ℤ` from curve degree additivity).
* **Proved Euler-characteristic surface models**: for `ℙ²` we instantiate `euler d = (d+1)(d+2)/2`
  and prove `inter d d' = d * d'` (so `O(1)·O(1) = 1`, `O(-K_{ℙ²})·line = 3`); for the
  one-point blowup of `ℙ²` (Hirzebruch lattice `ℤ H ⊕ ℤ E`, `H² = 1`, `E² = -1`, `H·E = 0`)
  we instantiate `blowupEuler (a,b) = (a(a+3) - b(b-1))/2 + 1` and prove
  `inter (a,b) (c,d) = a*c - b*d`. On this lattice `ξ = H` (section of the ruling) and
  `F = H - E` (fibre of the ruling) satisfy `IsHyperbolicSectionFibrePair` with `d = 1`
  (`B(ξ,F) = 1`, `B(F,F) = 0`, `B(ξ,ξ) = 1`) and give a concrete Néron–Severi Leray–Hirsch
  direct-sum equivalence with base pullback `π'^* Pic(ℙ¹)`.
* **Aglib geometric bridge (real line bundles and curves, not an abstract model)**: on any
  smooth proper geometrically connected curve `X : FScheme k` (`Properties X`), Aglib's
  `curveDegree` Picard-group additive homomorphism is identified with the OAI
  Euler-characteristic difference `χ(X, L.val) - χ(X, (trivialLineBundle X.left).val)`
  using Aglib's proved Riemann–Roch Euler formula
  `moduleEulerChar_eq_curveDegree_add_one_sub_genus`. Consequently line-bundle degree
  is additive under tensor product and negates under dual, with trivial degree `0`.
* **Projection formula and `DemarkingCore` intersection facts**: `ProjectionFibration`
  packages pullback `π^*`, base pushforward of curve classes `π_*` and the projection
  formula `I (π^* D) C = J D (π_* C)`. We prove `hkBF'` (`π^* D · F = 0` when `π_* F = 0`),
  `hproj`-shape pullback-degree formulas and nefness (`hnef`) nonnegativity rules, and
  exhibit explicit non-vacuous models on the Euler-characteristic intersection lattice
  of the blown-up plane and on the Fano base `ℙ²` (`(-K_{ℙ²})·C = 3 deg C ≥ 3` for curves).
  These models back the **intersection/numerical** shapes of `hsigF`, `hkBF'`, `hnef`,
  `hproj`, `hdeg`; they do not construct threefold fibration geometry for `DemarkingCore`
  itself.
-/

set_option autoImplicit false

noncomputable section

namespace BirkarProblem6.Ports

section LeftNumericalDescent

variable {R L M P : Type*} [CommRing R]
variable [AddCommGroup L] [Module R L]
variable [AddCommGroup M] [Module R M]
variable [AddCommGroup P] [Module R P]

/-- Left radical of a bilinear pairing `b : L →ₗ[R] M →ₗ[R] P`, defined directly as `LinearMap.ker b`.
Self-contained replacement for `TauCeti.leftRadical` (Apache-2.0, no TauCeti dependency). -/
def leftRadical (b : L →ₗ[R] M →ₗ[R] P) : Submodule R L := LinearMap.ker b

/-- Membership in the left radical is equivalent to pointwise vanishing in the second variable. -/
@[simp] theorem mem_leftRadical_iff (b : L →ₗ[R] M →ₗ[R] P) (x : L) :
    x ∈ leftRadical b ↔ ∀ y, b x y = 0 := by
  constructor
  · intro hx y
    have hx' : x ∈ LinearMap.ker b := hx
    have hx0 : b x = 0 := LinearMap.mem_ker.mp hx'
    simpa using LinearMap.congr_fun hx0 y
  · intro hx
    apply LinearMap.mem_ker.mpr
    exact LinearMap.ext hx

/-- The left numerical quotient module `L ⧸ leftRadical b` (self-contained replacement for
`TauCeti.LeftNumericalQuotient`). -/
abbrev LeftNumericalQuotient (b : L →ₗ[R] M →ₗ[R] P) := L ⧸ leftRadical b

/-- Quotient projection map onto `LeftNumericalQuotient b` (replacement for
`TauCeti.leftNumericalQuotientMk`). -/
def leftNumericalQuotientMk (b : L →ₗ[R] M →ₗ[R] P) : L →ₗ[R] LeftNumericalQuotient b :=
  (leftRadical b).mkQ

@[simp] theorem leftNumericalQuotientMk_apply (b : L →ₗ[R] M →ₗ[R] P) (x : L) :
    leftNumericalQuotientMk b x = Submodule.Quotient.mk x := rfl

theorem leftNumericalQuotientMk_surjective (b : L →ₗ[R] M →ₗ[R] P) :
    Function.Surjective (leftNumericalQuotientMk b) := fun q =>
  Submodule.Quotient.induction_on (C := fun q => ∃ a : L, leftNumericalQuotientMk b a = q) q (fun x => ⟨x, rfl⟩)

@[simp] theorem leftNumericalQuotientMk_eq_zero_iff (b : L →ₗ[R] M →ₗ[R] P) (x : L) :
    leftNumericalQuotientMk b x = 0 ↔ x ∈ leftRadical b := by
  show (Submodule.Quotient.mk x : LeftNumericalQuotient b) = 0 ↔ x ∈ leftRadical b
  exact Submodule.Quotient.mk_eq_zero

theorem ker_leftNumericalQuotientMk (b : L →ₗ[R] M →ₗ[R] P) :
    LinearMap.ker (leftNumericalQuotientMk b) = leftRadical b := by
  ext x
  rw [LinearMap.mem_ker]
  exact leftNumericalQuotientMk_eq_zero_iff b x

theorem separatingLeft_iff_leftRadical_eq_bot (b : L →ₗ[R] M →ₗ[R] P) :
    b.SeparatingLeft ↔ leftRadical b = ⊥ := by
  have hSepIff : b.SeparatingLeft ↔ ∀ x : L, (∀ y, b x y = 0) → x = 0 := Iff.rfl
  rw [hSepIff]
  constructor
  · intro hSep
    apply LinearMap.ker_eq_bot'.mpr
    intro m hm
    have hm0 : b m = 0 := hm
    exact hSep m fun y => by simpa using LinearMap.congr_fun hm0 y
  · intro hKer x hx
    have hx' : x ∈ leftRadical b := (mem_leftRadical_iff b x).mpr hx
    have hx0 : x ∈ LinearMap.ker b := hx'
    have hmem : x ∈ (⊥ : Submodule R L) := by
      rw [← hKer]
      exact hx0
    simpa using hmem

/-- Two-sided numerical invariance of an $R$-bilinear form $B$ on $L$ with respect to a bilinear
pairing $b : L \to_R M \to_R P$: $B$ vanishes whenever either argument lies in
`leftRadical b`. -/
def IsNumericallyInvariantBilin (b : L →ₗ[R] M →ₗ[R] P) (B : LinearMap.BilinForm R L) : Prop :=
  (∀ x ∈ leftRadical b, ∀ y : L, B x y = 0) ∧
    (∀ x : L, ∀ y ∈ leftRadical b, B x y = 0)

/-- Characterization of `AlgebraicGeometry.ProjectiveBundle.IsNumericallyInvariantBilin` by
vanishing on `leftRadical b` in each argument. -/
theorem isNumericallyInvariantBilin_iff (b : L →ₗ[R] M →ₗ[R] P)
    (B : LinearMap.BilinForm R L) :
    IsNumericallyInvariantBilin b B ↔
      (∀ x ∈ leftRadical b, ∀ y : L, B x y = 0) ∧
        (∀ x : L, ∀ y ∈ leftRadical b, B x y = 0) := Iff.rfl

/-- Left-radical vanishing extracted from
`AlgebraicGeometry.ProjectiveBundle.IsNumericallyInvariantBilin`. -/
theorem IsNumericallyInvariantBilin.leftRadical_le_ker {b : L →ₗ[R] M →ₗ[R] P}
    {B : LinearMap.BilinForm R L} (hB : IsNumericallyInvariantBilin b B) :
    leftRadical b ≤ LinearMap.ker B := fun x hx ↦
  LinearMap.mem_ker.mpr (LinearMap.ext (hB.1 x hx))

/-- Right-argument vanishing on `leftRadical b` expressed via `LinearMap.ker B.flip`. -/
theorem IsNumericallyInvariantBilin.leftRadical_le_ker_flip {b : L →ₗ[R] M →ₗ[R] P}
    {B : LinearMap.BilinForm R L} (hB : IsNumericallyInvariantBilin b B) :
    leftRadical b ≤ LinearMap.ker B.flip := fun y hy ↦
  LinearMap.mem_ker.mpr (LinearMap.ext fun x ↦ hB.2 x y hy)

/-- The zero bilinear form is numerically invariant with respect to every pairing $b$. -/
theorem isNumericallyInvariantBilin_zero (b : L →ₗ[R] M →ₗ[R] P) :
    IsNumericallyInvariantBilin b (0 : LinearMap.BilinForm R L) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Numerical invariance is closed under addition of bilinear forms. -/
theorem IsNumericallyInvariantBilin.add {b : L →ₗ[R] M →ₗ[R] P} {B₁ B₂ : LinearMap.BilinForm R L}
    (h₁ : IsNumericallyInvariantBilin b B₁) (h₂ : IsNumericallyInvariantBilin b B₂) :
    IsNumericallyInvariantBilin b (B₁ + B₂) :=
  ⟨fun x hx y ↦ by simp [h₁.1 x hx y, h₂.1 x hx y],
    fun x y hy ↦ by simp [h₁.2 x y hy, h₂.2 x y hy]⟩

/-- Numerical invariance is closed under scalar multiplication. -/
theorem IsNumericallyInvariantBilin.smul {b : L →ₗ[R] M →ₗ[R] P} {B : LinearMap.BilinForm R L}
    (r : R) (hB : IsNumericallyInvariantBilin b B) :
    IsNumericallyInvariantBilin b (r • B) :=
  ⟨fun x hx y ↦ by simp [hB.1 x hx y], fun x y hy ↦ by simp [hB.2 x y hy]⟩

/-- Numerical invariance is preserved under `LinearMap.flip`. -/
theorem IsNumericallyInvariantBilin.flip {b : L →ₗ[R] M →ₗ[R] P} {B : LinearMap.BilinForm R L}
    (hB : IsNumericallyInvariantBilin b B) :
    IsNumericallyInvariantBilin b B.flip :=
  ⟨fun x hx y ↦ hB.2 y x hx, fun x y hy ↦ hB.1 y hy x⟩

/-- A symmetric $R$-bilinear form vanishing on `leftRadical b` in its first argument is
numerically invariant in both arguments. -/
theorem isNumericallyInvariantBilin_of_isSymm {b : L →ₗ[R] M →ₗ[R] P}
    {B : LinearMap.BilinForm R L} (hSymm : B.IsSymm)
    (hLeft : ∀ x ∈ leftRadical b, ∀ y : L, B x y = 0) :
    IsNumericallyInvariantBilin b B :=
  ⟨hLeft, fun x y hy ↦ (hSymm.eq x y).trans (hLeft y hy x)⟩

/-- Canonical descent of a numerically invariant $R$-bilinear form $B$ on $L$ to a bundled
`LinearMap.BilinForm` on `LeftNumericalQuotient b`. -/
def descendLeftNumericalBilin (b : L →ₗ[R] M →ₗ[R] P) (B : LinearMap.BilinForm R L)
    (hB : IsNumericallyInvariantBilin b B) :
    LinearMap.BilinForm R (LeftNumericalQuotient b) :=
  B.liftQ₂ (leftRadical b) (leftRadical b)
    hB.leftRadical_le_ker hB.leftRadical_le_ker_flip

/-- Definitional unfolding of `descendLeftNumericalBilin` via `LinearMap.liftQ₂`. -/
theorem descendLeftNumericalBilin_def (b : L →ₗ[R] M →ₗ[R] P) (B : LinearMap.BilinForm R L)
    (hB : IsNumericallyInvariantBilin b B) :
    descendLeftNumericalBilin b B hB =
      B.liftQ₂ (leftRadical b) (leftRadical b)
        hB.leftRadical_le_ker hB.leftRadical_le_ker_flip := rfl

/-- Evaluating `AlgebraicGeometry.ProjectiveBundle.descendLeftNumericalBilin` on numerical quotient
classes `[x]` and `[y]` recovers `B x y`. -/
@[simp] theorem descendLeftNumericalBilin_mk (b : L →ₗ[R] M →ₗ[R] P)
    (B : LinearMap.BilinForm R L) (hB : IsNumericallyInvariantBilin b B) (x y : L) :
    descendLeftNumericalBilin b B hB (leftNumericalQuotientMk b x)
      (leftNumericalQuotientMk b y) = B x y := by
  rw [descendLeftNumericalBilin_def, leftNumericalQuotientMk_apply,
    leftNumericalQuotientMk_apply]
  exact LinearMap.liftQ₂_mk hB.leftRadical_le_ker hB.leftRadical_le_ker_flip x y

/-- `AlgebraicGeometry.ProjectiveBundle.descendLeftNumericalBilin` is the unique $R$-bilinear form
on `LeftNumericalQuotient b` agreeing with $B$ on quotient representatives. -/
theorem descendLeftNumericalBilin_unique (b : L →ₗ[R] M →ₗ[R] P) (B : LinearMap.BilinForm R L)
    (hB : IsNumericallyInvariantBilin b B)
    (C : LinearMap.BilinForm R (LeftNumericalQuotient b))
    (hC : ∀ x y : L,
      C (leftNumericalQuotientMk b x) (leftNumericalQuotientMk b y) = B x y) :
    C = descendLeftNumericalBilin b B hB := by
  apply LinearMap.ext₂; intro q r
  obtain ⟨x, rfl⟩ := leftNumericalQuotientMk_surjective b q
  obtain ⟨y, rfl⟩ := leftNumericalQuotientMk_surjective b r
  rw [hC, descendLeftNumericalBilin_mk]

/-- Existence and uniqueness of the descended $R$-bilinear form on
`LeftNumericalQuotient b`. -/
theorem existsUnique_descendLeftNumericalBilin (b : L →ₗ[R] M →ₗ[R] P)
    (B : LinearMap.BilinForm R L) (hB : IsNumericallyInvariantBilin b B) :
    ∃! C : LinearMap.BilinForm R (LeftNumericalQuotient b),
      ∀ x y : L,
        C (leftNumericalQuotientMk b x) (leftNumericalQuotientMk b y) = B x y :=
  ⟨descendLeftNumericalBilin b B hB, descendLeftNumericalBilin_mk b B hB,
    descendLeftNumericalBilin_unique b B hB⟩

/-- The descended form `descendLeftNumericalBilin b B hB` is symmetric if and only if $B$ is
symmetric. -/
@[simp] theorem isSymm_descendLeftNumericalBilin_iff (b : L →ₗ[R] M →ₗ[R] P)
    (B : LinearMap.BilinForm R L) (hB : IsNumericallyInvariantBilin b B) :
    (descendLeftNumericalBilin b B hB).IsSymm ↔ B.IsSymm := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun h ↦ ⟨fun q r ↦ ?_⟩⟩
  · simpa only [descendLeftNumericalBilin_mk] using
      h.eq (leftNumericalQuotientMk b x) (leftNumericalQuotientMk b y)
  · obtain ⟨x, rfl⟩ := leftNumericalQuotientMk_surjective b q
    obtain ⟨y, rfl⟩ := leftNumericalQuotientMk_surjective b r
    simpa only [descendLeftNumericalBilin_mk] using h.eq x y

/-- Symmetry transfers from $B$ to `AlgebraicGeometry.ProjectiveBundle.descendLeftNumericalBilin`.
-/
theorem isSymm_descendLeftNumericalBilin {b : L →ₗ[R] M →ₗ[R] P} {B : LinearMap.BilinForm R L}
    (hB : IsNumericallyInvariantBilin b B) (hSymm : B.IsSymm) :
    (descendLeftNumericalBilin b B hB).IsSymm :=
  (isSymm_descendLeftNumericalBilin_iff b B hB).mpr hSymm

/-- The descended $R$-bilinear form on `LeftNumericalQuotient b` is left-separating if and
only if `LinearMap.ker B ≤ leftRadical b`. -/
theorem separatingLeft_descendLeftNumericalBilin_iff (b : L →ₗ[R] M →ₗ[R] P)
    (B : LinearMap.BilinForm R L) (hB : IsNumericallyInvariantBilin b B) :
    (descendLeftNumericalBilin b B hB).SeparatingLeft ↔
      LinearMap.ker B ≤ leftRadical b := by
  refine ⟨fun hSep x hx ↦ ?_, fun hSep q hq ↦ ?_⟩
  · rw [← leftNumericalQuotientMk_eq_zero_iff]
    refine hSep (leftNumericalQuotientMk b x) fun r ↦ ?_
    obtain ⟨y, rfl⟩ := leftNumericalQuotientMk_surjective b r
    rw [descendLeftNumericalBilin_mk]
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
  · obtain ⟨x, rfl⟩ := leftNumericalQuotientMk_surjective b q
    rw [leftNumericalQuotientMk_eq_zero_iff]
    refine hSep (LinearMap.mem_ker.mpr (LinearMap.ext fun y ↦ ?_))
    simpa only [descendLeftNumericalBilin_mk, LinearMap.zero_apply] using
      hq (leftNumericalQuotientMk b y)

/-- When a symmetric numerically invariant $R$-bilinear form $B$ satisfies
`LinearMap.ker B ≤ leftRadical b`, its descended form on `LeftNumericalQuotient b`
is nondegenerate. -/
theorem nondegenerate_descendLeftNumericalBilin {b : L →ₗ[R] M →ₗ[R] P}
    {B : LinearMap.BilinForm R L} (hB : IsNumericallyInvariantBilin b B) (hSymm : B.IsSymm)
    (hSep : LinearMap.ker B ≤ leftRadical b) :
    (descendLeftNumericalBilin b B hB).Nondegenerate := by
  have hL := (separatingLeft_descendLeftNumericalBilin_iff b B hB).mpr hSep
  exact ⟨hL, fun r hr ↦ hL r fun q ↦
    ((isSymm_descendLeftNumericalBilin hB hSymm).eq r q).symm ▸ hr q⟩

/-- When a bilinear pairing $b$ is left-separating, `leftNumericalQuotientMk b` is
bijective. -/
theorem bijective_leftNumericalQuotientMk_of_separatingLeft {b : L →ₗ[R] M →ₗ[R] P}
    (hSep : b.SeparatingLeft) :
    Function.Bijective (leftNumericalQuotientMk b) :=
  ⟨LinearMap.ker_eq_bot.mp
      ((ker_leftNumericalQuotientMk b).trans
        ((separatingLeft_iff_leftRadical_eq_bot b).mp hSep)),
    leftNumericalQuotientMk_surjective b⟩

end LeftNumericalDescent

section SelfNumericalDescentAndGram

variable {R : Type*} [CommRing R]

/-- Every symmetric $R$-bilinear form $B$ on $L$ is numerically invariant with respect to itself as
the self-pairing $B : L \to_R L \to_R R$. -/
theorem isNumericallyInvariantBilin_self {L : Type*} [AddCommGroup L] [Module R L]
    {B : LinearMap.BilinForm R L} (hSymm : B.IsSymm) :
    IsNumericallyInvariantBilin B B :=
  isNumericallyInvariantBilin_of_isSymm hSymm fun x hx y ↦
    (mem_leftRadical_iff B x).mp hx y

/-- For every symmetric $R$-bilinear form $B$ on $L$, the descended form on
`LeftNumericalQuotient B` is unconditionally nondegenerate. -/
theorem nondegenerate_descendLeftNumericalBilin_self {L : Type*} [AddCommGroup L] [Module R L]
    {B : LinearMap.BilinForm R L} (hSymm : B.IsSymm) :
    (descendLeftNumericalBilin B B (isNumericallyInvariantBilin_self hSymm)).Nondegenerate :=
  nondegenerate_descendLeftNumericalBilin (isNumericallyInvariantBilin_self hSymm) hSymm
    fun x hx ↦ (mem_leftRadical_iff B x).mpr fun y ↦
      by simpa using LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y

/-- Canonical $R$-bilinear isometry identifying the descended self-pairing form on
`LeftNumericalQuotient B` with $B$ whenever $B$ is symmetric and nondegenerate. -/
noncomputable def descendLeftNumericalSelfIsometryEquiv {L : Type*} [AddCommGroup L] [Module R L]
    {B : LinearMap.BilinForm R L} (hSymm : B.IsSymm) (hNondeg : B.Nondegenerate) :
    (descendLeftNumericalBilin B B (isNumericallyInvariantBilin_self hSymm)).IsometryEquiv B :=
  let eQ : L ≃ₗ[R] LeftNumericalQuotient B :=
    LinearEquiv.ofBijective (leftNumericalQuotientMk B)
      (bijective_leftNumericalQuotientMk_of_separatingLeft hNondeg.1)
  { toLinearEquiv := eQ.symm
    map_app' := fun q r ↦ by
      obtain ⟨x, rfl⟩ := leftNumericalQuotientMk_surjective B q
      obtain ⟨y, rfl⟩ := leftNumericalQuotientMk_surjective B r
      exact (congrArg₂ (fun u v ↦ B u v) (eQ.symm_apply_apply x) (eQ.symm_apply_apply y)).trans
        (descendLeftNumericalBilin_mk B B (isNumericallyInvariantBilin_self hSymm) x y).symm }

/-- Underlying linear equivalence of `descendLeftNumericalSelfIsometryEquiv`. -/
theorem descendLeftNumericalSelfIsometryEquiv_def {L : Type*} [AddCommGroup L] [Module R L]
    {B : LinearMap.BilinForm R L} (hSymm : B.IsSymm) (hNondeg : B.Nondegenerate) :
    (descendLeftNumericalSelfIsometryEquiv hSymm hNondeg).toLinearEquiv =
      (LinearEquiv.ofBijective (leftNumericalQuotientMk B)
        (bijective_leftNumericalQuotientMk_of_separatingLeft hNondeg.1)).symm := rfl

/-- The inverse of `descendLeftNumericalSelfIsometryEquiv` is the numerical quotient map
`leftNumericalQuotientMk B`. -/
@[simp] theorem descendLeftNumericalSelfIsometryEquiv_symm_apply {L : Type*}
    [AddCommGroup L] [Module R L] {B : LinearMap.BilinForm R L} (hSymm : B.IsSymm)
    (hNondeg : B.Nondegenerate) (x : L) :
    (descendLeftNumericalSelfIsometryEquiv hSymm hNondeg).symm x =
      leftNumericalQuotientMk B x := rfl

/-- Evaluating `descendLeftNumericalSelfIsometryEquiv` on the quotient class of `x` recovers `x`.
-/
@[simp] theorem descendLeftNumericalSelfIsometryEquiv_mk {L : Type*} [AddCommGroup L]
    [Module R L] {B : LinearMap.BilinForm R L} (hSymm : B.IsSymm) (hNondeg : B.Nondegenerate)
    (x : L) :
    descendLeftNumericalSelfIsometryEquiv hSymm hNondeg (leftNumericalQuotientMk B x) =
      x := by
  rw [← descendLeftNumericalSelfIsometryEquiv_symm_apply hSymm hNondeg x]
  exact (descendLeftNumericalSelfIsometryEquiv hSymm hNondeg).toLinearEquiv.apply_symm_apply x

/-- Over any commutative ring $R$, if an $R$-module $M$ admits a finite basis $b$ whose Gram matrix
`LinearMap.BilinForm.toMatrix b B` has unit determinant in $R$, then $B$ is nondegenerate. -/
theorem nondegenerate_of_isUnit_det_toMatrix {M ι : Type*} [AddCommGroup M] [Module R M]
    [Fintype ι] [DecidableEq ι] {B : LinearMap.BilinForm R M} (b : Module.Basis ι R M)
    (hdet : IsUnit (LinearMap.BilinForm.toMatrix b B).det) : B.Nondegenerate :=
  (LinearMap.BilinForm.nondegenerate_toMatrix_iff b).mp
    (Matrix.Nondegenerate.of_det_mem_nonZeroDivisors hdet.mem_nonZeroDivisors)

end SelfNumericalDescentAndGram

section HyperbolicPairIsometry

variable {R : Type*} [CommSemiring R]

/-- A pair $(\xi, F)$ in an $R$-module $M$ equipped with an $R$-bilinear form $B$ is a relative
hyperplane–fibre pair of degree $d \in R$ if $B(\xi, \xi) = d$, $B(\xi, F) = 1$, and
$B(F, F) = 0$. -/
def IsHyperbolicSectionFibrePair {M : Type*} [AddCommMonoid M] [Module R M]
    (B : LinearMap.BilinForm R M) (d : R) (ξ F : M) : Prop :=
  B ξ ξ = d ∧ B ξ F = 1 ∧ B F F = 0

/-- Characterization of `AlgebraicGeometry.ProjectiveBundle.IsHyperbolicSectionFibrePair` by the
three intersection identities $B(\xi, \xi) = d$, $B(\xi, F) = 1$, and $B(F, F) = 0$. -/
@[simp] theorem isHyperbolicSectionFibrePair_iff {M : Type*} [AddCommMonoid M] [Module R M]
    (B : LinearMap.BilinForm R M) (d : R) (ξ F : M) :
    IsHyperbolicSectionFibrePair B d ξ F ↔ B ξ ξ = d ∧ B ξ F = 1 ∧ B F F = 0 := Iff.rfl

/-- Bilinear isometric equivalences preserve relative hyperplane–fibre pairs of degree $d$. -/
theorem isHyperbolicSectionFibrePair_isometryEquiv_iff {M₁ M₂ : Type*} [AddCommMonoid M₁]
    [Module R M₁] [AddCommMonoid M₂] [Module R M₂] {B₁ : LinearMap.BilinForm R M₁}
    {B₂ : LinearMap.BilinForm R M₂} (e : B₁.IsometryEquiv B₂) (d : R) (ξ F : M₁) :
    IsHyperbolicSectionFibrePair B₂ d (e ξ) (e F) ↔ IsHyperbolicSectionFibrePair B₁ d ξ F := by
  simp [IsHyperbolicSectionFibrePair]

end HyperbolicPairIsometry

section HyperbolicPlaneSplitting

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For a symmetric bilinear form $B$, the $2 \times 2$ Gram matrix of a relative hyperplane–fibre
pair $(\xi, F)$ of degree $d$ is $\begin{pmatrix} d & 1 \\ 1 & 0 \end{pmatrix}$. -/
theorem IsHyperbolicSectionFibrePair.toMatrixAux_eq {B : LinearMap.BilinForm R M} {d : R}
    {ξ F : M} (hSymm : B.IsSymm) (h : IsHyperbolicSectionFibrePair B d ξ F) :
    LinearMap.BilinForm.toMatrixAux ![ξ, F] B =
      Matrix.of fun | 0, 0 => d | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0 := by
  ext i j; fin_cases i <;> fin_cases j
  · simp [h.1]
  · simp [h.2.1]
  · simp [hSymm.eq F ξ, h.2.1]
  · simp [h.2.2]

/-- For a symmetric bilinear form $B$, the $2 \times 2$ Gram matrix of any relative
hyperplane–fibre pair $(\xi, F)$ of degree $d$ has determinant $-1$. -/
theorem IsHyperbolicSectionFibrePair.gram_det_eq_neg_one {B : LinearMap.BilinForm R M} {d : R}
    {ξ F : M} (hSymm : B.IsSymm) (h : IsHyperbolicSectionFibrePair B d ξ F) :
    (LinearMap.BilinForm.toMatrixAux ![ξ, F] B).det = -1 := by
  rw [h.toMatrixAux_eq hSymm, Matrix.det_fin_two]; simp

/-- The $2 \times 2$ Gram determinant of a symmetric relative hyperplane–fibre pair $(\xi, F)$ is a
unit in $R$. -/
theorem IsHyperbolicSectionFibrePair.isUnit_gram_det {B : LinearMap.BilinForm R M} {d : R}
    {ξ F : M} (hSymm : B.IsSymm) (h : IsHyperbolicSectionFibrePair B d ξ F) :
    IsUnit (LinearMap.BilinForm.toMatrixAux ![ξ, F] B).det :=
  (h.gram_det_eq_neg_one hSymm) ▸ isUnit_one.neg

/-- Over any commutative ring $R$, any symmetric relative hyperplane–fibre pair $(\xi, F)$ is
$R$-linearly independent. -/
theorem IsHyperbolicSectionFibrePair.linearIndependent {B : LinearMap.BilinForm R M} {d : R}
    {ξ F : M} (hSymm : B.IsSymm) (h : IsHyperbolicSectionFibrePair B d ξ F) :
    LinearIndependent R ![ξ, F] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hsum : g 0 • ξ + g 1 • F = 0 := by simpa [Fin.sum_univ_two] using hg
  have ha : g 0 = 0 := by simpa [h.2.1, h.2.2] using congrArg (fun x ↦ B x F) hsum
  have hb : g 1 = 0 := by simpa [ha, hSymm.eq F ξ, h.2.1] using congrArg (fun x ↦ B x ξ) hsum
  intro i; fin_cases i <;> assumption

/-- Over a nontrivial commutative ring $R$, the hyperplane class $\xi$ of a relative
hyperplane–fibre pair is nonzero. -/
theorem IsHyperbolicSectionFibrePair.left_ne_zero [Nontrivial R] {B : LinearMap.BilinForm R M}
    {d : R} {ξ F : M} (h : IsHyperbolicSectionFibrePair B d ξ F) : ξ ≠ 0 := fun h0 ↦ by
  have h1 := h.2.1; rw [h0, LinearMap.BilinForm.zero_left] at h1; exact zero_ne_one h1

/-- Over a nontrivial commutative ring $R$, the fibre class $F$ of a relative hyperplane–fibre pair
is nonzero. -/
theorem IsHyperbolicSectionFibrePair.right_ne_zero [Nontrivial R] {B : LinearMap.BilinForm R M}
    {d : R} {ξ F : M} (h : IsHyperbolicSectionFibrePair B d ξ F) : F ≠ 0 := fun h0 ↦ by
  have h1 := h.2.1; rw [h0, LinearMap.BilinForm.zero_right] at h1; exact zero_ne_one h1

/-- Translating $\xi \mapsto \xi + l \cdot F$ along a symmetric bilinear form shifts the degree of
a relative hyperplane–fibre pair from $d$ to $d + 2l$. -/
theorem IsHyperbolicSectionFibrePair.add_smul_right {B : LinearMap.BilinForm R M} {d : R}
    {ξ F : M} (hSymm : B.IsSymm) (h : IsHyperbolicSectionFibrePair B d ξ F) (l : R) :
    IsHyperbolicSectionFibrePair B (d + 2 * l) (ξ + l • F) F := by
  refine ⟨?_, by simp [h.2.1, h.2.2], h.2.2⟩
  simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
    LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hSymm.eq F ξ,
    h.1, h.2.1, h.2.2]; ring

/-- Orthogonal complement submodule $\{x \in M \mid B(x, \xi) = 0 \land B(x, F) = 0\}$ of a pair
$(\xi, F)$ with respect to an $R$-bilinear form $B$. -/
def planeOrthogonal (B : LinearMap.BilinForm R M) (ξ F : M) : Submodule R M :=
  LinearMap.ker (B.flip ξ) ⊓ LinearMap.ker (B.flip F)

/-- Definitional unfolding of `planeOrthogonal` as an intersection of flipped kernels. -/
theorem planeOrthogonal_def (B : LinearMap.BilinForm R M) (ξ F : M) :
    planeOrthogonal B ξ F = LinearMap.ker (B.flip ξ) ⊓ LinearMap.ker (B.flip F) := rfl

/-- Membership in `AlgebraicGeometry.ProjectiveBundle.planeOrthogonal` means $B(x, \xi) = 0$ and
$B(x, F) = 0$. -/
@[simp] theorem mem_planeOrthogonal_iff (B : LinearMap.BilinForm R M) (ξ F x : M) :
    x ∈ planeOrthogonal B ξ F ↔ B x ξ = 0 ∧ B x F = 0 := Iff.rfl

/-- Linear endomorphism $x \mapsto x - B(x, F)\xi - (B(x, \xi) - d\,B(x, F))F$ projecting along a
pair $(\xi, F)$ of nominal degree $d$ with respect to an $R$-bilinear form $B$. -/
def planeOrthogonalProj (B : LinearMap.BilinForm R M) (d : R) (ξ F : M) : M →ₗ[R] M :=
  LinearMap.id - (B.flip F).smulRight ξ - (B.flip ξ - d • B.flip F).smulRight F

/-- Definitional unfolding of `planeOrthogonalProj` as an $R$-linear endomorphism. -/
theorem planeOrthogonalProj_def (B : LinearMap.BilinForm R M) (d : R) (ξ F : M) :
    planeOrthogonalProj B d ξ F =
      LinearMap.id - (B.flip F).smulRight ξ - (B.flip ξ - d • B.flip F).smulRight F := rfl

/-- Pointwise formula for `AlgebraicGeometry.ProjectiveBundle.planeOrthogonalProj`. -/
@[simp] theorem planeOrthogonalProj_apply (B : LinearMap.BilinForm R M) (d : R)
    (ξ F x : M) : planeOrthogonalProj B d ξ F x = x - B x F • ξ - (B x ξ - d * B x F) • F := by
  simp [planeOrthogonalProj_def, smul_eq_mul]

/-- `AlgebraicGeometry.ProjectiveBundle.planeOrthogonalProj` acts as the identity on elements of
`AlgebraicGeometry.ProjectiveBundle.planeOrthogonal`. -/
theorem planeOrthogonalProj_eq_self_of_mem {B : LinearMap.BilinForm R M} {d : R} {ξ F x : M}
    (hx : x ∈ planeOrthogonal B ξ F) : planeOrthogonalProj B d ξ F x = x := by
  rcases (mem_planeOrthogonal_iff B ξ F x).mp hx with ⟨hxξ, hxF⟩; simp [hxξ, hxF]

/-- For a symmetric relative hyperplane–fibre pair $(\xi, F)$ of degree $d$,
`AlgebraicGeometry.ProjectiveBundle.planeOrthogonalProj` lands in
`AlgebraicGeometry.ProjectiveBundle.planeOrthogonal`. -/
theorem IsHyperbolicSectionFibrePair.planeOrthogonalProj_mem {B : LinearMap.BilinForm R M} {d : R}
    {ξ F : M} (hSymm : B.IsSymm) (h : IsHyperbolicSectionFibrePair B d ξ F) (x : M) :
    planeOrthogonalProj B d ξ F x ∈ planeOrthogonal B ξ F := by
  rw [mem_planeOrthogonal_iff]; refine ⟨?_, ?_⟩
  · simp only [planeOrthogonalProj_apply, LinearMap.BilinForm.sub_left,
      LinearMap.BilinForm.smul_left, hSymm.eq F ξ, h.1, h.2.1]; ring
  · simp only [planeOrthogonalProj_apply, LinearMap.BilinForm.sub_left,
      LinearMap.BilinForm.smul_left, h.2.1, h.2.2]; ring

/-- Canonical orthogonal direct-sum $R$-linear equivalence
$P_{\xi, F}^\perp \oplus (R \times R) \simeq_R M$ induced by a symmetric relative hyperplane–fibre
pair $(\xi, F)$ of degree $d$. -/
def planeOrthogonalEquiv {B : LinearMap.BilinForm R M} {d : R} {ξ F : M} (hSymm : B.IsSymm)
    (h : IsHyperbolicSectionFibrePair B d ξ F) : (planeOrthogonal B ξ F × (R × R)) ≃ₗ[R] M where
  toFun p := p.1.val + p.2.1 • ξ + p.2.2 • F
  invFun x := (⟨planeOrthogonalProj B d ξ F x, h.planeOrthogonalProj_mem hSymm x⟩,
    (B x F, B x ξ - d * B x F))
  map_add' p₁ p₂ := by simp [add_smul]; abel
  map_smul' r p := by simp [smul_add, mul_smul]
  left_inv p := by
    rcases p with ⟨⟨u, hu⟩, ⟨a, b⟩⟩
    rcases (mem_planeOrthogonal_iff B ξ F u).mp hu with ⟨huξ, huF⟩
    have hF : B (u + a • ξ + b • F) F = a := by simp [huF, h.2.1, h.2.2]
    have hξ : B (u + a • ξ + b • F) ξ = d * a + b := by
      simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left, huξ,
        hSymm.eq F ξ, h.1, h.2.1]; ring
    ext
    · simp only [planeOrthogonalProj_apply, hF, hξ]
      have hsub : d * a + b - d * a = b := by ring
      rw [hsub]; abel
    · exact hF
    · dsimp only; rw [hξ, hF]; ring
  right_inv x := by simp only [planeOrthogonalProj_apply]; abel

/-- Forward formula for `planeOrthogonalEquiv`: $(u, (a, b)) \mapsto u + a\xi + b F$. -/
@[simp] theorem planeOrthogonalEquiv_apply {B : LinearMap.BilinForm R M} {d : R}
    {ξ F : M} (hSymm : B.IsSymm) (h : IsHyperbolicSectionFibrePair B d ξ F)
    (p : planeOrthogonal B ξ F × (R × R)) :
    planeOrthogonalEquiv hSymm h p = p.1.val + p.2.1 • ξ + p.2.2 • F := rfl

/-- Inverse formula for `planeOrthogonalEquiv`, splitting $x$ into its orthogonal projection and
$(\xi, F)$-coordinates. -/
@[simp] theorem planeOrthogonalEquiv_symm_apply {B : LinearMap.BilinForm R M} {d : R}
    {ξ F : M} (hSymm : B.IsSymm) (h : IsHyperbolicSectionFibrePair B d ξ F) (x : M) :
    (planeOrthogonalEquiv hSymm h).symm x =
      (⟨planeOrthogonalProj B d ξ F x, h.planeOrthogonalProj_mem hSymm x⟩,
        (B x F, B x ξ - d * B x F)) := rfl

/-- Under `AlgebraicGeometry.ProjectiveBundle.planeOrthogonalEquiv`, $B$ decomposes orthogonally as
$B$ on $P_{\xi, F}^\perp$ plus $d a_1 a_2 + a_1 b_2 + b_1 a_2$. -/
theorem bilin_planeOrthogonalEquiv {B : LinearMap.BilinForm R M} {d : R} {ξ F : M}
    (hSymm : B.IsSymm) (h : IsHyperbolicSectionFibrePair B d ξ F)
    (p₁ p₂ : planeOrthogonal B ξ F × (R × R)) :
    B (planeOrthogonalEquiv hSymm h p₁) (planeOrthogonalEquiv hSymm h p₂) =
      B p₁.1.val p₂.1.val + (d * p₁.2.1 * p₂.2.1 + p₁.2.1 * p₂.2.2 + p₁.2.2 * p₂.2.1) := by
  rcases p₁ with ⟨⟨u₁, hu₁⟩, ⟨a₁, b₁⟩⟩; rcases p₂ with ⟨⟨u₂, hu₂⟩, ⟨a₂, b₂⟩⟩
  rcases (mem_planeOrthogonal_iff B ξ F u₁).mp hu₁ with ⟨hu₁ξ, hu₁F⟩
  rcases (mem_planeOrthogonal_iff B ξ F u₂).mp hu₂ with ⟨hu₂ξ, hu₂F⟩
  have hξu₂ : B ξ u₂ = 0 := (hSymm.eq ξ u₂).trans hu₂ξ
  have hFu₂ : B F u₂ = 0 := (hSymm.eq F u₂).trans hu₂F
  simp only [planeOrthogonalEquiv_apply, LinearMap.BilinForm.add_left,
    LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
    hu₁ξ, hu₁F, hξu₂, hFu₂, hSymm.eq F ξ, h.1, h.2.1, h.2.2]; ring

end HyperbolicPlaneSplitting

section ProjectiveBundleDirectSum

variable {R MB M : Type*} [CommRing R]
variable [AddCommGroup MB] [Module R MB]
variable [AddCommGroup M] [Module R M]

/-- Leray–Hirsch projective-bundle direct-sum homomorphism $M_B \times R \to_R M$ sending
$(b, a) \mapsto \pi^*(b) + a \xi$. -/
def projBundleDirectSumMap (pullback : MB →ₗ[R] M) (ξ : M) : MB × R →ₗ[R] M :=
  pullback.comp (LinearMap.fst R MB R) + (LinearMap.id.smulRight ξ).comp (LinearMap.snd R MB R)

/-- Definitional unfolding of `projBundleDirectSumMap` via product projections. -/
theorem projBundleDirectSumMap_def (pullback : MB →ₗ[R] M) (ξ : M) :
    projBundleDirectSumMap pullback ξ =
      pullback.comp (LinearMap.fst R MB R) +
        (LinearMap.id.smulRight ξ).comp (LinearMap.snd R MB R) := rfl

/-- Pointwise evaluation of `AlgebraicGeometry.ProjectiveBundle.projBundleDirectSumMap`. -/
@[simp] theorem projBundleDirectSumMap_apply (pullback : MB →ₗ[R] M) (ξ : M)
    (p : MB × R) : projBundleDirectSumMap pullback ξ p = pullback p.1 + p.2 • ξ := rfl

/-- Applying a fibre-degree functional $\delta : M \to_R R$ with $\delta(\pi^*(b)) = 0$ and
$\delta(\xi) = 1$ to $\pi^*(b) + a\xi$ recovers $a$. -/
theorem fibreDeg_projBundleDirectSumMap {pullback : MB →ₗ[R] M} {ξ : M} {fibreDeg : M →ₗ[R] R}
    (hpb : ∀ b : MB, fibreDeg (pullback b) = 0) (hξ : fibreDeg ξ = 1) (p : MB × R) :
    fibreDeg (projBundleDirectSumMap pullback ξ p) = p.2 := by
  simp [hpb p.1, hξ]

/-- Under $\delta(\pi^*(b)) = 0$ and $\delta(\xi) = 1$, $(b, a) \mapsto \pi^*(b) + a\xi$ is
injective if and only if $\pi^*$ is injective. -/
theorem injective_projBundleDirectSumMap_iff {pullback : MB →ₗ[R] M} {ξ : M}
    {fibreDeg : M →ₗ[R] R} (hpb : ∀ b : MB, fibreDeg (pullback b) = 0) (hξ : fibreDeg ξ = 1) :
    Function.Injective (projBundleDirectSumMap pullback ξ) ↔ Function.Injective pullback := by
  refine ⟨fun hInj b₁ b₂ hb ↦ ?_, fun hInj p₁ p₂ hp ↦ ?_⟩
  · exact congrArg Prod.fst (hInj (a₁ := (b₁, 0)) (a₂ := (b₂, 0)) (by simpa using hb))
  · have ha : p₁.2 = p₂.2 := by
      have hf := congrArg fibreDeg hp
      rwa [fibreDeg_projBundleDirectSumMap hpb hξ, fibreDeg_projBundleDirectSumMap hpb hξ] at hf
    exact Prod.ext (hInj (by simpa [projBundleDirectSumMap_apply, ha] using hp)) ha

/-- Under $\delta(\pi^*(b)) = 0$ and $\delta(\xi) = 1$, $(b, a) \mapsto \pi^*(b) + a\xi$ is
surjective if and only if $x - \delta(x)\xi \in \mathrm{im}(\pi^*)$ for every $x \in M$. -/
theorem surjective_projBundleDirectSumMap_iff {pullback : MB →ₗ[R] M} {ξ : M}
    {fibreDeg : M →ₗ[R] R} (hpb : ∀ b : MB, fibreDeg (pullback b) = 0) (hξ : fibreDeg ξ = 1) :
    Function.Surjective (projBundleDirectSumMap pullback ξ) ↔
      ∀ x : M, x - fibreDeg x • ξ ∈ LinearMap.range pullback := by
  refine ⟨fun hSurj x ↦ ?_, fun hSpan x ↦ ?_⟩
  · rcases hSurj x with ⟨p, rfl⟩; rw [fibreDeg_projBundleDirectSumMap hpb hξ]; exact ⟨p.1, by simp⟩
  · rcases hSpan x with ⟨b, hb⟩
    exact ⟨(b, fibreDeg x), by rw [projBundleDirectSumMap_apply, hb, sub_add_cancel]⟩

/-- Canonical Leray–Hirsch direct-sum $R$-linear equivalence $M_B \times R \simeq_R M$ sending
$(b, a) \mapsto \pi^*(b) + a\xi$ when $\pi^*$ is injective, $\delta(\pi^*(b)) = 0$,
$\delta(\xi) = 1$, and $x - \delta(x)\xi \in \mathrm{im}(\pi^*)$. -/
noncomputable def projBundleDirectSumEquiv {pullback : MB →ₗ[R] M} {ξ : M} {fibreDeg : M →ₗ[R] R}
    (hInj : Function.Injective pullback) (hpb : ∀ b : MB, fibreDeg (pullback b) = 0)
    (hξ : fibreDeg ξ = 1) (hSpan : ∀ x : M, x - fibreDeg x • ξ ∈ LinearMap.range pullback) :
    (MB × R) ≃ₗ[R] M :=
  LinearEquiv.ofBijective (projBundleDirectSumMap pullback ξ)
    ⟨(injective_projBundleDirectSumMap_iff hpb hξ).mpr hInj,
      (surjective_projBundleDirectSumMap_iff hpb hξ).mpr hSpan⟩

/-- Definitional unfolding of `projBundleDirectSumEquiv` via `LinearEquiv.ofBijective`. -/
theorem projBundleDirectSumEquiv_def {pullback : MB →ₗ[R] M} {ξ : M} {fibreDeg : M →ₗ[R] R}
    (hInj : Function.Injective pullback) (hpb : ∀ b : MB, fibreDeg (pullback b) = 0)
    (hξ : fibreDeg ξ = 1) (hSpan : ∀ x : M, x - fibreDeg x • ξ ∈ LinearMap.range pullback) :
    projBundleDirectSumEquiv hInj hpb hξ hSpan =
      LinearEquiv.ofBijective (projBundleDirectSumMap pullback ξ)
        ⟨(injective_projBundleDirectSumMap_iff hpb hξ).mpr hInj,
          (surjective_projBundleDirectSumMap_iff hpb hξ).mpr hSpan⟩ := rfl

/-- Forward formula for `projBundleDirectSumEquiv`: $(b, a) \mapsto \pi^*(b) + a\xi$. -/
@[simp] theorem projBundleDirectSumEquiv_apply {pullback : MB →ₗ[R] M} {ξ : M}
    {fibreDeg : M →ₗ[R] R} (hInj : Function.Injective pullback)
    (hpb : ∀ b : MB, fibreDeg (pullback b) = 0) (hξ : fibreDeg ξ = 1)
    (hSpan : ∀ x : M, x - fibreDeg x • ξ ∈ LinearMap.range pullback) (p : MB × R) :
    projBundleDirectSumEquiv hInj hpb hξ hSpan p = pullback p.1 + p.2 • ξ := rfl

/-- The second coordinate of `(projBundleDirectSumEquiv hInj hpb hξ hSpan).symm x` equals
`fibreDeg x`. -/
@[simp] theorem projBundleDirectSumEquiv_symm_snd {pullback : MB →ₗ[R] M} {ξ : M}
    {fibreDeg : M →ₗ[R] R} (hInj : Function.Injective pullback)
    (hpb : ∀ b : MB, fibreDeg (pullback b) = 0) (hξ : fibreDeg ξ = 1)
    (hSpan : ∀ x : M, x - fibreDeg x • ξ ∈ LinearMap.range pullback) (x : M) :
    ((projBundleDirectSumEquiv hInj hpb hξ hSpan).symm x).2 = fibreDeg x := by
  let e := projBundleDirectSumEquiv hInj hpb hξ hSpan
  have hf := congrArg fibreDeg (e.apply_symm_apply x)
  rw [projBundleDirectSumEquiv_apply] at hf
  have h0 : fibreDeg (pullback (e.symm x).1 + (e.symm x).2 • ξ) = (e.symm x).2 := by simp [hpb, hξ]
  exact h0.symm.trans hf

/-- The inverse of `projBundleDirectSumEquiv` sends `pullback b` to `(b, 0)`. -/
@[simp] theorem projBundleDirectSumEquiv_symm_pullback {pullback : MB →ₗ[R] M} {ξ : M}
    {fibreDeg : M →ₗ[R] R} (hInj : Function.Injective pullback)
    (hpb : ∀ b : MB, fibreDeg (pullback b) = 0) (hξ : fibreDeg ξ = 1)
    (hSpan : ∀ x : M, x - fibreDeg x • ξ ∈ LinearMap.range pullback) (b : MB) :
    (projBundleDirectSumEquiv hInj hpb hξ hSpan).symm (pullback b) = (b, 0) :=
  (projBundleDirectSumEquiv hInj hpb hξ hSpan).symm_apply_eq.mpr (by simp)

/-- The inverse of `projBundleDirectSumEquiv` sends $\xi$ to `(0, 1)`. -/
@[simp] theorem projBundleDirectSumEquiv_symm_xi {pullback : MB →ₗ[R] M} {ξ : M}
    {fibreDeg : M →ₗ[R] R} (hInj : Function.Injective pullback)
    (hpb : ∀ b : MB, fibreDeg (pullback b) = 0) (hξ : fibreDeg ξ = 1)
    (hSpan : ∀ x : M, x - fibreDeg x • ξ ∈ LinearMap.range pullback) :
    (projBundleDirectSumEquiv hInj hpb hξ hSpan).symm ξ = (0, 1) :=
  (projBundleDirectSumEquiv hInj hpb hξ hSpan).symm_apply_eq.mpr (by simp)

/-- Specialization of `AlgebraicGeometry.ProjectiveBundle.projBundleDirectSumEquiv` to the
intersection-with-fibre functional `B.flip F` for an $R$-bilinear form $B$ on $M$ satisfying
injectivity of $\pi^*$, $B(\pi^*(b), F) = 0$, $B(\xi, F) = 1$, and
$x - B(x, F)\xi \in \mathrm{im}(\pi^*)$. -/
noncomputable def projBundleNeronSeveriDirectSumEquiv {B : LinearMap.BilinForm R M} {ξ F : M}
    {pullback : MB →ₗ[R] M} (hInj : Function.Injective pullback)
    (hpb : ∀ b : MB, B (pullback b) F = 0) (hξ : B ξ F = 1)
    (hSpan : ∀ x : M, x - B x F • ξ ∈ LinearMap.range pullback) : (MB × R) ≃ₗ[R] M :=
  projBundleDirectSumEquiv (fibreDeg := B.flip F) hInj hpb hξ hSpan

/-- Definitional unfolding of `projBundleNeronSeveriDirectSumEquiv` via
`projBundleDirectSumEquiv`. -/
theorem projBundleNeronSeveriDirectSumEquiv_def {B : LinearMap.BilinForm R M} {ξ F : M}
    {pullback : MB →ₗ[R] M} (hInj : Function.Injective pullback)
    (hpb : ∀ b : MB, B (pullback b) F = 0) (hξ : B ξ F = 1)
    (hSpan : ∀ x : M, x - B x F • ξ ∈ LinearMap.range pullback) :
    projBundleNeronSeveriDirectSumEquiv hInj hpb hξ hSpan =
      projBundleDirectSumEquiv (fibreDeg := B.flip F) hInj hpb hξ hSpan := rfl

/-- Forward formula for `projBundleNeronSeveriDirectSumEquiv`: $(b, a) \mapsto \pi^*(b) + a\xi$. -/
@[simp] theorem projBundleNeronSeveriDirectSumEquiv_apply {B : LinearMap.BilinForm R M}
    {ξ F : M} {pullback : MB →ₗ[R] M} (hInj : Function.Injective pullback)
    (hpb : ∀ b : MB, B (pullback b) F = 0) (hξ : B ξ F = 1)
    (hSpan : ∀ x : M, x - B x F • ξ ∈ LinearMap.range pullback) (p : MB × R) :
    projBundleNeronSeveriDirectSumEquiv hInj hpb hξ hSpan p = pullback p.1 + p.2 • ξ := rfl

/-- The second coordinate of `(projBundleNeronSeveriDirectSumEquiv hInj hpb hξ hSpan).symm x`
equals $B(x, F)$. -/
@[simp] theorem projBundleNeronSeveriDirectSumEquiv_symm_snd {B : LinearMap.BilinForm R M}
    {ξ F : M} {pullback : MB →ₗ[R] M} (hInj : Function.Injective pullback)
    (hpb : ∀ b : MB, B (pullback b) F = 0) (hξ : B ξ F = 1)
    (hSpan : ∀ x : M, x - B x F • ξ ∈ LinearMap.range pullback) (x : M) :
    ((projBundleNeronSeveriDirectSumEquiv hInj hpb hξ hSpan).symm x).2 = B x F :=
  projBundleDirectSumEquiv_symm_snd (fibreDeg := B.flip F) hInj hpb hξ hSpan x

/-- The inverse of `projBundleNeronSeveriDirectSumEquiv` sends `pullback b` to `(b, 0)`. -/
@[simp] theorem projBundleNeronSeveriDirectSumEquiv_symm_pullback
    {B : LinearMap.BilinForm R M} {ξ F : M} {pullback : MB →ₗ[R] M}
    (hInj : Function.Injective pullback) (hpb : ∀ b : MB, B (pullback b) F = 0) (hξ : B ξ F = 1)
    (hSpan : ∀ x : M, x - B x F • ξ ∈ LinearMap.range pullback) (b : MB) :
    (projBundleNeronSeveriDirectSumEquiv hInj hpb hξ hSpan).symm (pullback b) = (b, 0) :=
  projBundleDirectSumEquiv_symm_pullback (fibreDeg := B.flip F) hInj hpb hξ hSpan b

/-- The inverse of `projBundleNeronSeveriDirectSumEquiv` sends $\xi$ to `(0, 1)`. -/
@[simp] theorem projBundleNeronSeveriDirectSumEquiv_symm_xi {B : LinearMap.BilinForm R M}
    {ξ F : M} {pullback : MB →ₗ[R] M} (hInj : Function.Injective pullback)
    (hpb : ∀ b : MB, B (pullback b) F = 0) (hξ : B ξ F = 1)
    (hSpan : ∀ x : M, x - B x F • ξ ∈ LinearMap.range pullback) :
    (projBundleNeronSeveriDirectSumEquiv hInj hpb hξ hSpan).symm ξ = (0, 1) :=
  projBundleDirectSumEquiv_symm_xi (fibreDeg := B.flip F) hInj hpb hξ hSpan

end ProjectiveBundleDirectSum

section NumericalInvarianceWitnesses

/-- Asymmetric $\mathbb{Z}$-bilinear pairing $b((a, c))(t) = a t$ from
$\mathbb{Z} \times \mathbb{Z}$ and $\mathbb{Z}$ to $\mathbb{Z}$, whose left radical is
$\{0\} \times \mathbb{Z}$. -/
def fstScalarPairing : (ℤ × ℤ) →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun p t ↦ p.1 * t) (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ mul_assoc _ _ _)
    (fun _ _ _ ↦ mul_add _ _ _) (fun _ _ _ ↦ mul_left_comm _ _ _)

/-- Definitional unfolding of `fstScalarPairing` via `LinearMap.mk₂`. -/
theorem fstScalarPairing_def :
    fstScalarPairing =
      LinearMap.mk₂ ℤ (fun p t ↦ p.1 * t) (fun _ _ _ ↦ add_mul _ _ _)
        (fun _ _ _ ↦ mul_assoc _ _ _) (fun _ _ _ ↦ mul_add _ _ _)
        (fun _ _ _ ↦ mul_left_comm _ _ _) := rfl

/-- Pointwise evaluation of `fstScalarPairing`: `((a, c), t) ↦ a * t`. -/
@[simp] theorem fstScalarPairing_apply (p : ℤ × ℤ) (t : ℤ) :
    fstScalarPairing p t = p.1 * t := rfl

/-- Left radical characterization $\mathrm{rad}_L(b) = \{0\} \times \mathbb{Z}$ for
`AlgebraicGeometry.ProjectiveBundle.fstScalarPairing`. -/
theorem mem_leftRadical_fstScalarPairing_iff (p : ℤ × ℤ) :
    p ∈ leftRadical fstScalarPairing ↔ p.1 = 0 := by
  rw [mem_leftRadical_iff]
  exact ⟨fun h ↦ by simpa using h 1, fun hp t ↦ by simp [hp]⟩

/-- First-coordinate $\mathbb{Z}$-bilinear form $((a_1, b_1), (a_2, b_2)) \mapsto a_1 a_2$ on
$\mathbb{Z} \times \mathbb{Z}$, whose left radical is $\{0\} \times \mathbb{Z}$. -/
def fstProjectionBilinForm : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ (fun p q ↦ p.1 * q.1) (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ mul_assoc _ _ _)
    (fun _ _ _ ↦ mul_add _ _ _) (fun _ _ _ ↦ mul_left_comm _ _ _)

/-- Definitional unfolding of `fstProjectionBilinForm` via `LinearMap.mk₂`. -/
theorem fstProjectionBilinForm_def :
    fstProjectionBilinForm =
      LinearMap.mk₂ ℤ (fun p q ↦ p.1 * q.1) (fun _ _ _ ↦ add_mul _ _ _)
        (fun _ _ _ ↦ mul_assoc _ _ _) (fun _ _ _ ↦ mul_add _ _ _)
        (fun _ _ _ ↦ mul_left_comm _ _ _) := rfl

/-- Pointwise evaluation of `fstProjectionBilinForm`: `(p, q) ↦ p.1 * q.1`. -/
@[simp] theorem fstProjectionBilinForm_apply (p q : ℤ × ℤ) :
    fstProjectionBilinForm p q = p.1 * q.1 := rfl

/-- Left radical characterization $\mathrm{rad}_L(B_1) = \{0\} \times \mathbb{Z}$ for
`AlgebraicGeometry.ProjectiveBundle.fstProjectionBilinForm`. -/
theorem mem_leftRadical_fstProjectionBilinForm_iff (p : ℤ × ℤ) :
    p ∈ leftRadical fstProjectionBilinForm ↔ p.1 = 0 := by
  rw [mem_leftRadical_iff]
  exact ⟨fun h ↦ by simpa using h (1, 0), fun hp q ↦ by simp [hp]⟩

/-- Second-coordinate $\mathbb{Z}$-bilinear form $((a_1, b_1), (a_2, b_2)) \mapsto b_1 b_2$ on
$\mathbb{Z} \times \mathbb{Z}$. -/
def sndProjectionBilinForm : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ (fun p q ↦ p.2 * q.2) (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ mul_assoc _ _ _)
    (fun _ _ _ ↦ mul_add _ _ _) (fun _ _ _ ↦ mul_left_comm _ _ _)

/-- Definitional unfolding of `sndProjectionBilinForm` via `LinearMap.mk₂`. -/
theorem sndProjectionBilinForm_def :
    sndProjectionBilinForm =
      LinearMap.mk₂ ℤ (fun p q ↦ p.2 * q.2) (fun _ _ _ ↦ add_mul _ _ _)
        (fun _ _ _ ↦ mul_assoc _ _ _) (fun _ _ _ ↦ mul_add _ _ _)
        (fun _ _ _ ↦ mul_left_comm _ _ _) := rfl

/-- Pointwise evaluation of `sndProjectionBilinForm`: `(p, q) ↦ p.2 * q.2`. -/
@[simp] theorem sndProjectionBilinForm_apply (p q : ℤ × ℤ) :
    sndProjectionBilinForm p q = p.2 * q.2 := rfl

/-- Symmetry of the second-coordinate $\mathbb{Z}$-bilinear form
`AlgebraicGeometry.ProjectiveBundle.sndProjectionBilinForm`. -/
theorem isSymm_sndProjectionBilinForm : sndProjectionBilinForm.IsSymm :=
  ⟨fun p q ↦ mul_comm p.2 q.2⟩

/-- Positive non-vacuity witness for
`AlgebraicGeometry.ProjectiveBundle.IsNumericallyInvariantBilin` with respect to
`AlgebraicGeometry.ProjectiveBundle.fstScalarPairing` on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem isNumericallyInvariantBilin_fstScalarPairing :
    IsNumericallyInvariantBilin fstScalarPairing fstProjectionBilinForm :=
  isNumericallyInvariantBilin_of_isSymm ⟨fun p q ↦ mul_comm p.1 q.1⟩ fun x hx y ↦ by
    rw [mem_leftRadical_fstScalarPairing_iff] at hx
    simp [hx]

/-- Negative non-tautology witness for
`AlgebraicGeometry.ProjectiveBundle.IsNumericallyInvariantBilin` with respect to
`AlgebraicGeometry.ProjectiveBundle.fstScalarPairing`: `sndProjectionBilinForm` is symmetric yet
fails numerical invariance at $(0, 1) \in \mathrm{rad}_L(b)$. -/
theorem not_isNumericallyInvariantBilin_fstScalarPairing :
    ¬ IsNumericallyInvariantBilin fstScalarPairing sndProjectionBilinForm := by
  intro h
  have hmem : ((0 : ℤ), (1 : ℤ)) ∈ leftRadical fstScalarPairing :=
    (mem_leftRadical_fstScalarPairing_iff (0, 1)).mpr rfl
  have h0 := h.1 (0, 1) hmem (0, 1)
  simp at h0

/-- Positive non-vacuity witness for
`AlgebraicGeometry.ProjectiveBundle.IsNumericallyInvariantBilin` on $\mathbb{Z} \times \mathbb{Z}$
with nontrivial radical $\{0\} \times \mathbb{Z}$. -/
theorem isNumericallyInvariantBilin_fstProjectionBilinForm :
    IsNumericallyInvariantBilin fstProjectionBilinForm fstProjectionBilinForm :=
  isNumericallyInvariantBilin_self ⟨fun p q ↦ mul_comm p.1 q.1⟩

/-- Negative non-tautology witness for
`AlgebraicGeometry.ProjectiveBundle.IsNumericallyInvariantBilin` on $\mathbb{Z} \times \mathbb{Z}$
with respect to `fstProjectionBilinForm`. -/
theorem not_isNumericallyInvariantBilin_sndProjectionBilinForm :
    ¬ IsNumericallyInvariantBilin fstProjectionBilinForm sndProjectionBilinForm := by
  intro h
  have hmem : ((0 : ℤ), (1 : ℤ)) ∈ leftRadical fstProjectionBilinForm :=
    (mem_leftRadical_fstProjectionBilinForm_iff (0, 1)).mpr rfl
  have h0 := h.1 (0, 1) hmem (0, 1)
  simp at h0

/-- Existential positive witness for
`AlgebraicGeometry.ProjectiveBundle.IsNumericallyInvariantBilin` on $\mathbb{Z} \times \mathbb{Z}$
that is nonzero and has nontrivial left radical. -/
theorem exists_isNumericallyInvariantBilin_intProd :
    ∃ B : LinearMap.BilinForm ℤ (ℤ × ℤ),
      B ≠ 0 ∧ IsNumericallyInvariantBilin fstProjectionBilinForm B :=
  ⟨fstProjectionBilinForm, fun h0 ↦ by
    have h1 : (1 : ℤ) = 0 := by simpa using LinearMap.congr_fun₂ h0 (1, 0) (1, 0)
    exact one_ne_zero h1,
    isNumericallyInvariantBilin_fstProjectionBilinForm⟩

/-- Existential negative witness for
`AlgebraicGeometry.ProjectiveBundle.IsNumericallyInvariantBilin` on $\mathbb{Z} \times \mathbb{Z}$.
-/
theorem exists_not_isNumericallyInvariantBilin_intProd :
    ∃ B : LinearMap.BilinForm ℤ (ℤ × ℤ),
      ¬ IsNumericallyInvariantBilin fstProjectionBilinForm B :=
  ⟨sndProjectionBilinForm, not_isNumericallyInvariantBilin_sndProjectionBilinForm⟩

end NumericalInvarianceWitnesses

end BirkarProblem6.Ports

namespace BirkarProblem6.Ports

/-! ## 2. Euler-characteristic `degree` and `inter` (port of OAI `Defs.lean` and `Basic.lean`) -/

section MultiplicativeLine

variable {G : Type*} [CommGroup G]

/-- Euler-characteristic degree of a line bundle in multiplicative `Line` form.
Ported formula: `L.degree f = L.euler f - (1 : X.Line).euler f` from OAI `Defs.lean`
(`LineBundle.degree`), with `e` playing the role of `fun L => L.euler f`. -/
def lineDegree (e : G → ℤ) (L : G) : ℤ := e L - e 1

/-- Euler-characteristic intersection number of two line bundles in multiplicative `Line` form.
Ported formula: `L.inter f M = (L * M).degree f - L.degree f - M.degree f` from OAI `Defs.lean`. -/
def lineInter (e : G → ℤ) (L M : G) : ℤ := lineDegree e (L * M) - lineDegree e L - lineDegree e M

/-- Ported `degree_one` (`Basic.lean`): the trivial bundle has degree `0`. -/
@[simp] lemma lineDegree_one (e : G → ℤ) : lineDegree e 1 = 0 := sub_self _

/-- Euler-characteristic formula `L·M = χ(L⊗M) − χ(L) − χ(M) + χ(𝒪)`. -/
lemma lineInter_eq_euler (e : G → ℤ) (L K : G) :
    lineInter e L K = e (L * K) - e L - e K + e 1 := by
  simp only [lineInter, lineDegree] <;> ring

/-- Ported `inter_one` (`Basic.lean`, unconditional). -/
@[simp] lemma lineInter_one (e : G → ℤ) (L : G) : lineInter e L 1 = 0 := by
  simp only [lineInter, lineDegree, mul_one] <;> ring

/-- Ported `one_inter` (`Basic.lean`, unconditional). -/
@[simp] lemma lineOne_inter (e : G → ℤ) (L : G) : lineInter e 1 L = 0 := by
  simp only [lineInter, lineDegree, one_mul] <;> ring

/-- Ported `inter_comm` (`Basic.lean`, unconditional). -/
lemma lineInter_comm (e : G → ℤ) (L K : G) : lineInter e L K = lineInter e K L := by
  simp only [lineInter]
  rw [mul_comm L K]
  ring

/-- Surface line-bundle Euler characteristic with the surface additivity property.
`inter_mul_right` is the exact multiplicative form of OAI `LineBundle.inter_mul`
(`Basic.lean` line 92), which OAI derives from properness and `krullDim ≤ 2`; here it is
an explicit field so the Euler-characteristic definition remains self-contained. -/
structure LineEulerInterData (G : Type*) [CommGroup G] where
  euler : G → ℤ
  inter_mul_right : ∀ L K J : G, lineInter euler L (K * J) = lineInter euler L K + lineInter euler L J

/-- Ported `mul_inter` (`Basic.lean` line 99): additivity in the left factor. -/
lemma lineInter_mul_left (D : LineEulerInterData G) (L K J : G) :
    lineInter D.euler (L * K) J = lineInter D.euler L J + lineInter D.euler K J := by
  calc lineInter D.euler (L * K) J = lineInter D.euler J (L * K) :=
        lineInter_comm D.euler (L * K) J
    _ = lineInter D.euler J L + lineInter D.euler J K := D.inter_mul_right J L K
    _ = lineInter D.euler L J + lineInter D.euler K J := by
        rw [lineInter_comm D.euler J L, lineInter_comm D.euler J K]

/-- Ported `LineBundle.interHom` (`Basic.lean` line 103):
`Additive G →+ Additive G →+ ℤ` bilinear intersection homomorphism. -/
def lineInterHom (D : LineEulerInterData G) : Additive G →+ Additive G →+ ℤ where
  toFun L :=
    { toFun := fun K => lineInter D.euler L.toMul K.toMul
      map_zero' := lineInter_one D.euler L.toMul
      map_add' := fun K₁ K₂ => D.inter_mul_right L.toMul K₁.toMul K₂.toMul }
  map_zero' := by
    ext K
    exact lineOne_inter D.euler K.toMul
  map_add' L₁ L₂ := by
    ext K
    exact lineInter_mul_left D L₁.toMul L₂.toMul K.toMul

@[simp] lemma lineInterHom_apply (D : LineEulerInterData G) (L K : G) :
    lineInterHom D (Additive.ofMul L) (Additive.ofMul K) = lineInter D.euler L K := rfl

end MultiplicativeLine

section AdditivePic

variable {P : Type*} [AddCommGroup P]

/-- Degree on Picard classes via Euler characteristic (`L.euler f - (1 : X.Line).euler f`):
on `Pic`, tensor product of `L` with `𝒪` corresponds to `L + 0` and `χ(𝒪)` is `e 0`. -/
def picEulerDegree (e : P → ℤ) (L : P) : ℤ := e L - e 0

/-- Intersection number on additive Picard classes: `(L + M).degree - L.degree - M.degree`
(the additive Picard translation of `(L * M).degree f - L.degree f - M.degree f`). -/
def picInter (e : P → ℤ) (L M : P) : ℤ :=
  picEulerDegree e (L + M) - picEulerDegree e L - picEulerDegree e M

/-- Classical Euler-characteristic intersection formula `L·M = χ(L+M) − χ(L) − χ(M) + χ(0)`. -/
lemma picInter_eq_euler (e : P → ℤ) (L M : P) :
    picInter e L M = e (L + M) - e L - e M + e 0 := by
  simp only [picInter, picEulerDegree] <;> ring

/-- Ported `degree_one` on additive Picard groups. -/
@[simp] lemma picEulerDegree_zero (e : P → ℤ) : picEulerDegree e 0 = 0 := sub_self _

/-- Ported `inter_one` on additive Picard groups (unconditional). -/
@[simp] lemma picInter_zero_right (e : P → ℤ) (L : P) : picInter e L 0 = 0 := by
  simp only [picInter, picEulerDegree, add_zero] <;> ring

/-- Ported `one_inter` on additive Picard groups (unconditional). -/
@[simp] lemma picInter_zero_left (e : P → ℤ) (L : P) : picInter e 0 L = 0 := by
  simp only [picInter, picEulerDegree, zero_add] <;> ring

/-- Ported `inter_comm` on additive Picard groups (unconditional). -/
lemma picInter_comm (e : P → ℤ) (L M : P) : picInter e L M = picInter e M L := by
  simp only [picInter]
  rw [add_comm L M]
  ring

/-- Curve (dimension ≤ 1) Euler characteristic data with degree additivity.
`degree_add` is the additive form of OAI `degree_mul` (`(L * K).degree f = L.degree f + K.degree f`). -/
structure CurvePicEulerData (P : Type*) [AddCommGroup P] where
  euler : P → ℤ
  degree_add : ∀ L K : P,
    picEulerDegree euler (L + K) = picEulerDegree euler L + picEulerDegree euler K

/-- Ported `Pic.degreeHom` (`Basic.lean` line 158): degree is an additive homomorphism `P →+ ℤ`. -/
def picDegreeHom (D : CurvePicEulerData P) : P →+ ℤ where
  toFun L := picEulerDegree D.euler L
  map_zero' := picEulerDegree_zero D.euler
  map_add' := D.degree_add

@[simp] lemma picDegreeHom_apply (D : CurvePicEulerData P) (L : P) :
    picDegreeHom D L = picEulerDegree D.euler L := rfl

lemma picEulerDegree_neg (D : CurvePicEulerData P) (L : P) :
    picEulerDegree D.euler (-L) = -picEulerDegree D.euler L := map_neg (picDegreeHom D) L

lemma picEulerDegree_sub (D : CurvePicEulerData P) (L K : P) :
    picEulerDegree D.euler (L - K) = picEulerDegree D.euler L - picEulerDegree D.euler K :=
  map_sub (picDegreeHom D) L K

lemma picEulerDegree_nsmul (D : CurvePicEulerData P) (n : ℕ) (L : P) :
    picEulerDegree D.euler (n • L) = n * picEulerDegree D.euler L := by
  simpa only [nsmul_eq_mul] using map_nsmul (picDegreeHom D) n L

lemma picEulerDegree_zsmul (D : CurvePicEulerData P) (n : ℤ) (L : P) :
    picEulerDegree D.euler (n • L) = n * picEulerDegree D.euler L := by
  simpa only [smul_eq_mul, zsmul_eq_mul] using map_zsmul (picDegreeHom D) n L

/-- Surface (dimension ≤ 2) Euler characteristic data with right additivity of `inter`
(OAI `Pic.inter_add` / `LineBundle.inter_mul`). -/
structure PicEulerSurface (P : Type*) [AddCommGroup P] where
  euler : P → ℤ
  inter_add_right : ∀ L K J : P,
    picInter euler L (K + J) = picInter euler L K + picInter euler L J

/-- Ported `Pic.add_inter` (`Basic.lean` line 183): additivity in the left argument. -/
lemma picInter_add_left (D : PicEulerSurface P) (L K J : P) :
    picInter D.euler (L + K) J = picInter D.euler L J + picInter D.euler K J := by
  calc picInter D.euler (L + K) J = picInter D.euler J (L + K) := picInter_comm D.euler (L + K) J
    _ = picInter D.euler J L + picInter D.euler J K := D.inter_add_right J L K
    _ = picInter D.euler L J + picInter D.euler K J := by
        rw [picInter_comm D.euler J L, picInter_comm D.euler J K]

/-- Ported `Pic.interHom` (`Basic.lean` line 168): bilinear intersection homomorphism
`P →+ P →+ ℤ` on Picard classes. This is directly the type of `DemarkingCore.I`. -/
def picInterHom (D : PicEulerSurface P) : P →+ P →+ ℤ where
  toFun L :=
    { toFun := fun K => picInter D.euler L K
      map_zero' := picInter_zero_right D.euler L
      map_add' := fun K J => D.inter_add_right L K J }
  map_zero' := by
    ext K
    exact picInter_zero_left D.euler K
  map_add' L₁ L₂ := by
    ext K
    exact picInter_add_left D L₁ L₂ K

/-- Ported `interHom_apply` (`Basic.lean` line 176). -/
@[simp] lemma picInterHom_apply (D : PicEulerSurface P) (L K : P) :
    picInterHom D L K = picInter D.euler L K := rfl

/-- Ported `inter_inv` (`Basic.lean` line 111, additive Picard form): `L·(-K) = -(L·K)`. -/
lemma picInter_neg_right (D : PicEulerSurface P) (L K : P) :
    picInter D.euler L (-K) = -picInter D.euler L K := map_neg (picInterHom D L) K

/-- Ported `inter_div` (additive form): `L·(K - J) = L·K - L·J`. -/
lemma picInter_sub_right (D : PicEulerSurface P) (L K J : P) :
    picInter D.euler L (K - J) = picInter D.euler L K - picInter D.euler L J :=
  map_sub (picInterHom D L) K J

/-- Ported `inter_pow` (additive form): `L·(n • K) = n * (L·K)`. -/
lemma picInter_nsmul_right (D : PicEulerSurface P) (L K : P) (n : ℕ) :
    picInter D.euler L (n • K) = n * picInter D.euler L K := by
  simpa only [nsmul_eq_mul] using map_nsmul (picInterHom D L) n K

/-- Ported `inter_zpow` (additive form): `L·(n • K) = n * (L·K)` for `n : ℤ`. -/
lemma picInter_zsmul_right (D : PicEulerSurface P) (L K : P) (n : ℤ) :
    picInter D.euler L (n • K) = n * picInter D.euler L K := by
  simpa only [smul_eq_mul, zsmul_eq_mul] using map_zsmul (picInterHom D L) n K

lemma picInter_neg_left (D : PicEulerSurface P) (L K : P) :
    picInter D.euler (-L) K = -picInter D.euler L K := by
  rw [picInter_comm, picInter_neg_right, picInter_comm]

lemma picInter_sub_left (D : PicEulerSurface P) (L K J : P) :
    picInter D.euler (L - K) J = picInter D.euler L J - picInter D.euler K J := by
  rw [picInter_comm, picInter_sub_right, picInter_comm, picInter_comm D.euler J K]

lemma picInter_nsmul_left (D : PicEulerSurface P) (L K : P) (n : ℕ) :
    picInter D.euler (n • L) K = n * picInter D.euler L K := by
  rw [picInter_comm, picInter_nsmul_right, picInter_comm D.euler K L]

lemma picInter_zsmul_left (D : PicEulerSurface P) (L K : P) (n : ℤ) :
    picInter D.euler (n • L) K = n * picInter D.euler L K := by
  rw [picInter_comm, picInter_zsmul_right, picInter_comm D.euler K L]

end AdditivePic

/-! ## 3. Explicit Euler-characteristic surface intersection models (`ℙ²` and `Bl_p ℙ²`) -/

/-- Euler characteristic of `𝒪(d)` on `ℙ²`: `χ(ℙ², 𝒪(d)) = (d+1)(d+2)/2`. -/
def p2Euler (d : ℤ) : ℤ := (d + 1) * (d + 2) / 2

private lemma int_two_cases (x : ℤ) : ∃ k : ℤ, x = 2 * k ∨ x = 2 * k + 1 :=
  ⟨x / 2, by omega⟩

private lemma two_mul_p2Euler (d : ℤ) : 2 * p2Euler d = d * d + 3 * d + 2 := by
  have hdiv : 2 * p2Euler d = (d + 1) * (d + 2) := by
    have hmod : ((d + 1) * (d + 2)) % 2 = 0 := by
      obtain ⟨k, hk | hk⟩ := int_two_cases d <;> subst hk
      · have e1 : (2 * k + 1) * (2 * k + 2) = 2 * ((2 * k + 1) * (k + 1)) := by ring
        omega
      · have e2 : (2 * k + 1 + 1) * (2 * k + 1 + 2) = 2 * ((k + 1) * (2 * k + 3)) := by ring
        omega
    unfold p2Euler
    omega
  calc 2 * p2Euler d = (d + 1) * (d + 2) := hdiv
    _ = d * d + 3 * d + 2 := by ring

/-- On `Pic(ℙ²) ≅ ℤ` (`d` = degree of `𝒪(d)`), the Euler-characteristic intersection number
equals the Bézout intersection product `L * M`. -/
theorem p2Inter_eq_mul (L M : ℤ) : picInter p2Euler L M = L * M := by
  have h1 := two_mul_p2Euler (L + M)
  have h2 := two_mul_p2Euler L
  have h3 := two_mul_p2Euler M
  have h0 := two_mul_p2Euler 0
  simp only [picInter, picEulerDegree]
  ring_nf at h1 h2 h3 h0 ⊢
  omega

/-- `ℙ²` as a `PicEulerSurface` with genuine Euler characteristic `p2Euler`. -/
def p2PicEulerSurface : PicEulerSurface ℤ where
  euler := p2Euler
  inter_add_right L K J := by
    simp only [p2Inter_eq_mul] <;> ring

/-- `𝒪(1)` squared on `ℙ²` is `1`: `O(1)·O(1) = 1`. -/
theorem p2_O1_inter_O1 : picInter p2Euler 1 1 = 1 := by
  rw [p2Inter_eq_mul]
  norm_num

/-- Anticanonical divisor `O(-K_{ℙ²}) = O(3)` paired with a line class has intersection `3`:
`(-K_{ℙ²})·line = 3`. -/
theorem p2_anticanonical_inter_line : picInter p2Euler 3 1 = 3 := by
  rw [p2Inter_eq_mul]
  norm_num

/-- Fano degree bound on `ℙ²` (`hdeg` shape): for any curve class of degree `C ≥ 1`,
`(-K_{ℙ²})·C = 3 * C ≥ 3`, and the bound is sharp (equality at `C = 1`, a line). -/
theorem p2_anticanonical_inter_ge_three (C : ℤ) (hC : 1 ≤ C) :
    3 ≤ picInter p2Euler 3 C := by
  rw [p2Inter_eq_mul]
  omega

/-- Riemann–Roch Euler characteristic of `a H + b E` on the one-point blowup `Bl_p ℙ²`
with `K = -3H + E`, `H² = 1`, `E² = -1`, `H·E = 0`:
`χ(aH + bE) = 1 + ((aH+bE)² - (aH+bE)·K)/2 = (a(a+3) - b(b-1))/2 + 1`. -/
def blowupEuler (u : ℤ × ℤ) : ℤ := (u.1 * (u.1 + 3) - u.2 * (u.2 - 1)) / 2 + 1

lemma blowupEuler_pair_eq (a b : ℤ) :
    blowupEuler (a, b) = (a * (a + 3) - b * (b - 1)) / 2 + 1 := rfl

private lemma two_mul_blowup_div (a b : ℤ) :
    2 * ((a * (a + 3) - b * (b - 1)) / 2) = a * (a + 3) - b * (b - 1) := by
  obtain ⟨k, hk | hk⟩ := int_two_cases a <;> subst hk <;>
    obtain ⟨l, hl | hl⟩ := int_two_cases b <;> subst hl
  · have e1 : (2 * k) * (2 * k + 3) = 2 * (2 * k * k + 3 * k) := by ring
    have e2 : (2 * l) * (2 * l - 1) = 2 * (2 * l * l - l) := by ring
    omega
  · have e1 : (2 * k) * (2 * k + 3) = 2 * (2 * k * k + 3 * k) := by ring
    have e2 : (2 * l + 1) * (2 * l + 1 - 1) = 2 * ((2 * l + 1) * l) := by ring
    omega
  · have e1 : (2 * k + 1) * (2 * k + 1 + 3) = 2 * (2 * k * k + 5 * k + 2) := by ring
    have e2 : (2 * l) * (2 * l - 1) = 2 * (2 * l * l - l) := by ring
    omega
  · have e1 : (2 * k + 1) * (2 * k + 1 + 3) = 2 * (2 * k * k + 5 * k + 2) := by ring
    have e2 : (2 * l + 1) * (2 * l + 1 - 1) = 2 * ((2 * l + 1) * l) := by ring
    omega

private lemma two_mul_blowupEuler (a b : ℤ) :
    2 * blowupEuler (a, b) = a * (a + 3) - b * (b - 1) + 2 := by
  rw [blowupEuler_pair_eq]
  have h := two_mul_blowup_div a b
  omega

/-- Intersection number derived from Euler characteristic on the `(H, E)` lattice of `Bl_p ℙ²`
is the exact surface intersection form `a c - b d` (`H² = 1`, `H·E = 0`, `E² = -1`). -/
theorem blowupInter_eq (a b c d : ℤ) :
    picInter blowupEuler (a, b) (c, d) = a * c - b * d := by
  have h1 := two_mul_blowupEuler (a + c) (b + d)
  have h2 := two_mul_blowupEuler a b
  have h3 := two_mul_blowupEuler c d
  have h0 := two_mul_blowupEuler 0 0
  unfold picInter picEulerDegree
  change (blowupEuler (a + c, b + d) - blowupEuler (0, 0))
      - (blowupEuler (a, b) - blowupEuler (0, 0))
      - (blowupEuler (c, d) - blowupEuler (0, 0)) = a * c - b * d
  ring_nf at h1 h2 h3 h0 ⊢
  omega

lemma blowupInter_pair (u v : ℤ × ℤ) :
    picInter blowupEuler u v = u.1 * v.1 - u.2 * v.2 := by
  rcases u with ⟨a, b⟩
  rcases v with ⟨c, d⟩
  exact blowupInter_eq a b c d

/-- The Euler-characteristic intersection form on `Bl_p ℙ²` is a `PicEulerSurface` (bilinear). -/
def blowupPicEulerSurface : PicEulerSurface (ℤ × ℤ) where
  euler := blowupEuler
  inter_add_right L K J := by
    simp only [blowupInter_pair, Prod.fst_add, Prod.snd_add] <;> ring

/-- Bundled `AddMonoidHom` intersection pairing `I : N →+ N →+ ℤ` on `Bl_p ℙ²` coming from
Euler characteristic `blowupEuler` via the ported `picInterHom` construction. -/
def blowupInterAddHom : (ℤ × ℤ) →+ (ℤ × ℤ) →+ ℤ := picInterHom blowupPicEulerSurface

lemma blowupInterAddHom_apply (u v : ℤ × ℤ) :
    blowupInterAddHom u v = u.1 * v.1 - u.2 * v.2 := blowupInter_pair u v

/-- `blowupInterAddHom` is symmetric (surface intersection commutativity). -/
theorem blowupInterAddHom_isSymm (u v : ℤ × ℤ) :
    blowupInterAddHom u v = blowupInterAddHom v u := by
  rw [blowupInterAddHom_apply, blowupInterAddHom_apply]
  ring

/-- Bilinear intersection form on `Bl_p ℙ²` as a `LinearMap.BilinForm ℤ (ℤ × ℤ)` for the
`IsHyperbolicSectionFibrePair` / Néron–Severi machine. -/
def blowupBilin : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ (fun u v => u.1 * v.1 - u.2 * v.2)
    (by intros; simp only [Prod.fst_add, Prod.snd_add] <;> ring)
    (by intros; simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)
    (by intros; simp only [Prod.fst_add, Prod.snd_add] <;> ring)
    (by intros; simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)

@[simp] lemma blowupBilin_apply (u v : ℤ × ℤ) :
    blowupBilin u v = u.1 * v.1 - u.2 * v.2 := rfl

/-- Bridge: the Euler-characteristic `inter` and `blowupBilin` agree pointwise. -/
theorem picInter_blowupEuler_eq_blowupBilin (u v : ℤ × ℤ) :
    picInter blowupEuler u v = blowupBilin u v := by
  rw [blowupInter_pair, blowupBilin_apply]

theorem blowupBilin_isSymm : blowupBilin.IsSymm :=
  ⟨fun u v => by rw [blowupBilin_apply, blowupBilin_apply]; ring⟩

/-- Hyperplane class `H = (1, 0)` (also a section of the ruling `Bl_p ℙ² → ℙ¹` given by
projection from `p` to a line at infinity). -/
def blowupXi : ℤ × ℤ := (1, 0)

/-- Fibre class `F = H - E = (1, -1)` of the ruling (strict transform of a line through `p`). -/
def blowupFibre : ℤ × ℤ := (1, -1)

/-- Section·fibre hyperbolic pair on `Bl_p ℙ²` from Euler-characteristic intersection theory:
`B(ξ, ξ) = 1`, `B(ξ, F) = 1` (`hsigF` shape), `B(F, F) = 0`. -/
theorem blowup_isHyperbolicSectionFibrePair :
    IsHyperbolicSectionFibrePair blowupBilin 1 blowupXi blowupFibre := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [blowupBilin_apply] <;> norm_num [blowupXi, blowupFibre]

/-- `F · F = 0` (`B(F,F) = 0`) on `Bl_p ℙ²`. -/
theorem blowup_fibre_self_inter : blowupBilin blowupFibre blowupFibre = 0 :=
  blowup_isHyperbolicSectionFibrePair.2.2

/-- Section·fibre intersection `H · (H - E) = 1` (`hsigF` shape). -/
theorem blowup_section_inter_fibre : blowupBilin blowupXi blowupFibre = 1 :=
  blowup_isHyperbolicSectionFibrePair.2.1

/-- Gram determinant of the section–fibre pair on `Bl_p ℙ²` is `-1` (unimodular hyperbolic plane). -/
theorem blowup_gram_det_eq_neg_one :
    (LinearMap.BilinForm.toMatrixAux ![blowupXi, blowupFibre] blowupBilin).det = -1 :=
  blowup_isHyperbolicSectionFibrePair.gram_det_eq_neg_one blowupBilin_isSymm

/-- `ξ = H` and `F = H - E` are `ℤ`-linearly independent in `Pic(Bl_p ℙ²)`. -/
theorem blowup_section_fibre_linearIndependent :
    LinearIndependent ℤ ![blowupXi, blowupFibre] :=
  blowup_isHyperbolicSectionFibrePair.linearIndependent blowupBilin_isSymm

/-- Degree-shift invariance of fibre intersection for shifted sections `ξ + l • F`:
`(ξ + l·F) · F = 1` for every `l : ℤ` (`hsigF` preserved under shifting the section by fibres). -/
theorem blowup_shifted_section_inter_fibre (l : ℤ) :
    blowupBilin (blowupXi + l • blowupFibre) blowupFibre = 1 :=
  (blowup_isHyperbolicSectionFibrePair.add_smul_right blowupBilin_isSymm l).2.1

end BirkarProblem6.Ports

namespace BirkarProblem6.Ports

/-! ## 4. Aglib geometric bridge: Euler-characteristic degree on line bundles over curves -/

section AglibCurveBridge

open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Cohomology
  AlgebraicGeometry.Scheme.Modules.Invertible
open AlgebraicGeometry.Scheme.OverField (FScheme)

universe u

/-- Aglib's actual Picard-group degree homomorphism on a smooth proper geometrically connected
field curve, with all global smoothness/product-formula inputs supplied by Aglib's proved theorems. -/
def aglibCurvePicDegree {k : Type u} [Field k] (X : FScheme k)
    (hX : AlgebraicGeometry.Scheme.OverField.Curve.Properties X) : PicardGroup X.left →+ ℤ :=
  AlgebraicGeometry.Scheme.OverField.Curve.curveDegree
    AlgebraicGeometry.Scheme.smoothFieldNormality
    AlgebraicGeometry.Scheme.normalComponentsOpen
    AlgebraicGeometry.Scheme.smoothFieldRegularity
    AlgebraicGeometry.Scheme.smoothClosedPointDimension
    AlgebraicGeometry.Scheme.smoothFieldDimension
    AlgebraicGeometry.Scheme.OverField.Curve.Picard.Degree.properCurveProductFormula X hX

/-- Coherent Euler characteristic `χ(X, L.val)` of the module sheaf of a line bundle `L`. -/
def aglibLineEuler {k : Type u} [Field k] (X : FScheme k) (L : LineBundle X.left) : ℤ :=
  moduleEulerChar X.hom L.val

/-- Line-bundle degree defined by the exact OAI Euler-characteristic formula
`L.euler f - (1 : X.Line).euler f`, with `𝒪 = trivialLineBundle` and `χ` = Aglib `moduleEulerChar`. -/
def aglibLineDegreeEuler {k : Type u} [Field k] (X : FScheme k) (L : LineBundle X.left) : ℤ :=
  aglibLineEuler X L - aglibLineEuler X (trivialLineBundle X.left)

/-- **Aglib bridge for OAI's Euler-characteristic degree formula**: on a smooth proper
geometrically connected curve over a field, `χ(X, L) − χ(X, 𝒪)` equals Aglib's actual Picard
degree `curveDegree (classOf L)`. Proved from Aglib's Riemann–Roch Euler characteristic theorem. -/
theorem aglibLineDegreeEuler_eq_curveDegree {k : Type u} [Field k] (X : FScheme k)
    (hX : AlgebraicGeometry.Scheme.OverField.Curve.Properties X) (L : LineBundle X.left) :
    aglibLineDegreeEuler X L = aglibCurvePicDegree X hX (classOf X.left L) := by
  have h1 := AlgebraicGeometry.Scheme.OverField.Curve.moduleEulerChar_eq_curveDegree_add_one_sub_genus
    X hX L
  have h0 := AlgebraicGeometry.Scheme.OverField.Curve.moduleEulerChar_eq_curveDegree_add_one_sub_genus
    X hX (trivialLineBundle X.left)
  simp only [classOf_trivial, map_zero, zero_add] at h0
  unfold aglibLineDegreeEuler aglibLineEuler aglibCurvePicDegree
  omega

/-- The Euler-characteristic degree of the trivial line bundle is `0`. -/
theorem aglibLineDegreeEuler_trivial {k : Type u} [Field k] (X : FScheme k) :
    aglibLineDegreeEuler X (trivialLineBundle X.left) = 0 := sub_self _

/-- Degree is additive under tensor product of line bundles (genuine Aglib `LineBundle` tensor). -/
theorem aglibLineDegreeEuler_tensor {k : Type u} [Field k] (X : FScheme k)
    (hX : AlgebraicGeometry.Scheme.OverField.Curve.Properties X) (L M : LineBundle X.left) :
    aglibLineDegreeEuler X (tensorLineBundle X.left L M) =
      aglibLineDegreeEuler X L + aglibLineDegreeEuler X M := by
  simp only [aglibLineDegreeEuler_eq_curveDegree, classOf_tensor]
  exact map_add (aglibCurvePicDegree X hX) _ _

/-- Degree negates under dual line bundle (`L⁻¹` in the multiplicative `Line` group). -/
theorem aglibLineDegreeEuler_dual {k : Type u} [Field k] (X : FScheme k)
    (hX : AlgebraicGeometry.Scheme.OverField.Curve.Properties X) (L : LineBundle X.left) :
    aglibLineDegreeEuler X (dualLineBundle X.left L) = -aglibLineDegreeEuler X L := by
  simp only [aglibLineDegreeEuler_eq_curveDegree, classOf_dual]
  exact map_neg (aglibCurvePicDegree X hX) _

/-- Picard-class equality implies equality of Euler-characteristic line-bundle degrees. -/
theorem aglibLineDegreeEuler_eq_of_classOf_eq {k : Type u} [Field k] (X : FScheme k)
    (hX : AlgebraicGeometry.Scheme.OverField.Curve.Properties X) (L M : LineBundle X.left)
    (h : classOf X.left L = classOf X.left M) : aglibLineDegreeEuler X L = aglibLineDegreeEuler X M := by
  rw [aglibLineDegreeEuler_eq_curveDegree X hX L, aglibLineDegreeEuler_eq_curveDegree X hX M, h]

/-- Additivity of the bundled curve Picard degree homomorphism (`degreeHom` on a curve). -/
theorem aglibCurvePicDegree_add {k : Type u} [Field k] (X : FScheme k)
    (hX : AlgebraicGeometry.Scheme.OverField.Curve.Properties X) (a b : PicardGroup X.left) :
    aglibCurvePicDegree X hX (a + b) = aglibCurvePicDegree X hX a + aglibCurvePicDegree X hX b :=
  map_add (aglibCurvePicDegree X hX) a b

end AglibCurveBridge

/-! ## 5. Projection formula and the five `DemarkingCore` intersection facts -/

/-- Intersection package for a fibration `π : X → B` with pullback of divisor classes,
pushforward of curve/cycle classes to the base, and the projection formula
`I (π^* D) C = J D (π_* C)`. -/
structure ProjectionFibration (N_X N_B : Type*) [AddCommGroup N_X] [AddCommGroup N_B] where
  I : N_X →+ N_X →+ ℤ
  J : N_B →+ N_B →+ ℤ
  pull : N_B →+ N_X
  push : N_X →+ N_B
  proj : ∀ (D : N_B) (C : N_X), I (pull D) C = J D (push C)

/-- Evaluation of `map_add` in the first argument of a nested `AddMonoidHom` pairing. -/
lemma addMonoidHom2_add_left_apply {N : Type*} [AddCommGroup N] (I : N →+ N →+ ℤ) (X Y F : N) :
    I (X + Y) F = I X F + I Y F :=
  congrArg (fun g : N →+ ℤ => g F) (map_add I X Y)

/-- Evaluation of `map_zsmul` in the first argument of a nested `AddMonoidHom` pairing. -/
lemma addMonoidHom2_zsmul_left_apply {N : Type*} [AddCommGroup N] (I : N →+ N →+ ℤ)
    (b : ℤ) (X F : N) : I (b • X) F = b * I X F := by
  have h := congrArg (fun g : N →+ ℤ => g F) (map_zsmul I b X)
  simpa only [smul_eq_mul, zsmul_eq_mul] using h

namespace ProjectionFibration

variable {N_X N_B : Type*} [AddCommGroup N_X] [AddCommGroup N_B]

/-- **`hkBF'` from projection formula**: if `π` contracts the curve class `F` (`π_* F = 0`), then
the intersection with any pulled-back divisor class `π^* D` vanishes: `(π^* D) · F = 0`. -/
theorem inter_pull_fibre_eq_zero (P : ProjectionFibration N_X N_B) {F : N_X}
    (hF : P.push F = 0) (D : N_B) : P.I (P.pull D) F = 0 := by
  rw [P.proj, hF]
  exact map_zero (P.J D)

/-- **`hproj` shape**: intersection with pulled-back `π^* D` equals `degC` defined by the base
intersection `J D (π_* F)`. -/
theorem inter_pull_eq_degC (P : ProjectionFibration N_X N_B) (D : N_B) (C : N_X) :
    P.I (P.pull D) C = P.J D (P.push C) := P.proj D C

/-- Section / fibre degree pairing: if `push ξ = p0` and `J D p0 = degBase D`, then
`(π^* D) · ξ = degBase D` (`inter (π^* L) F = deg(L)` style fibre–pullback formula). -/
theorem inter_pull_section_eq {P : ProjectionFibration N_X N_B} {ξ p0 : N_X}
    (hξ : P.push ξ = p0) {degBase : N_B → ℤ} {D : N_B}
    (hD : P.J D p0 = degBase D) : P.I (P.pull D) ξ = degBase D := by
  calc P.I (P.pull D) ξ = P.J D (P.push ξ) := P.proj D ξ
    _ = P.J D p0 := by rw [hξ]
    _ = degBase D := hD

end ProjectionFibration

/-- Nefness nonnegativity on a fibre from additivity: if `A` and `B` both pair nonnegatively
with `F`, so does their sum (`Dnef` sum shape). -/
theorem inter_add_nonneg_right {N : Type*} [AddCommGroup N] (I : N →+ N →+ ℤ) (A B F : N)
    (hA : 0 ≤ I A F) (hB : 0 ≤ I B F) : 0 ≤ I (A + B) F := by
  rw [addMonoidHom2_add_left_apply]
  omega

/-- Abstract structure carrying the five intersection-theoretic `Prop` fields of
`DemarkingCore` (`hsigF`, `hkBF'`, `hnef`, `hproj`, `hdeg`), with `IsCurveImage b'` standing for
`IsCurveB (π '' (π' ⁻¹' {b'}))`. All fields here are proved for concrete models below. -/
structure SectionFibreIntersectionFacts (N B' : Type*) [AddCommGroup N] where
  I : N →+ N →+ ℤ
  sigCls' : N
  kB' : N
  kB : N
  Dnef : N
  fibreClass : B' → N
  degC : B' → ℤ
  IsCurveImage : B' → Prop
  hsigF : ∀ b' : B', I sigCls' (fibreClass b') = 1
  hkBF' : ∀ b' : B', I kB' (fibreClass b') = 0
  hnef : ∀ b' : B', 0 ≤ I Dnef (fibreClass b')
  hproj : ∀ b' : B', I kB (fibreClass b') = degC b'
  hdeg : ∀ b' : B', IsCurveImage b' → 3 ≤ degC b'

namespace SectionFibreIntersectionFacts

variable {N B' : Type*} [AddCommGroup N]

/-- Polarized class `A = sigCls' + b • kB'` still pairs to `1` with `F'` (`A · F' = 1`,
abstract analogue of `WeierstrassDemarking.inter_polarized_eq_one`). -/
theorem inter_polarized_eq_one (S : SectionFibreIntersectionFacts N B') (A : N) (b : ℤ)
    (hA : A = S.sigCls' + b • S.kB') (b' : B') : S.I A (S.fibreClass b') = 1 := by
  rw [hA, addMonoidHom2_add_left_apply, addMonoidHom2_zsmul_left_apply, S.hsigF b', S.hkBF' b'] <;> ring

/-- Strict degree inequality `2 < degC b'` on curve images (the arithmetic form needed in
Birkar's `1 = A·F' ≥ (b−1)·degC` chain). -/
theorem two_lt_degC_of_curveImage (S : SectionFibreIntersectionFacts N B') (b' : B')
    (hC : S.IsCurveImage b') : 2 < S.degC b' := by
  have h := S.hdeg b' hC
  omega

end SectionFibreIntersectionFacts

/-! ### Concrete non-vacuous model on the Euler-characteristic `Bl_p ℙ²` lattice -/

/-- Bundled intersection pairing `I` of our concrete model (`picInterHom` of `blowupEuler`). -/
def blModelI : (ℤ × ℤ) →+ (ℤ × ℤ) →+ ℤ := blowupInterAddHom

lemma blModelI_apply (u v : ℤ × ℤ) : blModelI u v = u.1 * v.1 - u.2 * v.2 :=
  blowupInterAddHom_apply u v

/-- Explicit five-fact model with `I` symmetric bilinear and Euler-characteristic derived. -/
def blSectionFibreIntersectionModel : SectionFibreIntersectionFacts (ℤ × ℤ) ℤ where
  I := blModelI
  sigCls' := blowupXi
  kB' := (2, -2)
  kB := (3, 0)
  Dnef := (4, 0)
  fibreClass := fun _ => blowupFibre
  degC := fun _ => 3
  IsCurveImage := fun _ => True
  hsigF b' := by
    simp only [blModelI_apply] <;> norm_num [blowupXi, blowupFibre]
  hkBF' b' := by
    simp only [blModelI_apply] <;> norm_num [blowupFibre]
  hnef b' := by
    simp only [blModelI_apply] <;> norm_num [blowupFibre]
  hproj b' := by
    simp only [blModelI_apply] <;> norm_num [blowupFibre]
  hdeg b' _ := le_rfl

/-- Our model's `Dnef` satisfies the `Dnef = sigCls + kB` decomposition with `sigCls = H = (1,0)`. -/
theorem blModel_Dnef_eq_sigCls_add_kB :
    blSectionFibreIntersectionModel.Dnef =
      (1, 0) + blSectionFibreIntersectionModel.kB := rfl

/-- `I` in our model is symmetric (stronger than bare bi-additivity). -/
theorem blModel_I_isSymm (u v : ℤ × ℤ) :
    blSectionFibreIntersectionModel.I u v = blSectionFibreIntersectionModel.I v u :=
  blowupInterAddHom_isSymm u v

/-- Non-triviality of the model's pairing: it is not the zero pairing. -/
theorem blModel_I_ne_zero : blSectionFibreIntersectionModel.I ≠ 0 := by
  intro h
  have hval := congrArg (fun f : (ℤ × ℤ) →+ (ℤ × ℤ) →+ ℤ => f (1, 0) (1, -1)) h
  have hL : blSectionFibreIntersectionModel.I (1, 0) (1, -1) = 1 := by
    change blModelI (1, 0) (1, -1) = 1
    rw [blModelI_apply]
    norm_num
  have hR : ((0 : (ℤ × ℤ) →+ (ℤ × ℤ) →+ ℤ) (1, 0) (1, -1)) = 0 := rfl
  rw [hL, hR] at hval
  norm_num at hval

/-- The `Dnef · F'` value on our model is `4` (strictly positive). -/
theorem blModel_Dnef_inter_fibre_val (b' : ℤ) :
    blSectionFibreIntersectionModel.I blSectionFibreIntersectionModel.Dnef
      (blSectionFibreIntersectionModel.fibreClass b') = 4 := by
  change blModelI (4, 0) blowupFibre = 4
  rw [blModelI_apply]
  norm_num [blowupFibre]

/-- `A = sigCls' + b • kB'` pairs to `1` with the fibre on our concrete model for every `b : ℤ`. -/
theorem blModel_polarized_inter_fibre (b : ℤ) :
    blSectionFibreIntersectionModel.I
      (blSectionFibreIntersectionModel.sigCls' + b • blSectionFibreIntersectionModel.kB')
      (blSectionFibreIntersectionModel.fibreClass b') = 1 :=
  blSectionFibreIntersectionModel.inter_polarized_eq_one _ b rfl b'

/-! ### `ProjectionFibration` instantiation on the ruling `π' : Bl_p ℙ² → ℙ¹` -/

/-- Base intersection pairing on `ℙ¹` in degree coordinates: `J d₁ d₂ = d₁ * d₂`. -/
def intMulPairing : ℤ →+ ℤ →+ ℤ where
  toFun a :=
    { toFun := fun b => a * b
      map_zero' := by simp
      map_add' := by intros x y; simp [mul_add] <;> ring }
  map_zero' := by ext b; simp
  map_add' a₁ a₂ := by ext b; simp [add_mul] <;> ring

@[simp] lemma intMulPairing_apply (a b : ℤ) : intMulPairing a b = a * b := rfl

/-- Pullback along `π' : Bl_p ℙ² → ℙ¹`: a base divisor class of degree `d` pulls back to `d • F`
where `F = H - E = (1, -1)` (`(d, -d)` in `(H, E)` coordinates). -/
def blPrimePull : ℤ →+ (ℤ × ℤ) where
  toFun d := (d, -d)
  map_zero' := by simp
  map_add' d₁ d₂ := by apply Prod.ext <;> simp [Prod.fst_add, Prod.snd_add] <;> ring

@[simp] lemma blPrimePull_apply (d : ℤ) : blPrimePull d = (d, -d) := rfl

/-- Curve-class pushforward `π'_*` on `(H, E)` coordinates: `push (x, y) = x + y = F · (x, y)`
equals intersection with the fibre `F`, i.e. `deg(π'_* C)` on the base curve `ℙ¹`. -/
def blPrimePush : (ℤ × ℤ) →+ ℤ where
  toFun C := C.1 + C.2
  map_zero' := by simp
  map_add' C₁ C₂ := by simp [Prod.fst_add, Prod.snd_add] <;> ring

@[simp] lemma blPrimePush_apply (C : ℤ × ℤ) : blPrimePush C = C.1 + C.2 := rfl

/-- `π'_*` applied to the fibre class `F = H - E` is `0` (a fibre pushed forward to a base
divisor class vanishes: `π'(F)` is a point). -/
theorem blPrimePush_fibre_eq_zero : blPrimePush blowupFibre = 0 := by
  simp [blowupFibre]

/-- `π'` fibration with projection formula `π'^* D · C = deg(D) · (F · C)` on `Bl_p ℙ²`,
using the Euler-characteristic intersection pairing `blowupInterAddHom`. -/
def blRulingProjectionFibration : ProjectionFibration (ℤ × ℤ) ℤ where
  I := blModelI
  J := intMulPairing
  pull := blPrimePull
  push := blPrimePush
  proj d C := by
    rw [blModelI_apply, blPrimePull_apply, intMulPairing_apply, blPrimePush_apply]
    ring

/-- `hkBF'` via projection formula and `π'_* F' = 0`: for every base class `d`
(in particular `kB' = pull 2 = (2, -2)` = `π'^*(-K_{ℙ¹})`), `(π'^* d) · F' = 0`. -/
theorem blModel_hkBF_via_projectionFormula (d : ℤ) :
    blRulingProjectionFibration.I (blRulingProjectionFibration.pull d)
      blowupFibre = 0 :=
  blRulingProjectionFibration.inter_pull_fibre_eq_zero blPrimePush_fibre_eq_zero d

/-- The `kB'` class `(2, -2)` of our model is indeed `π'^*(-K_{ℙ¹})` (`pull` of degree `2`). -/
theorem blModel_kB_prime_eq_pull_anticanonicalP1 :
    blSectionFibreIntersectionModel.kB' = blRulingProjectionFibration.pull 2 := by
  change (2, -2) = blPrimePull 2
  rw [blPrimePull_apply]

/-- `hproj` shape for `π'^* D` against any curve class `C`: `I (π'^* D) C = deg(D) * push(C)`. -/
theorem blRuling_proj_degree_formula (d : ℤ) (C : ℤ × ℤ) :
    blRulingProjectionFibration.I (blRulingProjectionFibration.pull d) C =
      d * blRulingProjectionFibration.push C :=
  blRulingProjectionFibration.inter_pull_eq_degC d C

/-! ### Leray–Hirsch Néron–Severi direct sum for the ruling of `Bl_p ℙ²` -/

/-- `π'^* : Pic(ℙ¹) → Pic(Bl_p ℙ²)` as a `LinearMap` over `ℤ` (`d ↦ d • F`). -/
def blPrimePullbackLinear : ℤ →ₗ[ℤ] (ℤ × ℤ) where
  toFun d := (d, -d)
  map_add' d₁ d₂ := by apply Prod.ext <;> simp [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' a b := by apply Prod.ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem blPrimePullbackLinear_injective : Function.Injective blPrimePullbackLinear :=
  fun d₁ d₂ h => congrArg Prod.fst h

theorem blPrimePullback_inter_fibre (b : ℤ) :
    blowupBilin (blPrimePullbackLinear b) blowupFibre = 0 := by
  rw [blowupBilin_apply]
  simp [blPrimePullbackLinear, blowupFibre] <;> ring

theorem blowup_fibreDeg_xi : blowupBilin blowupXi blowupFibre = 1 := blowup_section_inter_fibre

/-- Every divisor class on `Bl_p ℙ²` decomposes modulo `π'^* Pic(ℙ¹)` along the section `ξ = H`:
`x - B(x, F)·ξ` lies in the image of `π'^*`. -/
theorem blowup_x_sub_inter_fibre_mem_range (x : ℤ × ℤ) :
    x - blowupBilin x blowupFibre • blowupXi ∈ LinearMap.range blPrimePullbackLinear := by
  refine ⟨-x.2, ?_⟩
  apply Prod.ext <;> simp [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, blPrimePullbackLinear, blowupBilin_apply, blowupXi, blowupFibre] <;> ring

/-- Leray–Hirsch Néron–Severi direct sum equivalence `Pic(ℙ¹) × ℤ ≃ₗ[ℤ] Pic(Bl_p ℙ²)` (numerically
`ℤ × ℤ`), `(b, a) ↦ π'^*(b) + a ξ`, for the Euler-characteristic intersection pairing. -/
noncomputable def blPrimeNeronSeveriDirectSumEquiv : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ) :=
  projBundleNeronSeveriDirectSumEquiv (B := blowupBilin) (ξ := blowupXi) (F := blowupFibre)
    blPrimePullbackLinear_injective blPrimePullback_inter_fibre blowup_fibreDeg_xi
    blowup_x_sub_inter_fibre_mem_range

/-- Forward formula for our concrete Néron–Severi equivalence. -/
theorem blPrimeNeronSeveriDirectSumEquiv_apply (p : ℤ × ℤ) :
    blPrimeNeronSeveriDirectSumEquiv p =
      blPrimePullbackLinear p.1 + p.2 • blowupXi := rfl

/-- The fibre coordinate of the inverse isomorphism is `B(x, F) = x.1 + x.2`. -/
theorem blPrimeNeronSeveriDirectSumEquiv_symm_snd (x : ℤ × ℤ) :
    (blPrimeNeronSeveriDirectSumEquiv.symm x).2 = x.1 + x.2 := by
  have h := projBundleNeronSeveriDirectSumEquiv_symm_snd
    (B := blowupBilin) (ξ := blowupXi) (F := blowupFibre) (pullback := blPrimePullbackLinear)
    blPrimePullbackLinear_injective blPrimePullback_inter_fibre blowup_fibreDeg_xi
    blowup_x_sub_inter_fibre_mem_range x
  calc (blPrimeNeronSeveriDirectSumEquiv.symm x).2 = blowupBilin x blowupFibre := h
    _ = x.1 + x.2 := by
        rw [blowupBilin_apply]
        simp [blowupFibre] <;> ring

/-- Base pullback classes map to `(b, 0)` under the inverse Leray–Hirsch isomorphism. -/
theorem blPrimeNeronSeveriDirectSumEquiv_symm_pullback (b : ℤ) :
    blPrimeNeronSeveriDirectSumEquiv.symm (blPrimePullbackLinear b) = (b, 0) :=
  projBundleNeronSeveriDirectSumEquiv_symm_pullback blPrimePullbackLinear_injective
    blPrimePullback_inter_fibre blowup_fibreDeg_xi
    blowup_x_sub_inter_fibre_mem_range b

/-! ### Fano base `ℙ²` model for `hproj` and `hdeg` via projection formula -/

def p2xP1InterHom : (ℤ × ℤ) →+ (ℤ × ℤ) →+ ℤ where
  toFun u :=
    { toFun := fun v => u.1 * v.1 + u.2 * v.2
      map_zero' := by simp
      map_add' := by intros a b; simp only [Prod.fst_add, Prod.snd_add] <;> ring }
  map_zero' := by ext v; simp
  map_add' a b := by ext v; simp only [Prod.fst_add, Prod.snd_add] <;> ring

def p2xP1Pull : ℤ →+ (ℤ × ℤ) where
  toFun d := (d, 0)
  map_zero' := by simp
  map_add' d₁ d₂ := by apply Prod.ext <;> simp

def p2xP1Push : (ℤ × ℤ) →+ ℤ where
  toFun C := C.1
  map_zero' := by simp
  map_add' C₁ C₂ := by rw [Prod.fst_add]

/-- Projection fibration with base `B = ℙ²`, `kB = pull 3` = `π^*(-K_{ℙ²})`. -/
def p2BaseProjectionFibration : ProjectionFibration (ℤ × ℤ) ℤ where
  I := p2xP1InterHom
  J := intMulPairing
  pull := p2xP1Pull
  push := p2xP1Push
  proj d C := by
    change (d * C.1 + 0 * C.2) = d * C.1
    ring

/-- `hproj` on the `ℙ²` base model: `kB = π^*(-K_{ℙ²})` pairs with `F` to give
`degC F = (-K_{ℙ²}) · π_* F = 3 * push(F)`. -/
theorem p2Base_proj (F : ℤ × ℤ) :
    p2BaseProjectionFibration.I (p2BaseProjectionFibration.pull 3) F =
      3 * p2BaseProjectionFibration.push F :=
  p2BaseProjectionFibration.proj 3 F

/-- `hdeg` for curves on the Fano surface `ℙ²`: whenever `π_* F` has degree `≥ 1` (a curve image),
`degC F = (-K_{ℙ²})·(π_* F) ≥ 3`. -/
theorem p2Base_hdeg_of_curve (F : ℤ × ℤ)
    (hF : 1 ≤ p2BaseProjectionFibration.push F) :
    3 ≤ p2BaseProjectionFibration.I (p2BaseProjectionFibration.pull 3) F := by
  rw [p2BaseProjectionFibration.proj]
  change (3 : ℤ) ≤ 3 * F.1
  change (1 : ℤ) ≤ F.1 at hF
  omega

/-- Sharpness on a line `F = (1, 0)`: `(-K_{ℙ²}) · line = 3` exactly. -/
theorem p2Base_sharp_line :
    p2BaseProjectionFibration.I (p2BaseProjectionFibration.pull 3) (1, 0) = 3 := by
  rw [p2Base_proj]
  change (3 : ℤ) * 1 = 3
  norm_num

end BirkarProblem6.Ports

end
