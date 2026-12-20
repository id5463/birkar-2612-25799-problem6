import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.FieldTheory.Perfect
import Mathlib.Topology.KrullDimension
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Birational.Birational
import Aglib.LinearAlgebra.ExteriorPower.Semilinear

/-!
# Log pairs, log discrepancies, and klt/lc (v4.34.1 port)

Vendored, trimmed port of `facebookresearch/atlas-lean`
`library/MathlibExt/AlgebraicGeometry/LogPairs.lean` (Meta Platforms, Inc. and
affiliates) to this repository's Lean v4.34.1, with the same *shape* of the
definitions:

* `NormalVariety k n`: a normal integral finite-type separated scheme over `Spec k`
  of Krull dimension `n` (`X : Over (Spec (.of k))` plus `IsNormalIntegral`),
  with the codimension-one points `PrimePoint V := {x : V.X // coheight x = 1}`;
* `CanonicalData V`: a nonzero rational top form and canonical frames at every
  prime point (`CanonicalFrame`, via `exteriorPower.mapSemilinear` from Aglib);
* `CartierAtlas` / `CartierLine` / `CartierCombination`: a Cartier divisor by
  its coefficient function (coefficients are `ord`-values of a function field
  function — the ported `Scheme.ord`);
* `LogPair k n`: `variety`, `canonical`, `boundary : RealWeil` (effective),
  `adjoint : CartierCombination` normalizing `K + Δ`;
* `BirationalModel P`, `logDiscrepancy M p : ℝ`, and
  `IsKlt P := HasModelCalculus P ∧ ∀ M p, 0 < logDiscrepancy M p`,
  `IsLogCanonical P` likewise with `0 ≤`.

Simplifications relative to the atlas-lean source (documented deviations):

* the atlas `CartierLine.line` is a line bundle `{L : X.Modules // IsLineBundle L}`
  built from `IsLineBundle` / `LineBundle`; those modules (`CurveVectorBundles`,
  `ProjectiveLineSystems`, `CoherentCurveLinearSeries`, `CurvePositivity`,
  `BirationalResolution`, `RationalResolution`) depend on mathlib v4.36 APIs that
  are absent in v4.34.1 (`RingTheory/Depth/Basic`), so we keep only the divisor
  *coefficient* part of a Cartier line, i.e. the `CartierAtlas` data;
* `IsBirationalMorphism f` is `Scheme.BirationalOver f (𝟙 X)` from mathlib
  v4.34.1 (`Mathlib.AlgebraicGeometry.Birational.Birational`), the same as atlas;
* `IsNormalIntegral X` is the one-line `∀ x, IsIntegrallyClosed (stalk x)`
  (identical to atlas's definition; not imported from RationalResolution).
-/

namespace BirkarProblem6.Vendor.LogPairs

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry _root_.TopologicalSpace Order
open scoped BigOperators AlgebraicGeometry

universe u

noncomputable section

/-- A `k`-scheme `X` is a normal integral variety if it is integral with all stalks
integrally closed.

**Not the same as Aglib's `Scheme.NormalStalks` (different statement).**  Aglib,
in `Aglib/AlgebraicGeometry/Properties/Normal/Basic.lean` (namespace
`AlgebraicGeometry.Scheme`), defines

    def NormalStalks (X : Scheme.{u}) : Prop :=
      ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)

which is strictly stronger than the present definition (it also asserts
`IsDomain` at every stalk, and it takes no `[IsIntegral X]` argument, whereas
here integrality is a hypothesis and only `IsIntegrallyClosed` is asserted).
So this definition is kept as is; `Scheme.NormalStalks X` implies it. -/
def IsNormalIntegral (X : Scheme.{u}) [IsIntegral X] : Prop :=
  ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)

/-- `f : Y ⟶ X` is a birational morphism (a partial isomorphism over `X`,
`Scheme.BirationalOver f (𝟙 X)`, from mathlib). -/
abbrev IsBirationalMorphism {X Y : Scheme.{u}} (f : Y ⟶ X) : Prop :=
  Scheme.BirationalOver f (𝟙 X)

/-- The scalar homomorphism on global regular functions induced by `f : X ⟶ Spec k`. -/
noncomputable def globalScalarMap {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) : k →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop).hom

/-- A normal integral variety over `k` of Krull dimension `n`. -/
structure NormalVariety (k : Type u) [Field k] (n : ℕ) where
  X : Over (Spec (CommRingCat.of k))
  [integral : IsIntegral X.left]
  [noetherian : IsNoetherian X.left]
  [separated : IsSeparated X.hom]
  [finiteType : LocallyOfFiniteType X.hom]
  [quasiCompact : QuasiCompact X.hom]
  normal : IsNormalIntegral X.left
  dimension : topologicalKrullDim X.left = (n : ℕ)

attribute [instance] NormalVariety.integral NormalVariety.noetherian
  NormalVariety.separated NormalVariety.finiteType NormalVariety.quasiCompact

variable {k : Type u} [Field k] {n : ℕ}

/-- The codimension-one points of `V`. -/
abbrev PrimePoint (V : NormalVariety k n) := {x : V.X.left // coheight x = 1}
abbrev IntegerWeil (V : NormalVariety k n) := PrimePoint V →₀ ℤ
abbrev RealWeil (V : NormalVariety k n) := PrimePoint V →₀ ℝ
abbrev FunctionField (V : NormalVariety k n) := V.X.left.functionField
abbrev LocalRing (V : NormalVariety k n) (x : V.X.left) := V.X.left.presheaf.stalk x

def localScalar (V : NormalVariety k n) (x : V.X.left) : k →+* LocalRing V x :=
  (V.X.left.presheaf.germ ⊤ x (by trivial)).hom.comp (globalScalarMap V.X.hom)

def fractionScalar (V : NormalVariety k n) : k →+* FunctionField V :=
  letI : Nonempty (⊤ : V.X.left.Opens) := ⟨⟨genericPoint V.X.left, by trivial⟩⟩
  (V.X.left.germToFunctionField ⊤).hom.comp (globalScalarMap V.X.hom)

def localAlgebra (V : NormalVariety k n) (x : V.X.left) :
    Algebra k (LocalRing V x) := (localScalar V x).toAlgebra

def fractionAlgebra (V : NormalVariety k n) :
    Algebra k (FunctionField V) := (fractionScalar V).toAlgebra

def localToField (V : NormalVariety k n) (x : V.X.left) :
    letI : Algebra k (LocalRing V x) := localAlgebra V x
    letI : Algebra k (FunctionField V) := fractionAlgebra V
    LocalRing V x →ₐ[k] FunctionField V := by
  letI : Algebra k (LocalRing V x) := localAlgebra V x
  letI : Algebra k (FunctionField V) := fractionAlgebra V
  letI : Nonempty (⊤ : V.X.left.Opens) := ⟨⟨genericPoint V.X.left, by trivial⟩⟩
  refine { __ := algebraMap (LocalRing V x) (FunctionField V), commutes' := ?_ }
  intro a
  exact (Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X.left) (x := x)
    (U := ⊤) (by trivial) (globalScalarMap V.X.hom a))



/-! ## Canonical frames and top forms -/

/-- The native Kähler map `Ω[R/k] → Ω[S/k]` semilinear along `f`. -/
def differentialMap {R S : Type u} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) :
    KaehlerDifferential k R →ₛₗ[f.toRingHom] KaehlerDifferential k S := by
  letI : Algebra R S := f.toRingHom.toAlgebra
  letI : IsScalarTower k R S :=
    IsScalarTower.of_algebraMap_eq' (by ext a; exact (f.commutes a).symm)
  let g := KaehlerDifferential.map k k R S
  refine { toFun := g, map_add' := g.map_add, map_smul' := ?_ }
  intro a b
  rw [g.map_smul]
  rfl

/-- Top `n`-forms on the local ring at `x`. -/
abbrev LocalTopForms (V : NormalVariety k n) (x : V.X.left) :=
  letI : Algebra k (LocalRing V x) := localAlgebra V x
  ↥(⋀[LocalRing V x]^n (KaehlerDifferential k (LocalRing V x)))

/-- Rational top `n`-forms on the function field. -/
abbrev RationalTopForms (V : NormalVariety k n) :=
  letI : Algebra k (FunctionField V) := fractionAlgebra V
  ↥(⋀[FunctionField V]^n (KaehlerDifferential k (FunctionField V)))

/-- The local top form ↦ rational top form map (semilinear along `localToField`). -/
def localTopMap (V : NormalVariety k n) (x : V.X.left) :
    letI : Algebra k (LocalRing V x) := localAlgebra V x
    letI : Algebra k (FunctionField V) := fractionAlgebra V
    LocalTopForms V x →ₛₗ[(localToField V x).toRingHom] RationalTopForms V := by
  letI : Algebra k (LocalRing V x) := localAlgebra V x
  letI : Algebra k (FunctionField V) := fractionAlgebra V
  exact exteriorPower.mapSemilinear n (differentialMap (localToField V x))

/-- An actual canonical frame and its normalized rational image. -/
structure CanonicalFrame (V : NormalVariety k n) (p : PrimePoint V) where
  localBasis : Module.Basis Unit (LocalRing V p.val) (LocalTopForms V p.val)
  rationalBasis : Module.Basis Unit (FunctionField V) (RationalTopForms V)
  normalized : rationalBasis () = localTopMap V p.val (localBasis ())

/-- The order-of-vanishing coefficient of a rational top form at a prime point. -/
def canonicalCoefficient (V : NormalVariety k n) (eta : RationalTopForms V)
    (frames : ∀ p : PrimePoint V, CanonicalFrame V p) (p : PrimePoint V) : ℤ :=
  V.X.left.ord ((frames p).rationalBasis.repr eta ()) p.val

/-- Canonical data of a normal variety over a perfect field. -/
structure CanonicalData (V : NormalVariety k n) where
  [perfect : PerfectField k]
  form : RationalTopForms V
  nonzero : form ≠ 0
  frames : ∀ p : PrimePoint V, CanonicalFrame V p
  finite : (Function.support (canonicalCoefficient V form frames)).Finite

/-- The canonical divisor defined by the canonical data. -/
def canonicalDivisor {V : NormalVariety k n} (C : CanonicalData V) : IntegerWeil V :=
  Finsupp.ofSupportFinite (canonicalCoefficient V C.form C.frames) C.finite


/-! ## Cartier data and log pairs -/

/-- A Cartier atlas: a finite affine open cover with rational functions `functions i`
and unit transitions.  Coefficients are the `ord`-values of the functions.

**Aglib counterpart (do not re-invent):** this is the hand-written, coefficient-only
version of an effective Cartier divisor.  Aglib has the genuine (ideal-sheaf) notions
in `Aglib/AlgebraicGeometry/EffectiveCartierDivisor/Relative/Basic.lean`, namespace
`AlgebraicGeometry.Scheme.Hom`:

* `IsEffectiveCartier (i : D ⟶ X) : Prop` — a closed immersion `i` whose
  `idealModule i` is locally rank one (`isClosedImmersion`, `isLocallyRankOne`);
* `IsRelativeEffectiveCartier (i : D ⟶ X) (p : X ⟶ T) : Prop`, extending
  `IsEffectiveCartier i` with `flat : Flat (i ≫ p)`.

The locally-rank-one notion itself is `AlgebraicGeometry.Scheme.Modules.Invertible.IsLocallyRankOne`
(`Aglib/AlgebraicGeometry/Modules/Invertible/Basic.lean`), and the line bundle it
gives is `LineBundle` there.  This `CartierAtlas` is kept only because the ported
atlas-lean code is phrased in terms of `ord`-values of rational functions; a future
rewrite should replace `CartierAtlas`/`CartierLine` by the Aglib notions above. -/
structure CartierAtlas (V : NormalVariety k n) where
  size : ℕ
  opens : Fin size → V.X.left.Opens
  affine : ∀ i, IsAffineOpen (opens i)
  nonempty : ∀ i, Nonempty (opens i)
  overlapNonempty : ∀ i j, Nonempty (opens i ⊓ opens j : V.X.left.Opens)
  covers : ∀ x : V.X.left, ∃ i, x ∈ opens i
  functions : Fin size → (FunctionField V)ˣ
  transitions : ∀ i j, Γ(V.X.left, opens i ⊓ opens j)ˣ
  transitionFunctions : ∀ i j,
    letI := overlapNonempty i j
    V.X.left.germToFunctionField (opens i ⊓ opens j) (transitions i j) =
      (functions i : FunctionField V) / functions j

/-- The coefficient of a Cartier atlas at a prime point (via `Scheme.ord`). -/
def CartierAtlas.coefficient {V : NormalVariety k n} (D : CartierAtlas V)
    (p : PrimePoint V) : ℤ :=
  V.X.left.ord (D.functions (Classical.choose (D.covers p.val))) p.val

/-- A Cartier line: a Cartier atlas with finite support of its coefficient. -/
structure CartierLine (V : NormalVariety k n) extends CartierAtlas V where
  finite : (Function.support toCartierAtlas.coefficient).Finite

/-- The Weil divisor of a Cartier line. -/
def CartierLine.divisor {V : NormalVariety k n} (D : CartierLine V) : IntegerWeil V :=
  Finsupp.ofSupportFinite D.toCartierAtlas.coefficient D.finite

/-- Embed integral Weil divisors in real ones. -/
def realCast {V : NormalVariety k n} (D : IntegerWeil V) : RealWeil V :=
  D.mapRange (fun a : ℤ => (a : ℝ)) (by simp)

/-- A real linear combination of Cartier lines. -/
structure CartierCombination (V : NormalVariety k n) where
  size : ℕ
  components : Fin size → CartierLine V
  coefficients : Fin size → ℝ

/-- The real Weil divisor of a Cartier combination. -/
def CartierCombination.divisor {V : NormalVariety k n} (D : CartierCombination V) : RealWeil V :=
  ∑ i, D.coefficients i • realCast (D.components i).divisor

/-- A log pair over a perfect field `k`: a normal variety, canonical data, an effective
real boundary and an adjoint Cartier combination representing `K + Δ`. -/
structure LogPair (k : Type u) [Field k] (n : ℕ) where
  variety : NormalVariety k n
  canonical : CanonicalData variety
  boundary : RealWeil variety
  effective : ∀ p, 0 ≤ boundary p
  adjoint : CartierCombination variety
  normalized : adjoint.divisor = realCast (canonicalDivisor canonical) + boundary

/-- Replace the adjoint combination of a log pair. -/
def LogPair.withAdjoint (P : LogPair k n) (D : CartierCombination P.variety)
    (h : D.divisor = realCast (canonicalDivisor P.canonical) + P.boundary) : LogPair k n :=
  { P with adjoint := D, normalized := h }


/-! ## Birational models, log discrepancies, klt/lc -/

/-- The field map along a birational morphism, via the generic-point stalk map. -/
def genericMap {V W : NormalVariety k n} (f : W.X ⟶ V.X)
    (h : f.left (genericPoint W.X.left) = genericPoint V.X.left) :
    FunctionField V ⟶ FunctionField W :=
  eqToHom (congrArg (fun x => V.X.left.presheaf.stalk x) h.symm) ≫
    f.left.stalkMap (genericPoint W.X.left)

/-- Pushforward of rational top forms along a field map `f : K(V) →ₐ K(W)`. -/
def rationalTopMap {V W : NormalVariety k n}
    (f : letI : Algebra k (FunctionField V) := fractionAlgebra V
      letI : Algebra k (FunctionField W) := fractionAlgebra W
      FunctionField V →ₐ[k] FunctionField W) :
    letI : Algebra k (FunctionField V) := fractionAlgebra V
    letI : Algebra k (FunctionField W) := fractionAlgebra W
    RationalTopForms V →ₛₗ[f.toRingHom] RationalTopForms W := by
  letI : Algebra k (FunctionField V) := fractionAlgebra V
  letI : Algebra k (FunctionField W) := fractionAlgebra W
  exact exteriorPower.mapSemilinear n (differentialMap f)

/-- Canonical comparison data for a fixed actual birational morphism. -/
structure BirationalData (P : LogPair k n) (W : NormalVariety k n)
    (f : W.X ⟶ P.variety.X) where
  generic : f.left (genericPoint W.X.left) = genericPoint P.variety.X.left
  fieldIso :
    letI : Algebra k (FunctionField P.variety) := fractionAlgebra P.variety
    letI : Algebra k (FunctionField W) := fractionAlgebra W
    FunctionField P.variety ≃ₐ[k] FunctionField W
  fieldNormalized : fieldIso.toRingHom = (genericMap f generic).hom
  canonical : CanonicalData W
  formNormalized :
    letI : Algebra k (FunctionField P.variety) := fractionAlgebra P.variety
    letI : Algebra k (FunctionField W) := fractionAlgebra W
    canonical.form = rationalTopMap fieldIso.toAlgHom P.canonical.form

/-- A proper normal birational model `W → X` of the log pair `P`, with the
normalized comparison data. -/
structure BirationalModel (P : LogPair k n) where
  variety : NormalVariety k n
  map : variety.X ⟶ P.variety.X
  [proper : IsProper map.left]
  birational : IsBirationalMorphism map.left
  data : BirationalData P variety map

attribute [instance] BirationalModel.proper

/-- The explicit producer contract: every proper birational normal model carries
`BirationalData`. -/
class HasModelCalculus (P : LogPair k n) : Prop where
  data : ∀ (W : NormalVariety k n) (f : W.X ⟶ P.variety.X) [IsProper f.left],
    IsBirationalMorphism f.left → Nonempty (BirationalData P W f)

/-- The coefficient at a prime divisor `p` of a birational model of a Cartier line:
pull back the Cartier datum of the image of `p` and take its `ord`. -/
def pulledCartierCoefficient {P : LogPair k n} (M : BirationalModel P)
    (D : CartierLine P.variety) (p : PrimePoint M.variety) : ℤ :=
  M.variety.X.left.ord
    (M.data.fieldIso (D.functions (Classical.choose (D.covers (M.map.left p.val))))) p.val

/-- The coefficient at `p` of the pullback of a Cartier combination. -/
def pulledCombinationCoefficient {P : LogPair k n} (M : BirationalModel P)
    (D : CartierCombination P.variety) (p : PrimePoint M.variety) : ℝ :=
  ∑ i, D.coefficients i * (pulledCartierCoefficient M (D.components i) p : ℝ)

/-- The log discrepancy of a prime divisor `p` on a birational model `M` of the
log pair `P`: one plus the coefficient of the canonical divisor of the model,
minus the coefficient of the pullback of the adjoint Cartier combination. -/
def logDiscrepancy {P : LogPair k n} (M : BirationalModel P) (p : PrimePoint M.variety) : ℝ :=
  1 + (canonicalDivisor M.data.canonical p : ℝ) - pulledCombinationCoefficient M P.adjoint p

/-- Kawamata log terminal: every prime divisor on every proper birational normal
model has positive log discrepancy. -/
def IsKlt (P : LogPair k n) : Prop :=
  HasModelCalculus P ∧
    ∀ M : BirationalModel P, ∀ p : PrimePoint M.variety, 0 < logDiscrepancy M p

/-- Log canonical: as `IsKlt`, with nonnegative log discrepancies. -/
def IsLogCanonical (P : LogPair k n) : Prop :=
  HasModelCalculus P ∧
    ∀ M : BirationalModel P, ∀ p : PrimePoint M.variety, 0 ≤ logDiscrepancy M p

theorem IsKlt.isLogCanonical {P : LogPair k n} (h : IsKlt P) : IsLogCanonical P :=
  ⟨h.1, fun M p => (h.2 M p).le⟩

/-- The order of vanishing at `p` of the field-isomorphism image of a unit. -/
def valuationOnBase {P : LogPair k n} (M : BirationalModel P) (p : PrimePoint M.variety)
    (a : (FunctionField P.variety)ˣ) : ℤ :=
  M.variety.X.left.ord (M.data.fieldIso a) p.val

/-- Q-factoriality: multiples of every finite integral Weil divisor are Cartier. -/
def IsQFactorial (V : NormalVariety k n) : Prop :=
  ∀ D : IntegerWeil V, ∃ m : ℕ, 0 < m ∧ ∃ C : CartierLine V, C.divisor = m • D

end

end BirkarProblem6.Vendor.LogPairs
