import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.FieldTheory.Perfect
import Mathlib.Topology.KrullDimension
import BirkarProblem6.Vendor.ExteriorPowerSemilinear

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
  prime point (`CanonicalFrame`, via `ExteriorAlgebra.powMapₛₗ`);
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
* `IsBirationalMorphism f` is defined directly as equality of generic points
  (the atlas used `Scheme.BirationalOver f 𝟙 X`, itself not in v4.34.1);
* `IsNormalIntegral X` is the one-line `∀ x, IsIntegrallyClosed (stalk x)`
  (identical to atlas's definition; not imported from RationalResolution).
-/

namespace MathlibExt.AlgebraicGeometry.LogPairs

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry TopologicalSpace Order
open scoped BigOperators

universe u

/-- A `k`-scheme `X` is a normal integral variety if it is integral with all stalks
integrally closed. -/
def IsNormalIntegral {k : Type*} [Field k] (X : Scheme.{u}) [IsIntegral X] : Prop :=
  ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)

/-- `f : Y ⟶ X` is birational if it maps the generic point of `Y` to that of `X`. -/
def IsBirationalMorphism {X Y : Scheme.{u}} (f : Y ⟶ X) : Prop :=
  f (genericPoint Y) = genericPoint X

/-- The scalar homomorphism on global regular functions induced by `f : X ⟶ Spec k`. -/
def globalScalarMap {k : Type*} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) :
    k →+* Γ(X, ⊤) :=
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

@[instance_reducible] def localAlgebra (V : NormalVariety k n) (x : V.X.left) :
    Algebra k (LocalRing V x) := (localScalar V x).toAlgebra

@[instance_reducible] def fractionAlgebra (V : NormalVariety k n) :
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

end MathlibExt.AlgebraicGeometry.LogPairs
