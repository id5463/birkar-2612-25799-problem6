import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# Membership of `1` / `ι` / products in the graded exterior powers

The three facts below are not in Aglib's `Aglib.LinearAlgebra.ExteriorPower.Semilinear`
(which covers the *semilinear base-change* map `exteriorPower.mapSemilinear`).
They were ported from atlas-lean `ExteriorPowerSemilinear.lean` and are what the
`LogPairs` witness still uses (`1 ∈ ⋀[K]^0 Ω` for the 0-dimensional form).

Everything else in the earlier `Vendor/ExteriorPowerSemilinear.lean` (`mapₛₗ`,
`powMapₛₗ`, …) is superseded by Aglib's `exteriorPower.mapSemilinear` (same
toolchain v4.34.1) and that file was deleted.
-/

namespace ExteriorAlgebra

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- `1` lies in `⋀[R]^0 M`. -/
theorem one_mem_exteriorPower : (1 : ExteriorAlgebra R M) ∈ ⋀[R]^0 M := by
  rw [show (⋀[R]^0 M) = 1 from pow_zero _]
  exact Submodule.mem_one.2 ⟨1, map_one _⟩

/-- The generators lie in `⋀[R]^1 M`. -/
theorem ι_mem_exteriorPower (m : M) : ExteriorAlgebra.ι R m ∈ ⋀[R]^1 M := by
  rw [show (⋀[R]^1 M) = LinearMap.range (ExteriorAlgebra.ι R) from pow_one _]
  exact LinearMap.mem_range_self _ m

/-- `⋀[R]^i M` and `⋀[R]^j M` multiply into `⋀[R]^(i + j) M`. -/
theorem mul_mem_exteriorPower {i j : ℕ} {x y : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^i M) (hy : y ∈ ⋀[R]^j M) : x * y ∈ ⋀[R]^(i + j) M := by
  rw [show (⋀[R]^(i + j) M) = (⋀[R]^i M) * (⋀[R]^j M) from pow_add _ i j]
  exact Submodule.mul_mem_mul hx hy

end ExteriorAlgebra
