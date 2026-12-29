/-
Adapted from constantterm/gln (Levent Alpöge), commit 9924a353b78b2920c20fdf585ae0e302d6206451, Apache-2.0.

  Upstream repository: https://github.com/constantterm/gln
  Exact commit:        9924a353b78b2920c20fdf585ae0e302d6206451 (branch main)
  Upstream license:    Apache License 2.0 (full text in LICENSES/Apache-2.0.txt
                       and at http://www.apache.org/licenses/LICENSE-2.0)
  Upstream file path:  AbelianVarieties/EllipticCurves/LiouvilleTheorem.lean
  Local file path:     BirkarProblem6/Ports/Gln/Kodaira/LiouvilleTheorem.lean
  Upstream module:     AbelianVarieties.EllipticCurves.LiouvilleTheorem
  Local module:        BirkarProblem6.Ports.Gln.Kodaira.LiouvilleTheorem
  Upstream SHA-256 (LF bytes of the upstream file): 36c60b0139f2b34c7b988e6ed08a93aecf5915d0ef83f683aa446e33ca5d8b30

Adapted / import-path-only changes made by this port:
  * `namespace Map` / `end Map` renamed to `namespace BirkarProblem6.Ports.Gln.Kodaira` /
    `end BirkarProblem6.Ports.Gln.Kodaira`. Namespace only; every declaration name inside is unchanged.
  * Upstream import module paths `AbelianVarieties.EllipticCurves.<M>` rewritten to
    `BirkarProblem6.Ports.Gln.Kodaira.<M>`. (`import Mathlib` unchanged.)
  * Options `set_option maxHeartbeats 4000000`, `set_option maxSynthPendingDepth 3` and
    `set_option synthInstance.maxHeartbeats 400000` added below the imports: these are
    exactly the `leanOptions` upstream gln sets for its `s9_L1` library
    (`roots = ["AbelianVarieties.EllipticCurves", "PadicHodgeTheory.PeriodRings"]` in
    upstream `lakefile.toml`), and its `autoImplicit = false` matches this repository's
    `leanOptions`. Statements and proofs are unchanged from upstream.
-/

import Mathlib

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace BirkarProblem6.Ports.Gln.Kodaira

theorem map_add_of_generic {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A → B)
    (hφ : (Set.range φ).Infinite) (h : ∀ a b, φ a ≠ φ b → φ a ≠ -φ b → φ (a + b) = φ a + φ b)
    (a b : A) : φ (a + b) = φ a + φ b := by
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hφ.exists_notMem_finite
    (Set.toFinite {φ a, -φ a, φ b - φ a, -φ b - φ a, φ (a + b), -φ (a + b)})
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, eq_sub_iff_add_eq] at ht
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := ht
  have e := h t a h₁ h₂
  apply add_left_cancel (a := φ t)
  rw [← h t _ h₅ h₆, ← add_assoc, h _ b (e ▸ h₃) (e ▸ h₄), e, add_assoc]

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem exists_pole {x : F} (hx : Transcendental K x) :
    ∃ O : ValuationSubring F, O.valuation.IsTrivialOn K ∧ 1 < O.valuation x := by
  obtain ⟨O, hO, hxO⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure K F).toSubring) (x := x) fun h => hx (IsIntegral.isAlgebraic h)
  have h (c : K) : O.valuation (algebraMap K F c) ≤ 1 :=
    (O.valuation_le_one_iff _).2 (hO isIntegral_algebraMap)
  refine ⟨O, ⟨fun c hc => (h c).antisymm ?_⟩, not_le.1 (mt (O.valuation_le_one_iff _).1 hxO)⟩
  have := h c⁻¹
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff])] at this

theorem eq_zero_of_lt_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
    [v.IsTrivialOn K] {f : F} (hf : IsAlgebraic K f) (h : v f < 1) : f = 0 :=
  of_not_not fun h0 => Valuation.transcendental_of_ne_one K f h0 h.ne hf

end BirkarProblem6.Ports.Gln.Kodaira
