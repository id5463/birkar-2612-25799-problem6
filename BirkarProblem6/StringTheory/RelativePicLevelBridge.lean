import BirkarProblem6.StringTheory.PolarizedFlexLevel

/-!
# Seesaw-to-quotient level bridge for relative polarization classes

In the origin-free `deg A = 3` flex rule `D_L = {p : O_E(3p) ≅ L}`, reconstructibility
on a geometric fiber gives `L_s ≅ L'_s`. Over a base scheme `S`, the seesaw theorem lifts
fiberwise line-bundle isomorphisms on smooth projective geometrically integral curves to
`L' ≅ L ⊗ p^*N` for some `N ∈ Pic(S)`. Passing to relative classes `Pic(X/S)` means that
the difference `p' - p` lies in the kernel of the natural map `π : P →+ M` from absolute
line-bundle classes `P` to relative classes `M`.

This file proves the exact group-theoretic bridge, parameterized by any surjective additive
homomorphism `π : P →+ M` and surjectivity of multiplication by `q` on `P` (so no particular
quotient-group construction or `Pic` API is hard-coded):

1. multiplication by `q` is also surjective on the target `M` of `π`;
2. `b ↦ levelFlexFiber q b` is injective on relative parameters `b : M`;
3. equality of assigned level sets in `M` yields an explicit base-kernel difference
   `d : P` with `π d = 0` and `p' = p + d` — the exact algebraic shape of
   `L' = L ⊗ (base pullback)` in seesaw;
4. a concrete non-vacuous infinite-group model over `ℚ` with `q = 3` (multiplication by `3`
   surjective and explicit point-set membership).
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.StringTheory

universe u v

private theorem map_nsmul_local {P : Type u} {M : Type v} [AddCommGroup P] [AddCommGroup M]
    (π : P →+ M) (q : ℕ) (p : P) : π (q • p) = q • π p := by
  induction q with
  | zero => simp
  | succ n ih => rw [succ_nsmul, map_add, ih, succ_nsmul]

/-- Multiplication by `q` descends to be surjective along any surjective additive homomorphism. -/
theorem levelFlex_mulSurj_of_surjective_hom {P : Type u} {M : Type v}
    [AddCommGroup P] [AddCommGroup M] (π : P →+ M) (hπ : Function.Surjective π) (q : ℕ)
    (hSurjP : Function.Surjective (fun p : P => q • p)) :
    Function.Surjective (fun m : M => q • m) := by
  intro m
  obtain ⟨p₀, hp₀⟩ := hπ m
  obtain ⟨p, hp⟩ := hSurjP p₀
  change q • p = p₀ at hp
  refine ⟨π p, ?_⟩
  change q • π p = m
  rw [← map_nsmul_local π q p, hp, hp₀] <;> rfl

/-- Injectivity of level-fiber parameters on the relative class group `M`. -/
theorem levelFlex_relative_parameter_injective {P : Type u} {M : Type v}
    [AddCommGroup P] [AddCommGroup M] (π : P →+ M) (hπ : Function.Surjective π) (q : ℕ)
    (hSurjP : Function.Surjective (fun p : P => q • p)) :
    Function.Injective (fun b : M => levelFlexFiber q b) :=
  levelFlex_parameter_injective q (levelFlex_mulSurj_of_surjective_hom π hπ q hSurjP)

/-- **Seesaw composition**: if two absolute class parameters have equal level point sets on
the relative parameter group, their classes are equal in `M`, and the difference in `P` is
explicitly realized by an element `d` in the kernel of `π` (the base-pulled-back part). -/
theorem levelFlex_seesaw_kernel_difference {P : Type u} {M : Type v}
    [AddCommGroup P] [AddCommGroup M] (π : P →+ M) (hπ : Function.Surjective π) (q : ℕ)
    (hSurjP : Function.Surjective (fun p : P => q • p)) (p p' : P)
    (hLevel : levelFlexFiber q (π p) = levelFlexFiber q (π p')) :
    ∃ d : P, π d = 0 ∧ p' = p + d := by
  have hEq : π p = π p' :=
    levelFlex_relative_parameter_injective π hπ q hSurjP hLevel
  refine ⟨p' - p, ?_, ?_⟩
  · rw [map_sub, hEq, sub_self]
  · abel

/-- A concrete non-vacuous infinite-group model: `P = M = ℚ`, `q = 3`, `π` the identity,
multiplication by `3` is surjective on `ℚ`, and the fiber over `5/3` explicitly contains `5/9`. -/
theorem levelFlex_seesaw_concrete_rationals :
    Function.Surjective (fun p : ℚ => (3 : ℕ) • p) ∧
      Set.Nonempty (levelFlexFiber 3 ((5 : ℚ) / 3)) ∧
      (∀ p p' : ℚ, levelFlexFiber 3 p = levelFlexFiber 3 p' → ∃ d : ℚ, d = 0 ∧ p' = p + d) := by
  have hSurjQ : Function.Surjective (fun p : ℚ => (3 : ℕ) • p) := by
    intro y
    refine ⟨y / 3, ?_⟩
    simp [nsmul_eq_mul]
    ring
  have hpi : Function.Surjective (AddMonoidHom.id ℚ) := fun x => ⟨x, rfl⟩
  refine ⟨hSurjQ, ?_, ?_⟩
  · refine ⟨5 / 9, ?_⟩
    change (3 : ℕ) • ((5 : ℚ) / 9) = (5 : ℚ) / 3
    simp [nsmul_eq_mul] <;> ring
  · intro p p' hEq
    obtain ⟨d, hd0, heq⟩ := levelFlex_seesaw_kernel_difference (AddMonoidHom.id ℚ) hpi 3 hSurjQ p p' hEq
    exact ⟨d, hd0, heq⟩

end BirkarProblem6.StringTheory

end
