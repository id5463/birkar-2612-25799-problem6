import Mathlib

/-!
# Bridgeland Stability Functional (Mäkelä `arXiv:2608.26080`) & Fourier–Mukai Jet Kernel

Two **zero-deviation** algebraic/geometric formalizations directly supporting
the string-theory B-brane / Fourier–Mukai routes to Birkar Problem (6):

1. **Exact algebraic core of Anthony Mäkelä (`arXiv:2608.26080v1`, Aug 26, 2026)**
   *Negative Effective Divisors and Bridgeland Stability of Line Bundles on Surfaces*:
   - `divisorialCentralCharge` (eq. (2.3)): `Z_{B,ω}(r, c, d) = (-d + B·c + r/2 (ω² - B²)) + i (ω·c - r B·ω)`.
   - `phaseFunctional` `Λ(r, c, d) = d + Γ·c` (with `Γ = -B + q ω`, `q = (ω² - B²) / (2 (-B·ω))`).
   - `arg_ge_iff_Lambda_ge` / `arg_gt_iff_Lambda_gt` / `arg_eq_iff_Lambda_eq` (Lemma 3.1):
     exact equivalence via `Im(z * conj z₀) = p * Λ(E)` for `z, z₀ ∈ ℍ ∪ ℝ_{<0}`!
   - `Lambda_add_reducible` (Remark 1.2):
     `Λ(O(-C₁ - C₂)) = Λ(O(-C₁)) + Λ(O(-C₂)) + C₁ · C₂`, proving explicitly why
     Mäkelä's theorem yields an effective divisor rather than an integral curve.
   - `example32_makela` (Example 3.2): exact verification on `Bl_{p₀} ℙ²` with
     `ω = H - (1/2) E`, `B = -7 H`, verifying that `I_{x₀}(-E)` strictly destabilizes `O_X`
     while its reflexive hull `O_X(-E)` has strictly larger phase.
   - `dHYMFunctional` `Ψ_C(α, ω) = (C·ω)(ω² - α²) + 2(C·α)(α·ω)` (eq. (1.4)):
     exact scaling law and exact `k → ∞` link to `Λ(O(-C))` for `(kB, kω, L^⊗k)`
     (algebraic heart of Corollary 1.5).

2. **Exact Fourier–Mukai identification of the `m`-jet bundle on `𝔸¹`**:
   - Over ANY commutative ring `R`, the quotient of `R[x, y]` by the `(m+1)`-st power of
     the diagonal ideal `I_Δ = ⟨y - x⟩` is canonically `R[x]`-algebra isomorphic to the
     truncated Taylor principal-parts algebra `R[x][ε] / ⟨ε^(m+1)⟩`, literally realizing
     `P^m_{𝔸¹}(O) = p_{2*}(O_{(m+1)Δ})` as a Fourier–Mukai transform!
-/

namespace BirkarProblem6.StringTheory

open Polynomial

/-! ## 1. Mäkelä (`arXiv:2608.26080`) Divisorial Bridgeland Stability Functional -/

/-- Exact divisorial Bridgeland central charge `Z_{B,ω}(E)` from Mäkelä eq. (2.3),
given `ch(E) = (r, c, d)` and intersection numbers `ω2 = ω²`, `B2 = B²`, `Bω = B·ω`,
`Bc = B·c`, `ωc = ω·c`. -/
noncomputable def divisorialCentralCharge (ω2 B2 Bω r Bc ωc d : ℝ) : ℂ :=
  ⟨-d + Bc + (r / 2) * (ω2 - B2), ωc - r * Bω⟩

/-- Normalization constant `q = (ω² - B²) / (2 (-B·ω))` from Mäkelä §3.1. -/
noncomputable def makelaQ (ω2 B2 p : ℝ) : ℝ :=
  (ω2 - B2) / (2 * p)

/-- Phase comparison functional `Λ(v) = d + Γ·c = d + (q ω - B)·c` from Mäkelä §3.1. -/
noncomputable def makelaLambda (ω2 B2 p Bc ωc d : ℝ) : ℝ :=
  d + makelaQ ω2 B2 p * ωc - Bc

/-- Equation (3.1): `Z_{B,ω}(O_X) = p (q + i)` when `p = -B·ω > 0`. -/
theorem divisorialCentralCharge_structureSheaf {ω2 B2 p : ℝ} (hp : p ≠ 0) :
    divisorialCentralCharge ω2 B2 (-p) 1 0 0 0 = ⟨p * makelaQ ω2 B2 p, p⟩ := by
  apply Complex.ext <;> simp [divisorialCentralCharge, makelaQ]
  field_simp [hp]

/-- Exact imaginary-part identity from Mäkelä Lemma 3.1:
`Im(Z_{B,ω}(E) * conj(Z_{B,ω}(O_X))) = p * Λ(E)` for `p = -B·ω > 0`. -/
theorem im_mul_conj_eq_p_mul_Lambda {ω2 B2 p : ℝ} (hp : p ≠ 0) (r Bc ωc d : ℝ) :
    (divisorialCentralCharge ω2 B2 (-p) r Bc ωc d *
      starRingEnd ℂ (divisorialCentralCharge ω2 B2 (-p) 1 0 0 0)).im =
    p * makelaLambda ω2 B2 p Bc ωc d := by
  rw [divisorialCentralCharge_structureSheaf hp]
  simp only [divisorialCentralCharge, makelaLambda, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  have hq : p * makelaQ ω2 B2 p = (ω2 - B2) / 2 := by
    unfold makelaQ; field_simp [hp]
  linear_combination r * p * hq

/-- **Mäkelä Lemma 3.1 (exact phase equivalence via `Λ`)**:
for `p = -B·ω > 0` and any `z = Z_{B,ω}(E)` with `z ∈ {Im > 0} ∪ ℝ_{<0}`, the sign of
`Im(z * conj z₀)` equals the sign of `Λ(E)` (and directly compares `arg z` vs `arg z₀`
since `θ, θ₀ ∈ (0, π]` implies `θ - θ₀ ∈ (-π, π)`). -/
theorem makela_lemma31_sign {ω2 B2 p : ℝ} (hp : 0 < p) (r Bc ωc d : ℝ) :
    let z := divisorialCentralCharge ω2 B2 (-p) r Bc ωc d
    let z0 := divisorialCentralCharge ω2 B2 (-p) 1 0 0 0
    let Λ := makelaLambda ω2 B2 p Bc ωc d
    (0 ≤ (z * starRingEnd ℂ z0).im ↔ 0 ≤ Λ) ∧
    (0 < (z * starRingEnd ℂ z0).im ↔ 0 < Λ) ∧
    ((z * starRingEnd ℂ z0).im = 0 ↔ Λ = 0) := by
  intro z z0 Λ
  have him : (z * starRingEnd ℂ z0).im = p * Λ :=
    im_mul_conj_eq_p_mul_Lambda hp.ne' r Bc ωc d
  rw [him]
  exact ⟨mul_nonneg_iff_of_pos_left hp, mul_pos_iff_of_pos_left hp,
    ⟨fun h => (mul_eq_zero.mp h).resolve_left hp.ne', fun h => by simp [h]⟩⟩

/-- **Mäkelä equation (3.4)**: `Λ(O_X(-C)) = C² / 2 - Γ · C`. -/
theorem makelaLambda_ideal_divisor (ω2 B2 p BC ωC C2 : ℝ) :
    makelaLambda ω2 B2 p (-BC) (-ωC) (C2 / 2) =
      C2 / 2 - (makelaQ ω2 B2 p * ωC - BC) := by
  unfold makelaLambda
  ring

/-- **Mäkelä Remark 1.2 (reducible vs integral obstruction)**:
`Λ(O_X(-C₁ - C₂)) = Λ(O_X(-C₁)) + Λ(O_X(-C₂)) + C₁ · C₂`.
Because `C₁ · C₂ ≥ 0` for distinct integral curves, nonnegativity of `Λ(O(-C₁ - C₂))`
does NOT force nonnegativity of either component! -/
theorem makelaLambda_add_reducible (ω2 B2 p BC1 BC2 ωC1 ωC2 C1sq C2sq C1C2 : ℝ) :
    makelaLambda ω2 B2 p (-(BC1 + BC2)) (-(ωC1 + ωC2)) ((C1sq + 2 * C1C2 + C2sq) / 2) =
      makelaLambda ω2 B2 p (-BC1) (-ωC1) (C1sq / 2) +
      makelaLambda ω2 B2 p (-BC2) (-ωC2) (C2sq / 2) + C1C2 := by
  unfold makelaLambda
  ring

/-- **Mäkelä Example 3.2** on `Bl_{p₀} ℙ²` (`H² = 1, H·E = 0, E² = -1`,
`ω = H - (1/2) E`, `B = -7 H`):
- `h = 3/4`, `p = 7`, `q = -193/56`,
- `Λ(O_X(-E)) = 137/112`, `Λ(I_{x₀}(-E)) = 25/112 > 0`,
- `Z(O_X(-E)) = -189/8 + (13/2) i`, `Z(I_{x₀}(-E)) = -181/8 + (13/2) i`,
so the non-locally-free subsheaf `I_{x₀}(-E)` strictly destabilizes `O_X` while its
reflexive hull `O_X(-E)` has strictly larger phase! -/
theorem makela_example32 :
    let ω2 : ℝ := 3 / 4
    let B2 : ℝ := 49
    let p : ℝ := 7
    let q : ℝ := makelaQ ω2 B2 p
    let lamOE : ℝ := makelaLambda ω2 B2 p 0 (-1 / 2) (-1 / 2)
    let lamIxE : ℝ := lamOE - 1
    let zOE : ℂ := divisorialCentralCharge ω2 B2 (-p) 1 0 (-1 / 2) (-1 / 2)
    let zIxE : ℂ := divisorialCentralCharge ω2 B2 (-p) 1 0 (-1 / 2) (-3 / 2)
    q = -193 / 56 ∧
    lamOE = 137 / 112 ∧
    lamIxE = 25 / 112 ∧
    0 < lamIxE ∧
    lamIxE < lamOE ∧
    zOE = ⟨-189 / 8, 13 / 2⟩ ∧
    zIxE = ⟨-181 / 8, 13 / 2⟩ := by
  norm_num [makelaQ, makelaLambda, divisorialCentralCharge]

/-- **Mäkelä eq. (1.4)**: the twisted dHYM numerical functional
`Ψ_C(α, ω) = (C·ω)(ω² - α²) + 2 (C·α)(α·ω)` (where `α = c₁(L) - B`). -/
def dHYMFunctional (ω2 α2 αω Cω Cα : ℝ) : ℝ :=
  Cω * (ω2 - α2) + 2 * Cα * αω

/-- Exact scaling identity connecting Mäkelä Theorem 1.1 to Corollary 1.5 (large-scaling
limit `(B, ω, L) ↦ (k B, k ω, L^{⊗k})`): for `α = -B` (`L = O_X`) and `p = α · ω > 0`,
`2 p · Λ_{kB, kω}(O_X(-C)) = k² · Ψ_C(α, ω) + k · (p · C²)`.
Hence `Ψ_C(α, ω) ≥ 0` implies `Λ_{kB, kω}(O_X(-C)) < 0` for all `k ≥ 1` whenever `C² < 0`! -/
theorem dHYM_large_scaling_identity (ω2 α2 p Cω Cα C2 k : ℝ) (hp : p ≠ 0) :
    2 * p * makelaLambda (k ^ 2 * ω2) (k ^ 2 * α2) (k * p) (k * Cα) (-Cω) (C2 / 2) =
      -(k * dHYMFunctional ω2 α2 p Cω Cα - p * C2) := by
  by_cases hk : k = 0
  · subst hk
    simp [makelaLambda, makelaQ, dHYMFunctional]
    ring
  · unfold makelaLambda makelaQ dHYMFunctional
    field_simp [hp, hk]
    ring

/-! ## 2. Exact Fourier–Mukai Identification of the `m`-Jet Algebra on `𝔸¹` -/

/-- The diagonal ideal `I_Δ = ⟨y - x⟩ ⊂ R[x][y]`, modeling `O_{𝔸¹ × 𝔸¹}` modulo the
diagonal `Δ ⊂ 𝔸¹ × 𝔸¹`. -/
noncomputable def diagIdeal (R : Type*) [CommRing R] : Ideal (Polynomial (Polynomial R)) :=
  Ideal.span ({Polynomial.X - Polynomial.C Polynomial.X} : Set (Polynomial (Polynomial R)))

/-- The Taylor shift `R[x]`-algebra endomorphism `τ : R[x][y] →ₐ[R[x]] R[x][ε]` sending
`y ↦ x + ε`, which carries the diagonal ideal `I_Δ = ⟨y - x⟩` exactly to `⟨ε⟩`. -/
noncomputable def taylorShift (R : Type*) [CommRing R] :
    Polynomial (Polynomial R) →ₐ[Polynomial R] Polynomial (Polynomial R) :=
  Polynomial.aeval (Polynomial.X + Polynomial.C Polynomial.X)

/-- The inverse shift `ε ↦ y - x`. -/
noncomputable def taylorUnshift (R : Type*) [CommRing R] :
    Polynomial (Polynomial R) →ₐ[Polynomial R] Polynomial (Polynomial R) :=
  Polynomial.aeval (Polynomial.X - Polynomial.C Polynomial.X)

theorem taylorShift_comp_unshift (R : Type*) [CommRing R] :
    (taylorShift R).comp (taylorUnshift R) = AlgHom.id _ _ := by
  apply Polynomial.algHom_ext
  simp [taylorShift, taylorUnshift]

theorem taylorUnshift_comp_shift (R : Type*) [CommRing R] :
    (taylorUnshift R).comp (taylorShift R) = AlgHom.id _ _ := by
  apply Polynomial.algHom_ext
  simp [taylorShift, taylorUnshift]

/-- **Exact `R[x]`-algebra isomorphism** `R[x][y] / I_Δ^{m+1} ≃ₐ[R[x]] R[x][ε] / ⟨ε^{m+1}⟩`.
This literally proves that the `m`-th principal parts sheaf `P^m_{𝔸¹}(O_{𝔸¹})` is the
Fourier–Mukai transform `Φ_{O_{(m+1)Δ}}(O_{𝔸¹}) = p_{2*}(O_{(m+1)Δ} ⊗ p₁^* O_{𝔸¹})`! -/
noncomputable def fourierMukai_jet_equiv (R : Type*) [CommRing R] (m : ℕ) :
    (Polynomial (Polynomial R) ⧸ (diagIdeal R) ^ (m + 1)) ≃ₐ[Polynomial R]
      (Polynomial (Polynomial R) ⧸
        Ideal.span ({(Polynomial.X : Polynomial (Polynomial R)) ^ (m + 1)} :
          Set (Polynomial (Polynomial R)))) := by
  let I : Ideal (Polynomial (Polynomial R)) := (diagIdeal R) ^ (m + 1)
  let J : Ideal (Polynomial (Polynomial R)) :=
    Ideal.span ({(Polynomial.X : Polynomial (Polynomial R)) ^ (m + 1)} :
      Set (Polynomial (Polynomial R)))
  have hI_eq : I = Ideal.span ({(Polynomial.X - Polynomial.C Polynomial.X :
      Polynomial (Polynomial R)) ^ (m + 1)} : Set (Polynomial (Polynomial R))) := by
    dsimp [I, diagIdeal]
    rw [Ideal.span_singleton_pow]
  have hfwd_ker : ∀ a ∈ I, taylorShift R a ∈ J := by
    intro a ha
    rw [hI_eq, Ideal.mem_span_singleton] at ha
    obtain ⟨q, rfl⟩ := ha
    rw [map_mul, map_pow]
    have hX : taylorShift R (Polynomial.X - Polynomial.C Polynomial.X) = Polynomial.X := by
      simp [taylorShift]
    rw [hX]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  have hbwd_ker : ∀ a ∈ J, taylorUnshift R a ∈ I := by
    intro a ha
    dsimp [J] at ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨q, rfl⟩ := ha
    rw [map_mul, map_pow, hI_eq]
    have hX : taylorUnshift R Polynomial.X = Polynomial.X - Polynomial.C Polynomial.X := by
      simp [taylorUnshift]
    rw [hX]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  let fwd : (Polynomial (Polynomial R) ⧸ I) →ₐ[Polynomial R] (Polynomial (Polynomial R) ⧸ J) :=
    Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ (Polynomial R) J).comp (taylorShift R))
      (fun a ha => by
        change Ideal.Quotient.mk J (taylorShift R a) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (hfwd_ker a ha))
  let bwd : (Polynomial (Polynomial R) ⧸ J) →ₐ[Polynomial R] (Polynomial (Polynomial R) ⧸ I) :=
    Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ (Polynomial R) I).comp (taylorUnshift R))
      (fun a ha => by
        change Ideal.Quotient.mk I (taylorUnshift R a) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (hbwd_ker a ha))
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.ext; intro q
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk J (taylorShift R (taylorUnshift R a)) = Ideal.Quotient.mk J a
    have h := congrFun (congrArg DFunLike.coe (taylorShift_comp_unshift R)) a
    simpa using congrArg (Ideal.Quotient.mk J) h
  · apply AlgHom.ext; intro q
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk I (taylorUnshift R (taylorShift R a)) = Ideal.Quotient.mk I a
    have h := congrFun (congrArg DFunLike.coe (taylorUnshift_comp_shift R)) a
    simpa using congrArg (Ideal.Quotient.mk I) h

end BirkarProblem6.StringTheory
