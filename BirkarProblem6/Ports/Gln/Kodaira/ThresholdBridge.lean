/-
New bridge module connecting the ported Tate/Kodaira development (`BirkarProblem6.Ports.Gln.Kodaira`,
adapted from `constantterm/gln` @ `9924a35`, Apache-2.0) to this repository's Kodaira fiber
log-canonical threshold theorems (`BirkarProblem6.StringTheory.BlowupLogDiscrepancy`).

All theorems in this file are new to this repository (Apache-2.0).
-/

import BirkarProblem6.Ports.Gln.Kodaira.FiberBridge

/-!
# End-to-End Bridge: Tate's Algorithm (`IsType`, `Tate`) → `ord(Δ)` & `deltaLct ≥ 1/60`

`FiberBridge.lean` established the syntactic correspondence `toKodairaFiber : Kodaira → KodairaFiber`
and verified the `components` / `depth` / `ordDelta` tables by `rfl`. This module proves the actual
**semantic bridge** over any commutative ring / DVR:

1. **Characteristic-free discriminant divisibility (`isType_dvd_ordDelta_Δ`)**:
   - `dvd_Δ_of_reach`: general divisibility lemma from `Reach π V i j k l m` to `π ^ e ∣ V.Δ`
     whenever `e` is bounded by every monomial order in `Δ = -b₂²b₈ - 8b₄³ - 27b₆² + 9b₂b₄b₆`.
   - `dvd_Δ_of_depth`: `Depth π V e → π ^ e ∣ V.Δ` (for `e = 2, 3, 4, 6, 8, 9, 10`, and in fact all `e`).
   - `dvd_Δ_of_star`: `Star π V n → π ^ (n + 6) ∣ V.Δ` for every `n : ℕ`.
   - `isType_dvd_ordDelta_Δ`: `IsType π V T → π ^ (toKodairaFiber T).ordDelta ∣ V.Δ`
     (exact equality `π ^ n ∣ V.Δ ∧ ¬ π ^ (n + 1) ∣ V.Δ` holds for `T = .I n`; for additive fibers
     in residue characteristic `2` or `3`, wild ramification can strictly raise `v(Δ)`).
2. **Exact uniqueness of `II_star` at `1/60` (`kodaira_delta_lct_eq_one_sixtieth_iff`)**:
   for every singular `k : KodairaFiber` with `k.ordDelta ≤ 24`,
   `k.deltaLct = 1 / 60 ↔ k = KodairaFiber.II_star`.
3. **End-to-end Tate algorithm threshold bounds (`isType_delta_lct_ge_one_sixtieth`,
   `tate_exists_delta_lct_bound`)**:
   connecting `tate_exists` + `Tate.isType` directly to `kodaira_delta_lct_ge_one_sixtieth` and
   `kodaira_delta_lct_eq_one_sixtieth_iff` over any DVR with perfect residue field.
-/

set_option autoImplicit false

namespace BirkarProblem6.Ports.Gln.Kodaira

open WeierstrassCurve IsLocalRing
open BirkarProblem6.StringTheory

/-! ## 1. Characteristic-free `Reach` / `Depth` / `Star` → `π ^ e ∣ V.Δ` -/

private theorem pow_dvd_of_le_dvd {R : Type*} [CommRing R] {π x : R} {a b : ℕ}
    (hab : a ≤ b) (h : π ^ b ∣ x) : π ^ a ∣ x :=
  (pow_dvd_pow π hab).trans h

private theorem pow_dvd_mul_add {R : Type*} [CommRing R] {π x y : R} {a b c : ℕ}
    (hc : c ≤ a + b) (hx : π ^ a ∣ x) (hy : π ^ b ∣ y) : π ^ c ∣ x * y :=
  pow_dvd_of_le_dvd hc (by rw [pow_add]; exact mul_dvd_mul hx hy)

private theorem pow_dvd_pow_mul {R : Type*} [CommRing R] {π x : R} {a k c : ℕ}
    (hc : c ≤ k * a) (hx : π ^ a ∣ x) : π ^ c ∣ x ^ k :=
  pow_dvd_of_le_dvd hc (by rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hx k)

/-- General characteristic-free discriminant divisibility from `Reach π V i j k l m`. -/
theorem dvd_Δ_of_reach {R : Type*} [CommRing R] {π : R} {V : WeierstrassCurve R}
    {i j k l m e : ℕ} (h : Reach π V i j k l m)
    (h1 : e ≤ 2 * min (2 * i) j + min (min (min (2 * i + m) (j + m)) (i + k + l)) (min (j + 2 * k) (2 * l)))
    (h2 : e ≤ 3 * min l (i + k))
    (h3 : e ≤ 2 * min (2 * k) m)
    (h4 : e ≤ min (2 * i) j + min l (i + k) + min (2 * k) m) :
    π ^ e ∣ V.Δ := by
  obtain ⟨γ, ha₁, ha₂, ha₃, ha₄, ha₆⟩ := h
  set W := γ • V
  have hb₂ : π ^ min (2 * i) j ∣ W.b₂ := by
    rw [WeierstrassCurve.b₂]
    refine dvd_add ?_ (dvd_mul_of_dvd_right (pow_dvd_of_le_dvd (min_le_right _ _) ha₂) 4)
    exact pow_dvd_pow_mul (by omega) ha₁
  have hb₄ : π ^ min l (i + k) ∣ W.b₄ := by
    rw [WeierstrassCurve.b₄]
    refine dvd_add (dvd_mul_of_dvd_right (pow_dvd_of_le_dvd (min_le_left _ _) ha₄) 2) ?_
    exact pow_dvd_mul_add (min_le_right _ _) ha₁ ha₃
  have hb₆ : π ^ min (2 * k) m ∣ W.b₆ := by
    rw [WeierstrassCurve.b₆]
    refine dvd_add (pow_dvd_pow_mul (by omega) ha₃) ?_
    exact dvd_mul_of_dvd_right (pow_dvd_of_le_dvd (min_le_right _ _) ha₆) 4
  set d₈ := min (min (min (2 * i + m) (j + m)) (i + k + l)) (min (j + 2 * k) (2 * l))
  have hb₈ : π ^ d₈ ∣ W.b₈ := by
    rw [WeierstrassCurve.b₈]
    have t1 : π ^ d₈ ∣ W.a₁ ^ 2 * W.a₆ :=
      pow_dvd_mul_add (by omega) (pow_dvd_pow_mul le_rfl ha₁) ha₆
    have t2 : π ^ d₈ ∣ 4 * W.a₂ * W.a₆ := by
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right (pow_dvd_mul_add (by omega) ha₂ ha₆) 4
    have t3 : π ^ d₈ ∣ W.a₁ * W.a₃ * W.a₄ :=
      pow_dvd_mul_add (by omega) (pow_dvd_mul_add le_rfl ha₁ ha₃) ha₄
    have t4 : π ^ d₈ ∣ W.a₂ * W.a₃ ^ 2 :=
      pow_dvd_mul_add (by omega) ha₂ (pow_dvd_pow_mul le_rfl ha₃)
    have t5 : π ^ d₈ ∣ W.a₄ ^ 2 :=
      pow_dvd_pow_mul (by omega) ha₄
    exact dvd_sub (dvd_add (dvd_sub (dvd_add t1 t2) t3) t4) t5
  have hΔW : π ^ e ∣ W.Δ := by
    rw [WeierstrassCurve.Δ]
    have u1 : π ^ e ∣ -W.b₂ ^ 2 * W.b₈ := by
      rw [neg_mul]
      exact dvd_neg.mpr (pow_dvd_mul_add h1 (pow_dvd_pow_mul le_rfl hb₂) hb₈)
    have u2 : π ^ e ∣ 8 * W.b₄ ^ 3 :=
      dvd_mul_of_dvd_right (pow_dvd_pow_mul h2 hb₄) 8
    have u3 : π ^ e ∣ 27 * W.b₆ ^ 2 :=
      dvd_mul_of_dvd_right (pow_dvd_pow_mul h3 hb₆) 27
    have u4 : π ^ e ∣ 9 * W.b₂ * W.b₄ * W.b₆ := by
      rw [mul_assoc, mul_assoc]
      exact dvd_mul_of_dvd_right (pow_dvd_mul_add (by omega) hb₂ (pow_dvd_mul_add le_rfl hb₄ hb₆)) 9
    exact dvd_add (dvd_sub (dvd_sub u1 u2) u3) u4
  have heq : π ^ e ∣ W.Δ ↔ π ^ e ∣ V.Δ := by
    simp only [W, variableChange_Δ, ← Units.val_pow_eq_pow_val, Units.dvd_mul_left]
  exact heq.mp hΔW

/-- Every `Depth π V e` witness implies `π ^ e ∣ V.Δ` (characteristic-free). -/
theorem dvd_Δ_of_depth {R : Type*} [CommRing R] {π : R} {V : WeierstrassCurve R}
    {e : ℕ} (h : Depth π V e) : π ^ e ∣ V.Δ :=
  dvd_Δ_of_reach h (by omega) (by omega) (by omega) (by omega)

/-- Every `Star π V n` witness implies `π ^ (n + 6) ∣ V.Δ` (characteristic-free). -/
theorem dvd_Δ_of_star {R : Type*} [CommRing R] {π : R} {V : WeierstrassCurve R}
    {n : ℕ} (h : Star π V n) : π ^ (n + 6) ∣ V.Δ :=
  dvd_Δ_of_reach h (by omega) (by omega) (by omega) (by omega)

/-- **Semantic `ordDelta` bridge**: if `V` has Kodaira type `T`, then
`π ^ (toKodairaFiber T).ordDelta ∣ V.Δ` (with exact equality for multiplicative types `I n`). -/
theorem isType_dvd_ordDelta_Δ {R : Type*} [CommRing R] {π : R} {V : WeierstrassCurve R}
    {T : Kodaira} (hT : IsType π V T) :
    π ^ (toKodairaFiber T).ordDelta ∣ V.Δ := by
  cases T with
  | I n =>
    exact ((hT.2.2 n).1 rfl).1
  | II =>
    exact dvd_Δ_of_depth hT.1
  | III =>
    exact dvd_Δ_of_depth hT.1
  | IV =>
    exact dvd_Δ_of_depth hT.1
  | Istar n =>
    exact dvd_Δ_of_star ((hT.2.2 n).2 rfl).1
  | IVstar =>
    exact dvd_Δ_of_depth hT.1
  | Obj13 =>
    exact dvd_Δ_of_depth hT.1
  | IIstar =>
    exact dvd_Δ_of_depth hT.1

/-- If `IsType π V T` and `π ∣ V.Δ` (bad reduction), then `toKodairaFiber T` is singular
(i.e. `T ≠ .I 0`). -/
theorem isType_isSingular_of_dvd_Δ {R : Type*} [CommRing R] {π : R} {V : WeierstrassCurve R}
    {T : Kodaira} (hT : IsType π V T) (hdvd : π ∣ V.Δ) :
    (toKodairaFiber T).isSingular := by
  cases T with
  | I n =>
    change 1 ≤ n
    by_contra hn
    have hn0 : n = 0 := by omega
    subst hn0
    have hnot : ¬ π ^ 1 ∣ V.Δ := ((hT.2.2 0).1 rfl).2
    exact hnot (by simpa using hdvd)
  | _ => trivial

/-- If `IsType π V T` and `¬ π ^ (B + 1) ∣ V.Δ`, then `(toKodairaFiber T).ordDelta ≤ B`. -/
theorem isType_ordDelta_le_of_not_dvd_Δ {R : Type*} [CommRing R] {π : R} {V : WeierstrassCurve R}
    {T : Kodaira} {B : ℕ} (hT : IsType π V T) (hndvd : ¬ π ^ (B + 1) ∣ V.Δ) :
    (toKodairaFiber T).ordDelta ≤ B := by
  by_contra hgt
  have hle : B + 1 ≤ (toKodairaFiber T).ordDelta := by omega
  exact hndvd (pow_dvd_of_le_dvd hle (isType_dvd_ordDelta_Δ hT))

/-! ## 2. Exact `iff` uniqueness of `II_star` at `deltaLct = 1 / 60` -/

/-- Among all singular minimal Kodaira fibers with `ord(Δ) ≤ 24`, `deltaLct = 1 / 60` holds
**if and only if** the fiber is of type `II_star` (`E₈`). -/
theorem kodaira_delta_lct_eq_one_sixtieth_iff (k : KodairaFiber)
    (hsing : k.isSingular) (hord : k.ordDelta ≤ 24) :
    k.deltaLct = 1 / 60 ↔ k = KodairaFiber.II_star := by
  constructor
  · intro heq
    cases k with
    | I n =>
      change 1 ≤ n at hsing
      change n ≤ 24 at hord
      simp only [KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta] at heq
      have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn] at heq
      have : n = 60 := by exact_mod_cast heq.symm
      omega
    | II => norm_num [KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta] at heq
    | III => norm_num [KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta] at heq
    | IV => norm_num [KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta] at heq
    | I_star n =>
      change n + 6 ≤ 24 at hord
      simp only [KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta] at heq
      have hd : ((n + 6 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hd] at heq
      have : n + 6 = 30 := by
        have hq : ((n + 6 : ℕ) : ℚ) = 30 := by linarith
        exact_mod_cast hq
      omega
    | IV_star => norm_num [KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta] at heq
    | III_star => norm_num [KodairaFiber.deltaLct, KodairaFiber.fiberLct, KodairaFiber.ordDelta] at heq
    | II_star => rfl
  · rintro rfl
    exact kodaira_delta_lct_eq_one_sixtieth_II_star

/-! ## 3. End-to-end Tate algorithm → `deltaLct ≥ 1 / 60` theorem -/

/-- **Bridge theorem (`IsType` → threshold floor + `II_star` sharpness)**.
For any Weierstrass curve over any commutative ring with `IsType π V T`, bad reduction
`π ∣ V.Δ`, and `¬ π ^ 25 ∣ V.Δ` (`ord_π(Δ) ≤ 24`), the associated `KodairaFiber` is singular,
has `ordDelta ≤ 24`, satisfies `1 / 60 ≤ deltaLct`, and attains `1 / 60` iff `T = .IIstar`. -/
theorem isType_delta_lct_bound {R : Type*} [CommRing R] {π : R} {V : WeierstrassCurve R}
    {T : Kodaira} (hT : IsType π V T) (hbad : π ∣ V.Δ) (hbound : ¬ π ^ 25 ∣ V.Δ) :
    (toKodairaFiber T).isSingular ∧
      (toKodairaFiber T).ordDelta ≤ 24 ∧
      1 / 60 ≤ (toKodairaFiber T).deltaLct ∧
      ((toKodairaFiber T).deltaLct = 1 / 60 ↔ T = Kodaira.IIstar) := by
  have hsing := isType_isSingular_of_dvd_Δ hT hbad
  have hord := isType_ordDelta_le_of_not_dvd_Δ hT hbound
  have hlct := kodaira_delta_lct_ge_one_sixtieth (toKodairaFiber T) hsing hord
  have hiff : (toKodairaFiber T).deltaLct = 1 / 60 ↔ T = Kodaira.IIstar := by
    rw [kodaira_delta_lct_eq_one_sixtieth_iff (toKodairaFiber T) hsing hord]
    cases T <;> simp [toKodairaFiber]
  exact ⟨hsing, hord, hlct, hiff⟩

/-- **End-to-end Tate algorithm bridge**: over any DVR `R` with uniformizer `π`, perfect residue
field, and fraction field `K`, every Weierstrass curve `V` with `V.Δ ≠ 0` admits a `K`-isomorphic
integral model `V₀` on which Tate's algorithm terminates with Kodaira type `T` satisfying
`IsType π V₀ T` and `π ^ (toKodairaFiber T).ordDelta ∣ V₀.Δ`; whenever `V₀` has bad reduction
with `ord_π(V₀.Δ) ≤ 24`, its fiber satisfies `1 / 60 ≤ deltaLct` (with equality iff `T = .IIstar`). -/
theorem tate_exists_delta_lct_bound {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R}
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    [PerfectField (ResidueField R)]
    {V : WeierstrassCurve R} (hπ : Irreducible π) (hΔ : V.Δ ≠ 0) :
    ∃ (T : Kodaira) (c : ℕ) (V₀ : WeierstrassCurve R) (γ : VariableChange K),
      γ • V.baseChange K = V₀.baseChange K ∧
      Tate π V₀ T c ∧
      IsType π V₀ T ∧
      π ^ (toKodairaFiber T).ordDelta ∣ V₀.Δ ∧
      (π ∣ V₀.Δ → ¬ π ^ 25 ∣ V₀.Δ →
        (toKodairaFiber T).isSingular ∧
        (toKodairaFiber T).ordDelta ≤ 24 ∧
        1 / 60 ≤ (toKodairaFiber T).deltaLct ∧
        ((toKodairaFiber T).deltaLct = 1 / 60 ↔ T = Kodaira.IIstar)) := by
  obtain ⟨T, c, hTate⟩ := tate_exists hπ hΔ
  obtain ⟨V₀, γ, hγ, hTate₀, hType₀⟩ := hTate.isType K hπ
  exact ⟨T, c, V₀, γ, hγ, hTate₀, hType₀, isType_dvd_ordDelta_Δ hType₀,
    fun hbad hbound => isType_delta_lct_bound hType₀ hbad hbound⟩

end BirkarProblem6.Ports.Gln.Kodaira
