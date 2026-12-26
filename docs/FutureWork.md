# Future work and honest boundaries (snapshot after PR #78)

## Deferred options
(Option B remains not started.)
**A. Extend `ScalarDiscConverse` to the other 10 smooth del Pezzo surfaces. DONE at the polynomial / linear-system model level (PR by `agent/scalardisc-delpezzo`).**
All 9 remaining smooth del Pezzo families (`P1xP1` and `Bl_r P2` for `r = 1..8`) are covered in `BirkarProblem6/StringTheory/ScalarDiscConverseDelPezzo.lean` (namespace `BirkarProblem6.StringTheory`), using the exact fibre sets `4f^3 + 27g^2 = Delta_0` and sixth-power boundary `Delta_0 != C lam * h^6` of `ScalarDiscConverse.lean` (no black-box Lang-Neron, standard axioms only):
- `P1xP1` (bidegree `(a,b)`, including `L = -K = O(2,2)` with `K_B^2 = 8`): modelled by bihomogeneous polynomials `IsBihomogeneous d1 d2 F` in `MvPolynomial (Fin 2 ⊕ Fin 2) k` (weighted homogeneity for the two coordinate weights). Proves weighted divisor homogeneity `isWeightedHomogeneous_of_dvd` (UFD min-max component argument), sixth-root bihomogeneity `isBihomogeneous_of_eq_C_mul_pow_six`, finiteness over algebraically closed char-0 fields (`scalarDisc_p1xP1_fiber_finite`, `..._anticanonical_fiber_finite`) and exact `<->` boundary over C with pairwise non-isomorphic `I0*` families (`scalarDisc_p1xP1_boundary_iff_complex`, `..._anticanonical_boundary_iff_complex`, `..._cy3_boundary_iff_complex`).
- `Bl_r P2` for `r = 1..8` (`L = -K_B`, `L^2 = 9 - r`): linear-system model `BlSection` / `blSectionSubmodule` (degree-`3l` plane forms vanishing to order `>= l` at `r` centres `pts : Fin r -> Fin 3 -> k`), with the injective pullback `H0(B, L^l) -> H0(P2, O(3l))` formalized as the injective `k`-linear inclusion `blPullbackLinearMap` into `homogeneousSubmodule (Fin 3) k (3l)` (`blPullbackLinearMap_injective`). Multiplicity of sixth roots is proved via `MvPowerSeries` initial forms (`vanishesAtPoint_of_pow_six`), giving `BlSection_of_eq_C_mul_pow_six` and hence finiteness over algebraically closed char-0 fields and exact `<->` boundary over C (`scalarDisc_bl_fiber_finite`, `scalarDisc_bl_boundary_iff_complex`, `scalarDisc_bl_cy3_boundary_iff_complex`, `scalarDisc_bl_delPezzo_boundary_iff_complex`).

Still open (scheme-level only, not claimed): realizing `P1xP1` and `Bl_r P2` as schemes, their line bundles as sheaves, identifying `IsBihomogeneous` / `BlSection` with `CategoryTheory.Sheaf.H`, and general `C(B)` Lang-Neron for arbitrary function fields.

**B. Real NS(X_{f,g}) intersection pairing and `hsecond`.**
Prove pi_* O_X(m sigma) = O_B + sum_{j=2..m} L^{-j}, hence h0(X, m sigma)=1, and discharge `WeierstrassCY3DemarkingResidual`. Estimate: weeks. Chow/intersection infrastructure could be borrowed from AxiomMath/MMP (Lean v4.36.0 vs ours v4.34.1: version mismatch).

Heavier: Kollar Def-Thm 4.7 (months). Out of scope: ATG Cor 5.9, SimAdelic Thm 1.3.

## Remaining boundaries
- NS(X_{f,g}) pairing + `hsecond` still inside `WeierstrassCY3DemarkingResidual`.
- Kollar higher-dim local stability / general klt openness open.
- General C(B) Lang-Neron not formalized (FunctionFieldBSD covers finite constant fields only).
- Literal A3 only on `minOpens46` (I0 u I1 locus); 1/3444 only an f=0 example.

## Paper summary (paper30, plain language)
We study Birkar's Problem (6): canonically attach an effective divisor to polarized varieties. On Weierstrass elliptic Calabi-Yau varieties the rule is D_c = sigma + c*pi^*Delta (sigma zero section, Delta = 4f^3+27g^2). Axioms: target membership, isomorphism invariance, base change (restricted version in general, literal on the minimal locus). Stability thresholds: exact for the ten Kodaira fibre types (smallest II*: 1/60); codim-2 (4,6) collisions give 1/(72m+60), so no uniform threshold, bounded m<=8 gives 1/636. Three-identity spine: pi^*Delta = Fitt_0(coker Phi) exactly, and the arithmetic height comparison follows only one-way with exact 2/5 and asymptotic 5/3 slack. Uniqueness: in a (1,b)-polarized threefold (b>=2) there is no second elliptic fibration/section. Everything formalizable is machine-checked in Lean 4 (395 files, 1708 declarations, standard axioms only).
