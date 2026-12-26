# Future work and honest boundaries (snapshot after PR #78)

## Deferred options (not started)
**A. Extend `ScalarDiscConverse` to the other 10 smooth del Pezzo surfaces.**
P1xP1 needs the bihomogeneous UFD; Bl_r P2 via the injective pullback H0(L^k) -> H0(P2, O(3k)). Estimate: days.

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
