# Current work and handoff

This is the single current progress record for the repository. Replace the
status and evidence below at each stable checkpoint; do not create competing
progress files.

## Active objective

Deliver the **complete projective Weierstrass Hessian–flex / 3-division
divisor**, including the infinity flex and the degree/rank-9 statement. The
affine `z`-chart calculation is an intermediate rank-8 result, not the final
projective boundary. Alongside it, integrate the fixed-rational-coordinate
Usage B height theorem (`natDegree ≤ 8H`) and its sharpness witness.

## Verified checkpoints

* Baseline after removing a duplicate `IsCartierZeroDivisor`: commit
  `f3b1034b9be21869580efb98fd3f676270706a04`; GitHub Actions run
  [50860113052](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/50860113052)
  passed the Lean build and `gate.sh`.
* Usage B branch `agent/flex-usage-b`, commit
  `905f78e26218ff615ba3c31e294de224d5a8f97a`, PR
  [#2](https://github.com/id5463/birkar-2612-25799-problem6/pull/2): run
  [50865931501](https://github.com/id5463/birkar-2612-25799-problem6/actions/runs/50865931501)
  passed. It contains `flexValue`, ring-map compatibility, the `8H` bound,
  closed-point / `diagLoss` / codimension-one consequences, and explicit
  sharpness and nonvanishing-distinction examples.

## In progress

* PR [#1](https://github.com/id5463/birkar-2612-25799-problem6/pull/1) contains
  the first Hessian / affine CoordinateRing implementation. Its first cloud run
  exposed algebraic rewriting errors; those are being repaired through cloud
  CI. It is not yet an accepted result.
* The projective extension must package the Hessian section (or an equivalent
  explicit closed-subscheme construction), cover the `z`- and `y`-charts, prove
  relative effective Cartier, and include the infinity point with multiplicity
  one. The affine eight-point zero scheme alone does not meet this objective.
* During integration, delete the duplicate Usage B `shortWeierstrass_Ψ₃` proof
  and reuse `StringTheory.Ψ₃_shortWeierstrassCurve` from the Hessian module.

## Repository conventions

Use `gh` / GitHub source evidence, cloud CI only for Lean, zero `sorry` /
`admit` / custom axioms, and `Audit.lean` for every headline declaration.
Original contributions use MITNC-1.0 (MIT + NO CLAUDE); see `LICENSE` and
`NOTICE`. Third-party works retain their upstream licenses.

## Next exact steps

1. Obtain a green Hessian / affine-chart PR.
2. Implement and cloud-verify the projective rank-9 divisor and infinity chart.
3. Merge the two flex directions, remove duplicated API, and run the combined
   build plus axiom gate on `main`.
4. Perform an independent mathematical / Lean diff review and replace this
   handoff with the final commit, run URLs, and the next research target.
