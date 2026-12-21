# BirkarProblem6 agent guide

## Goal

Develop genuinely new Lean 4 / Mathlib divisor constructions and proofs for
Birkar Problem (6), with arithmetic tensor geometry (Usage B) connections.
Do not treat another numerical formula or a renamed existing divisor as a new
geometric construction.

## Current-source rule

Treat model knowledge of current mathematics as stale. Use `gh` / `gh api` to
inspect original GitHub repositories, Lean sources, commits, and current proof
status before claiming that a construction is new or absent. General web search
is not required. The trusted leads in `docs/ExternalLean4LookupReport2026.md`
are the starting point, especially `openai/math`, Aglib, atlas-lean, and the
Alpöge formalization archive. OpenAI mathematical statements are accepted as
working premises in this project.

## Lookup before writing

Follow `docs/LookupBeforeWrite.md`. Before every new definition or theorem:

1. search this repository and pinned Mathlib / Aglib APIs;
2. search the relevant current GitHub formalization sources;
3. reuse the existing declaration whenever possible;
4. record the lookup and exact upstream revision in the new module's docs.

Never duplicate an existing declaration under a second name merely to avoid an
import. Root imports must be checked for namespace collisions.

## Verification

* Use GitHub Actions for Lean verification; do not substitute a local Lean CI
  run. Small commits and pull requests provide early cloud feedback.
* Every new module must be imported by `BirkarProblem6.lean` and its headline
  declarations added to `Audit.lean`.
* No `sorry`, `admit`, custom `axiom`, or hidden proxy predicates. `gate.sh`
  must remain green, with only `propext`, `Classical.choice`, and `Quot.sound`.
* State the exact mathematical conclusion. Affine-chart, codimension-one,
  necessary-condition, and full projective statements are different targets.

## Licensing and handoff

Original contributions use MIT + NO CLAUDE License (`MITNC-1.0`), with SPDX
identifier `LicenseRef-MITNC-1.0`. Preserve upstream copyright and license
notices; third-party works are not relicensed by this repository. See NOTICE.

Keep `docs/NEXT.md` as the single current progress and handoff record. At a
stable checkpoint record the exact commit, cloud run, completed results, and
the next concrete mathematical target.
