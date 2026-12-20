# Rule: look up before you write

**User-mandated, 2026-12-20, repeated many times.** The user's words: hand-written
content is not the point; do not hand-write again what already exists.

## Rule

Before adding ANY definition / lemma / file to this repository, search the
existing formalizations first:

1. Same-toolchain repos — **usable as Lake dependencies, no porting needed**:
   - `kangxyz/aglib` — Lean v4.34.1, mathlib `d13f23b7` (identical to this repo;
     is a Lake dependency since commit `5601153`: `lakefile.toml` +
     `lake-manifest.json`). 16181 files. Contains e.g.
     `Modules/Invertible/{Basic,Ample,Power,Tensor,Stalk}` (`IsLocallyRankOne`,
     `LineBundle`, `LineBundle.IsAmple`, tensor powers),
     `EffectiveCartierDivisor/Relative/Basic` (`IsRelativeEffectiveCartier`),
     `LinearAlgebra/ExteriorPower/Semilinear` (`exteriorPower.mapSemilinear`),
     `EllipticCurve/Weierstrass/*`, `Cohomology/Duality/Projective/Canonical`,
     `IdealSheaf/Cartier/*`, `Cohomology/Proper/Birational*`.
   - `openai/math` (also mathlib `d13f23b7`) — BSD rank (Dec 19 2026),
     Sha finiteness, elliptic RH, Tate conjecture, FunctionFieldBSD,
     EllipticRank, 54906 entries.
   - `facebookresearch/atlas-lean` — `LogPairs` (`IsKlt`, `logDiscrepancy`),
     `AffineLogThresholds` (`localThreshold`), `ExteriorPowerSemilinear`.
   - `AndrewVSutherland/alpoge-anon-claude`, `AxiomMath/Stacks`.
2. Other toolchains — **port or copy, never re-invent**: `AxiomMath/MMP` (v4.36:
   `IsLogDiscrepancy`, `IsLogCanonicalPair`, `IsDltPair`), `TauCetiProject/TauCeti`
   (BSD statements), mathlib4 master.
3. Only if nothing exists anywhere: write it, and record in the same commit the
   search that found nothing.

## Efficient way to search (no API quota)

`gh api search/code` is a **legacy, incomplete** engine and is rate-limited
(30/min; it returned 403 in this session). Instead:

```sh
git clone --filter=blob:none --no-checkout --depth 1 <url>   # ~1 MB, seconds
cd <repo> && git ls-tree -r HEAD --name-only                # ALL paths (16k)
git sparse-checkout init --cone && git sparse-checkout set <dir>
git checkout                                                # pulls only <dir>
grep -rn "<name>" <dir>
git show HEAD:<path>                                        # single file on demand
```

Local path lists from this session: `/tmp/aglib_paths.txt` (16181),
`/tmp/oai_tree_new.json` (openai/math), `/tmp/atlas_tree.json`.

## Why this rule exists (2026-12-20)

I re-wrote from scratch what already existed:

| hand-written (wasted) | existing |
|---|---|
| `Vendor/ExteriorPowerSemilinear.lean` (249 lines) | Aglib `exteriorPower.mapSemilinear` — **fixed**: file deleted, `LogPairs` uses Aglib's map; `Vendor/ExteriorPowerGrading.lean` keeps only the 3 lemmas Aglib lacks |
| `Vendor/LineBundles.lean` (`IsLineBundle`, `LineBundle`, `moduleTensor`, `power`, `IsAmpleLine`, `InverseLine`) | Aglib `Modules/Invertible/*` — file already deleted |
| `CartierAtlas` / `CartierLine` (hand, coefficient-only) | Aglib `IsRelativeEffectiveCartier` — **still hand-written in `Vendor/LogPairs.lean`**; to be replaced |

## State at 2026-12-20 17:30 CST

- remote `main` = `09ef4332` (CI green, run 50607606722, 2m35s)
- Aglib is a Lake dependency; `Vendor/ExteriorPowerSemilinear.lean` deleted;
  `LogPairs` uses `exteriorPower.mapSemilinear`; `Vendor/ExteriorPowerGrading.lean`
  keeps `one_mem_exteriorPower`, `ι_mem_exteriorPower`, `mul_mem_exteriorPower`.
- next: replace the hand `CartierAtlas`/`CartierLine` with Aglib's
  `IsRelativeEffectiveCartier` (and Aglib's `LineBundle` for a `line` field).
