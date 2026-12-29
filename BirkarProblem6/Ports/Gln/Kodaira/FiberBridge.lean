/-
Bridge between the ported Tate/Kodaira vocabulary (`constantterm/gln`, Apache-2.0) and this
repository's own Kodaira fibre table.

Adapted from constantterm/gln (Levent Alpöge), commit 9924a353b78b2920c20fdf585ae0e302d6206451,
Apache-2.0 (for the `Kodaira` constructors and `Kodaira.components` / `Kodaira.depth` used
below). The bridge statements themselves are new to this repository.

  Upstream repository: https://github.com/constantterm/gln
  Exact commit:        9924a353b78b2920c20fdf585ae0e302d6206451 (branch main)
  Upstream license:    Apache License 2.0 (full text in LICENSES/Apache-2.0.txt
                       and at http://www.apache.org/licenses/LICENSE-2.0)
  Local file path:     BirkarProblem6/Ports/Gln/Kodaira/FiberBridge.lean
  Local module:        BirkarProblem6.Ports.Gln.Kodaira.FiberBridge

This file has no upstream counterpart; it only *states* the dictionary between the ported
`BirkarProblem6.Ports.Gln.Kodaira.Kodaira` inductive and this repository's
`BirkarProblem6.StringTheory.KodairaFiber` inductive (`BlowupLogDiscrepancy.lean`), together
with the two upstream `components` / `depth` tables as `rfl`-checked lemmas.
-/

import BirkarProblem6.Ports.Gln.Kodaira.TateAdditiveIndex
import BirkarProblem6.StringTheory.BlowupLogDiscrepancy

/-!
# Bridge: gln `Kodaira` types ↔ this repository's `KodairaFiber`

The ported Tate-algorithm development (`BirkarProblem6.Ports.Gln.Kodaira.*`, adapted from
`constantterm/gln` @ `9924a35`) classifies a Weierstrass curve over a DVR by an inductive type

```
inductive Kodaira
  | I (n : ℕ) | II | III | IV | Istar (n : ℕ) | IVstar | Obj13 | IIstar
```

with `Kodaira.components` (number of irreducible components of the special fibre) and
`Kodaira.depth` (the `v(Δ)`-threshold used by the `Depth`/`IsType` witnesses).

This repository's own Kodaira table is `KodairaFiber` in
`BirkarProblem6/StringTheory/BlowupLogDiscrepancy.lean` (namespace
`BirkarProblem6.StringTheory`), with constructors
`I n, II, III, IV, I_star n, IV_star, III_star, II_star` and `ordDelta` = the vanishing order
of `Δ`. The two types are the same table up to renaming; `toKodairaFiber` is the explicit
correspondence:

| gln `Kodaira`   | this repository `KodairaFiber` | fibre      | `components` | depth / `ordDelta` |
| --------------- | ------------------------------ | ---------- | ------------ | ------------------ |
| `I n`           | `I n`                          | `I_n`      | `n` (`I 0 ↦ 1`) | `depth = 0`, `ordDelta = n` |
| `II`            | `II`                           | cusp       | `1`          | `2` / `2`          |
| `III`           | `III`                          | tacnode    | `2`          | `3` / `3`          |
| `IV`            | `IV`                           | triple pt  | `3`          | `4` / `4`          |
| `Istar n`       | `I_star n`                     | `D_{n+4}`  | `n + 5`      | `depth = 6`, `ordDelta = n + 6` |
| `IVstar`        | `IV_star`                      | `E₆`       | `7`          | `8` / `8`          |
| `Obj13`         | `III_star`                     | `E₇`       | `8`          | `9` / `9`          |
| `IIstar`        | `II_star`                      | `E₈`       | `9`          | `10` / `10`        |

So the gln name `Obj13` is this repository's `III_star` (`E₇`, 8 components, `ord(Δ) = 9`).
The only two places where `Kodaira.depth` is *not* `ordDelta` are exactly the two
parameterised rows: `I n` (where `depth` is deliberately `0` and `v(Δ) = n` is carried by the
`IsType` conjunct `π ^ n ∣ V.Δ ∧ ¬π ^ (n + 1) ∣ V.Δ`) and `Istar n` (where `depth` is the
fixed `6`, and `v(Δ) = n + 6`). Both facts are recorded below as `rfl` lemmas.

Everything in this file is `rfl`-checked: no new mathematics is asserted.
-/

namespace BirkarProblem6.Ports.Gln.Kodaira

open BirkarProblem6.StringTheory

/-! ## The constructor correspondence -/

/-- The gln `Kodaira` type (ported verbatim from `constantterm/gln`) read as this
repository's `KodairaFiber` fibre class. -/
def toKodairaFiber : Kodaira → KodairaFiber
  | .I n => .I n
  | .II => .II
  | .III => .III
  | .IV => .IV
  | .Istar n => .I_star n
  | .IVstar => .IV_star
  | .Obj13 => .III_star
  | .IIstar => .II_star

theorem toKodairaFiber_I (n : ℕ) : toKodairaFiber (.I n) = KodairaFiber.I n := rfl

theorem toKodairaFiber_II : toKodairaFiber .II = KodairaFiber.II := rfl

theorem toKodairaFiber_III : toKodairaFiber .III = KodairaFiber.III := rfl

theorem toKodairaFiber_IV : toKodairaFiber .IV = KodairaFiber.IV := rfl

theorem toKodairaFiber_Istar (n : ℕ) : toKodairaFiber (.Istar n) = KodairaFiber.I_star n := rfl

theorem toKodairaFiber_IVstar : toKodairaFiber .IVstar = KodairaFiber.IV_star := rfl

theorem toKodairaFiber_Obj13 : toKodairaFiber .Obj13 = KodairaFiber.III_star := rfl

theorem toKodairaFiber_IIstar : toKodairaFiber .IIstar = KodairaFiber.II_star := rfl

/-! ## The gln `Kodaira.components` table (as ported, `rfl`-checked) -/

theorem components_I_zero : Kodaira.components (.I 0) = 1 := rfl

theorem components_I_succ (n : ℕ) : Kodaira.components (.I (n + 1)) = n + 1 := rfl

theorem components_II : Kodaira.components .II = 1 := rfl

theorem components_III : Kodaira.components .III = 2 := rfl

theorem components_IV : Kodaira.components .IV = 3 := rfl

theorem components_Istar (n : ℕ) : Kodaira.components (.Istar n) = n + 5 := rfl

theorem components_IVstar : Kodaira.components .IVstar = 7 := rfl

theorem components_Obj13 : Kodaira.components .Obj13 = 8 := rfl

theorem components_IIstar : Kodaira.components .IIstar = 9 := rfl

/-! ## `Kodaira.depth` against this repository's `KodairaFiber.ordDelta`

`Kodaira.depth` (from `TateKodairaType.lean`) is the valuation threshold `e` used by
`Depth π V e`; `KodairaFiber.ordDelta` is this repository's exact `ord_v(Δ)`. They agree on
every unparameterised fibre, and differ on exactly the two parameterised families
`I n` and `Istar n`. -/

theorem ordDelta_toKodairaFiber_I (n : ℕ) : KodairaFiber.ordDelta (toKodairaFiber (.I n)) = n :=
  rfl

theorem ordDelta_toKodairaFiber_II : KodairaFiber.ordDelta (toKodairaFiber .II) = 2 := rfl

theorem ordDelta_toKodairaFiber_III : KodairaFiber.ordDelta (toKodairaFiber .III) = 3 := rfl

theorem ordDelta_toKodairaFiber_IV : KodairaFiber.ordDelta (toKodairaFiber .IV) = 4 := rfl

theorem ordDelta_toKodairaFiber_Istar (n : ℕ) :
    KodairaFiber.ordDelta (toKodairaFiber (.Istar n)) = n + 6 := rfl

theorem ordDelta_toKodairaFiber_IVstar : KodairaFiber.ordDelta (toKodairaFiber .IVstar) = 8 := rfl

theorem ordDelta_toKodairaFiber_Obj13 : KodairaFiber.ordDelta (toKodairaFiber .Obj13) = 9 := rfl

theorem ordDelta_toKodairaFiber_IIstar :
    KodairaFiber.ordDelta (toKodairaFiber .IIstar) = 10 := rfl

theorem depth_II : Kodaira.depth .II = KodairaFiber.ordDelta (toKodairaFiber .II) := rfl

theorem depth_III : Kodaira.depth .III = KodairaFiber.ordDelta (toKodairaFiber .III) := rfl

theorem depth_IV : Kodaira.depth .IV = KodairaFiber.ordDelta (toKodairaFiber .IV) := rfl

theorem depth_IVstar : Kodaira.depth .IVstar = KodairaFiber.ordDelta (toKodairaFiber .IVstar) := rfl

theorem depth_Obj13 : Kodaira.depth .Obj13 = KodairaFiber.ordDelta (toKodairaFiber .Obj13) := rfl

theorem depth_IIstar : Kodaira.depth .IIstar = KodairaFiber.ordDelta (toKodairaFiber .IIstar) := rfl

theorem depth_Istar (n : ℕ) :
    Kodaira.depth (.Istar n) = 6 ∧ KodairaFiber.ordDelta (toKodairaFiber (.Istar n)) = n + 6 :=
  ⟨rfl, rfl⟩

theorem depth_I (n : ℕ) :
    Kodaira.depth (.I n) = 0 ∧ KodairaFiber.ordDelta (toKodairaFiber (.I n)) = n :=
  ⟨rfl, rfl⟩

end BirkarProblem6.Ports.Gln.Kodaira
