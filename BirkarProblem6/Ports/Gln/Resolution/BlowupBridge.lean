/-
Copyright (c) 2026 id5463. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Bridge module for the ported `constantterm/gln` scheme-level blowup layer
(`BirkarProblem6.Ports.Gln.Resolution`): it uses the ported declarations only, and
adds one short corollary that exhibits them together.
-/
import BirkarProblem6.Ports.Gln.Resolution.Blowup.BlowupGlobal
import BirkarProblem6.Ports.Gln.Resolution.Blowup.BlowupProper
import BirkarProblem6.Ports.Gln.Resolution.Statement

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace BirkarProblem6.Ports.Gln.Resolution.BlowupBridge

universe u

/-!
# Bridge: existence of a proper blowup of a centre ideal sheaf

This repository's own scheme-level blowup machinery is developed in
`BirkarProblem6.StringTheory.WeierstrassSchemeDemarkingModel` (chart gluing along
`AffineGlueSpec` / `bundleScheme`) and in `BirkarProblem6.Rules.*` for relative effective
Cartier divisors.  The gln port under `BirkarProblem6.Ports.Gln.Resolution` provides the
abstract interface instead: `IsBlowup π I` is the universal property of the blowup of a
centre ideal sheaf `I` on `X`, and `BlowupSeq` is a finite tower of such steps.

The corollary below is the intended entry point for that port: every centre ideal sheaf on a
locally Noetherian scheme has a blowup in the scheme category (`blowup I`), that blowup is
proper over the base (`isProper_of_isBlowup`), and it is the unique `I`-blowup up to unique
isomorphism (`IsBlowup.exists_iso` in `BlowupBasic`).  A multi-step morphism is packaged by
`BlowupSeq` (`obj`, `down`, `blowupMap`, `structMap`, `top`, `topMap`), whose steps are
required to be `IsBlowup` at the given centres (`BlowupSeq.isBlowup`); we do not construct a
non-trivial `BlowupSeq` here, since the towers used downstream are built by the principalization
layers of gln that are out of scope of this port.
-/

/-- Existence of a proper blowup for every centre ideal sheaf on a locally Noetherian scheme:
`blowup I` satisfies the universal property `IsBlowup` and is proper over the base. -/
theorem exists_blowup_isProper {X : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian X]
    (I : X.IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsBlowup π I ∧ AlgebraicGeometry.IsProper π :=
  ⟨blowup I, blowup.proj I, blowup.isBlowup_proj I, isProper_of_isBlowup (blowup.isBlowup_proj I)⟩

end BirkarProblem6.Ports.Gln.Resolution.BlowupBridge
