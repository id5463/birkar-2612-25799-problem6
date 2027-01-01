/-
Third-party port from openai/math (Apache License 2.0).

Upstream repository: https://github.com/openai/math
Upstream commit:     25d68c071b4859f800ddbe07a3d51f37830104d2
Upstream path:       lean/OAI/AlgebraicGeometry/HilbertScheme/Presentations/Ideal/PullbackVanishing.lean
Upstream module:     OAI.AlgebraicGeometry.HilbertScheme.Presentations.Ideal.PullbackVanishing
Local module:        BirkarProblem6.Vendor.OAI.AlgebraicGeometry.HilbertScheme.Presentations.Ideal.PullbackVanishing
Copyright:           Copyright (c) 2026 OpenAI. All rights reserved.
License:             Apache License 2.0 (see NOTICE and LICENSES/Apache-2.0.txt;
                     full text at http://www.apache.org/licenses/LICENSE-2.0)

Scope of modifications: only the import module paths were rewritten to
`BirkarProblem6.Vendor.OAI.*`; all source namespaces and declarations are
unchanged (只改写了 import 模块路径到 `BirkarProblem6.Vendor.OAI.*`，源码命名空间与声明未改动).
This ported file retains its upstream Apache License 2.0 and OpenAI copyright;
it is not relicensed under this repository's MITNC-1.0 license, which applies
only to original project contributions of this repository.
-/

import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # Pullback Vanishing -/

namespace OAI.AlgebraicGeometry.HilbertScheme.Presentations.Ideal.PullbackVanishing

noncomputable section

/-! Vanishing of an ideal is unchanged by an isomorphism or by
reassociating an iterated base change. -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

theorem ideal_comap_iso_eq_bot_iff {X Y : Scheme.{u}} (e : X ≅ Y)
    (K : Y.IdealSheafData) : K.comap e.hom = ⊥ ↔ K = ⊥ := by
  constructor
  · intro h
    have he := congrArg (fun J : X.IdealSheafData => J.comap e.inv) h
    simpa only [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
      Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_bot] using he
  · intro h
    rw [h, Scheme.IdealSheafData.comap_bot]

theorem pullback_ideal_vanishing_comp {X S T U : Scheme.{u}}
    (f : X ⟶ S) (g : T ⟶ S) (h : U ⟶ T) (K : X.IdealSheafData) :
    (K.comap (pullback.fst f g)).comap (pullback.fst (pullback.snd f g) h) = ⊥ ↔
      K.comap (pullback.fst f (h ≫ g)) = ⊥ := by
  let e := pullbackLeftPullbackSndIso f g h
  rw [← Scheme.IdealSheafData.comap_comp,
    ← pullbackLeftPullbackSndIso_hom_fst, Scheme.IdealSheafData.comap_comp]
  exact ideal_comap_iso_eq_bot_iff e _

end

end OAI.AlgebraicGeometry.HilbertScheme.Presentations.Ideal.PullbackVanishing
