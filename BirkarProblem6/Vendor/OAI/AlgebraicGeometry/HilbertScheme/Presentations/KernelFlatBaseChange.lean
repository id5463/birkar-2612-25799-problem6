/-
Third-party port from openai/math (Apache License 2.0).

Upstream repository: https://github.com/openai/math
Upstream commit:     25d68c071b4859f800ddbe07a3d51f37830104d2
Upstream path:       lean/OAI/AlgebraicGeometry/HilbertScheme/Presentations/KernelFlatBaseChange.lean
Upstream module:     OAI.AlgebraicGeometry.HilbertScheme.Presentations.KernelFlatBaseChange
Local module:        BirkarProblem6.Vendor.OAI.AlgebraicGeometry.HilbertScheme.Presentations.KernelFlatBaseChange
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

import BirkarProblem6.Vendor.OAI.AlgebraicGeometry.HilbertScheme.Presentations.Closed.ImmersionIdealEmbedding
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! # Kernel Flat Base Change -/

namespace OAI.AlgebraicGeometry.HilbertScheme.Presentations.KernelFlatBaseChange

noncomputable section

/-! The kernel ideal of a quasi-compact morphism commutes with flat
base change, by factoring through its scheme-theoretic image. -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u
variable {X Y S : Scheme.{u}}

theorem toImage_schemeTheoreticallyDominant (g : Y ⟶ S) :
    IsSchemeTheoreticallyDominant g.toImage := by
  constructor
  apply Closed.ImmersionIdealEmbedding.ideal_map_closed_injective g.imageι
  dsimp only
  rw [Scheme.IdealSheafData.map_ker, g.toImage_imageι,
    Scheme.IdealSheafData.map_bot, g.ker.ker_subschemeι]

theorem kernel_flat_baseChange (f : X ⟶ S) (g : Y ⟶ S)
    [Flat f] [QuasiCompact g] :
    (pullback.fst f g).ker = g.ker.comap f := by
  let : IsSchemeTheoreticallyDominant g.toImage := toImage_schemeTheoreticallyDominant g
  let e := pullbackLeftPullbackSndIso f g.imageι g.toImage
  have hz : (pullback.fst (pullback.snd f g.imageι) g.toImage).ker = ⊥ :=
    Scheme.Hom.ker_eq_bot _
  calc
    (pullback.fst f g).ker = (pullback.fst f (g.toImage ≫ g.imageι)).ker := by
      rw [g.toImage_imageι]
    _ = (e.hom ≫ pullback.fst f (g.toImage ≫ g.imageι)).ker :=
      (Scheme.Hom.ker_comp_of_isIso e.hom _).symm
    _ = (pullback.fst (pullback.snd f g.imageι) g.toImage ≫
        pullback.fst f g.imageι).ker := by
      rw [pullbackLeftPullbackSndIso_hom_fst]
    _ = g.ker.comap f := by
      rw [Scheme.Hom.ker_comp, hz, Scheme.IdealSheafData.map_bot,
        Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, g.ker.ker_subschemeι]

theorem ideal_vanishing_flat_baseChange (f : X ⟶ S) (g : Y ⟶ S)
    [Flat f] [QuasiCompact g] (K : X.IdealSheafData) :
    K.comap (pullback.fst f g) = ⊥ ↔ K ≤ g.ker.comap f := by
  rw [← le_bot_iff, ← Scheme.IdealSheafData.le_map_iff_comap_le,
    Scheme.IdealSheafData.map_bot, kernel_flat_baseChange]

end

end OAI.AlgebraicGeometry.HilbertScheme.Presentations.KernelFlatBaseChange
