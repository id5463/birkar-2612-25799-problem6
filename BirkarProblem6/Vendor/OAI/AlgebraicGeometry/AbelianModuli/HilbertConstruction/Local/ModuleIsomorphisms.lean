/-
Provenance / 移植溯源说明（Apache License 2.0）
- Upstream repository: `https://github.com/openai/math` (`openai/math`)
- Exact commit: `25d68c071b4859f800ddbe07a3d51f37830104d2`
- Upstream module: `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.ModuleIsomorphisms`
- Upstream original path: `lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Local/ModuleIsomorphisms.lean`
- Upstream source SHA-256 (LF bytes): `1c66d60dc7a6fe067f5968d8e55e8686e5538495cd97ec0c2955d03a70f66c20`
- Local module: `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.ModuleIsomorphisms`
- Local file: `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Local/ModuleIsomorphisms.lean`
- Copyright (c) 2026 OpenAI. All rights reserved.
- License: Apache License 2.0（完整文本与声明详见 `LICENSES/Apache-2.0.txt` 与根目录 `NOTICE`）；
  本移植文件保留上游 OpenAI 版权并遵循 Apache-2.0，不随本仓原创部分的 MITNC-1.0 重新许可。
- Modification scope: 仅改写 import 模块路径，命名空间与声明未改。
  Only `OAI.*` import module paths were rewritten to `BirkarProblem6.Vendor.OAI.*`;
  all `namespace` names, declaration names, statements, and proofs are unchanged from upstream.
-/

import BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.Nonvanishing
import Mathlib.Topology.Sheaves.Stalks

/-! # Module Isomorphisms -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.ModuleIsomorphisms

noncomputable section

/-! Local detection of isomorphisms of actual module sheaves on schemes. -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {L M : X.Modules}

/-- A module-sheaf map that is invertible on a neighborhood of every point is invertible. -/
theorem moduleMap_isIso_of_locally (a : L ⟶ M)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsIso ((Scheme.Modules.pullback U.ι).map a)) :
    IsIso a := by
  have hs (x : X) : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map a.mapPresheaf) := by
    obtain ⟨U, hx, hU⟩ := h x
    have : IsIso ((Scheme.Modules.restrictFunctor U.ι).map a) :=
      (Power.Nonvanishing.isIso_restrict_map_iff U.ι a).mpr hU
    let y : U.toScheme := ⟨x, hx⟩
    let e := Scheme.Modules.restrictStalkNatIso U.ι y
    have ht : IsIso (((Scheme.Modules.toPresheaf U.toScheme) ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
          ((Scheme.Modules.restrictFunctor U.ι).map a)) :=
      Functor.map_isIso _ _
    have he : IsIso (((Scheme.Modules.restrictFunctor U.ι) ⋙
        Scheme.Modules.toPresheaf U.toScheme ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map a) ↔
        IsIso (((Scheme.Modules.toPresheaf X) ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (U.ι y)).map a) := by
      have hn := congrArg (fun z => IsIso z) (e.hom.naturality a)
      simpa only [isIso_comp_right_iff, isIso_comp_left_iff] using hn.to_iff
    exact he.mp ht
  let b : (⟨L.presheaf, L.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} X) ⟶
      (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} X) := ⟨a.mapPresheaf⟩
  have hb : IsIso b := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso b
  have hb' : IsIso ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).map b) :=
    @Functor.map_isIso _ _ _ _ _ _ (TopCat.Sheaf.forget AddCommGrpCat.{u} X) b hb
  have : IsIso ((Scheme.Modules.toPresheaf X).map a) := hb'
  exact isIso_of_reflects_iso a (Scheme.Modules.toPresheaf X)

/-- Local invertibility and global invertibility are equivalent for module-sheaf maps. -/
theorem moduleMap_isIso_iff_locally (a : L ⟶ M) :
    IsIso a ↔ ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsIso ((Scheme.Modules.pullback U.ι).map a) := by
  constructor
  · intro ha x
    let := ha
    exact ⟨⊤, trivial, (Scheme.Modules.pullback (⊤ : X.Opens).ι).map_isIso a⟩
  · exact moduleMap_isIso_of_locally a

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.ModuleIsomorphisms
