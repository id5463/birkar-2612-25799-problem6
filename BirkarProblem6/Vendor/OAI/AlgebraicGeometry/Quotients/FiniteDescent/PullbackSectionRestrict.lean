/-
Provenance / 移植溯源说明（Apache License 2.0）
- Upstream repository: `https://github.com/openai/math` (`openai/math`)
- Exact commit: `25d68c071b4859f800ddbe07a3d51f37830104d2`
- Upstream module: `OAI.AlgebraicGeometry.Quotients.FiniteDescent.PullbackSectionRestrict`
- Upstream original path: `lean/OAI/AlgebraicGeometry/Quotients/FiniteDescent/PullbackSectionRestrict.lean`
- Upstream source SHA-256 (LF bytes): `8eb0b3c32ba61650e1599ad55668de0588ca23b1eea65f2eaf89ef554bc23864`
- Local module: `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.Quotients.FiniteDescent.PullbackSectionRestrict`
- Local file: `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/Quotients/FiniteDescent/PullbackSectionRestrict.lean`
- Copyright (c) 2026 OpenAI. All rights reserved.
- License: Apache License 2.0（完整文本与声明详见 `LICENSES/Apache-2.0.txt` 与根目录 `NOTICE`）；
  本移植文件保留上游 OpenAI 版权并遵循 Apache-2.0，不随本仓原创部分的 MITNC-1.0 重新许可。
- Modification scope: 仅改写 import 模块路径，命名空间与声明未改。
  Only `OAI.*` import module paths were rewritten to `BirkarProblem6.Vendor.OAI.*`;
  all `namespace` names, declaration names, statements, and proofs are unchanged from upstream.
-/

import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! # Pullback Section Restrict -/

namespace OAI.AlgebraicGeometry.Quotients.FiniteDescent.PullbackSectionRestrict

noncomputable section

/-! The canonical semilinear pullback of local sections and its restriction compatibility. -/

set_option backward.isDefEq.respectTransparency false

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite

universe u

namespace Construction.PullbackSectionCoefficients

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)

def map (U : X.Opens) : Γ(M, U) →ₛₗ[(f.app U).hom]
    Γ((Scheme.Modules.pullback f).obj M, f ⁻¹ᵁ U) where
  toFun := ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U)
  map_add' := (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U)).hom.map_add
  map_smul' r x :=
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U)).hom.map_smul r x

theorem restrict {U V : X.Opens} (h : V ≤ U) (s : Γ(M, U)) :
    PullbackSectionCoefficients.map f M V (M.presheaf.map (homOfLE h).op s) =
      ((Scheme.Modules.pullback f).obj M).presheaf.map
        ((TopologicalSpace.Opens.map f.base).map (homOfLE h)).op (PullbackSectionCoefficients.map f M U s) :=
  (PresheafOfModules.naturality_apply
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val (homOfLE h).op s)

theorem naturality {M N : X.Modules} (a : M ⟶ N) (U : X.Opens) (s : Γ(M, U)) :
    PullbackSectionCoefficients.map f N U (a.val.app (op U) s) =
      ((Scheme.Modules.pullback f).map a).val.app (op (f ⁻¹ᵁ U)) (PullbackSectionCoefficients.map f M U s) := by
  have h := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality a
  have h' := congrArg (fun z => z.val.app (op U)) h
  exact ConcreteCategory.congr_hom h' s

end Construction.PullbackSectionCoefficients

end

end OAI.AlgebraicGeometry.Quotients.FiniteDescent.PullbackSectionRestrict
