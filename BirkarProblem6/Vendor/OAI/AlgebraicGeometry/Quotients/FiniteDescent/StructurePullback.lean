/-
Provenance / 移植溯源说明（Apache License 2.0）
- Upstream repository: `https://github.com/openai/math` (`openai/math`)
- Exact commit: `25d68c071b4859f800ddbe07a3d51f37830104d2`
- Upstream module: `OAI.AlgebraicGeometry.Quotients.FiniteDescent.StructurePullback`
- Upstream original path: `lean/OAI/AlgebraicGeometry/Quotients/FiniteDescent/StructurePullback.lean`
- Upstream source SHA-256 (LF bytes): `48a05fd1d5d196e4d3d0180210fdecead9fab5f37e105815a75d6f7bc12f2e2a`
- Local module: `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.Quotients.FiniteDescent.StructurePullback`
- Local file: `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/Quotients/FiniteDescent/StructurePullback.lean`
- Copyright (c) 2026 OpenAI. All rights reserved.
- License: Apache License 2.0（完整文本与声明详见 `LICENSES/Apache-2.0.txt` 与根目录 `NOTICE`）；
  本移植文件保留上游 OpenAI 版权并遵循 Apache-2.0，不随本仓原创部分的 MITNC-1.0 重新许可。
- Modification scope: 仅改写 import 模块路径，命名空间与声明未改。
  Only `OAI.*` import module paths were rewritten to `BirkarProblem6.Vendor.OAI.*`;
  all `namespace` names, declaration names, statements, and proofs are unchanged from upstream.
-/

import BirkarProblem6.Vendor.OAI.AlgebraicGeometry.Quotients.FiniteDescent.PullbackSectionRestrict
import BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles

/-! # Structure Pullback -/

namespace OAI.AlgebraicGeometry.Quotients.FiniteDescent.StructurePullback

noncomputable section

/-! The canonical pullback of a structure-sheaf section is ordinary
pullback of its regular function. -/

set_option backward.isDefEq.respectTransparency false

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles

universe u

namespace Construction.StructurePullbackValues

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

theorem apply (U : X.Opens) (r : Γ(X, U)) :
    (AbelianModuli.HilbertConstruction.Line.Bundles.structureModulePullbackIso f).hom.app (f ⁻¹ᵁ U)
      (PullbackSectionRestrict.Construction.PullbackSectionCoefficients.map f (AbelianModuli.HilbertConstruction.Line.Bundles.structureModule X) U r) = f.app U r := by
  have : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward f).IsRightAdjoint
  have he : ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _)
      (AbelianModuli.HilbertConstruction.Line.Bundles.structureModulePullbackIso f).hom =
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  rw [Adjunction.homEquiv_unit] at he
  exact congrArg (fun a : AbelianModuli.HilbertConstruction.Line.Bundles.structureModule X ⟶
    (Scheme.Modules.pushforward f).obj (AbelianModuli.HilbertConstruction.Line.Bundles.structureModule Y) => a.app U r) he

end Construction.StructurePullbackValues

end

end OAI.AlgebraicGeometry.Quotients.FiniteDescent.StructurePullback
