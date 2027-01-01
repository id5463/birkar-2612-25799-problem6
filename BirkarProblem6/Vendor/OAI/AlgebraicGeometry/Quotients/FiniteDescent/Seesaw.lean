/-
Provenance / 移植溯源说明（Apache License 2.0）
- Upstream repository: `https://github.com/openai/math` (`openai/math`)
- Exact commit: `25d68c071b4859f800ddbe07a3d51f37830104d2`
- Upstream module: `OAI.AlgebraicGeometry.Quotients.FiniteDescent.Seesaw`
- Upstream original path: `lean/OAI/AlgebraicGeometry/Quotients/FiniteDescent/Seesaw.lean`
- Upstream source SHA-256 (LF bytes): `7858bdfc753fe082c03dc3ff1adfc42f25a85ad75bd8f41aea749aad2f86252b`
- Local module: `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.Quotients.FiniteDescent.Seesaw`
- Local file: `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/Quotients/FiniteDescent/Seesaw.lean`
- Copyright (c) 2026 OpenAI. All rights reserved.
- License: Apache License 2.0（完整文本与声明详见 `LICENSES/Apache-2.0.txt` 与根目录 `NOTICE`）；
  本移植文件保留上游 OpenAI 版权并遵循 Apache-2.0，不随本仓原创部分的 MITNC-1.0 重新许可。
- Modification scope: 仅改写 import 模块路径，命名空间与声明未改。
  Only `OAI.*` import module paths were rewritten to `BirkarProblem6.Vendor.OAI.*`;
  all `namespace` names, declaration names, statements, and proofs are unchanged from upstream.
-/

import BirkarProblem6.Vendor.OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenCounit

/-! # Seesaw -/

namespace OAI.AlgebraicGeometry.Quotients.FiniteDescent.Seesaw.Construction.SeesawDescent

noncomputable section

/-! The seesaw descent step: local frames over the base and a trivial
restriction to a section give one global frame. -/

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u

variable {X S : Scheme.{u}} (f : X ⟶ S) (M : X.Modules)
variable (hO : ∀ U : S.Opens,
  IsIso (SheafOfModules.unitToPushforwardObjUnit (f ∣_ U).toRingCatSheafHom))
variable (hn : ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ Nonempty
  ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M ≅ AbelianModuli.HilbertConstruction.Line.Bundles.structureModule (f ⁻¹ᵁ U).toScheme))

def trivial (s : S ⟶ X) (hs : s ≫ f = 𝟙 _)
    (e : (Scheme.Modules.pullback s).obj M ≅ AbelianModuli.HilbertConstruction.Line.Bundles.structureModule S) : M ≅ AbelianModuli.HilbertConstruction.Line.Bundles.structureModule X := by
  have := OpenCounit.Construction.OpenCounitDescent.counit f M hO hn
  let N := (Scheme.Modules.pushforward f).obj M
  let c : (Scheme.Modules.pullback f).obj N ≅ M :=
    asIso ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app M)
  let q : (Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback f).obj N) ≅ N :=
    (Scheme.Modules.pullbackComp s f).app N ≪≫
      (Scheme.Modules.pullbackCongr hs).app N ≪≫ (Scheme.Modules.pullbackId S).app N
  let n : N ≅ AbelianModuli.HilbertConstruction.Line.Bundles.structureModule S := q.symm ≪≫ (Scheme.Modules.pullback s).mapIso c ≪≫ e
  exact c.symm ≪≫ (Scheme.Modules.pullback f).mapIso n ≪≫ AbelianModuli.HilbertConstruction.Line.Bundles.structureModulePullbackIso f

end

end OAI.AlgebraicGeometry.Quotients.FiniteDescent.Seesaw.Construction.SeesawDescent
