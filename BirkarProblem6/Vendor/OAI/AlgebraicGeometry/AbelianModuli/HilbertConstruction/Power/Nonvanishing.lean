/-
Provenance / 移植溯源说明（Apache License 2.0）
- Upstream repository: `https://github.com/openai/math` (`openai/math`)
- Exact commit: `25d68c071b4859f800ddbe07a3d51f37830104d2`
- Upstream module: `OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.Nonvanishing`
- Upstream original path: `lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Power/Nonvanishing.lean`
- Upstream source SHA-256 (LF bytes): `8baea834291c6fefa0b16d83f4760a234cfa715379768a2c9ae585ca4d383395`
- Local module: `BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.Nonvanishing`
- Local file: `BirkarProblem6/Vendor/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Power/Nonvanishing.lean`
- Copyright (c) 2026 OpenAI. All rights reserved.
- License: Apache License 2.0（完整文本与声明详见 `LICENSES/Apache-2.0.txt` 与根目录 `NOTICE`）；
  本移植文件保留上游 OpenAI 版权并遵循 Apache-2.0，不随本仓原创部分的 MITNC-1.0 重新许可。
- Modification scope: 仅改写 import 模块路径，命名空间与声明未改。
  Only `OAI.*` import module paths were rewritten to `BirkarProblem6.Vendor.OAI.*`;
  all `namespace` names, declaration names, statements, and proofs are unchanged from upstream.
-/

import BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.RestrictionMaps
import BirkarProblem6.Vendor.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.Nonvanishing

/-! # Nonvanishing -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.Nonvanishing

noncomputable section

/-! A section that locally frames a line bundle also frames each of its tensor powers there. -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {L M : Y.Modules}

/-- The restriction and pullback functors give the same local invertibility condition. -/
theorem isIso_restrict_map_iff (f : X ⟶ Y) [IsOpenImmersion f] (a : L ⟶ M) :
    IsIso ((Scheme.Modules.restrictFunctor f).map a) ↔
      IsIso ((Scheme.Modules.pullback f).map a) := by
  have h := congrArg (fun z => IsIso z) ((Scheme.Modules.restrictFunctorIsoPullback f).hom.naturality a)
  simpa only [isIso_comp_right_iff, isIso_comp_left_iff] using h.to_iff

/-- Local invertibility of a module morphism implies local invertibility of its tensor power. -/
theorem tensorPowerMap_pullback_isIso (f : X ⟶ Y) [IsOpenImmersion f]
    (a : L ⟶ M) (n : ℕ) [IsIso ((Scheme.Modules.pullback f).map a)] :
    IsIso ((Scheme.Modules.pullback f).map (TensorPower.Maps.tensorPowerMap a n)) := by
  have : IsIso ((Scheme.Modules.restrictFunctor f).map a) :=
    (isIso_restrict_map_iff f a).mpr inferInstance
  exact (isIso_restrict_map_iff f (TensorPower.Maps.tensorPowerMap a n)).mp (TensorPower.RestrictionMaps.tensorPowerMap_restrict_isIso f a)

/-- A frame on an open subscheme raises to a frame on that same open. -/
theorem tensorPowerSection_pullback_isIso (f : X ⟶ Y) [IsOpenImmersion f]
    (s : Line.Bundles.structureModule Y ⟶ L) (n : ℕ) [IsIso (Ample.LineBundles.pullbackSection f s)] :
    IsIso (Ample.LineBundles.pullbackSection f (TensorPower.Maps.tensorPowerSection s n)) := by
  have : IsIso ((Scheme.Modules.pullback f).map s) :=
    (Section.Nonvanishing.isIso_pullbackSection_iff f s).mp inferInstance
  have : IsIso ((Scheme.Modules.pullback f).map (TensorPower.Maps.tensorPowerMap s n)) :=
    tensorPowerMap_pullback_isIso f s n
  apply (Section.Nonvanishing.isIso_pullbackSection_iff f (TensorPower.Maps.tensorPowerSection s n)).mpr
  simp only [TensorPower.Maps.tensorPowerSection, Functor.map_comp]
  infer_instance

/-- Taking a section to a tensor power preserves every point where it already generates. -/
theorem sectionNonvanishing_le_tensorPowerSection (s : Line.Bundles.structureModule Y ⟶ L) (n : ℕ) :
    Ample.LineBundles.sectionNonvanishing s ≤ Ample.LineBundles.sectionNonvanishing (TensorPower.Maps.tensorPowerSection s n) := by
  apply sSup_le
  intro U hU
  have : IsIso (Ample.LineBundles.pullbackSection U.ι s) := hU
  apply le_sSup
  exact tensorPowerSection_pullback_isIso U.ι s n

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.Nonvanishing
