-- Adapted from constantterm/gln (Levent Alpöge), commit
-- 9924a353b78b2920c20fdf585ae0e302d6206451, Apache License 2.0 (see NOTICE).
-- Upstream paths:
--   AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/Schemes/GlobalSections/BijectiveOfAffineOpens.lean
--   AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/Schemes/GlobalSections/BijectiveOfRestriction.lean
-- Local path: BirkarProblem6/Ports/GlnGlobalSections.lean
--
-- Import/namespace changes: upstream imports `Mathlib` together with the gln-internal module
-- `AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand`, which only defines the
-- `p2m_exact_reverting` / `p2m_open` / `p2m_export` / `p2m_reactivate` porting macros. That
-- module is not ported: the macros are elaboration-time sugar and every invocation in the two
-- upstream files is replaced here by the proof it dispatches to. Upstream states the public
-- theorems in the root `AlgebraicGeometry` namespace as aliases of `FermatProofs.S_*` wrapper
-- declarations; here every declaration is stated directly in
-- `BirkarProblem6.Ports.GlnGlobalSections`. All statements are unchanged; see the module
-- docstring for the added corollaries.

import Mathlib

/-!
# Affine-basis descent for the structure-sheaf map `p.app`

Let `p : X ⟶ B` be a morphism of schemes.  The basis of affine opens `B.affineOpens` carries a
local criterion for bijectivity of the induced ring maps
`p.app U : Γ(B, U) ⟶ Γ(X, p ⁻¹ᵁ U)`:

`bijective_app_of_forall_isAffineOpen` (upstream
`AlgebraicGeometry.bijective_app_of_forall_isAffineOpen`): if `p.app U` is bijective for every
*affine* open `U` of `B`, then it is bijective for *every* open `U` of `B`.

This is the chart-to-global-sections descent step: a glued scheme is given by affine charts, the
affine opens form a basis, and bijectivity on that basis is exactly what one can check chartwise.
In this repository it is the interface needed to pass from the affine charts of the nine-chart
Weierstrass threefold model (`BirkarProblem6.StringTheory.WeierstrassScheme`, whose structure
morphism is `weierstrassPi`) to statements about `p.app U` for arbitrary opens `U` of the base,
i.e. to sheaf-level statements about `π_* O_X` once the values on affine opens are known.

Proof outline (upstream's): view `p` as the morphism of sheaves of rings
`f : B.sheaf ⟶ (TopCat.Sheaf.pushforward p.base).obj X.sheaf`, apply
`TopCat.Presheaf.app_bijective_of_stalkFunctor_map_bijective`, and establish bijectivity of the
induced map on stalks at every point `x` of `B` using that `B.affineOpens` is a basis
(`Scheme.isBasis_affineOpens`): injectivity from
`TopCat.Presheaf.stalkFunctor_map_injective_of_isBasis`, and surjectivity from
`TopCat.Presheaf.exists_mem_germ_eq_of_isBasis` together with the basis-indexed surjectivity
lemma `BasisStalkSurjective.stalkFunctor_map_surjective_of_isBasis` proved below.

`bijective_app_of_bijective_appTop_morphismRestrict` (upstream
`AlgebraicGeometry.bijective_app_of_bijective_appTop_morphismRestrict`) is the companion
statement relating `p.app U` to the global sections map `appTop` of the restriction
`p ∣_ U`, again by comparing on the open image `U.ι ''ᵁ ⊤ = U`.

## Correspondence with upstream

Upstream (`constantterm/gln`, `Schemes/GlobalSections/`) to this file:

* `AlgebraicGeometry.bijective_app_of_forall_isAffineOpen` ->
  `bijective_app_of_forall_isAffineOpen`
* `AlgebraicGeometry.bijective_app_of_bijective_appTop_morphismRestrict` ->
  `bijective_app_of_bijective_appTop_morphismRestrict`
* `FermatProofs.S_AlgebraicGeometry_bijective_app_of_forall_isAffineOpen.BasisStalkSurjective.stalkFunctor_map_surjective_of_isBasis`
  -> `BasisStalkSurjective.stalkFunctor_map_surjective_of_isBasis`
* `FermatProofs.S_AlgebraicGeometry_bijective_app_of_bijective_appTop_morphismRestrict.P4Aux.bijective_app_congr`
  -> `bijective_app_congr`

Local additions (not in upstream, derived here):

* `bijective_app_of_isBasis`: the same descent with an arbitrary basis `Opens.IsBasis b` in place
  of `B.affineOpens` (the proof only uses that the hypothesis holds on a basis).
* `bijective_appTop_of_forall_isAffineOpen`: the `U = ⊤` corollary, the form used for `H⁰`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TopologicalSpace Opposite

universe u

namespace BirkarProblem6.Ports.GlnGlobalSections

/-! ## Basis-indexed surjectivity of maps on stalks -/

namespace BasisStalkSurjective

open TopCat TopCat.Presheaf

theorem stalkFunctor_map_surjective_of_isBasis {X : TopCat.{u}} {B : Set (Opens X)}
    (hB : Opens.IsBasis B) {F G : X.Presheaf CommRingCat.{u}} {α : F ⟶ G}
    (hα : ∀ U ∈ B, Function.Surjective (α.app (op U))) (x : X) :
    Function.Surjective ((stalkFunctor _ x).map α) := by
  intro t
  obtain ⟨U, hxU, hU, t, rfl⟩ := exists_mem_germ_eq_of_isBasis hB G x t
  obtain ⟨s, rfl⟩ := hα U hU t
  exact ⟨F.germ U x hxU s, by rw [stalkFunctor_map_germ_apply]⟩

end BasisStalkSurjective

/-! ## Descent from the affine-open basis -/

theorem bijective_app_of_forall_isAffineOpen {X B : Scheme.{u}} (p : X ⟶ B)
    (h : ∀ U : B.Opens, IsAffineOpen U → Function.Bijective (p.app U)) (U : B.Opens) :
    Function.Bijective (p.app U) := by
  let F : TopCat.Sheaf CommRingCat.{u} B.carrier := B.sheaf
  let G : TopCat.Sheaf CommRingCat.{u} B.carrier := (TopCat.Sheaf.pushforward _ p.base).obj X.sheaf
  let f : F ⟶ G := ⟨p.c⟩
  exact TopCat.Presheaf.app_bijective_of_stalkFunctor_map_bijective f U (fun x _ =>
    ⟨TopCat.Presheaf.stalkFunctor_map_injective_of_isBasis B.isBasis_affineOpens
        (fun V hV => (h V hV).1) x,
     BasisStalkSurjective.stalkFunctor_map_surjective_of_isBasis B.isBasis_affineOpens
        (fun V hV => (h V hV).2) x⟩)

theorem bijective_app_of_isBasis {X B : Scheme.{u}} (p : X ⟶ B) {b : Set B.Opens}
    (hb : Opens.IsBasis b) (h : ∀ U ∈ b, Function.Bijective (p.app U)) (U : B.Opens) :
    Function.Bijective (p.app U) := by
  let F : TopCat.Sheaf CommRingCat.{u} B.carrier := B.sheaf
  let G : TopCat.Sheaf CommRingCat.{u} B.carrier := (TopCat.Sheaf.pushforward _ p.base).obj X.sheaf
  let f : F ⟶ G := ⟨p.c⟩
  exact TopCat.Presheaf.app_bijective_of_stalkFunctor_map_bijective f U (fun x _ =>
    ⟨TopCat.Presheaf.stalkFunctor_map_injective_of_isBasis hb
        (fun V hV => (h V hV).1) x,
     BasisStalkSurjective.stalkFunctor_map_surjective_of_isBasis hb
        (fun V hV => (h V hV).2) x⟩)

theorem bijective_appTop_of_forall_isAffineOpen {X B : Scheme.{u}} (p : X ⟶ B)
    (h : ∀ U : B.Opens, IsAffineOpen U → Function.Bijective (p.app U)) :
    Function.Bijective p.appTop :=
  bijective_app_of_forall_isAffineOpen p h ⊤

/-! ## From `appTop` of the restriction to `app` on the open -/

theorem bijective_app_congr {X B : Scheme.{u}} (p : X ⟶ B) {V W : B.Opens} (e : V = W)
    (h : Function.Bijective (p.app V)) : Function.Bijective (p.app W) := by
  subst e; exact h

set_option backward.isDefEq.respectTransparency false in
theorem bijective_app_of_bijective_appTop_morphismRestrict {X B : Scheme.{u}} (p : X ⟶ B)
    (U : B.Opens) (h : Function.Bijective (p ∣_ U).appTop) : Function.Bijective (p.app U) := by
  have e : U.ι ''ᵁ ⊤ = U := U.ι_image_top
  apply bijective_app_congr p e
  have key : p.app (U.ι ''ᵁ ⊤) =
      (p ∣_ U).appTop ≫ X.presheaf.map (eqToHom (image_morphismRestrict_preimage p U ⊤).symm).op := by
    simp only [morphismRestrict_appTop, Category.assoc, ← Functor.map_comp, ← op_comp, eqToHom_trans,
      eqToHom_refl, op_id]
    rw [show X.presheaf.map (𝟙 _) = 𝟙 _ from X.presheaf.map_id _, Category.comp_id]
  rw [key]
  exact (ConcreteCategory.bijective_of_isIso
    (X.presheaf.map (eqToHom (image_morphismRestrict_preimage p U ⊤).symm).op)).comp h

end BirkarProblem6.Ports.GlnGlobalSections
