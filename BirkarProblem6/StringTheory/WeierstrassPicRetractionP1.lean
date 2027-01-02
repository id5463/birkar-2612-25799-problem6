import Mathlib
import BirkarProblem6.StringTheory.WeierstrassLineBundles
import BirkarProblem6.StringTheory.WeierstrassCY3DemarkingResidual5
import Aglib.AlgebraicGeometry.ProjectiveSpace.LinearEmbedding
import Aglib.AlgebraicGeometry.ProjectiveSpace.Line.PositiveTwist
import Aglib.AlgebraicGeometry.ProjectiveSpace.BaseChange.Twisting

/-!
# Linear-Slice Retraction Component `φ_ℓ : PicardGroup (weierstrassCY3 k hf hg) →+ ℤ`

Constructs the first genuine geometric degree functional needed to retract
`weierstrassPicHom : ℤ × ℤ →+ PicardGroup (weierstrassCY3 k hf hg)`:

    φ_ℓ := deg_{ℙ¹} ∘ ι_ℓ^* ∘ σ^* : PicardGroup (weierstrassCY3 k hf hg) →+ ℤ

where:
- `σ = weierstrassSigmaP2 k 3 hf hg : ℙ²_k ⟶ weierstrassCY3 k hf hg` is the zero section,
- `ι_ℓ = ProjectiveSpace.linearEmbedding k _ : nativeP1 k ⟶ ℙ²_k` is the coordinate line
  `x₂ = 0`, and
- `deg_{ℙ¹} = ProjectiveSpace.Line.degreeHom k : PicardGroup (nativeP1 k) →+ ℤ` is Aglib's
  residue-weighted Picard degree on `ℙ¹_k`.

## Main results (zero `sorry`, standard axioms only)

1. **`p1ToP2_preimage_coordinateOpen`**: `ι_ℓ⁻¹(U_0) = U_{⟨0⟩}`, `ι_ℓ⁻¹(U_1) = U_{⟨1⟩}`,
   `ι_ℓ⁻¹(U_2) = ⊥`.
2. **`p1ToP2_pullback_twistClassHom`**: `ι_ℓ^* (𝒪_{ℙ²}(m)) = 𝒪_{ℙ¹}(m)` in
   `PicardGroup (nativeP1 k)` for every `m : ℤ`.
3. **`phiLine_weierstrassPicHom`**: `φ_ℓ (weierstrassPicHom k hf hg (d, n)) = n - 3 * d` for
   **every** field `k`, **every** homogeneous `(f, g)` of degrees `(12, 18)` (even everywhere
   singular!), and every `(d, n) : ℤ × ℤ`.
4. **`picRetractionOfFiberDeg`** and **`residual5_hAPrime_of_fiberDeg`**: reduces the full
   `ℤ × ℤ`-retraction of `weierstrassPicHom` (and hence `residual5_hA'_of_pic_retraction`)
   strictly to constructing a single fiber-degree homomorphism
   `φ_F : PicardGroup (weierstrassCY3 k hf hg) →+ ℤ` satisfying
   `φ_F (weierstrassPicHom k hf hg (d, n)) = d`.
-/

noncomputable section

set_option autoImplicit false

namespace BirkarProblem6.StringTheory.WeierstrassPicRetractionP1

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules.Invertible
open AlgebraicGeometry.ProjectiveSpace
open BirkarProblem6.StringTheory.WeierstrassLineBundles
open BirkarProblem6.StringTheory.WeierstrassScheme

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Coordinate inclusion `ULift.{0} (Fin 2) ↪ Fin 3` selecting `x₀, x₁` (cutting out `x₂ = 0`). -/
def p1ToP2Idx : ULift.{0} (Fin 2) → Fin 3 := fun i => i.down.castSucc

theorem p1ToP2Idx_injective : Function.Injective p1ToP2Idx := by
  intro a b h
  cases a with | up a =>
  cases b with | up b =>
  congr 1
  exact Fin.castSucc_injective 2 h

/-- Coordinate line inclusion `ι_ℓ : nativeP1 k ⟶ ProjectiveSpace k (Fin 3)` (`x₂ = 0`). -/
def p1ToP2 (k : Type) [Field k] : Line.nativeP1 k ⟶ ProjectiveSpace k (Fin 3) :=
  ProjectiveSpace.linearEmbedding k p1ToP2Idx_injective

theorem gradedKillCompl_p1ToP2_X_castSucc (k : Type) [Field k] (i : ULift.{0} (Fin 2)) :
    MvPolynomial.gradedKillCompl k p1ToP2Idx_injective (MvPolynomial.X (p1ToP2Idx i)) =
      MvPolynomial.X i := by
  rw [MvPolynomial.gradedKillCompl_apply]
  have h := MvPolynomial.killCompl_rename_app (R := k) p1ToP2Idx_injective (MvPolynomial.X i)
  simpa [MvPolynomial.rename_X] using h

theorem gradedKillCompl_p1ToP2_X_last (k : Type) [Field k] :
    MvPolynomial.gradedKillCompl k p1ToP2Idx_injective (MvPolynomial.X (2 : Fin 3)) = 0 := by
  rw [MvPolynomial.gradedKillCompl_apply]
  simp [MvPolynomial.killCompl, p1ToP2Idx]

/-- Preimage of the three standard coordinate charts of `ℙ²_k` under `ι_ℓ`. -/
theorem p1ToP2_preimage_coordinateOpen (k : Type) [Field k] (j : Fin 3) :
    p1ToP2 k ⁻¹ᵁ coordinateOpen k (Fin 3) j =
      match j with
      | ⟨0, _⟩ => coordinateOpen k (ULift.{0} (Fin 2)) ⟨0⟩
      | ⟨1, _⟩ => coordinateOpen k (ULift.{0} (Fin 2)) ⟨1⟩
      | ⟨2, _⟩ => ⊥ := by
  ext x
  change x ∈ Proj.map (MvPolynomial.gradedKillCompl k p1ToP2Idx_injective)
      (MvPolynomial.irrelevant_le_map_gradedKillCompl k p1ToP2Idx_injective) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) k) (MvPolynomial.X j) ↔ _
  rw [Proj.map_preimage_basicOpen]
  fin_cases j
  · change x ∈ Proj.basicOpen _ (MvPolynomial.gradedKillCompl k p1ToP2Idx_injective
        (MvPolynomial.X (p1ToP2Idx ⟨0⟩))) ↔ _
    rw [gradedKillCompl_p1ToP2_X_castSucc]
    rfl
  · change x ∈ Proj.basicOpen _ (MvPolynomial.gradedKillCompl k p1ToP2Idx_injective
        (MvPolynomial.X (p1ToP2Idx ⟨1⟩))) ↔ _
    rw [gradedKillCompl_p1ToP2_X_castSucc]
    rfl
  · change x ∈ Proj.basicOpen _ (MvPolynomial.gradedKillCompl k p1ToP2Idx_injective
        (MvPolynomial.X (2 : Fin 3))) ↔ False
    rw [gradedKillCompl_p1ToP2_X_last]
    exact by simp [Proj.basicOpen_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back `X_{j₁} / X_{j₂}` from `ℙ²_k` along `ι_ℓ` yields `X_{i₁} / X_{i₂}` on `ℙ¹_k`. -/
theorem p1ToP2_appLE_coordinateTransitionOn (k : Type) [Field k]
    (i₁ i₂ : ULift.{0} (Fin 2))
    {W : (ProjectiveSpace k (Fin 3)).Opens} {V : (Line.nativeP1 k).Opens}
    (h1 : W ≤ coordinateOpen k (Fin 3) (p1ToP2Idx i₁))
    (h2 : W ≤ coordinateOpen k (Fin 3) (p1ToP2Idx i₂))
    (h1' : V ≤ coordinateOpen k (ULift.{0} (Fin 2)) i₁)
    (h2' : V ≤ coordinateOpen k (ULift.{0} (Fin 2)) i₂)
    (e : V ≤ p1ToP2 k ⁻¹ᵁ W) :
    ((p1ToP2 k).appLE W V e).hom
        (coordinateTransitionOn k (Fin 3) (p1ToP2Idx i₁) (p1ToP2Idx i₂) h1 h2 :
          Γ(ProjectiveSpace k (Fin 3), W)) =
      (coordinateTransitionOn k (ULift.{0} (Fin 2)) i₁ i₂ h1' h2' :
        Γ(Line.nativeP1 k, V)) := by
  let g := MvPolynomial.gradedKillCompl k p1ToP2Idx_injective
  let hg := MvPolynomial.irrelevant_le_map_gradedKillCompl k p1ToP2Idx_injective
  let s : MvPolynomial (Fin 3) k := MvPolynomial.X (p1ToP2Idx i₁) * MvPolynomial.X (p1ToP2Idx i₂)
  have hs : s ∈ MvPolynomial.homogeneousSubmodule (Fin 3) k (1 + 1) :=
    (MvPolynomial.isHomogeneous_X k _).mul (MvPolynomial.isHomogeneous_X k _)
  have hW := le_basicOpen_coordinate_mul k (Fin 3) (p1ToP2Idx i₁) (p1ToP2Idx i₂) h1 h2
  have hV : V ≤ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (ULift.{0} (Fin 2)) k) (g s) := by
    change V ≤ p1ToP2 k ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) k) s
    exact e.trans (fun x hx => hW hx)
  have hgs : g s = MvPolynomial.X i₁ * MvPolynomial.X i₂ := by
    rw [show s = MvPolynomial.X (p1ToP2Idx i₁) * MvPolynomial.X (p1ToP2Idx i₂) from rfl,
      map_mul]
    change MvPolynomial.gradedKillCompl k p1ToP2Idx_injective (MvPolynomial.X (p1ToP2Idx i₁)) *
      MvPolynomial.gradedKillCompl k p1ToP2Idx_injective (MvPolynomial.X (p1ToP2Idx i₂)) = _
    rw [gradedKillCompl_p1ToP2_X_castSucc, gradedKillCompl_p1ToP2_X_castSucc]
  have h₁ := congrArg (fun φ => φ.hom ((Proj.awayToSection
      (MvPolynomial.homogeneousSubmodule (Fin 3) k) s).hom
        (coordinateOverlapRatio k (Fin 3) (p1ToP2Idx i₁) (p1ToP2Idx i₂) (p1ToP2Idx i₁))))
    (Scheme.Hom.map_appLE (p1ToP2 k) e (homOfLE hW).op)
  have h₂ := congrArg (fun φ => φ.hom ((Proj.awayToSection
      (MvPolynomial.homogeneousSubmodule (Fin 3) k) s).hom
        (coordinateOverlapRatio k (Fin 3) (p1ToP2Idx i₁) (p1ToP2Idx i₂) (p1ToP2Idx i₁))))
    (Scheme.Hom.appLE_map (p1ToP2 k)
      (le_rfl : Proj.basicOpen (MvPolynomial.homogeneousSubmodule (ULift.{0} (Fin 2)) k) (g s) ≤
        p1ToP2 k ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) k) s)
      (homOfLE hV).op)
  have h₃ := ConcreteCategory.congr_hom (Proj.awayToSection_comp_appLE g hg hs)
    (coordinateOverlapRatio k (Fin 3) (p1ToP2Idx i₁) (p1ToP2Idx i₂) (p1ToP2Idx i₁))
  change ((p1ToP2 k).appLE W V e).hom
      ((ProjectiveSpace k (Fin 3)).presheaf.map (homOfLE hW).op |>.hom
        ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 3) k) s).hom
          (coordinateOverlapRatio k (Fin 3) (p1ToP2Idx i₁) (p1ToP2Idx i₂) (p1ToP2Idx i₁)))) = _
  refine h₁.trans (h₂.symm.trans ?_)
  change sectionRestrict (Line.nativeP1 k) hV
      ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 3) k) s ≫
        Scheme.Hom.appLE (Proj.map g hg)
          (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) k) s)
          (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (ULift.{0} (Fin 2)) k) (g s))
          le_rfl).hom
          (coordinateOverlapRatio k (Fin 3) (p1ToP2Idx i₁) (p1ToP2Idx i₂) (p1ToP2Idx i₁))) = _
  rw [h₃]
  change sectionRestrict (Line.nativeP1 k) hV
      ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (ULift.{0} (Fin 2)) k) (g s)).hom
        (HomogeneousLocalization.Away.map g s
          (coordinateOverlapRatio k (Fin 3) (p1ToP2Idx i₁) (p1ToP2Idx i₂) (p1ToP2Idx i₁)))) =
    sectionRestrict (Line.nativeP1 k)
      (le_basicOpen_coordinate_mul k (ULift.{0} (Fin 2)) i₁ i₂ h1' h2')
      ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (ULift.{0} (Fin 2)) k)
        (MvPolynomial.X i₁ * MvPolynomial.X i₂)).hom
          (coordinateOverlapRatio k (ULift.{0} (Fin 2)) i₁ i₂ i₁))
  rw [coordinateOverlapRatio, coordinateOverlapRatio, HomogeneousLocalization.Away.map_mk]
  exact sectionRestrict_awayToSection_congr (ULift.{0} (Fin 2)) hgs
    (by
      change (MvPolynomial.gradedKillCompl k p1ToP2Idx_injective
        (MvPolynomial.X (p1ToP2Idx i₁))) ^ 2 = MvPolynomial.X i₁ ^ 2
      rw [gradedKillCompl_p1ToP2_X_castSucc]) _ _ _ _ hV _

/-- **Exact linear-slice pullback**: `ι_ℓ^* 𝒪_{ℙ²}(m) = 𝒪_{ℙ¹}(m)` in `PicardGroup (nativeP1 k)`. -/
theorem p1ToP2_pullback_twistClassHom (k : Type) [Field k] (m : ℤ) :
    pullbackClass (p1ToP2 k) (ProjectiveSpace.twistClassHom k (Fin 3) m) =
      ProjectiveSpace.twistClassHom k (ULift.{0} (Fin 2)) m := by
  let cP2 := (coordinateUnitCocycle k (Fin 3)).zpow (-m)
  let cP1 := (coordinateUnitCocycle k (ULift.{0} (Fin 2))).zpow (-m)
  let cPull := cP2.pullbackCocycle (p1ToP2 k) (fun _ => rfl)
  rw [ProjectiveSpace.twistClassHom_apply, ProjectiveSpace.twistClassHom_apply]
  have hpull : pullbackClass (p1ToP2 k) (classOf _ (twistingLineBundle k (Fin 3) m)) =
      classOf (Line.nativeP1 k) (cPull.lineBundle
        (UnitCocycle.iSup_eq_top_of_preimage (fun _ => rfl) (iSup_coordinateOpen_eq_top k (Fin 3)))) :=
    UnitCocycle.classOf_pullbackLineBundle (p1ToP2 k) cP2 (fun _ => rfl)
      (iSup_coordinateOpen_eq_top k (Fin 3))
  rw [hpull]
  have hρ : ∀ i : ULift.{0} (Fin 2),
      coordinateOpen k (ULift.{0} (Fin 2)) i ≤ p1ToP2 k ⁻¹ᵁ coordinateOpen k (Fin 3) (p1ToP2Idx i) := by
    rintro ⟨i⟩
    rw [p1ToP2_preimage_coordinateOpen]
    fin_cases i <;> exact le_rfl
  have htr : ∀ i j : ULift.{0} (Fin 2),
      cP1.transition i j =
        Units.map (sectionRestrict (Line.nativeP1 k)
          (le_inf (inf_le_left.trans (hρ i)) (inf_le_right.trans (hρ j)))).toMonoidHom
          (cPull.transition (p1ToP2Idx i) (p1ToP2Idx j)) := by
    intro i j
    apply Units.ext
    have h1 : ((coordinateUnitCocycle k (ULift.{0} (Fin 2))).transition i j) =
        Units.map (sectionRestrict (Line.nativeP1 k)
          (le_inf (inf_le_left.trans (hρ i)) (inf_le_right.trans (hρ j)))).toMonoidHom
          (((coordinateUnitCocycle k (Fin 3)).pullbackCocycle (p1ToP2 k) (fun _ => rfl)).transition
            (p1ToP2Idx i) (p1ToP2Idx j)) := by
      apply Units.ext
      symm
      change sectionRestrict (Line.nativeP1 k) _
          (((p1ToP2 k).appLE _ _ le_rfl).hom
            ((coordinateTransitionOn k (Fin 3) (p1ToP2Idx i) (p1ToP2Idx j)
              inf_le_left inf_le_right).val)) = _
      have he : coordinateOpen k (ULift.{0} (Fin 2)) i ⊓ coordinateOpen k (ULift.{0} (Fin 2)) j ≤
          p1ToP2 k ⁻¹ᵁ (coordinateOpen k (Fin 3) (p1ToP2Idx i) ⊓
            coordinateOpen k (Fin 3) (p1ToP2Idx j)) :=
        le_inf (inf_le_left.trans (hρ i)) (inf_le_right.trans (hρ j))
      have hmap := congrArg (fun φ => φ.hom
          ((coordinateTransitionOn k (Fin 3) (p1ToP2Idx i) (p1ToP2Idx j)
            (inf_le_left : coordinateOpen k (Fin 3) (p1ToP2Idx i) ⊓
              coordinateOpen k (Fin 3) (p1ToP2Idx j) ≤ _)
            (inf_le_right : coordinateOpen k (Fin 3) (p1ToP2Idx i) ⊓
              coordinateOpen k (Fin 3) (p1ToP2Idx j) ≤ _) :
            (Γ(ProjectiveSpace k (Fin 3), _))ˣ).val))
        (Scheme.Hom.appLE_map (p1ToP2 k) (le_rfl : _ ≤ p1ToP2 k ⁻¹ᵁ _) (homOfLE he).op)
      refine hmap.symm.trans ?_
      exact p1ToP2_appLE_coordinateTransitionOn k i j inf_le_left inf_le_right
        inf_le_left inf_le_right he
    dsimp only [cP1, cP2, cPull, UnitCocycle.pullbackCocycle]
    simp only [UnitCocycle.zpow_transition, map_zpow]
    exact congrArg Units.val (congrArg (fun u => u ^ (-m)) h1)
  have hiso := refinementIso (iSup_coordinateOpen_eq_top k (ULift.{0} (Fin 2))) p1ToP2Idx hρ
    cPull cP1 htr
  exact (class_eq_iff (Line.nativeP1 k) _ _).mpr ⟨hiso⟩

/-- The **geometric linear-slice degree functional**
`φ_ℓ = deg_{ℙ¹} ∘ ι_ℓ^* ∘ σ^* : PicardGroup (weierstrassCY3 k hf hg) →+ ℤ`. -/
def phiLine (k : Type) [Field k] {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) :
    PicardGroup (weierstrassCY3 k hf hg) →+ ℤ :=
  (Line.degreeHom k).comp
    ((PullbackTensor.Local.pullbackHom (p1ToP2 k)).comp
      (PullbackTensor.Local.pullbackHom (weierstrassSigmaP2 k 3 hf hg)))

/-- **Exact evaluation on the `(σ, H)`-lattice**:
`φ_ℓ (weierstrassPicHom k hf hg (d, n)) = n - 3 * d` for every `(f, g)` over every field `k`. -/
theorem phiLine_weierstrassPicHom (k : Type) [Field k] {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18) (d n : ℤ) :
    phiLine k hf hg (weierstrassPicHom k hf hg (d, n)) = n - 3 * d := by
  dsimp only [phiLine, AddMonoidHom.comp_apply]
  rw [PullbackTensor.Local.pullbackHom_apply, PullbackTensor.Local.pullbackHom_apply,
    weierstrassSigmaP2_pullback_picHom, p1ToP2_pullback_twistClassHom,
    ProjectiveSpace.twistClassHom_apply]
  exact Line.degree_twist k (n - 3 * d)

/-- Assemble a full `ℤ × ℤ`-retraction `r` of `weierstrassPicHom` from any fiber-degree
homomorphism `φ_F : PicardGroup X →+ ℤ` satisfying `φ_F (weierstrassPicHom (d, n)) = d`. -/
def picRetractionOfFiberDeg (k : Type) [Field k] {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (φF : PicardGroup (weierstrassCY3 k hf hg) →+ ℤ) :
    PicardGroup (weierstrassCY3 k hf hg) →+ ℤ × ℤ :=
  AddMonoidHom.prod φF (phiLine k hf hg + (3 : ℤ) • φF)

theorem picRetractionOfFiberDeg_weierstrassPicHom (k : Type) [Field k]
    {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (φF : PicardGroup (weierstrassCY3 k hf hg) →+ ℤ)
    (hφF : ∀ d n : ℤ, φF (weierstrassPicHom k hf hg (d, n)) = d)
    (p : ℤ × ℤ) :
    picRetractionOfFiberDeg k hf hg φF (weierstrassPicHom k hf hg p) = p := by
  rcases p with ⟨d, n⟩
  apply Prod.ext
  · exact hφF d n
  · dsimp only [picRetractionOfFiberDeg, AddMonoidHom.prod_apply, AddMonoidHom.add_apply,
      AddMonoidHom.smul_apply, zsmul_eq_mul]
    rw [phiLine_weierstrassPicHom, hφF d n]
    ring

/-- **Reduction of `residual5_hA'_of_pic_retraction` strictly to a fiber-degree functional**:
given any `φ_F : PicardGroup X →+ ℤ` with `φ_F (weierstrassPicHom (d, n)) = d`, the numerical
identity `wPolar 2 = r L' + (r K' + r K')` holds unconditionally. -/
theorem residual5_hAPrime_of_fiberDeg (k : Type) [Field k] {f g : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 12) (hg : g.IsHomogeneous 18)
    (φF : PicardGroup (weierstrassCY3 k hf hg) →+ ℤ)
    (hφF : ∀ d n : ℤ, φF (weierstrassPicHom k hf hg (d, n)) = d)
    {L' K' : PicardGroup (weierstrassCY3 k hf hg)}
    (h : weierstrassPicHom k hf hg (WeierstrassSnapperNS.wPolar 2) = L' + (K' + K')) :
    WeierstrassSnapperNS.wPolar 2 =
      picRetractionOfFiberDeg k hf hg φF L' +
        (picRetractionOfFiberDeg k hf hg φF K' + picRetractionOfFiberDeg k hf hg φF K') :=
  residual5_hA'_of_pic_retraction k hf hg (picRetractionOfFiberDeg k hf hg φF)
    (picRetractionOfFiberDeg_weierstrassPicHom k hf hg φF hφF) h

end BirkarProblem6.StringTheory.WeierstrassPicRetractionP1
