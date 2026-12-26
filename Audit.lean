import BirkarProblem6

/-!
# Axiom Audit for `BirkarProblem6`

Every headline theorem across all modules must depend solely on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Verified automatically by `gate.sh`.
-/

-- Core.NumericalData
#print axioms BirkarProblem6.Core.cokernel_boundary_coeff_mem_phiSet
#print axioms BirkarProblem6.Core.eval_targetVolumePoly
#print axioms BirkarProblem6.Core.targetVolumePoly_comp
#print axioms BirkarProblem6.Core.boundary_adjusted_class
#print axioms BirkarProblem6.Core.eq_of_nsmul_eq_of_torsion_free

-- Core.DivisorRule
#print axioms BirkarProblem6.Core.FunctorialDivisorRule.toNatTrans
#print axioms BirkarProblem6.Core.moduli_morphism_exists_unique
#print axioms BirkarProblem6.Core.sections_eq_of_eq_on_dense
#print axioms BirkarProblem6.Core.reconstruction_criterion
#print axioms BirkarProblem6.Core.lc_sum_rule_interval

-- Rules.CokernelAndMinors
#print axioms BirkarProblem6.Rules.det_associated_of_compat
#print axioms BirkarProblem6.Rules.span_det_eq_of_compat
#print axioms BirkarProblem6.Rules.emultiplicity_det_eq_of_compat
#print axioms BirkarProblem6.Rules.maxMinorIdeal_square
#print axioms BirkarProblem6.Rules.maxMinorIdeal_map
#print axioms BirkarProblem6.Rules.maxMinorIdeal_eq_of_compat
#print axioms BirkarProblem6.Rules.exampleNonSquare_no_proper_principal_divisor
#print axioms BirkarProblem6.Rules.exampleNonSquare_baseChange_has_divisor

-- Rules.PrincipalPartsAndForms
#print axioms BirkarProblem6.Rules.sum_sym_rank
#print axioms BirkarProblem6.Rules.sum_sym_det_exp
#print axioms BirkarProblem6.Rules.sym_det_exp_identity
#print axioms BirkarProblem6.Rules.det_principalParts_rank1
#print axioms BirkarProblem6.Rules.det_principalParts_rank_s
#print axioms BirkarProblem6.Rules.exterior_power_det_identity
#print axioms BirkarProblem6.Rules.twisted_form_jet_det
#print axioms BirkarProblem6.Rules.evalBundle_ker_equiv
#print axioms BirkarProblem6.Rules.evalBundle_coker_equiv
#print axioms BirkarProblem6.Rules.evalBundle_coker_length_eq

-- TensorGeometry.PlacedTensorPrice
#print axioms BirkarProblem6.TensorGeometry.softR_le_of_width_le
#print axioms BirkarProblem6.TensorGeometry.softR_width_le_add_log
#print axioms BirkarProblem6.TensorGeometry.PlacedPrice.val_birkar_compat
#print axioms BirkarProblem6.TensorGeometry.diagLoss_nonneg
#print axioms BirkarProblem6.TensorGeometry.diagLoss_le_mean_mul_lam
#print axioms BirkarProblem6.TensorGeometry.diagLoss_hasDerivAt_zero
#print axioms BirkarProblem6.TensorGeometry.diagLoss_second_deriv_zero
#print axioms BirkarProblem6.TensorGeometry.diagLoss_tendsto_rank_drop
#print axioms BirkarProblem6.TensorGeometry.diagLoss_tensor_add

-- UsageB.AdelicBoundsAndThresholds
#print axioms BirkarProblem6.UsageB.bad_place_count_bound
#print axioms BirkarProblem6.UsageB.total_mult_le_of_simultaneous_comparison
#print axioms BirkarProblem6.UsageB.total_mult_le_of_width_comparison
#print axioms BirkarProblem6.UsageB.single_place_mult_le
#print axioms BirkarProblem6.UsageB.degen_place_count_le
#print axioms BirkarProblem6.UsageB.birkar_lc_threshold_bound
#print axioms BirkarProblem6.UsageB.birkar_klt_threshold_bound
#print axioms BirkarProblem6.UsageB.jet_rule_uniform_klt_threshold
#print axioms BirkarProblem6.UsageB.coldPrice_pf_gap_bounds
#print axioms BirkarProblem6.UsageB.arch_width_shift_penalty
#print axioms BirkarProblem6.UsageB.hodge_displacement_nonvanishing
#print axioms BirkarProblem6.UsageB.dec11_implies_dec14_gap_sum

-- Rules.RuleComparisonAndHigherDiag
#print axioms BirkarProblem6.Rules.fatPointConditions_strictMono
#print axioms BirkarProblem6.Rules.vhs_usageB_combined
#print axioms BirkarProblem6.Rules.proportional_rules_equiv
#print axioms BirkarProblem6.Rules.sum_rule_common_refinement
#print axioms BirkarProblem6.Rules.common_refinement_product_morphism

-- UsageB.ExamplesAndSmithBridge
#print axioms BirkarProblem6.UsageB.smithRectMatrix_leading_det
#print axioms BirkarProblem6.UsageB.maxMinorIdeal_smithRectMatrix
#print axioms BirkarProblem6.UsageB.smith_diagLoss_deriv_eq_fitt0_exp
#print axioms BirkarProblem6.UsageB.smith_compat_fitt0_eq_and_deriv
#print axioms BirkarProblem6.UsageB.jet_ratio_identity
#print axioms BirkarProblem6.UsageB.fano_jet_coeff_pos_iff
#print axioms BirkarProblem6.UsageB.projective_space_R1_vanishes
#print axioms BirkarProblem6.UsageB.curve_wronskian_constants
#print axioms BirkarProblem6.UsageB.curve_wronskian_degree
#print axioms BirkarProblem6.UsageB.calabiYau_jet_volume_poly
#print axioms BirkarProblem6.UsageB.k3_jet_constants
#print axioms BirkarProblem6.UsageB.k3_R1_uniform_klt_threshold

-- UsageB.UnifiedPipeline
#print axioms BirkarProblem6.UsageB.targetGamma_comp_subset
#print axioms BirkarProblem6.UsageB.numericalData_transform_comp
#print axioms BirkarProblem6.UsageB.diagLoss_ge_single_spike
#print axioms BirkarProblem6.UsageB.spike_exp_lower_bound
#print axioms BirkarProblem6.UsageB.coldPrice_pf_to_birkar_klt_threshold
#print axioms BirkarProblem6.UsageB.example_2x3_smith_complete

-- Rules.SmithNormalForm
#print axioms BirkarProblem6.Rules.mulVecLin_injective_of_det_ne_zero
#print axioms BirkarProblem6.Rules.exists_snf_factors_of_nonzero_minor

-- TensorGeometry.MatrixAndHeightProof
#print axioms BirkarProblem6.TensorGeometry.matrix_abs_det_le_prod_row_norm
#print axioms BirkarProblem6.TensorGeometry.submatrix_det_sq_le_frobenius
#print axioms BirkarProblem6.TensorGeometry.log_submatrix_det_div_le
#print axioms BirkarProblem6.TensorGeometry.sum_factorization_mul_log_eq_log
#print axioms BirkarProblem6.TensorGeometry.sum_finset_factorization_mul_log_le
#print axioms BirkarProblem6.TensorGeometry.int_matrix_simultaneous_comparison
#print axioms BirkarProblem6.TensorGeometry.int_matrix_birkar_klt_threshold
#print axioms BirkarProblem6.TensorGeometry.int_matrix_snf_simultaneous_comparison

-- TensorGeometry.PlacedTensorPrice (additional)
#print axioms BirkarProblem6.TensorGeometry.softBot_coe_pos

-- TensorGeometry.PlacedTensor3D
#print axioms BirkarProblem6.TensorGeometry.semiperimeter_pair_left
#print axioms BirkarProblem6.TensorGeometry.semiperimeter_smul
#print axioms BirkarProblem6.TensorGeometry.dist_le_semiperimeter_ab
#print axioms BirkarProblem6.TensorGeometry.semiperimeter_unit_equilateral
#print axioms BirkarProblem6.TensorGeometry.diagLoss_width_comparison
#print axioms BirkarProblem6.TensorGeometry.unit_triangle_vs_flattening

-- Rules.FunctionFieldHeight
#print axioms BirkarProblem6.Rules.det_natDegree_le_mul_height
#print axioms BirkarProblem6.Rules.sum_irreducible_ord_deg_le
#print axioms BirkarProblem6.Rules.emultiplicity_prod_toNat_eq_sum
#print axioms BirkarProblem6.Rules.functionField_closed_point_comparison
#print axioms BirkarProblem6.Rules.functionField_snf_closed_point_comparison
#print axioms BirkarProblem6.Rules.sum_rootMultiplicity_le_natDegree
#print axioms BirkarProblem6.Rules.rootMultiplicity_prod
#print axioms BirkarProblem6.Rules.functionField_simultaneous_comparison
#print axioms BirkarProblem6.Rules.birkar_curve_family_degen_and_klt

-- UsageB.CurveFamilyAndTensorExamples
#print axioms BirkarProblem6.UsageB.birkarCurveMatrix_maxMinorIdeal
#print axioms BirkarProblem6.UsageB.eval_birkarCurveMatrix_maxMinorIdeal_eq_top_iff
#print axioms BirkarProblem6.UsageB.birkarCurveMatrix_sharp_degen_and_klt
#print axioms BirkarProblem6.UsageB.functionField_baseChange_comparison
#print axioms BirkarProblem6.UsageB.example_int_matrix_dec14_bound
#print axioms BirkarProblem6.UsageB.example_int_matrix_klt_at_2
#print axioms BirkarProblem6.UsageB.diagLoss_tensor_simultaneous_comparison
#print axioms BirkarProblem6.UsageB.triangle_width_bad_place_and_mult_bounds

-- UsageB.AlpogeVerifiedBridges
#print axioms BirkarProblem6.UsageB.flexPrice_tensorRestriction_mono
#print axioms BirkarProblem6.UsageB.tensorRestriction_refl
#print axioms BirkarProblem6.UsageB.tensorRestriction_trans
#print axioms BirkarProblem6.UsageB.comparison_of_tensorRestriction
#print axioms BirkarProblem6.UsageB.vojta_controls_nonreduced_mult
#print axioms BirkarProblem6.UsageB.vojta_single_component_mult_bound
#print axioms BirkarProblem6.UsageB.vojta_birkar_klt_threshold_of_excess
#print axioms BirkarProblem6.UsageB.bmyRho_nonneg
#print axioms BirkarProblem6.UsageB.bmyRho_le_min
#print axioms BirkarProblem6.UsageB.bmyRho_large_sandwich
#print axioms BirkarProblem6.UsageB.bmy_detDeg2_bounds
#print axioms BirkarProblem6.UsageB.manyTermAbc_to_birkar_klt_threshold

-- StringTheory.Weierstrass7Brane
#print axioms BirkarProblem6.StringTheory.WeierstrassCurve.Δ_short
#print axioms BirkarProblem6.StringTheory.det_sylvesterCubic
#print axioms BirkarProblem6.StringTheory.maxMinorIdeal_sylvesterCubic
#print axioms BirkarProblem6.StringTheory.weierstrassDiscriminant_rescale
#print axioms BirkarProblem6.StringTheory.span_weierstrassDiscriminant_rescale
#print axioms BirkarProblem6.StringTheory.map_weierstrassDiscriminant
#print axioms BirkarProblem6.StringTheory.maxMinorIdeal_sylvesterCubic_map
#print axioms BirkarProblem6.StringTheory.ordDelta_minimal_drop
#print axioms BirkarProblem6.StringTheory.weierstrass_fiber_irreducible
#print axioms BirkarProblem6.StringTheory.weierstrass_section_smooth
#print axioms BirkarProblem6.StringTheory.weierstrass_self_intersection_formula
#print axioms BirkarProblem6.StringTheory.weierstrassVolCoeff_pos
#print axioms BirkarProblem6.StringTheory.weierstrass_cy_volumes
#print axioms BirkarProblem6.StringTheory.weierstrass_k3_reconstruct_sigma

-- StringTheory.WeierstrassFlex
#print axioms BirkarProblem6.StringTheory.shortWeierstrassCurve
#print axioms BirkarProblem6.StringTheory.weierstrassCubicForm
#print axioms BirkarProblem6.StringTheory.weierstrassHessianMatrix
#print axioms BirkarProblem6.StringTheory.weierstrassHessianForm
#print axioms BirkarProblem6.StringTheory.weierstrassFlexForm
#print axioms BirkarProblem6.StringTheory.det_weierstrassHessianMatrix
#print axioms BirkarProblem6.StringTheory.z_mul_weierstrassHessianForm
#print axioms BirkarProblem6.StringTheory.Ψ₃_shortWeierstrassCurve
#print axioms BirkarProblem6.StringTheory.eval_Ψ₃_shortWeierstrassCurve
#print axioms BirkarProblem6.StringTheory.weierstrassFlexForm_affine_eq_eval_Ψ₃
#print axioms BirkarProblem6.StringTheory.weierstrassHessianForm_affine_on_curve
#print axioms BirkarProblem6.StringTheory.weierstrassFlexForm_rescale
#print axioms BirkarProblem6.StringTheory.weierstrassHessianForm_rescale
#print axioms BirkarProblem6.StringTheory.span_weierstrassFlexForm_rescale
#print axioms BirkarProblem6.StringTheory.span_weierstrassHessianForm_rescale
#print axioms BirkarProblem6.StringTheory.map_weierstrassCubicForm
#print axioms BirkarProblem6.StringTheory.map_weierstrassHessianMatrix
#print axioms BirkarProblem6.StringTheory.map_weierstrassHessianForm
#print axioms BirkarProblem6.StringTheory.map_weierstrassFlexForm
#print axioms BirkarProblem6.StringTheory.map_shortWeierstrassCurve
#print axioms BirkarProblem6.StringTheory.map_Ψ₃_shortWeierstrassCurve
#print axioms BirkarProblem6.StringTheory.natDegree_Ψ₃_shortWeierstrassCurve
#print axioms BirkarProblem6.StringTheory.Ψ₃_shortWeierstrassCurve_ne_zero
#print axioms BirkarProblem6.StringTheory.Ψ₃_zero_one
#print axioms BirkarProblem6.StringTheory.weierstrassDiscriminant_zero_one
#print axioms BirkarProblem6.StringTheory.weierstrassFlexSection
#print axioms BirkarProblem6.StringTheory.map_weierstrassFlexSection
#print axioms BirkarProblem6.StringTheory.weierstrassFlexSection_ne_zero
#print axioms BirkarProblem6.StringTheory.weierstrassFlexSection_isSMulRegular
#print axioms BirkarProblem6.StringTheory.weierstrassFlexQuotient_flat
#print axioms BirkarProblem6.StringTheory.weierstrassFlex_isRelativeEffectiveCartier
#print axioms BirkarProblem6.StringTheory.weierstrassFlexDivisorObj
#print axioms BirkarProblem6.StringTheory.weierstrassFlexDivisorObj_X

-- StringTheory.WeierstrassHigherDim
#print axioms BirkarProblem6.StringTheory.weierstrassRing_isPushout
#print axioms BirkarProblem6.StringTheory.weierstrassScheme_isPullback
#print axioms BirkarProblem6.StringTheory.quotientSpan_isPushout
#print axioms BirkarProblem6.StringTheory.weierstrassDiscLocus_isPullback
#print axioms BirkarProblem6.StringTheory.quotientSpan_isPullback
#print axioms BirkarProblem6.StringTheory.weierstrassTotal7Brane_isPullback
#print axioms BirkarProblem6.StringTheory.pderiv_weierstrassTotalEq
#print axioms BirkarProblem6.StringTheory.pderiv_weierstrassDiscriminant
#print axioms BirkarProblem6.StringTheory.weierstrass_jacobian_disc_identity
#print axioms BirkarProblem6.StringTheory.weierstrass_nodal_singular_iff_disc_singular
#print axioms BirkarProblem6.StringTheory.weierstrass_additive_singular_iff_dg_zero
#print axioms BirkarProblem6.StringTheory.codimWeight_sum
#print axioms BirkarProblem6.StringTheory.isWeightedHomogeneous_weierstrassTotalEq
#print axioms BirkarProblem6.StringTheory.weighted_reid_discrepancy_codim_r
#print axioms BirkarProblem6.StringTheory.cy3_cuspidal_IIstar_non_klt
#print axioms BirkarProblem6.StringTheory.cy3_IIstar_IIstar_I2_beats_K3_bound
-- StringTheory.Cy3LctSharp
#print axioms BirkarProblem6.StringTheory.weight_bound_of_le
#print axioms BirkarProblem6.StringTheory.cy3_IIstar_IIstar_I2_weight_bound
#print axioms BirkarProblem6.StringTheory.cy3_IIstar_IIstar_I2_ratio_ge
#print axioms BirkarProblem6.StringTheory.min_weight_excess_le
#print axioms BirkarProblem6.StringTheory.weight_bound_13_11
#print axioms BirkarProblem6.StringTheory.weight_ratio_13_11
#print axioms BirkarProblem6.StringTheory.cy3_s13_t11_beats_132
#print axioms BirkarProblem6.StringTheory.weight_bound_sum
#print axioms BirkarProblem6.StringTheory.weight_bound_pair
#print axioms BirkarProblem6.StringTheory.weight_bound_13_11_via_pair
#print axioms BirkarProblem6.StringTheory.weight_bound_pair_6_5
#print axioms BirkarProblem6.StringTheory.weight_bound_11

#print axioms BirkarProblem6.StringTheory.explicit_cy3_over_P2

-- StringTheory.WeierstrassProjective
#print axioms BirkarProblem6.StringTheory.shortCurveScheme_isProper
#print axioms BirkarProblem6.StringTheory.shortCurve_affineChart_open
#print axioms BirkarProblem6.StringTheory.shortCurve_affineChart_structure
#print axioms BirkarProblem6.StringTheory.shortCurve_affineChart_range
#print axioms BirkarProblem6.StringTheory.shortCurve_chart_open
#print axioms BirkarProblem6.StringTheory.shortCurve_affineChartRingEquiv
#print axioms BirkarProblem6.StringTheory.affineEquation_shortCurve
#print axioms BirkarProblem6.StringTheory.weierstrassIdeal_eq
#print axioms BirkarProblem6.StringTheory.weierstrassRingAffineEquationRingAlgEquiv
#print axioms BirkarProblem6.StringTheory.weierstrassRingAffineRingAlgEquiv
#print axioms BirkarProblem6.StringTheory.weierstrassRingAffineRingEquiv
#print axioms BirkarProblem6.StringTheory.weierstrassRingChartRingEquiv
#print axioms BirkarProblem6.StringTheory.weierstrassChart
#print axioms BirkarProblem6.StringTheory.weierstrassChart_open
#print axioms BirkarProblem6.StringTheory.weierstrassChart_range
#print axioms BirkarProblem6.StringTheory.weierstrassChart_structure

-- StringTheory.Cy3SingularLocus
#print axioms BirkarProblem6.StringTheory.pderiv_cy3F
#print axioms BirkarProblem6.StringTheory.pderiv_cy3G
#print axioms BirkarProblem6.StringTheory.pderiv_weierstrassDiscriminant_cy3
#print axioms BirkarProblem6.StringTheory.eval_cy3_critical_eq_zero
#print axioms BirkarProblem6.StringTheory.explicit_cy3_singular_iff

-- StringTheory.BlowupLogDiscrepancy
#print axioms BirkarProblem6.StringTheory.cusp_three_blowup_pullbacks
#print axioms BirkarProblem6.StringTheory.cusp_log_discrepancies_and_klt_iff
#print axioms BirkarProblem6.StringTheory.tacnode_two_blowup_pullbacks
#print axioms BirkarProblem6.StringTheory.tacnode_log_discrepancies_and_klt_iff
#print axioms BirkarProblem6.StringTheory.triple_point_blowup_pullback
#print axioms BirkarProblem6.StringTheory.triple_point_log_discrepancy_and_klt_iff
#print axioms BirkarProblem6.StringTheory.node_blowup_pullback
#print axioms BirkarProblem6.StringTheory.node_log_discrepancy_and_klt_iff
#print axioms BirkarProblem6.StringTheory.du_val_star_weighted_discrepancies
#print axioms BirkarProblem6.StringTheory.kodaira_delta_lct_ge_one_sixtieth
#print axioms BirkarProblem6.StringTheory.kodaira_delta_lct_eq_one_sixtieth_II_star
#print axioms BirkarProblem6.StringTheory.ftheory_k3_uniform_klt_bound
#print axioms BirkarProblem6.StringTheory.ftheory_k3_c16_sharp_lc_at_one_tenth
#print axioms BirkarProblem6.StringTheory.explicit_k3_2IIstar_4I1

-- StringTheory.BridgelandAndFourierMukai
#print axioms BirkarProblem6.StringTheory.divisorialCentralCharge_structureSheaf
#print axioms BirkarProblem6.StringTheory.im_mul_conj_eq_p_mul_Lambda
#print axioms BirkarProblem6.StringTheory.makela_lemma31_sign
#print axioms BirkarProblem6.StringTheory.makelaLambda_ideal_divisor
#print axioms BirkarProblem6.StringTheory.makelaLambda_add_reducible
#print axioms BirkarProblem6.StringTheory.makela_example32
#print axioms BirkarProblem6.StringTheory.dHYM_large_scaling_identity
#print axioms BirkarProblem6.StringTheory.fourierMukai_jet_equiv

-- Problem6Instance
#print axioms BirkarProblem6.Problem6Instance.weierstrassDiscriminantRule
#print axioms BirkarProblem6.Problem6Instance.weierstrassDiscriminantNatTrans
#print axioms BirkarProblem6.Problem6Instance.weierstrassDiscriminantRule_assign
#print axioms BirkarProblem6.Problem6Instance.weierstrassDiscriminant_mem_maxMinorIdeal
#print axioms BirkarProblem6.Problem6Instance.weierstrassFittRule

-- Vendor.LogPairs (v4.34.1 port of atlas-lean LogPairs)
#print axioms BirkarProblem6.Vendor.LogPairs.IsNormalIntegral
#print axioms BirkarProblem6.Vendor.LogPairs.logDiscrepancy
#print axioms BirkarProblem6.Vendor.LogPairs.IsKlt
#print axioms BirkarProblem6.Vendor.LogPairs.IsLogCanonical
#print axioms BirkarProblem6.Vendor.LogPairs.IsKlt.isLogCanonical

-- Vendor.AffineLogThresholds
#print axioms BirkarProblem6.Vendor.AffineLogThresholds.density
#print axioms BirkarProblem6.Vendor.AffineLogThresholds.IntegrableNear
#print axioms BirkarProblem6.Vendor.AffineLogThresholds.localThreshold

-- Aglib (dependency): semilinear exterior-power map
#print axioms exteriorPower.mapSemilinear

-- Vendor.ExteriorPowerGrading
#print axioms ExteriorAlgebra.one_mem_exteriorPower

-- Vendor.LogPairsWitness
#print axioms BirkarProblem6.Vendor.LogPairsWitness.normalVarietyC
#print axioms BirkarProblem6.Vendor.LogPairsWitness.primePoint_specC_isEmpty
#print axioms BirkarProblem6.Vendor.LogPairsWitness.trivialLogPairC

-- Rules.CartierZeroRule (Aglib Cartier zero-locus divisor rule)
#print axioms BirkarProblem6.Rules.isEffectiveCartier_zeroInclusion
#print axioms BirkarProblem6.Rules.zeroInclusion_idealModule_iso_lineBundle
#print axioms BirkarProblem6.Rules.isCartierZeroDivisor_of_mono_flat
#print axioms BirkarProblem6.Rules.classOf_idealModule_zeroInclusion
#print axioms BirkarProblem6.Rules.isCartierZeroDivisor_pullbackToUnit
#print axioms BirkarProblem6.Rules.isCartierZeroDivisor_precomp_iso
#print axioms BirkarProblem6.Rules.isCartierZeroDivisor_precomp_iso_iff
#print axioms BirkarProblem6.Rules.isCartierZeroSection_of_geometricallyIntegral
#print axioms BirkarProblem6.Rules.isCartierZeroSection_of_mono_flat

-- Core.FunctorialDivisorRulePoly
#print axioms BirkarProblem6.Core.FunctorialDivisorRulePoly.toNatTrans
#print axioms BirkarProblem6.Core.FunctorialDivisorRulePoly.functorialDivisorRuleEquivPoly
#print axioms BirkarProblem6.Core.PseudoFunctorialDivisorRule.divFunctor
#print axioms BirkarProblem6.Core.PseudoFunctorialDivisorRule.toNatTrans
#print axioms BirkarProblem6.Core.moduli_morphism_exists_unique_poly
#print axioms BirkarProblem6.Core.pseudo_moduli_morphism_exists_unique
#print axioms BirkarProblem6.Core.moduli_morphism_exists_unique_ulift
#print axioms BirkarProblem6.Core.pseudo_moduli_morphism_exists_unique_ulift

-- Rules.CartierDivisorRuleInstance
#print axioms BirkarProblem6.Rules.isPullback_zeroSchemePullback
#print axioms BirkarProblem6.Rules.isRelativeEffectiveCartier_principalQuotient
#print axioms BirkarProblem6.Rules.isCartierZeroDivisor_of_regular_flat
#print axioms BirkarProblem6.Rules.CartierZeroDivisorObj.pullbackIdIso
#print axioms BirkarProblem6.Rules.CartierZeroDivisorObj.pullbackCompIso
#print axioms BirkarProblem6.Rules.CartierZeroDivisorObj.pullbackMapIso
#print axioms BirkarProblem6.Rules.cartierZeroRuleOfUniversal
#print axioms BirkarProblem6.Rules.cartierZeroRuleOfUniversal_moduli_morphism
#print axioms BirkarProblem6.Rules.weierstrassCubicPoly_quotient_flat
#print axioms BirkarProblem6.Rules.weierstrassCubicRule
#print axioms BirkarProblem6.Rules.weierstrassCubicRule_moduli_morphism
#print axioms BirkarProblem6.Rules.weierstrassDiscriminantUniv_quotient_flat
#print axioms BirkarProblem6.Rules.weierstrassDiscriminantUniv_isSMulRegular
#print axioms BirkarProblem6.Rules.weierstrassDiscriminantDivisorObj
#print axioms BirkarProblem6.Rules.weierstrassDiscriminantFiberObj

-- StringTheory.WeierstrassFermatAllDim
#print axioms BirkarProblem6.StringTheory.isHomogeneous_fermatDiscriminant
#print axioms BirkarProblem6.StringTheory.fermat_base_sections_smooth
#print axioms BirkarProblem6.StringTheory.fermat_affine_singular_iff
#print axioms BirkarProblem6.StringTheory.weierstrassHomPoly_infinity_unique
#print axioms BirkarProblem6.StringTheory.weierstrass_infinity_smooth
#print axioms BirkarProblem6.StringTheory.fermat_polarization_volume_pos
#print axioms BirkarProblem6.StringTheory.fermat_weierstrass_cy_over_Pn_smooth
#print axioms BirkarProblem6.StringTheory.tangentIIstar_weighted_and_discrepancy
#print axioms BirkarProblem6.StringTheory.tangentIIstar_no_uniform_lct_bound
#print axioms BirkarProblem6.StringTheory.tangentIIstar_crepant_blowup
#print axioms BirkarProblem6.StringTheory.cy3P2TangentM7G_no_sixth_power_dvd
#print axioms BirkarProblem6.StringTheory.explicit_cy3_P2_tangent_m7

-- StringTheory.WeierstrassHigherDimTangent
#print axioms BirkarProblem6.StringTheory.cy3P2TangentM7G_factors_no_sixth_power_dvd
#print axioms BirkarProblem6.StringTheory.cy3P2TangentM7G_all_points_ord_lt_12
#print axioms BirkarProblem6.StringTheory.cy3P2TangentM7G_global_minimal_and_lct
#print axioms BirkarProblem6.StringTheory.weierstrass_x_chart_no_infinity_points
#print axioms BirkarProblem6.StringTheory.fermat_weierstrass_cy_three_chart_smooth
#print axioms BirkarProblem6.StringTheory.cy4P3TangentG_no_sixth_power_dvd
#print axioms BirkarProblem6.StringTheory.cy4P3TangentG_all_points_minimal
#print axioms BirkarProblem6.StringTheory.cy4P3TangentG_all_toric_weights_canonical_and_sharp
#print axioms BirkarProblem6.StringTheory.cy4P3TangentG_crepant_blowup_b2
#print axioms BirkarProblem6.StringTheory.explicit_cy4_P3_tangent_708
#print axioms BirkarProblem6.StringTheory.rFoldIIstar_weighted_and_discrepancy
#print axioms BirkarProblem6.StringTheory.rFoldIIstar_all_toric_weights_canonical_and_sharp
#print axioms BirkarProblem6.StringTheory.rFoldIIstar_crepant_blowup_last_chart
#print axioms BirkarProblem6.StringTheory.rFoldIIstar_no_uniform_lct_bound

-- StringTheory.Cy3WeightedBlowupLct
#print axioms BirkarProblem6.StringTheory.weightedOrd_mul_eq
#print axioms BirkarProblem6.StringTheory.weightedOrd_pow_eq
#print axioms BirkarProblem6.StringTheory.initialForm_mul
#print axioms BirkarProblem6.StringTheory.weightedOrd_weierstrass_eq_min
#print axioms BirkarProblem6.StringTheory.cy3_IIstar_IIstar_I2_weightedOrd_sharp
#print axioms BirkarProblem6.StringTheory.cy3_s13_t11_weightedOrd_sharp
#print axioms BirkarProblem6.StringTheory.P13_11_singular_iff_origin
#print axioms BirkarProblem6.StringTheory.three_line_family_weightedOrd_ratio_ge
#print axioms BirkarProblem6.StringTheory.PIIstarI2_charts_at_22_33_6_6
#print axioms BirkarProblem6.StringTheory.P13_11_charts_at_286_429_66_78
#print axioms BirkarProblem6.StringTheory.weighted_pair_integrableNear_bound
#print axioms BirkarProblem6.StringTheory.localThreshold_le_sum_div_weightedOrd
#print axioms BirkarProblem6.StringTheory.cy3_IIstar_IIstar_I2_analytic_pair_bound
#print axioms BirkarProblem6.StringTheory.cy3_s13_t11_analytic_pair_bound
#print axioms BirkarProblem6.StringTheory.localThreshold_ΔIIstarI2_le_67_div_132
#print axioms BirkarProblem6.StringTheory.localThreshold_ΔIIstarI2Base_le_1_div_11
-- StringTheory.Cy3CodimTwoCollision
#print axioms BirkarProblem6.StringTheory.originIdeal
#print axioms BirkarProblem6.StringTheory.originIdeal_height
#print axioms BirkarProblem6.StringTheory.tangentIIstarG_not_pow_six_dvd
#print axioms BirkarProblem6.StringTheory.codimOne_height_one_minimal46
#print axioms BirkarProblem6.StringTheory.codimTwo_origin_minimality_fails
#print axioms BirkarProblem6.StringTheory.weightedOrd_tangentIIstarG
#print axioms BirkarProblem6.StringTheory.codimTwo_origin_weightedOrd
#print axioms BirkarProblem6.StringTheory.rFoldIIstar_coordinate_hyperplane_minimal
#print axioms BirkarProblem6.StringTheory.rFoldIIstar_origin_nonMinimal
#print axioms BirkarProblem6.StringTheory.codimTwoPairLogDisc
#print axioms BirkarProblem6.StringTheory.codimTwoPairLogDisc_eq
#print axioms BirkarProblem6.StringTheory.codimTwo_weightedBlowup_weights_and_orders
#print axioms BirkarProblem6.StringTheory.codimTwoPairLogDisc_klt_lc_iff
#print axioms BirkarProblem6.StringTheory.cy3_codimTwo_collision_analytic_pair_bound
#print axioms BirkarProblem6.StringTheory.codimTwo_base_localThreshold_le_one_div_eleven
#print axioms BirkarProblem6.StringTheory.codimTwo_pair_klt_control
#print axioms BirkarProblem6.StringTheory.codimTwo_pair_lc_control
#print axioms BirkarProblem6.StringTheory.weierstrass_codimTwo_klt_control
#print axioms BirkarProblem6.StringTheory.weierstrass_codimTwo_delta3_threshold
#print axioms BirkarProblem6.StringTheory.weierstrass_codimTwo_bounded_degree_klt_control
#print axioms BirkarProblem6.StringTheory.CodimTwoLctLowerInput
#print axioms BirkarProblem6.StringTheory.codimTwo_klt_control_of_lctInput
#print axioms BirkarProblem6.StringTheory.codimTwo_no_uniform_lct_lower_bound

-- UsageB.OpenAISync2026
#print axioms BirkarProblem6.UsageB.OpenAISync2026.ellipticCY_volume_recursion
#print axioms BirkarProblem6.UsageB.OpenAISync2026.k3_Dc_intersections
#print axioms BirkarProblem6.UsageB.OpenAISync2026.k3_Dc_ample_iff
#print axioms BirkarProblem6.UsageB.OpenAISync2026.k3_seshadri_exact_on_sigma
#print axioms BirkarProblem6.UsageB.OpenAISync2026.k3_and_res_sigma_crossover
#print axioms BirkarProblem6.UsageB.OpenAISync2026.k3_oai_039_threshold_lower_bound
#print axioms BirkarProblem6.UsageB.OpenAISync2026.k3_adelic_vs_kodaira_threshold

-- UsageB.OpenAISyncPhase2
#print axioms BirkarProblem6.UsageB.OpenAISyncPhase2.ellipticPn_selfInt_closed_form
#print axioms BirkarProblem6.UsageB.OpenAISyncPhase2.ellipticPn_crossover_exact
#print axioms BirkarProblem6.UsageB.OpenAISyncPhase2.ellipticPn_crossover_strictAnti_and_tendsto
#print axioms BirkarProblem6.UsageB.OpenAISyncPhase2.ellipticPn_nakai_moishezon_positive
#print axioms BirkarProblem6.UsageB.OpenAISyncPhase2.ellipticPn_seshadri_exact_on_sigma
#print axioms BirkarProblem6.UsageB.OpenAISyncPhase2.ellipticPn_submaximal
#print axioms BirkarProblem6.UsageB.OpenAISyncPhase2.quadratic_of_coprime_differences

-- UsageB.EllipticPnBirkarCore
#print axioms BirkarProblem6.UsageB.EllipticPnBirkarCore.ellipticPn_targetVolumePoly_identities
#print axioms BirkarProblem6.UsageB.EllipticPnBirkarCore.ellipticPnNumericalDataDelta_transform_spec
#print axioms BirkarProblem6.UsageB.EllipticPnBirkarCore.ellipticPn_boundary_adjusted_class
#print axioms BirkarProblem6.UsageB.EllipticPnBirkarCore.ellipticPn_reconstruction_reflects
#print axioms BirkarProblem6.UsageB.EllipticPnBirkarCore.ellipticPn_two_divisor_recovery
#print axioms BirkarProblem6.UsageB.EllipticPnBirkarCore.ellipticPn_slc_threshold_scale_equiv
#print axioms BirkarProblem6.UsageB.EllipticPnBirkarCore.ellipticPn_c16_phiSet_refinements

-- UsageB.BirkarProblem6Synthesis
#print axioms BirkarProblem6.UsageB.BirkarProblem6Synthesis.weierstrassDiscriminant_natDegree_le
#print axioms BirkarProblem6.UsageB.BirkarProblem6Synthesis.sylvesterCubic_entry_natDegree_le
#print axioms BirkarProblem6.UsageB.BirkarProblem6Synthesis.weierstrass_sharp_closed_point_comparison
#print axioms BirkarProblem6.UsageB.BirkarProblem6Synthesis.weierstrass_sylvester_snf_comparison
#print axioms BirkarProblem6.UsageB.BirkarProblem6Synthesis.weierstrass_P1_euler_balance
#print axioms BirkarProblem6.UsageB.BirkarProblem6Synthesis.explicit_k3_2IIstar_4I1_euler_exact
#print axioms BirkarProblem6.UsageB.BirkarProblem6Synthesis.jet_r_add_c_eq_r_succ
#print axioms BirkarProblem6.UsageB.BirkarProblem6Synthesis.ellipticPn_jetTargetData_sigma_eval
#print axioms BirkarProblem6.UsageB.BirkarProblem6Synthesis.cy_jet_reconstruct_Dc
#print axioms BirkarProblem6.UsageB.BirkarProblem6Synthesis.cy_jetTargetData_table
#print axioms BirkarProblem6.UsageB.BirkarProblem6Synthesis.harmonic_lc_sum_rule_inv
#print axioms BirkarProblem6.UsageB.BirkarProblem6Synthesis.weierstrass_plus_jet_harmonic_threshold

-- UsageB.WeierstrassFlexUsageB
#print axioms BirkarProblem6.UsageB.WeierstrassFlexUsageB.flexValue_eq
#print axioms BirkarProblem6.UsageB.WeierstrassFlexUsageB.map_flexValue
#print axioms BirkarProblem6.UsageB.WeierstrassFlexUsageB.flexValue_natDegree_le
#print axioms BirkarProblem6.UsageB.WeierstrassFlexUsageB.flexValue_sharp_closed_point_comparison
#print axioms BirkarProblem6.UsageB.WeierstrassFlexUsageB.flexValue_sharp_example
#print axioms BirkarProblem6.UsageB.WeierstrassFlexUsageB.flexValue_sharp_example_natDegree
#print axioms BirkarProblem6.UsageB.WeierstrassFlexUsageB.flex_height_lt_discriminant_height
#print axioms BirkarProblem6.UsageB.WeierstrassFlexUsageB.flexValue_zero_discriminant_27_example

-- StringTheory.WeierstrassFlexProjective
#print axioms BirkarProblem6.StringTheory.eight_mul_eval_weierstrassFlexCubicPoly
#print axioms BirkarProblem6.StringTheory.isHomogeneous_weierstrassFlexCubicPoly
#print axioms BirkarProblem6.StringTheory.map_weierstrassFlexCubicPoly
#print axioms BirkarProblem6.StringTheory.weierstrassFlexCubicPoly_eval_rescale
#print axioms BirkarProblem6.StringTheory.dehomogenize_flexHomSection
#print axioms BirkarProblem6.StringTheory.infinityDehomogenize_flexHomSection
#print axioms BirkarProblem6.StringTheory.weierstrassFlexInfinitySection_mem_maxIdeal
#print axioms BirkarProblem6.StringTheory.weierstrassFlexInfinitySection_ne_zero
#print axioms BirkarProblem6.StringTheory.weierstrassFlexInfinity_span_with_v_eq_maxIdeal
#print axioms BirkarProblem6.StringTheory.infinityFlexQuotientModV_algEquiv
#print axioms BirkarProblem6.StringTheory.infinityFlexLocal_span_eq_maximalIdeal
#print axioms BirkarProblem6.StringTheory.infinityFlexLocal_quotient_algEquiv
#print axioms BirkarProblem6.StringTheory.infinityFlexLocal_finrank_eq_one
#print axioms BirkarProblem6.StringTheory.affineFlexQuotient_finrank_eq_eight
#print axioms BirkarProblem6.StringTheory.projectiveFlex_degree_sum
#print axioms BirkarProblem6.StringTheory.flexTwistingBundle
#print axioms BirkarProblem6.StringTheory.flexSheafMap
#print axioms BirkarProblem6.StringTheory.flexSheafMap_chartZ_generator
#print axioms BirkarProblem6.StringTheory.flexSheafMap_chartY_generator
#print axioms BirkarProblem6.StringTheory.flexSheafMap_mono
#print axioms BirkarProblem6.StringTheory.projectiveFlex_isRelativeEffectiveCartier
#print axioms BirkarProblem6.StringTheory.projectiveFlexDivisorObj
#print axioms BirkarProblem6.StringTheory.projectiveFlex_kernel_chartZ
#print axioms BirkarProblem6.StringTheory.projectiveFlex_kernel_chartY
#print axioms BirkarProblem6.StringTheory.infinityPoint_mem_projectiveFlex
#print axioms BirkarProblem6.StringTheory.projectiveFlex_mem_affine_or_eq_infinity
#print axioms BirkarProblem6.StringTheory.infinityFlexQuotient_split
#print axioms BirkarProblem6.StringTheory.infinityFlexQuotient_split_fst
#print axioms BirkarProblem6.StringTheory.weierstrassTwoOpen_inf_eq_basicOpen
#print axioms BirkarProblem6.StringTheory.affineToChartZSectionEquiv_algebraMap
#print axioms BirkarProblem6.StringTheory.infinityToChartYSectionEquiv_algebraMap
#print axioms BirkarProblem6.StringTheory.projectiveFlex_globalSections_algEquiv
#print axioms BirkarProblem6.StringTheory.projectiveFlex_globalSections_finrank_eq_nine

-- StringTheory.WeierstrassCoefficientDivisor
#print axioms BirkarProblem6.StringTheory.coefficientGenerator
#print axioms BirkarProblem6.StringTheory.coefficientCokernelMatrix
#print axioms BirkarProblem6.StringTheory.coefficientSlope
#print axioms BirkarProblem6.StringTheory.coefficientVolCoeff
#print axioms BirkarProblem6.StringTheory.map_coefficientGenerator
#print axioms BirkarProblem6.StringTheory.coefficientCokernelMatrix_det
#print axioms BirkarProblem6.StringTheory.maxMinorIdeal_coefficientCokernelMatrix
#print axioms BirkarProblem6.StringTheory.maxMinorIdeal_coefficientCokernelMatrix_map
#print axioms BirkarProblem6.StringTheory.coefficientGenerator_rescale
#print axioms BirkarProblem6.StringTheory.span_coefficientGenerator_rescale
#print axioms BirkarProblem6.StringTheory.coefficientGenerator_ne_zero
#print axioms BirkarProblem6.StringTheory.mul_coefficientSlope_ratio
#print axioms BirkarProblem6.StringTheory.coefficientGenerator_natDegree_le
#print axioms BirkarProblem6.StringTheory.coefficientGenerator_closed_points_le
#print axioms BirkarProblem6.StringTheory.coefficientVolCoeff_pos
#print axioms BirkarProblem6.StringTheory.coefficient_k3_candidate_table
#print axioms BirkarProblem6.StringTheory.coefficientGenerator_span_ne_discriminant_example
#print axioms BirkarProblem6.StringTheory.coefficientSncInput
#print axioms BirkarProblem6.StringTheory.weierstrassDiscriminant_eval_ne_zero_of_f_root
#print axioms BirkarProblem6.StringTheory.weierstrassDiscriminant_eval_ne_zero_of_g_root
#print axioms BirkarProblem6.StringTheory.coefficientSncInput_disc_ne_zero_at_generator_root
#print axioms BirkarProblem6.StringTheory.coefficientTargetC
#print axioms BirkarProblem6.StringTheory.coefficientTargetGamma
#print axioms BirkarProblem6.StringTheory.coefficientTargetSigma
#print axioms BirkarProblem6.StringTheory.coefficientTargetC_pos
#print axioms BirkarProblem6.StringTheory.coefficientTargetSigma_eval
#print axioms BirkarProblem6.StringTheory.coefficientTargetSigma_pos
#print axioms BirkarProblem6.StringTheory.coefficientTarget_k3_polynom
#print axioms BirkarProblem6.StringTheory.coefficient_boundary_coefficients_mem_phiSet
#print axioms BirkarProblem6.StringTheory.coefficient_small_t_boundary_lt_one
#print axioms BirkarProblem6.StringTheory.coefficient_k3_small_t_witness

-- StringTheory.PolarizedFlexLevel
#print axioms BirkarProblem6.StringTheory.levelFlexFiber
#print axioms BirkarProblem6.StringTheory.levelFlexTorsion
#print axioms BirkarProblem6.StringTheory.mem_levelFlexFiber_iff
#print axioms BirkarProblem6.StringTheory.mem_levelFlexTorsion_iff
#print axioms BirkarProblem6.StringTheory.levelFlexFiber_nonempty
#print axioms BirkarProblem6.StringTheory.levelFlex_parameter_injective
#print axioms BirkarProblem6.StringTheory.levelFlex_set_eq_iff
#print axioms BirkarProblem6.StringTheory.levelFlex_disjoint_of_ne
#print axioms BirkarProblem6.StringTheory.levelFlexFiberEquivTorsion
#print axioms BirkarProblem6.StringTheory.levelFlex_natCard_eq_torsion
#print axioms BirkarProblem6.StringTheory.levelFlex_natCard_of_torsion_card
#print axioms BirkarProblem6.StringTheory.levelFlex_concrete_card_nine
#print axioms BirkarProblem6.StringTheory.levelFlex_smooth_klt_coeff_interval
#print axioms BirkarProblem6.StringTheory.levelFlex_t_one_coeff_eq_one
#print axioms BirkarProblem6.StringTheory.levelFlexTargetC
#print axioms BirkarProblem6.StringTheory.levelFlexTargetGamma
#print axioms BirkarProblem6.StringTheory.levelFlexTargetSigma
#print axioms BirkarProblem6.StringTheory.levelFlexTargetC_pos
#print axioms BirkarProblem6.StringTheory.levelFlex_source_over_target_int
#print axioms BirkarProblem6.StringTheory.levelFlexTargetSigma_eval
#print axioms BirkarProblem6.StringTheory.levelFlexTargetSigma_natDegree_le
#print axioms BirkarProblem6.StringTheory.levelFlexTargetGamma_pos
#print axioms BirkarProblem6.StringTheory.levelFlex_nine_mem_gamma
#print axioms BirkarProblem6.StringTheory.levelFlex_coeff_mem_targetPhi
#print axioms BirkarProblem6.StringTheory.levelFlex_targetVolumePoly_consistency

-- StringTheory.WeierstrassJetWronskian
#print axioms BirkarProblem6.StringTheory.scaledSecondJetMatrix
#print axioms BirkarProblem6.StringTheory.det_scaledSecondJetMatrix
#print axioms BirkarProblem6.StringTheory.map_scaledSecondJetMatrix
#print axioms BirkarProblem6.StringTheory.det_scaledSecondJetMatrix_eq_psi_add_curve
#print axioms BirkarProblem6.StringTheory.det_scaledSecondJetMatrix_on_curve
#print axioms BirkarProblem6.StringTheory.span_det_scaledSecondJet_eq_span_psi_on_curve
#print axioms BirkarProblem6.StringTheory.det_scaledSecondJetMatrix_map_on_curve
#print axioms BirkarProblem6.StringTheory.jetTwo_concrete_flex_and_nonflex
#print axioms BirkarProblem6.StringTheory.jetTwo_concrete_principal_ideals_differ

-- StringTheory.WeierstrassPsiSeparable
#print axioms BirkarProblem6.StringTheory.cubicRightPoly
#print axioms BirkarProblem6.StringTheory.psiThreeExplicit
#print axioms BirkarProblem6.StringTheory.bezCubic
#print axioms BirkarProblem6.StringTheory.bezQuad
#print axioms BirkarProblem6.StringTheory.psi_eq_psiThreeExplicit
#print axioms BirkarProblem6.StringTheory.bezout_cubic_psiThree
#print axioms BirkarProblem6.StringTheory.derivative_psiThreeExplicit
#print axioms BirkarProblem6.StringTheory.derivative_short_psiThree
#print axioms BirkarProblem6.StringTheory.no_common_root_cubic_psiThree
#print axioms BirkarProblem6.StringTheory.y_ne_zero_of_flex_on_smooth_curve
#print axioms BirkarProblem6.StringTheory.isCoprime_psiThree_cubicRight_of_disc_ne_zero
#print axioms BirkarProblem6.StringTheory.isCoprime_psiThree_derivative
#print axioms BirkarProblem6.StringTheory.separable_short_psiThree
#print axioms BirkarProblem6.StringTheory.squarefree_short_psiThree
#print axioms BirkarProblem6.StringTheory.psiThree_bezout_certificate_example

-- StringTheory.WeierstrassJetCartierBridge
#print axioms BirkarProblem6.StringTheory.curveCoordRing
#print axioms BirkarProblem6.StringTheory.curveMk
#print axioms BirkarProblem6.StringTheory.curveX
#print axioms BirkarProblem6.StringTheory.curveY
#print axioms BirkarProblem6.StringTheory.curveMk_scalar
#print axioms BirkarProblem6.StringTheory.curveX_sq_relation
#print axioms BirkarProblem6.StringTheory.eval_psi_at_curveX_eq_flexSection
#print axioms BirkarProblem6.StringTheory.jetDeterminant_span_eq_flexSection
#print axioms BirkarProblem6.StringTheory.jetWronskian_matches_relativeCartier_flex

-- StringTheory.RelativePicLevelBridge
#print axioms BirkarProblem6.StringTheory.levelFlex_mulSurj_of_surjective_hom
#print axioms BirkarProblem6.StringTheory.levelFlex_relative_parameter_injective
#print axioms BirkarProblem6.StringTheory.levelFlex_seesaw_kernel_difference
#print axioms BirkarProblem6.StringTheory.levelFlex_seesaw_concrete_rationals

-- StringTheory.WeierstrassFlexPointSet
#print axioms BirkarProblem6.StringTheory.affineFlexPoints
#print axioms BirkarProblem6.StringTheory.y_ne_zero_mem_affineFlexPoints
#print axioms BirkarProblem6.StringTheory.negY_mem_affineFlexPoints
#print axioms BirkarProblem6.StringTheory.negY_fixed_point_free
#print axioms BirkarProblem6.StringTheory.ncard_affineFlexPoints
#print axioms BirkarProblem6.StringTheory.affineFlex_algebraicClosure_example

-- StringTheory.WeierstrassFlexSupportPoints
#print axioms BirkarProblem6.StringTheory.pointIdeal
#print axioms BirkarProblem6.StringTheory.XClass_eq_curveX_sub
#print axioms BirkarProblem6.StringTheory.YClass_eq_curveY_sub
#print axioms BirkarProblem6.StringTheory.evalAtPoint
#print axioms BirkarProblem6.StringTheory.evalAtPoint_surjective
#print axioms BirkarProblem6.StringTheory.pointIdeal_eq_ker_evalAtPoint
#print axioms BirkarProblem6.StringTheory.pointIdealAlgEquiv
#print axioms BirkarProblem6.StringTheory.evalAtPoint_eq
#print axioms BirkarProblem6.StringTheory.evalAtPoint_eq_zero_of_mem
#print axioms BirkarProblem6.StringTheory.evalAtPoint_algebraMap
#print axioms BirkarProblem6.StringTheory.pointIdeal_isMaximal
#print axioms BirkarProblem6.StringTheory.flexSection_mem_pointIdeal
#print axioms BirkarProblem6.StringTheory.pointIdeal_injOn_affineFlexPoints
#print axioms BirkarProblem6.StringTheory.ncard_maximal_ideals_support_eq_eight
#print axioms BirkarProblem6.StringTheory.support_maximal_ideals_algebraicClosure_example

-- StringTheory.WeierstrassFlexReducedQuotient
#print axioms BirkarProblem6.StringTheory.isReduced_of_distinct_maximal_finrank
#print axioms BirkarProblem6.StringTheory.isReduced_affineFlexQuotient_smooth
#print axioms BirkarProblem6.StringTheory.isReduced_affineFlexQuotient_algebraicClosure_example

-- Vendor.OpenAILocalMultiplier (openai/math port, Apache-2.0)
#print axioms OAI.CartierSections.LocalMultiplier.exists_unit_quotient_of_span_eq
#print axioms OAI.CartierSections.LocalMultiplier.rounding_criterion
#print axioms OAI.CartierSections.LocalMultiplier.mem_admittingExponents_iff
#print axioms OAI.CartierSections.LocalMultiplier.admittingExponents_convex
#print axioms OAI.CartierSections.LocalMultiplier.admittingExponents_nonempty_iff
#print axioms OAI.CartierSections.LocalMultiplier.admittingExponents_relativelyOpen
#print axioms OAI.CartierSections.LocalMultiplier.admittingExponents_contractible
#print axioms OAI.CartierSections.LocalMultiplier.exists_eq_top_of_iSup_eq_top

-- StringTheory.WeierstrassFlexProjectiveReduced
#print axioms BirkarProblem6.StringTheory.affineFlexQZ_isReduced
#print axioms BirkarProblem6.StringTheory.affineFlexQZ_prod_k_isReduced
#print axioms BirkarProblem6.StringTheory.projectiveFlex_globalSections_isReduced
#print axioms BirkarProblem6.StringTheory.projectiveFlex_smooth_reduced_rank_nine_and_support
#print axioms BirkarProblem6.StringTheory.projectiveFlex_reduced_algebraicClosure_example

-- Vendor.OAI Seesaw closure (openai/math port, Apache-2.0)
#print axioms OAI.AlgebraicGeometry.Quotients.FiniteDescent.Seesaw.Construction.SeesawDescent.trivial
#print axioms OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenCounit.Construction.OpenCounitDescent.structure_counit
#print axioms OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenCounit.Construction.OpenCounitDescent.trivial_counit
#print axioms OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenCounit.Construction.OpenCounitDescent.counit_square
#print axioms OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenCounit.Construction.OpenCounitDescent.restricted_counit
#print axioms OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenCounit.Construction.OpenCounitDescent.counit
#print axioms OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenModule.Construction.OpenModuleBaseChange.moduleOpenBaseChangeIso_hom_app
#print axioms OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenPullbackIs.Construction.OpenPullbackSquare.openBaseChangeMap_app
#print axioms OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenPullbackIs.Construction.OpenPullbackSquare.restrict_map_app
#print axioms OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenPullbackIs.Construction.OpenPullbackSquare.restrictedUnit_isIso
#print axioms OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenPullbackIs.Construction.OpenPullbackSquare.openBaseChangeMap_isIso
#print axioms OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenPullbackIs.Construction.OpenPullbackSquare.rightMate
#print axioms OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenPullbackIs.Construction.OpenPullbackSquare.map_app
#print axioms OAI.AlgebraicGeometry.Quotients.FiniteDescent.OpenPullbackIs.Construction.OpenPullbackSquare.unit_square
#print axioms OAI.AlgebraicGeometry.Quotients.FiniteDescent.PullbackSectionRestrict.Construction.PullbackSectionCoefficients.restrict
#print axioms OAI.AlgebraicGeometry.Quotients.FiniteDescent.PullbackSectionRestrict.Construction.PullbackSectionCoefficients.naturality
#print axioms OAI.AlgebraicGeometry.Quotients.FiniteDescent.StructurePullback.Construction.StructurePullbackValues.apply
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.LineBundles.sectionNonvanishing_of_isIso
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles.LineBundle.trivial_isAmple
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles.LineBundle.pullbackClass_trivial
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles.LineBundle.pullbackClass_id
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles.LineBundle.pullbackClass_comp
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.Powers.structureModule_isTensorPower
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles.LineBundle.tensorPower_isTensorPower
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.ModuleIsomorphisms.moduleMap_isIso_of_locally
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.ModuleIsomorphisms.moduleMap_isIso_iff_locally
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.Nonvanishing.isIso_restrict_map_iff
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.Nonvanishing.sectionNonvanishing_le_tensorPowerSection
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.Nonvanishing.sectionNonvanishing_pullback
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.Powers.isTensorPower_one
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.Powers.IsTensorPower.unique
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.Powers.IsTensorPower.restrict
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.Powers.IsTensorPower.pullback_of_isOpenImmersion
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.PowerSheaf.tensorPowerModule_isTensorPower
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.PowerSheaf.tensorPowerHomEquiv_postcomp
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.Maps.tensorPowerMap_id
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.RestrictionMaps.tensorPowerRestrictIso_naturality

-- Vendor/OAI IdealCoefficientBaseChange bundle (openai/math commit 25d68c07, Apache-2.0)
-- OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientBaseChange (bundle main root module)
#print axioms OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientBaseChange.affineIdealCoefficient_baseChange
-- OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.IdealFunctoriality
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.IdealFunctoriality.affine_kernel_ideal
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.IdealFunctoriality.affine_subscheme_kernel
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.IdealFunctoriality.affine_ideal_map
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.IdealFunctoriality.affine_ideal_comap
-- OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families.FlatClosedFamily.proper
-- OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.BaseChange
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.BaseChange.closedFamilyBaseChange_isPullback
-- OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.Transport
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.Transport.closedFamilyTransport_isPullback
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families.FlatClosedFamily.ext
-- OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations.ProjectivePresentation.proper
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations.QuasiProjectivePresentation.separated
-- OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientTests
#print axioms OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientTests.affineIdealCoefficient_unique
#print axioms OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientTests.affineIdealCoefficient_test
#print axioms OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.IdealCoefficientTests.affineIdealCoefficient_of_tests
-- OAI.AlgebraicGeometry.HilbertScheme.Presentations.Closed.ImmersionIdealEmbedding
#print axioms OAI.AlgebraicGeometry.HilbertScheme.Presentations.Closed.ImmersionIdealEmbedding.ideal_comap_map_closed
#print axioms OAI.AlgebraicGeometry.HilbertScheme.Presentations.Closed.ImmersionIdealEmbedding.ideal_map_closed_injective
#print axioms OAI.AlgebraicGeometry.HilbertScheme.Presentations.Closed.ImmersionIdealEmbedding.ideal_map_comap_closed
#print axioms OAI.AlgebraicGeometry.HilbertScheme.Presentations.Closed.ImmersionIdealEmbedding.ideal_map_closed_range
-- OAI.AlgebraicGeometry.HilbertScheme.Presentations.Ideal.PullbackVanishing
#print axioms OAI.AlgebraicGeometry.HilbertScheme.Presentations.Ideal.PullbackVanishing.ideal_comap_iso_eq_bot_iff
#print axioms OAI.AlgebraicGeometry.HilbertScheme.Presentations.Ideal.PullbackVanishing.pullback_ideal_vanishing_comp
-- OAI.AlgebraicGeometry.HilbertScheme.Presentations.KernelFlatBaseChange
#print axioms OAI.AlgebraicGeometry.HilbertScheme.Presentations.KernelFlatBaseChange.toImage_schemeTheoreticallyDominant
#print axioms OAI.AlgebraicGeometry.HilbertScheme.Presentations.KernelFlatBaseChange.kernel_flat_baseChange
#print axioms OAI.AlgebraicGeometry.HilbertScheme.Presentations.KernelFlatBaseChange.ideal_vanishing_flat_baseChange
-- OAI.AlgebraicGeometry.HilbertScheme.Presentations.SpectrumIdealCoordinates
#print axioms OAI.AlgebraicGeometry.HilbertScheme.Presentations.SpectrumIdealCoordinates.spectrumIdealCoordinates_map
#print axioms OAI.AlgebraicGeometry.HilbertScheme.Presentations.SpectrumIdealCoordinates.spectrumIdealCoordinates_comap
#print axioms OAI.AlgebraicGeometry.HilbertScheme.Presentations.SpectrumIdealCoordinates.spectrumIdealCoordinates_kernel

-- StringTheory.WeierstrassTangentContact
#print axioms BirkarProblem6.StringTheory.tangentThirdX
#print axioms BirkarProblem6.StringTheory.tangentLinePoly
#print axioms BirkarProblem6.StringTheory.tangent_line_sq_sub_cubic_decomp
#print axioms BirkarProblem6.StringTheory.tangent_line_sq_sub_cubic_factor
#print axioms BirkarProblem6.StringTheory.four_y_sq_tangentThirdX_sub_x_add_psi
#print axioms BirkarProblem6.StringTheory.tangentThirdX_eq_x_iff_psi
#print axioms BirkarProblem6.StringTheory.flex_tangent_residual_eq_cube
#print axioms BirkarProblem6.StringTheory.nonflex_tangent_contact_order_two
#print axioms BirkarProblem6.StringTheory.tangent_contact_concrete_flex_and_nonflex

-- StringTheory.WeierstrassLineContact
#print axioms BirkarProblem6.StringTheory.lineSectionPoly
#print axioms BirkarProblem6.StringTheory.hornerQuadPoly
#print axioms BirkarProblem6.StringTheory.line_horner_factor
#print axioms BirkarProblem6.StringTheory.hornerQuadPoly_eval_x
#print axioms BirkarProblem6.StringTheory.line_section_eval_at_point
#print axioms BirkarProblem6.StringTheory.line_section_factor_through
#print axioms BirkarProblem6.StringTheory.hornerQuadPoly_eval_x_through
#print axioms BirkarProblem6.StringTheory.line_section_sq_dvd_iff_slope
#print axioms BirkarProblem6.StringTheory.line_orders_zero_one_tangent
#print axioms BirkarProblem6.StringTheory.flex_line_orders_zero_one_three
#print axioms BirkarProblem6.StringTheory.nonflex_line_orders_zero_one_two

-- Core.WeierstrassSectionDiscriminantRule  (the section–discriminant rule `kσ + p π^*Δ`)
#print axioms BirkarProblem6.Core.weierstrassSectionDiscriminantRule
#print axioms BirkarProblem6.Core.weierstrassSectionDiscriminantRule_assign
#print axioms BirkarProblem6.Core.weierstrassSectionDiscriminantRule_toSMM
#print axioms BirkarProblem6.Core.p_mul_weierstrassDiscriminant_mem_maxMinorIdeal
#print axioms BirkarProblem6.Core.sectionRule_ample_iff

-- Rules.WeierstrassDiscriminantRuleScheme  (scheme-level universal discriminant rule)
#print axioms BirkarProblem6.Rules.weierstrassDiscriminantRuleScheme
#print axioms BirkarProblem6.Rules.weierstrassDiscriminantRuleScheme_toNatTrans
#print axioms BirkarProblem6.Rules.weierstrassDiscriminantRuleScheme_assign
#print axioms BirkarProblem6.Rules.weierstrassDiscriminantRuleScheme_baseChange

-- Rules.WeierstrassInfinitySectionDivisor  (the zero section σ as a Cartier divisor)
#print axioms BirkarProblem6.Rules.weierstrassInfinitySection_isClosedImmersion
#print axioms BirkarProblem6.Rules.weierstrassInfinitySection_isRelativeEffectiveCartier
#print axioms BirkarProblem6.Rules.weierstrassInfinitySectionDivisorObj

-- Rules.WeierstrassInfinitySectionRule  (scheme-level zero-section rule)
#print axioms BirkarProblem6.Rules.weierstrassInfinitySectionRule
#print axioms BirkarProblem6.Rules.weierstrassInfinitySectionRule_toNatTrans

-- Rules.WeierstrassSectionDiscriminantRuleScheme  (weighted zero-section rule, `k σ`)
#print axioms BirkarProblem6.Rules.weierstrassWeightedSectionRule
#print axioms BirkarProblem6.Rules.weierstrassWeightedSectionRule_toNatTrans

-- StringTheory.WeierstrassDemarking  (de-marking `(1, b)`-polarised Weierstrass CY3)
#print axioms BirkarProblem6.StringTheory.DemarkingInput
#print axioms BirkarProblem6.StringTheory.demarking_inter_add_left
#print axioms BirkarProblem6.StringTheory.demarking_inter_zsmul_left
#print axioms BirkarProblem6.StringTheory.inter_polarized_eq_one
#print axioms BirkarProblem6.StringTheory.inter_decomp_eq
#print axioms BirkarProblem6.StringTheory.demarking_intersection_chain
#print axioms BirkarProblem6.StringTheory.demarking_curve_contradiction
#print axioms BirkarProblem6.StringTheory.curve_pullback_is_point
#print axioms BirkarProblem6.StringTheory.fibre_compat_of_preimage_eq
#print axioms BirkarProblem6.StringTheory.exists_comp_of_fibre_compat
#print axioms BirkarProblem6.StringTheory.isSection_comp_of_injective
#print axioms BirkarProblem6.StringTheory.eq_of_le_of_isSection
#print axioms BirkarProblem6.StringTheory.A_eq_Dnef_add
#print axioms BirkarProblem6.StringTheory.exists_preimage_eq_of_fibre
#print axioms BirkarProblem6.StringTheory.h0_smul_sigma_eq_one
#print axioms BirkarProblem6.StringTheory.section_unique_of_h0
#print axioms BirkarProblem6.StringTheory.weierstrass_cy3_demarking
#print axioms BirkarProblem6.StringTheory.weierstrass_cy3_reconstruct_sigma

-- Rules.WeierstrassInfinitySectionChartInput  (chart-level rank-one for the zero section)
#print axioms BirkarProblem6.Rules.ChartSectionInput
#print axioms BirkarProblem6.Rules.chartSectionInput_of_std

-- Rules.WeierstrassInfinitySectionCartier  (chart zero section = relative effective Cartier)
#print axioms BirkarProblem6.Rules.infinitySmoothSection_isClosedImmersion
#print axioms BirkarProblem6.Rules.infinitySmoothSection_isRelativeEffectiveCartier
#print axioms BirkarProblem6.Rules.weierstrassChartSectionDivisorObj
#print axioms BirkarProblem6.Rules.weierstrassChartSectionDivisorObjUniv
#print axioms BirkarProblem6.Rules.weierstrassChartSectionRule
#print axioms BirkarProblem6.Rules.weierstrassChartSectionRule_toNatTrans

-- Core.WeierstrassPriceExample  (worked example y^2 = x^3 + 5 and threshold arithmetic)
#print axioms BirkarProblem6.Core.weierstrassDiscriminant_zero_five
#print axioms BirkarProblem6.Core.weierstrassDiscriminant_zero_five_factor_odd
#print axioms BirkarProblem6.Core.sylvesterZeroFiveM_eq_sylvesterCubic
#print axioms BirkarProblem6.Core.det_sylvesterCubic_zero_five
#print axioms BirkarProblem6.Core.maxMinorIdeal_sylvesterCubic_zero_five_int
#print axioms BirkarProblem6.Core.sylvesterCubic_zero_five_entryIdeal_eq_top
#print axioms BirkarProblem6.Core.sylvesterCubic_zero_five_entryIdeal_eq_span_one
#print axioms BirkarProblem6.Core.sylvesterCubic_zero_five_entryIdeal_eq_one
#print axioms BirkarProblem6.Core.sylvesterCubic_zero_five_entries_gcd
#print axioms BirkarProblem6.Core.maxMinorIdeal_sylvesterCubic_zero_five_rat
#print axioms BirkarProblem6.Core.sylvesterZeroFiveU_isUnit_det
#print axioms BirkarProblem6.Core.sylvesterZeroFiveU_det_pm
#print axioms BirkarProblem6.Core.sylvesterZeroFiveV_isUnit_det
#print axioms BirkarProblem6.Core.sylvesterZeroFiveV_det_pm
#print axioms BirkarProblem6.Core.sylvesterZeroFive_U_mul_Uinv
#print axioms BirkarProblem6.Core.sylvesterZeroFive_V_mul_Vinv
#print axioms BirkarProblem6.Core.sylvesterZeroFive_mulM
#print axioms BirkarProblem6.Core.sylvesterZeroFive_P_mul_V
#print axioms BirkarProblem6.Core.sylvesterCubic_zero_five_snF
#print axioms BirkarProblem6.Core.sylvesterCubic_zero_five_snF_explicit
#print axioms BirkarProblem6.Core.sylvesterCubic_zero_five_snF_det
#print axioms BirkarProblem6.Core.maxMinorIdeal_sylvesterZeroFive_snfDiag
#print axioms BirkarProblem6.Core.smithDiagZeroFive_prod
#print axioms BirkarProblem6.Core.smithDiagZeroFive_dvd_chain
#print axioms BirkarProblem6.Core.smithDiagZeroFive_dvd_three_iff
#print axioms BirkarProblem6.Core.smithDiagZeroFive_dvd_five_iff
#print axioms BirkarProblem6.Core.factorization_675_prime_data
#print axioms BirkarProblem6.Core.pow_dvd_675_exact
#print axioms BirkarProblem6.Core.factorization_1_prime_data
#print axioms BirkarProblem6.Core.factorization_3_prime_data
#print axioms BirkarProblem6.Core.factorization_15_prime_data
#print axioms BirkarProblem6.Core.smithDiagZeroFive_prime_exponents
#print axioms BirkarProblem6.Core.weierstrassVolCoeff3
#print axioms BirkarProblem6.Core.weierstrassVolCoeff_three_pos
#print axioms BirkarProblem6.Core.weierstrassVolCoeff_three_pos_of_ample
#print axioms BirkarProblem6.Core.weierstrassVolCoeff_three_pos_of_div
#print axioms BirkarProblem6.Core.mul_denom_lt_iff_div_lt
#print axioms BirkarProblem6.Core.threshold_lt_of_pos
#print axioms BirkarProblem6.Core.exists_pos_consistent_threshold
#print axioms BirkarProblem6.Core.threshold_q5_lt_of_pos
#print axioms BirkarProblem6.Core.threshold_q5_consistent
#print axioms BirkarProblem6.Core.weierstrassVolCoeff_three_quarter
#print axioms BirkarProblem6.Core.weierstrass_cy3_P2_quarter_volume

-- Rules.WeierstrassInfinitySectionPullback  (chart pullback of the zero-section ideal module)
#print axioms BirkarProblem6.Rules.infinitySection_isAffineHom
#print axioms BirkarProblem6.Rules.infinitySection_chart_isPullback
#print axioms BirkarProblem6.Rules.infinitySection_chart_pullback_idealModule_iso
#print axioms BirkarProblem6.Rules.infinitySection_isLocallyRankOneAt_of_mem_chartRange

-- Rules.WeierstrassInfinitySectionRankOne  (zero-section ideal module is locally rank one)
#print axioms BirkarProblem6.Rules.infinitySection_idealModule_isLocallyRankOne
#print axioms BirkarProblem6.Rules.infinitySectionCartierInput_of_std

-- Rules.CartierDivisorSum  (sums of principal monic relative effective Cartier divisors)
#print axioms BirkarProblem6.Rules.isSMulRegular_mul
#print axioms BirkarProblem6.Rules.monicPolyCartierDivisorObj_mul
#print axioms BirkarProblem6.Rules.monicPolyCartierDivisorObj_one

-- Rules.WeierstrassSectionRuleOfStd  (section rules with InfinitySectionCartierInput discharged)
#print axioms BirkarProblem6.Rules.weierstrassInfinitySectionRuleOfStd
#print axioms BirkarProblem6.Rules.weierstrassWeightedSectionRuleOfStd
#print axioms BirkarProblem6.Rules.weierstrassInfinitySectionRuleOfStd_toNatTrans
#print axioms BirkarProblem6.Rules.weierstrassWeightedSectionRuleOfStd_toNatTrans

-- Rules.CartierZeroDivisorSum  (sums of relative effective Cartier divisors)
#print axioms BirkarProblem6.Rules.idealModule_ker_mul_subschemeι_isLocallyRankOne
#print axioms BirkarProblem6.Rules.isRelativeEffectiveCartier_ker_mul
#print axioms BirkarProblem6.Rules.kerMulI_isLocallyRankOne

-- Rules.WeierstrassSectionDiscriminantRuleFull  (k sigma + p pi^* Delta, scheme level)
#print axioms BirkarProblem6.Rules.weierstrassCoeffStructure
#print axioms BirkarProblem6.Rules.SecDiscPair
#print axioms BirkarProblem6.Rules.SecDiscPairIso
#print axioms BirkarProblem6.Rules.weierstrassSectionDiscriminantRuleFull
#print axioms BirkarProblem6.Rules.weierstrassSectionDiscriminantRuleFull_toNatTrans

-- StringTheory.WeierstrassBridge  (Sylvester presentation: SNF, price comparison, klt threshold)
#print axioms BirkarProblem6.StringTheory.sylvesterCubic_submatrix_id_det
#print axioms BirkarProblem6.StringTheory.weierstrass_sylvester_height_nonneg
#print axioms BirkarProblem6.StringTheory.weierstrass_snf_simultaneous_comparison

-- Rules.WeierstrassUnconditional  (layer 2 with the Aglib input discharged)
#print axioms BirkarProblem6.Rules.smoothRelativeDivisorIdeal
#print axioms BirkarProblem6.Rules.infinitySectionCartierInput
#print axioms BirkarProblem6.Rules.infinitySection_idealModule_isLocallyRankOneNoInput
#print axioms BirkarProblem6.Rules.infinitySmoothSection_isRelativeEffectiveCartierNoInput
#print axioms BirkarProblem6.Rules.weierstrassInfinitySectionRuleNoInput
#print axioms BirkarProblem6.Rules.weierstrassWeightedSectionRuleNoInput
#print axioms BirkarProblem6.Rules.weierstrassChartSectionRuleNoInput
#print axioms BirkarProblem6.Rules.weierstrassSectionDiscriminantRuleFullNoInput
#print axioms BirkarProblem6.Rules.weierstrassInfinitySectionRuleNoInput_toNatTrans
#print axioms BirkarProblem6.Rules.weierstrassSectionDiscriminantRuleFullNoInput_toNatTrans

#print axioms BirkarProblem6.Rules.isEffectiveCartier_ker_mul

#print axioms BirkarProblem6.StringTheory.weierstrass_total_mult_le

#print axioms BirkarProblem6.Rules.isSMulRegular_pow
#print axioms BirkarProblem6.Rules.monicPolyCartierDivisorObj_pow

-- StringTheory.WeierstrassDemarkingCore
#print axioms BirkarProblem6.StringTheory.DemarkingCore
#print axioms BirkarProblem6.StringTheory.demarkingCore_surj
#print axioms BirkarProblem6.StringTheory.demarkingCore_surj_second
#print axioms BirkarProblem6.StringTheory.demarkingCore_not_isCurveB_image
#print axioms BirkarProblem6.StringTheory.demarkingCore_image_eq_singleton
#print axioms BirkarProblem6.StringTheory.demarkingCore_exists_beta
#print axioms BirkarProblem6.StringTheory.demarkingCore_bijective_of_comp
#print axioms BirkarProblem6.StringTheory.demarkingCore_h0_smul_eq_one
#print axioms BirkarProblem6.StringTheory.demarkingCore_sigma_prime_subset
#print axioms BirkarProblem6.StringTheory.demarkingCore_isCurveX_preimage
#print axioms BirkarProblem6.StringTheory.DemarkingCore.toDemarkingInput
#print axioms BirkarProblem6.StringTheory.DemarkingCore.ofDemarkingInput
#print axioms BirkarProblem6.StringTheory.weierstrass_cy3_demarking_core
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassPushTwist_neg
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassPushCechH0_right_subsingleton
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassCechZeroEquivField
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassPushCechH0EquivField
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassPushCechH0_finrank_one
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassSigmaH0_eq_one
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassPushSheafH0Dim_eq_one
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassSigmaH0_eq_pushSheafH0Dim
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassSigmaH0_zero
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassSigmaH0_smul_sigmaD
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassSigmaH0_hLES
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassSigmaH0_pos
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassSigmaH0_hlinSys_unique
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrass_hsupp_sigmaD
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrass_hsupp_smul
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassNSPairing
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassNSPairing_apply
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassNSPairing_isSymm
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassNSPairing_nondegenerate
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrass_I_sigF
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrass_I_kBF
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrass_hnef_zero_le
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrass_hb
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassLinearlyEquivalent_iff_numerical
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassSectionFibreFacts
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrass_hF_curve
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrass_hcurve_antisym
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrass_himage_point_self
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.secLocalDivUPow_ker_eq_sigma_ker_pow
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.secLocalDivUPow_ker_eq_divU_ker_pow
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.WeierstrassCY3DemarkingResidual2.toDemarkingCore
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrass_cy3_demarking_of_residual2
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassCY3DemarkingResidual2Self
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassDemarkingCoreFull
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassDemarkingCoreFull_h0_eq
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrass_cy3_demarking_self
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassPushSummand
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassPushSheaf
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassPushSheafH0
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassPushSheaf_twist_subsingleton
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassPushSummand_some_subsingleton
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassPushSheafH0_zero_summand
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassPushSheafH0_equiv_product
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassPushSheafH0Collapse
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassPushSheafH0EquivZero
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassPushSummand_none_finrank
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassPushSheafH0_eq_one
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassPushSheafH0_eq_sum
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassSigmaH0_eq_pushSheafH0
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassPushSheafH0_eq_pushSheafH0Dim
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassPushSheafH0EquivSections
#print axioms BirkarProblem6.StringTheory.demarkingInput_sigma_eq
#print axioms BirkarProblem6.StringTheory.demarkingInput_sigma_ne_impossible
#print axioms BirkarProblem6.StringTheory.mulPairing
#print axioms BirkarProblem6.StringTheory.mulPairing_apply
#print axioms BirkarProblem6.StringTheory.prodFst_surjective
#print axioms BirkarProblem6.StringTheory.isSection_prod_fst
#print axioms BirkarProblem6.StringTheory.isSection_prod_snd
#print axioms BirkarProblem6.StringTheory.image_preimage_fst
#print axioms BirkarProblem6.StringTheory.image_preimage_snd
#print axioms BirkarProblem6.StringTheory.isCurveBTwoPoints
#print axioms BirkarProblem6.StringTheory.isCurveXFstFibres
#print axioms BirkarProblem6.StringTheory.not_isCurveBTwoPoints_singleton
#print axioms BirkarProblem6.StringTheory.hdeg_fst_singleton
#print axioms BirkarProblem6.StringTheory.himage_point_fst
#print axioms BirkarProblem6.StringTheory.hcurve_antisym_fstFibres
#print axioms BirkarProblem6.StringTheory.demarkingInputModel
#print axioms BirkarProblem6.StringTheory.demarkingInputModel_nonempty
#print axioms BirkarProblem6.StringTheory.demarkingCoreModel
#print axioms BirkarProblem6.StringTheory.demarkingCoreModel_nonempty
#print axioms BirkarProblem6.StringTheory.demarkingInputModel_demarking
#print axioms BirkarProblem6.StringTheory.demarkingCore_minimal_hb
#print axioms BirkarProblem6.StringTheory.demarkingCore_minimal_hA
#print axioms BirkarProblem6.StringTheory.demarkingCore_minimal_hA_prime
#print axioms BirkarProblem6.StringTheory.demarkingCore_minimal_hDnef_def
#print axioms BirkarProblem6.StringTheory.demarkingCore_minimal_hsigF
#print axioms BirkarProblem6.StringTheory.demarkingCore_minimal_hkBF_prime
#print axioms BirkarProblem6.StringTheory.demarkingCore_minimal_hnef
#print axioms BirkarProblem6.StringTheory.demarkingCore_minimal_hproj
#print axioms BirkarProblem6.StringTheory.demarkingCore_minimal_hdeg
#print axioms BirkarProblem6.StringTheory.demarkingCore_minimal_hF_curve
#print axioms BirkarProblem6.StringTheory.demarkingCore_minimal_hcurve_antisym
#print axioms BirkarProblem6.StringTheory.demarkingCore_minimal_himage_point
#print axioms BirkarProblem6.StringTheory.demarkingCore_minimal_hsec
#print axioms BirkarProblem6.StringTheory.demarkingCore_minimal_hsec_prime
#print axioms BirkarProblem6.StringTheory.demarkingCore_minimal_h0_zero
#print axioms BirkarProblem6.StringTheory.demarkingCore_minimal_hLES
#print axioms BirkarProblem6.StringTheory.demarkingCore_minimal_h0w_vanish
#print axioms BirkarProblem6.StringTheory.demarkingCore_minimal_h0_pos
#print axioms BirkarProblem6.StringTheory.demarkingCore_minimal_hlinSys_unique
#print axioms BirkarProblem6.StringTheory.demarkingCore_minimal_hsupp_smul
#print axioms BirkarProblem6.StringTheory.demarkingCore_minimal_hsupp_sigma_d
#print axioms BirkarProblem6.StringTheory.demarkingCore_minimal_hsecond



-- Rules.CartierZeroDivisorSum (flatness of the sum and unconditional relative sum)
#print axioms BirkarProblem6.Rules.flat_ker_mul_subschemeι_comp
#print axioms BirkarProblem6.Rules.isRelativeEffectiveCartier_ker_mul'
#print axioms BirkarProblem6.Rules.CartierSumFlat.flat_quotient_smul
#print axioms BirkarProblem6.Rules.CartierSumFlat.flat_subschemeι_comp_of_forall_exists
#print axioms BirkarProblem6.Rules.CartierSumFlat.ker_ideal_exists_span_singleton_le

-- StringTheory.WeierstrassDivisionPoly
#print axioms BirkarProblem6.StringTheory.psiThree
#print axioms BirkarProblem6.StringTheory.psiFourBody
#print axioms BirkarProblem6.StringTheory.psiFive
#print axioms BirkarProblem6.StringTheory.psiThree_eq_psiThreeExplicit
#print axioms BirkarProblem6.StringTheory.disc4
#print axioms BirkarProblem6.StringTheory.disc4_psiThree
#print axioms BirkarProblem6.StringTheory.resultant_chain_step
#print axioms BirkarProblem6.StringTheory.psiThree_eq_explicit
#print axioms BirkarProblem6.StringTheory.derivative_psiThree_eq
#print axioms BirkarProblem6.StringTheory.natDegree_psiThree
#print axioms BirkarProblem6.StringTheory.leadingCoeff_psiThree
#print axioms BirkarProblem6.StringTheory.psiFive_eq_explicit
#print axioms BirkarProblem6.StringTheory.derivative_psiFive_eq
#print axioms BirkarProblem6.StringTheory.natDegree_psiFive
#print axioms BirkarProblem6.StringTheory.leadingCoeff_psiFive
#print axioms BirkarProblem6.StringTheory.resultant_psiThree_mv
#print axioms BirkarProblem6.StringTheory.discr_psiThree_mv
#print axioms BirkarProblem6.StringTheory.resultant_psiThree_eq_three_mul_discr_mv
#print axioms BirkarProblem6.StringTheory.resultant_psiThree_int
#print axioms BirkarProblem6.StringTheory.discr_psiThree_int
#print axioms BirkarProblem6.StringTheory.resultant_psiThree_eq_three_mul_discr_int
#print axioms BirkarProblem6.StringTheory.discr_psiThree_zero_one
#print axioms BirkarProblem6.StringTheory.discr_psiThree_zero_one_eq
#print axioms BirkarProblem6.StringTheory.discr_psiThree_zero_five
#print axioms BirkarProblem6.StringTheory.discr_psiThree_zero_five_eq
#print axioms BirkarProblem6.StringTheory.psiThreeCoeffIdeal_eq
#print axioms BirkarProblem6.StringTheory.psiThreeCoeffRow
#print axioms BirkarProblem6.StringTheory.maxMinorIdeal_psiThreeCoeffRow
#print axioms BirkarProblem6.StringTheory.psiThreeCoeffIdealZ_one_not_mem
#print axioms BirkarProblem6.StringTheory.psiThreeCoeffIdealZ_not_top
#print axioms BirkarProblem6.StringTheory.psiThreeCoeffIdealZ_not_bot
#print axioms BirkarProblem6.StringTheory.psiThreeCoeffIdealZ_not_principal
#print axioms BirkarProblem6.StringTheory.maxMinorIdeal_psiThreeCoeffRow_not_principal
#print axioms BirkarProblem6.StringTheory.multMatrixD3
#print axioms BirkarProblem6.StringTheory.det_multMatrixD3
#print axioms BirkarProblem6.StringTheory.maxMinorIdeal_multMatrixD3
#print axioms BirkarProblem6.StringTheory.maxMinorIdeal_multMatrixD3_eq_span_one
#print axioms BirkarProblem6.StringTheory.multMatrixD2
#print axioms BirkarProblem6.StringTheory.minor_multMatrixD2_eq_one
#print axioms BirkarProblem6.StringTheory.maxMinorIdeal_multMatrixD2
#print axioms BirkarProblem6.StringTheory.multMatrixD1
#print axioms BirkarProblem6.StringTheory.maxMinorIdeal_multMatrixD1
#print axioms BirkarProblem6.StringTheory.weierstrassDiscriminant_zero_f
#print axioms BirkarProblem6.StringTheory.monomial_slice_identity
#print axioms BirkarProblem6.StringTheory.monomial_disc_slice_identity
#print axioms BirkarProblem6.StringTheory.iiStarTwoVarG
#print axioms BirkarProblem6.StringTheory.iiStarTwoVarG_slice
#print axioms BirkarProblem6.StringTheory.weierstrass_rfold_IIstar_slice
#print axioms BirkarProblem6.StringTheory.weierstrassVolCoeff_three_eq_quad
#print axioms BirkarProblem6.StringTheory.nine_mul_weierstrassVolCoeff_three
#print axioms BirkarProblem6.StringTheory.nine_sub_three_twentyfour_mul_weierstrassVolCoeff_pos
#print axioms BirkarProblem6.StringTheory.nine_mul_weierstrassVolCoeff_three_pos
#print axioms BirkarProblem6.StringTheory.nine_mul_weierstrassVolCoeff_three_quarter

-- StringTheory.WeierstrassDemarkingDischarge
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_hb
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_hA
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_hA'
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_hDnef_def
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_hsigF
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_hkBF'
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_hnef
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_hproj
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_hdeg
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_hF_curve
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_hcurve_antisym
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_himage_point
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_hsec
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_hsec'
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_h0_zero
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_hLES
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_h0ω_vanish
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_h0_pos
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_hlinSys_unique
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_hsupp_smul
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_hsupp_sigmaD
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_hsecond
#print axioms BirkarProblem6.StringTheory.demarkingDischargeCore
#print axioms BirkarProblem6.StringTheory.demarkingDischargeInput
#print axioms BirkarProblem6.StringTheory.weierstrass_cy3_demarking_discharge
#print axioms BirkarProblem6.StringTheory.demarkingDischargeCoreComplex
#print axioms BirkarProblem6.StringTheory.demarkingDischargeCore_nonempty
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_h0_nonconstant
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_linEq_nontrivial
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_linEq_h0_eq
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_I_symm
#print axioms BirkarProblem6.StringTheory.demarkingDischarge_sig_self

-- Ports.Adjunction (canonical adjunction for smooth effective Cartier divisors)
#print axioms BirkarProblem6.Ports.canonicalModule_isLocallyRankOne
#print axioms BirkarProblem6.Ports.cartierTensorSection_mono_of_isLocallyRankOne
#print axioms BirkarProblem6.Ports.nonempty_pullback_dualIdeal_tensor_canonical_iso
#print axioms BirkarProblem6.Ports.nonempty_pullback_canonical_twist_iso
#print axioms BirkarProblem6.Ports.nonempty_pullbackTensor_canonical_twist_iso
#print axioms BirkarProblem6.Ports.nonempty_pullback_canonical_twist_iso_of_isEffectiveCartier

-- StringTheory.WeierstrassRelativeStructure (relative adjunction, 3 sigma divisor, K=0 on smooth infinity chart)
#print axioms BirkarProblem6.StringTheory.classOf_eq_zero_of_iso_unit
#print axioms BirkarProblem6.StringTheory.moduleExteriorPowerZeroAffineIso
#print axioms BirkarProblem6.StringTheory.section_normal_iso_canonical_of_pullback_omega_unit
#print axioms BirkarProblem6.StringTheory.sectionAdjunction_classOf_pullback_add_canonical
#print axioms BirkarProblem6.StringTheory.weierstrassSmoothChartW
#print axioms BirkarProblem6.StringTheory.weierstrassSmoothChartMap
#print axioms BirkarProblem6.StringTheory.smoothChart_omegaFreeIsoSpec
#print axioms BirkarProblem6.StringTheory.smoothChart_omega_iso_unit
#print axioms BirkarProblem6.StringTheory.smoothChart_relativeCanonical_classOf_eq_zero
#print axioms BirkarProblem6.StringTheory.infinitySmoothSection_divisorLineBundle
#print axioms BirkarProblem6.StringTheory.infinitySmoothSection_normalLineBundle
#print axioms BirkarProblem6.StringTheory.infinitySmoothSection_normal_nonempty_iso_canonical
#print axioms BirkarProblem6.StringTheory.infinitySmoothSection_normal_iso_unit
#print axioms BirkarProblem6.StringTheory.infinitySmoothSection_normal_classOf_eq_zero
#print axioms BirkarProblem6.StringTheory.chartU
#print axioms BirkarProblem6.StringTheory.chartV
#print axioms BirkarProblem6.StringTheory.infinitySmoothRing_relation
#print axioms BirkarProblem6.StringTheory.infinitySmoothEval_ker
#print axioms BirkarProblem6.StringTheory.shortCurveChartFactor
#print axioms BirkarProblem6.StringTheory.shortCurve_chartV_mul_factor
#print axioms BirkarProblem6.StringTheory.shortCurve_jacobian_isUnit
#print axioms BirkarProblem6.StringTheory.shortCurve_localized_span_V_eq_pow
#print axioms BirkarProblem6.StringTheory.shortCurve_localized_span_pair_eq
#print axioms BirkarProblem6.StringTheory.shortCurveLocalEval
#print axioms BirkarProblem6.StringTheory.shortCurveLocalEval_ker
#print axioms BirkarProblem6.StringTheory.shortCurveLocalSigma
#print axioms BirkarProblem6.StringTheory.shortCurveLocalDivU
#print axioms BirkarProblem6.StringTheory.shortCurveLocalDivV
#print axioms BirkarProblem6.StringTheory.shortCurveLocalDivU_ker_eq
#print axioms BirkarProblem6.StringTheory.shortCurveLocalDivV_ker_eq_pow
#print axioms BirkarProblem6.StringTheory.shortCurveLocalDivV_ker_eq_sigma_ker_pow

-- StringTheory.WeierstrassRelativeCanonicalGlobal (chart-frame gluing of ω_{X/B}: global triviality and Picard class 0 on the smooth chart cover)
#print axioms BirkarProblem6.StringTheory.iso_unit_of_chartFrame_coboundary
#print axioms BirkarProblem6.StringTheory.classOf_eq_zero_of_chartFrame_coboundary
#print axioms BirkarProblem6.StringTheory.classOf_eq_zero_of_chartFrame_one
#print axioms BirkarProblem6.StringTheory.RelativeCanonicalChart
#print axioms BirkarProblem6.StringTheory.relativeCanonicalChartOpen
#print axioms BirkarProblem6.StringTheory.RelativeCanonicalChartIdx
#print axioms BirkarProblem6.StringTheory.relativeCanonicalChartCover
#print axioms BirkarProblem6.StringTheory.relativeCanonicalChartOpen_infinity
#print axioms BirkarProblem6.StringTheory.affineSmoothChartW
#print axioms BirkarProblem6.StringTheory.affineSmoothChartMap
#print axioms BirkarProblem6.StringTheory.affineSmoothChartMap_smoothOne
#print axioms BirkarProblem6.StringTheory.affineSmoothChart_omegaFreeIsoSpec
#print axioms BirkarProblem6.StringTheory.affineSmoothChart_omega_iso_unit
#print axioms BirkarProblem6.StringTheory.affineSmoothChart_relativeCanonical_classOf_eq_zero
#print axioms BirkarProblem6.StringTheory.mem_relativeCanonicalChartOpen_or_affineSingular
#print axioms BirkarProblem6.StringTheory.infinitySection_mem_relativeCanonicalChartOpen
#print axioms BirkarProblem6.StringTheory.weierstrass_relativeCanonical_iso_unit_of_chartCoboundary
#print axioms BirkarProblem6.StringTheory.weierstrass_relativeCanonical_classOf_eq_zero_of_chartCoboundary

-- Rules.WeierstrassCommonAmbientRule (section 8.3: common-ambient k sigma + m pi^* Delta & corrected pullback)
#print axioms BirkarProblem6.Rules.subschemeIsoOfEq
#print axioms BirkarProblem6.Rules.isRelativeEffectiveCartier_of_ideal_eq
#print axioms BirkarProblem6.Rules.isRelativeEffectiveCartier_ker
#print axioms BirkarProblem6.Rules.idealModule_isQuasicoherent_of_isEffectiveCartier
#print axioms BirkarProblem6.Rules.cartierZeroDivisorObjOfIdeal
#print axioms BirkarProblem6.Rules.isRelativeEffectiveCartier_top
#print axioms BirkarProblem6.Rules.isRelativeEffectiveCartier_ideal_mul
#print axioms BirkarProblem6.Rules.isRelativeEffectiveCartier_ideal_pow
#print axioms BirkarProblem6.Rules.isRelativeEffectiveCartier_pow
#print axioms BirkarProblem6.Rules.isRelativeEffectiveCartier_mul_pow
#print axioms BirkarProblem6.Rules.commonAmbientLinearCombObj
#print axioms BirkarProblem6.Rules.isRelativeEffectiveCartier_comap_of_flat
#print axioms BirkarProblem6.Rules.linearComb_scaling_and_ample_iff
#print axioms BirkarProblem6.Rules.ideal_comap_top_map_ΓSpecIso
#print axioms BirkarProblem6.Rules.specQuotient_ker_ideal_top_map
#print axioms BirkarProblem6.Rules.weierstrassCoeffStructure_flat
#print axioms BirkarProblem6.Rules.weierstrassDiscIdealUniv
#print axioms BirkarProblem6.Rules.weierstrassDiscInclusionUniv
#print axioms BirkarProblem6.Rules.weierstrassDiscIdealUniv_ideal_top_map
#print axioms BirkarProblem6.Rules.weierstrassDiscInclusionUniv_isRelativeEffectiveCartier
#print axioms BirkarProblem6.Rules.weierstrassDiscIdeal_comap_isPullback
#print axioms BirkarProblem6.Rules.weierstrassCoeffHom
#print axioms BirkarProblem6.Rules.weierstrassCoeffPoint
#print axioms BirkarProblem6.Rules.weierstrassCoeffHom_discriminantUniv
#print axioms BirkarProblem6.Rules.weierstrassCoeffHom_comp
#print axioms BirkarProblem6.Rules.weierstrassCoeffPoint_comp
#print axioms BirkarProblem6.Rules.weierstrassDiscIdealUniv_comap_coeffPoint
#print axioms BirkarProblem6.Rules.weierstrassCoeffPoint_comp_structure
#print axioms BirkarProblem6.Rules.weierstrassDiscIdealUniv_comap_ne_zero_vs_smooth
#print axioms BirkarProblem6.Rules.weierstrassPullbackDiscIdealUniv
#print axioms BirkarProblem6.Rules.weierstrassPullbackDisc_baseChange_eq
#print axioms BirkarProblem6.Rules.weierstrassUnivSection_isRelativeEffectiveCartier_over_param
#print axioms BirkarProblem6.Rules.weierstrassUnivSection_ker_isRelativeEffectiveCartier_over_param
#print axioms BirkarProblem6.Rules.weierstrassUnivSection_isRelativeEffectiveCartier_over_Z
#print axioms BirkarProblem6.Rules.weierstrassPullbackDisc_isRelativeEffectiveCartier_over_Z
#print axioms BirkarProblem6.Rules.weierstrassUnivCombIdeal
#print axioms BirkarProblem6.Rules.weierstrassUnivComb_isRelativeEffectiveCartier
#print axioms BirkarProblem6.Rules.weierstrassUnivCombDivisorObj
#print axioms BirkarProblem6.Rules.weierstrassUnivCombRule
#print axioms BirkarProblem6.Rules.CommonAmbientSecDisc
#print axioms BirkarProblem6.Rules.CommonAmbientSecDiscIso
#print axioms BirkarProblem6.Rules.CommonAmbientSecDiscIso.comb_comap_eq
#print axioms BirkarProblem6.Rules.CommonAmbientSecDiscIso.combSubschemeIso
#print axioms BirkarProblem6.Rules.CommonAmbientSecDiscIso.combSubschemeIso_hom_subschemeι
#print axioms BirkarProblem6.Rules.CommonAmbientSecDisc.pullback
#print axioms BirkarProblem6.Rules.CommonAmbientSecDisc.pullbackIdIso
#print axioms BirkarProblem6.Rules.CommonAmbientSecDisc.pullbackCompIso
#print axioms BirkarProblem6.Rules.CommonAmbientSecDisc.pullbackMapIso
#print axioms BirkarProblem6.Rules.CommonAmbientSecDisc.toIsRelativeEffectiveCartier
#print axioms BirkarProblem6.Rules.CommonAmbientSecDisc.toCartierZeroDivisorObj
#print axioms BirkarProblem6.Rules.weierstrassUnivCommonAmbient
#print axioms BirkarProblem6.Rules.weierstrassCommonAmbientRule
#print axioms BirkarProblem6.Rules.weierstrassCommonAmbientRule_toNatTrans
#print axioms BirkarProblem6.Rules.weierstrassCommonAmbientRule_moduli_morphism
#print axioms BirkarProblem6.Rules.weierstrassSmoothParamRing
#print axioms BirkarProblem6.Rules.weierstrassSmoothParamScheme
#print axioms BirkarProblem6.Rules.weierstrassSmoothInclusion
#print axioms BirkarProblem6.Rules.weierstrassDiscIdealUniv_comap_smoothInclusion
#print axioms BirkarProblem6.Rules.weierstrassSmoothCombIdeal
#print axioms BirkarProblem6.Rules.weierstrassSmoothComb_isRelativeEffectiveCartier
#print axioms BirkarProblem6.Rules.weierstrassSmoothCombDivisorObj
#print axioms BirkarProblem6.Rules.weierstrassSmoothLocusCombRule
#print axioms BirkarProblem6.Rules.weierstrassSmoothLocusCombRule_toNatTrans
#print axioms BirkarProblem6.Rules.weierstrassSmoothLocusCombRule_moduli_morphism
#print axioms BirkarProblem6.Rules.weierstrassDiscIdealUniv_comap_coeffPoint_eq_ker
#print axioms BirkarProblem6.Rules.weierstrassTotal7Brane_ideal_eq_comap
#print axioms BirkarProblem6.Rules.weierstrassTotal7Brane_comap_baseChange

-- Rules.WeierstrassOpenSubfunctorA3 (§8.7 open subfunctor A3, (4,6) non-minimality, target upgrade, G_m scaling)
#print axioms BirkarProblem6.Rules.weierstrassSmoothParamOpens
#print axioms BirkarProblem6.Rules.weierstrassSmoothParamι
#print axioms BirkarProblem6.Rules.weierstrassSmoothParam_isOpenImmersion
#print axioms BirkarProblem6.Rules.weierstrassSmoothParamOpens_isOpen
#print axioms BirkarProblem6.Rules.weierstrassSmoothParamOpens_eq_zeroLocus_compl
#print axioms BirkarProblem6.Rules.weierstrassDiscriminantZeroLocus_isClosed
#print axioms BirkarProblem6.Rules.weierstrassSmoothParamIsoSpecAway
#print axioms BirkarProblem6.Rules.weierstrassSmoothParamIsoSpecAway_hom_SpecMap
#print axioms BirkarProblem6.Rules.weierstrassSmoothParamOpens_ne_bot
#print axioms BirkarProblem6.Rules.weierstrassSmoothParamScheme_nonempty
#print axioms BirkarProblem6.Rules.weierstrassDiscriminantGlobalSection
#print axioms BirkarProblem6.Rules.pulledBackDiscriminant
#print axioms BirkarProblem6.Rules.pulledBackDiscriminant_comp
#print axioms BirkarProblem6.Rules.weierstrassDiscriminant_isUnit_on_smoothParam
#print axioms BirkarProblem6.Rules.isUnit_pulledBackDiscriminant_of_smooth
#print axioms BirkarProblem6.Rules.factors_through_weierstrassSmoothParam_iff
#print axioms BirkarProblem6.Rules.openSubfunctorInclusion
#print axioms BirkarProblem6.Rules.openSubfunctorInclusion_app_injective
#print axioms BirkarProblem6.Rules.openSubfunctor_mem_iff
#print axioms BirkarProblem6.Rules.openSubfunctor_baseChange_closed
#print axioms BirkarProblem6.Rules.openSubfunctor_isReduced
#print axioms BirkarProblem6.Rules.openSubfunctor_isLocallyNoetherian
#print axioms BirkarProblem6.Rules.weierstrassParamScheme_isReduced
#print axioms BirkarProblem6.Rules.weierstrassParamScheme_isLocallyNoetherian
#print axioms BirkarProblem6.Rules.weierstrassOpenSubscheme_isReduced
#print axioms BirkarProblem6.Rules.weierstrassOpenSubscheme_isLocallyNoetherian
#print axioms BirkarProblem6.Rules.weierstrassSmoothParamScheme_isReduced
#print axioms BirkarProblem6.Rules.weierstrassSmoothParamScheme_isLocallyNoetherian
#print axioms BirkarProblem6.Rules.OpenKltMinLocus.totalOpens
#print axioms BirkarProblem6.Rules.OpenKltMinLocus.totalOpens_le_smooth
#print axioms BirkarProblem6.Rules.OpenKltMinLocus.totalOpens_isReduced
#print axioms BirkarProblem6.Rules.OpenKltMinLocus.totalOpens_isLocallyNoetherian
#print axioms BirkarProblem6.Rules.OpenKltMinLocus.baseChange_isUnit_discriminant
#print axioms BirkarProblem6.Rules.weierstrassDiscriminantQuotMap
#print axioms BirkarProblem6.Rules.weierstrassDiscriminantIdealSheaf
#print axioms BirkarProblem6.Rules.weierstrassDiscriminantIdealSheaf_comap_smooth
#print axioms BirkarProblem6.Rules.modByMonic_eq_zero_iff_coeff_lt
#print axioms BirkarProblem6.Rules.dvd_pow_iff_modByMonic_coeff_lt
#print axioms BirkarProblem6.Rules.nonMinimalMonicCoeffSet
#print axioms BirkarProblem6.Rules.nonMinimalMonicIdeal
#print axioms BirkarProblem6.Rules.nonMinimalMonicIdeal_fg
#print axioms BirkarProblem6.Rules.nonMinimalMonicIdeal_le_ker_iff
#print axioms BirkarProblem6.Rules.nonMinimalMonicIdeal_map
#print axioms BirkarProblem6.Rules.mem_zeroLocus_nonMinimalMonicIdeal_iff
#print axioms BirkarProblem6.Rules.isClosed_zeroLocus_nonMinimalMonicIdeal
#print axioms BirkarProblem6.Rules.isOpen_compl_zeroLocus_nonMinimalMonicIdeal
#print axioms BirkarProblem6.Rules.nonMinimalIdeal46
#print axioms BirkarProblem6.Rules.nonMinimalIdeal46_map
#print axioms BirkarProblem6.Rules.mem_zeroLocus_nonMinimalIdeal46_iff
#print axioms BirkarProblem6.Rules.isClosed_zeroLocus_nonMinimalIdeal46
#print axioms BirkarProblem6.Rules.isOpen_compl_zeroLocus_nonMinimalIdeal46
#print axioms BirkarProblem6.Rules.isClosed_finite_nonMinimalLocus46
#print axioms BirkarProblem6.Rules.isOpen_finite_minimalLocus46
#print axioms BirkarProblem6.Rules.nonMinimalIncidenceIdeal46
#print axioms BirkarProblem6.Rules.isClosed_nonMinimalIncidenceLocus46
#print axioms BirkarProblem6.Rules.nonMinimalIncidenceIdeal46_eval_map
#print axioms BirkarProblem6.Rules.pow_twelve_dvd_weierstrassDiscriminant_of_dvd_46
#print axioms BirkarProblem6.Rules.isClosed_image_of_proper_projection
#print axioms BirkarProblem6.Rules.isOpen_minimal_complement_of_proper_projection
#print axioms BirkarProblem6.Rules.idealSheafData_comap_map_of_isIso
#print axioms BirkarProblem6.Rules.CartierZeroDivisorIso_ker_map
#print axioms BirkarProblem6.Rules.CartierZeroDivisorIso_ker_comap
#print axioms BirkarProblem6.Rules.CartierZeroDivisorObj_ker_pullback
#print axioms BirkarProblem6.Rules.CartierZeroDivisorOn.toObj
#print axioms BirkarProblem6.Rules.CartierZeroDivisorOn.kerIdeal
#print axioms BirkarProblem6.Rules.kerIdeal_eq_iff_iso_refl
#print axioms BirkarProblem6.Rules.idealSheafPullbackFunctor
#print axioms BirkarProblem6.Rules.strictIdealSheafRule
#print axioms BirkarProblem6.Rules.strictIdealSheafRule_moduli_morphism
#print axioms BirkarProblem6.Rules.comapPseudoRule
#print axioms BirkarProblem6.Rules.comapPseudoRule_toNatTrans
#print axioms BirkarProblem6.Rules.smmObj_map_of_iso_assign
#print axioms BirkarProblem6.Rules.targetSMMFunctorOfRule
#print axioms BirkarProblem6.Rules.targetSMMFst
#print axioms BirkarProblem6.Rules.targetSMMSnd
#print axioms BirkarProblem6.Rules.targetSMMToScalar
#print axioms BirkarProblem6.Rules.upgradedPseudoRuleOfRule
#print axioms BirkarProblem6.Rules.upgradedPseudoRuleOfRule_toNatTrans_fst
#print axioms BirkarProblem6.Rules.upgradedPseudoRuleOfRule_toNatTrans_snd
#print axioms BirkarProblem6.Rules.upgradedPseudoRuleOfRule_factors_scalar
#print axioms BirkarProblem6.Rules.weierstrassOpenRuleNoInput
#print axioms BirkarProblem6.Rules.weierstrassOpenRuleNoInput_toNatTrans
#print axioms BirkarProblem6.Rules.weierstrassOpenRuleNoInput_smm_map
#print axioms BirkarProblem6.Rules.weierstrassOpenUpgradedRuleNoInput
#print axioms BirkarProblem6.Rules.weierstrassOpenUpgradedRuleNoInput_factors_scalar
#print axioms BirkarProblem6.Rules.groupoidCoreNatTrans
#print axioms BirkarProblem6.Rules.FamilyDivisorGrpdRule.toTargetFunctor
#print axioms BirkarProblem6.Rules.FamilyDivisorGrpdRule.famSetoid
#print axioms BirkarProblem6.Rules.FamilyDivisorGrpdRule.targetSetoid
#print axioms BirkarProblem6.Rules.FamilyDivisorGrpdRule.toTarget_isoClasses_natural
#print axioms BirkarProblem6.Rules.pseudoRuleToDiscreteGroupoidRule
#print axioms BirkarProblem6.Rules.weierstrassDiscriminant_gm_rescale
#print axioms BirkarProblem6.Rules.span_weierstrassDiscriminant_gm_rescale
#print axioms BirkarProblem6.Rules.zeroLocus_weierstrassDiscriminant_gm_rescale
#print axioms BirkarProblem6.Rules.basicOpen_weierstrassDiscriminant_gm_rescale
#print axioms BirkarProblem6.Rules.gmScaleVec
#print axioms BirkarProblem6.Rules.gmScaleRingHom
#print axioms BirkarProblem6.Rules.gmScaleRingHom_one
#print axioms BirkarProblem6.Rules.gmScaleRingHom_comp
#print axioms BirkarProblem6.Rules.gmScaleRingEquiv
#print axioms BirkarProblem6.Rules.gmScaleRingHom_discriminant
#print axioms BirkarProblem6.Rules.gmScaleSpecAut
#print axioms BirkarProblem6.Rules.gmScaleSpecAut_preimage_basicOpen_discriminant
#print axioms BirkarProblem6.Rules.gmScaleSmoothAut
#print axioms BirkarProblem6.Rules.weierstrassOpenRuleNoInput_moduli_morphism
#print axioms BirkarProblem6.Rules.weierstrassOpenUpgradedRuleNoInput_moduli_morphism
#print axioms BirkarProblem6.Rules.OpenKltMinLocus.moduli_morphism

-- StringTheory.WeierstrassDemarkingGen (§8.9: del Pezzo bases, d >= 4, and failure boundaries)
#print axioms BirkarProblem6.StringTheory.demarking_gen_intersection_chain
#print axioms BirkarProblem6.StringTheory.demarking_gen_curve_contradiction
#print axioms BirkarProblem6.StringTheory.curve_pullback_is_point_gen
#print axioms BirkarProblem6.StringTheory.bm0_bound_iff_of_m0_one
#print axioms BirkarProblem6.StringTheory.bm0_bound_iff_of_m0_two
#print axioms BirkarProblem6.StringTheory.bm0_bound_iff_of_m0_three
#print axioms BirkarProblem6.StringTheory.bm0_bound_iff_of_two_le_m0
#print axioms BirkarProblem6.StringTheory.DemarkingGen
#print axioms BirkarProblem6.StringTheory.demarkingGen_surj
#print axioms BirkarProblem6.StringTheory.demarkingGen_surj_second
#print axioms BirkarProblem6.StringTheory.demarkingGen_A_eq_Dnef_add
#print axioms BirkarProblem6.StringTheory.demarkingGen_not_isCurveB_image
#print axioms BirkarProblem6.StringTheory.demarkingGen_image_eq_singleton
#print axioms BirkarProblem6.StringTheory.demarkingGen_pi_eq_of_pi'_eq
#print axioms BirkarProblem6.StringTheory.demarkingGen_exists_beta
#print axioms BirkarProblem6.StringTheory.demarkingGen_bijective_of_comp
#print axioms BirkarProblem6.StringTheory.demarkingGen_h0_smul_eq_one
#print axioms BirkarProblem6.StringTheory.demarkingGen_sigma_prime_subset
#print axioms BirkarProblem6.StringTheory.demarkingGen_isCurveX_preimage
#print axioms BirkarProblem6.StringTheory.demarkingGen_exists_preimage_eq
#print axioms BirkarProblem6.StringTheory.weierstrass_gen_demarking
#print axioms BirkarProblem6.StringTheory.DemarkingCore.toDemarkingGen
#print axioms BirkarProblem6.StringTheory.weierstrass_cy3_demarking_via_gen
#print axioms BirkarProblem6.StringTheory.hdeg_fst_singleton_gen
#print axioms BirkarProblem6.StringTheory.demarkingGenModel
#print axioms BirkarProblem6.StringTheory.demarkingGenModel_nonempty
#print axioms BirkarProblem6.StringTheory.demarkingGenModel_demarking
#print axioms BirkarProblem6.StringTheory.DelPezzoFamily
#print axioms BirkarProblem6.StringTheory.DelPezzoFamily.anticanonicalDeg
#print axioms BirkarProblem6.StringTheory.DelPezzoFamily.minCurveDeg
#print axioms BirkarProblem6.StringTheory.DelPezzoFamily.minPolB
#print axioms BirkarProblem6.StringTheory.DelPezzoFamily.allFamilies
#print axioms BirkarProblem6.StringTheory.DelPezzoFamily.allFamilies_length
#print axioms BirkarProblem6.StringTheory.DelPezzoFamily.allFamilies_nodup
#print axioms BirkarProblem6.StringTheory.DelPezzoFamily.mem_allFamilies
#print axioms BirkarProblem6.StringTheory.DelPezzoFamily.anticanonicalDeg_bounds
#print axioms BirkarProblem6.StringTheory.DelPezzoFamily.minCurveDeg_pos
#print axioms BirkarProblem6.StringTheory.DelPezzoFamily.minPolB_iff
#print axioms BirkarProblem6.StringTheory.weierstrass_gen_volume_pos
#print axioms BirkarProblem6.StringTheory.weierstrass_gen_volume_expanded_pos
#print axioms BirkarProblem6.StringTheory.sigmaPoly
#print axioms BirkarProblem6.StringTheory.sigmaPoly_natDegree_le
#print axioms BirkarProblem6.StringTheory.sigmaPoly_natDegree_eq
#print axioms BirkarProblem6.StringTheory.sigmaPoly_eval
#print axioms BirkarProblem6.StringTheory.sigmaPoly_P2_quarter_eval
#print axioms BirkarProblem6.StringTheory.sigmaPoly_P1xP1_quarter_eval
#print axioms BirkarProblem6.StringTheory.sigmaPoly_delPezzo_quarter_eval
#print axioms BirkarProblem6.StringTheory.sigmaPoly_delPezzo_all_quarter_eval
#print axioms BirkarProblem6.StringTheory.sigmaPoly_delPezzo_quarter_pos
#print axioms BirkarProblem6.StringTheory.sigmaPoly_P3_quarter_eval
#print axioms BirkarProblem6.StringTheory.sigmaPoly_P2_ne_P1xP1
#print axioms BirkarProblem6.StringTheory.weierstrass_higher_dim_demarking
#print axioms BirkarProblem6.StringTheory.delPezzo_b2_no_contradiction
#print axioms BirkarProblem6.StringTheory.non_1b_polarization_counterexample
#print axioms BirkarProblem6.StringTheory.hypPairing
#print axioms BirkarProblem6.StringTheory.hypPairing_apply
#print axioms BirkarProblem6.StringTheory.distinct_bb_fibrations_counterexample
#print axioms BirkarProblem6.StringTheory.torsionLinEq
#print axioms BirkarProblem6.StringTheory.torsionLinEq_refl
#print axioms BirkarProblem6.StringTheory.torsionLinEq_symm
#print axioms BirkarProblem6.StringTheory.torsionLinEq_trans
#print axioms BirkarProblem6.StringTheory.torsionLinEq_add
#print axioms BirkarProblem6.StringTheory.torsionLinEq_dvd_sub
#print axioms BirkarProblem6.StringTheory.torsionLinEq_unique_below_r
#print axioms BirkarProblem6.StringTheory.torsion_hsecond_fails_below_r
#print axioms BirkarProblem6.StringTheory.torsion_hsecond_strictly_weaker
#print axioms BirkarProblem6.StringTheory.torsion_hsecond_r3

-- Ports.Intersection (ported intersection-theory / Néron-Severi machinery, Euler-characteristic inter,
-- Aglib curve degree bridge, projection formula and section-fibre models)
#print axioms BirkarProblem6.Ports.IsHyperbolicSectionFibrePair
#print axioms BirkarProblem6.Ports.IsHyperbolicSectionFibrePair.toMatrixAux_eq
#print axioms BirkarProblem6.Ports.IsHyperbolicSectionFibrePair.gram_det_eq_neg_one
#print axioms BirkarProblem6.Ports.IsHyperbolicSectionFibrePair.isUnit_gram_det
#print axioms BirkarProblem6.Ports.IsHyperbolicSectionFibrePair.linearIndependent
#print axioms BirkarProblem6.Ports.IsHyperbolicSectionFibrePair.left_ne_zero
#print axioms BirkarProblem6.Ports.IsHyperbolicSectionFibrePair.right_ne_zero
#print axioms BirkarProblem6.Ports.IsHyperbolicSectionFibrePair.add_smul_right
#print axioms BirkarProblem6.Ports.planeOrthogonalEquiv
#print axioms BirkarProblem6.Ports.bilin_planeOrthogonalEquiv
#print axioms BirkarProblem6.Ports.projBundleDirectSumEquiv
#print axioms BirkarProblem6.Ports.projBundleNeronSeveriDirectSumEquiv
#print axioms BirkarProblem6.Ports.descendLeftNumericalBilin
#print axioms BirkarProblem6.Ports.descendLeftNumericalBilin_unique
#print axioms BirkarProblem6.Ports.existsUnique_descendLeftNumericalBilin
#print axioms BirkarProblem6.Ports.isSymm_descendLeftNumericalBilin_iff
#print axioms BirkarProblem6.Ports.separatingLeft_descendLeftNumericalBilin_iff
#print axioms BirkarProblem6.Ports.nondegenerate_descendLeftNumericalBilin
#print axioms BirkarProblem6.Ports.nondegenerate_descendLeftNumericalBilin_self
#print axioms BirkarProblem6.Ports.descendLeftNumericalSelfIsometryEquiv
#print axioms BirkarProblem6.Ports.descendLeftNumericalSelfIsometryEquiv_mk
#print axioms BirkarProblem6.Ports.nondegenerate_of_isUnit_det_toMatrix
#print axioms BirkarProblem6.Ports.exists_isNumericallyInvariantBilin_intProd
#print axioms BirkarProblem6.Ports.exists_not_isNumericallyInvariantBilin_intProd
#print axioms BirkarProblem6.Ports.lineDegree
#print axioms BirkarProblem6.Ports.lineInter
#print axioms BirkarProblem6.Ports.lineInter_eq_euler
#print axioms BirkarProblem6.Ports.lineInter_comm
#print axioms BirkarProblem6.Ports.lineInterHom
#print axioms BirkarProblem6.Ports.lineInter_mul_left
#print axioms BirkarProblem6.Ports.picEulerDegree
#print axioms BirkarProblem6.Ports.picInter
#print axioms BirkarProblem6.Ports.picInter_eq_euler
#print axioms BirkarProblem6.Ports.picInter_comm
#print axioms BirkarProblem6.Ports.picInterHom
#print axioms BirkarProblem6.Ports.picInter_add_left
#print axioms BirkarProblem6.Ports.picInter_neg_right
#print axioms BirkarProblem6.Ports.picInter_sub_right
#print axioms BirkarProblem6.Ports.picInter_zsmul_right
#print axioms BirkarProblem6.Ports.picDegreeHom
#print axioms BirkarProblem6.Ports.picEulerDegree_zsmul
#print axioms BirkarProblem6.Ports.p2Inter_eq_mul
#print axioms BirkarProblem6.Ports.p2PicEulerSurface
#print axioms BirkarProblem6.Ports.p2_O1_inter_O1
#print axioms BirkarProblem6.Ports.p2_anticanonical_inter_line
#print axioms BirkarProblem6.Ports.p2_anticanonical_inter_ge_three
#print axioms BirkarProblem6.Ports.blowupInter_eq
#print axioms BirkarProblem6.Ports.blowupPicEulerSurface
#print axioms BirkarProblem6.Ports.blowupInterAddHom
#print axioms BirkarProblem6.Ports.blowupBilin
#print axioms BirkarProblem6.Ports.blowup_isHyperbolicSectionFibrePair
#print axioms BirkarProblem6.Ports.blowup_section_inter_fibre
#print axioms BirkarProblem6.Ports.blowup_fibre_self_inter
#print axioms BirkarProblem6.Ports.blowup_gram_det_eq_neg_one
#print axioms BirkarProblem6.Ports.blowup_section_fibre_linearIndependent
#print axioms BirkarProblem6.Ports.blowup_shifted_section_inter_fibre
#print axioms BirkarProblem6.Ports.aglibCurvePicDegree
#print axioms BirkarProblem6.Ports.aglibLineEuler
#print axioms BirkarProblem6.Ports.aglibLineDegreeEuler
#print axioms BirkarProblem6.Ports.aglibLineDegreeEuler_eq_curveDegree
#print axioms BirkarProblem6.Ports.aglibLineDegreeEuler_tensor
#print axioms BirkarProblem6.Ports.aglibLineDegreeEuler_dual
#print axioms BirkarProblem6.Ports.aglibCurvePicDegree_add
#print axioms BirkarProblem6.Ports.ProjectionFibration
#print axioms BirkarProblem6.Ports.ProjectionFibration.inter_pull_fibre_eq_zero
#print axioms BirkarProblem6.Ports.ProjectionFibration.inter_pull_eq_degC
#print axioms BirkarProblem6.Ports.ProjectionFibration.inter_pull_section_eq
#print axioms BirkarProblem6.Ports.SectionFibreIntersectionFacts
#print axioms BirkarProblem6.Ports.SectionFibreIntersectionFacts.inter_polarized_eq_one
#print axioms BirkarProblem6.Ports.SectionFibreIntersectionFacts.two_lt_degC_of_curveImage
#print axioms BirkarProblem6.Ports.blSectionFibreIntersectionModel
#print axioms BirkarProblem6.Ports.blModel_I_isSymm
#print axioms BirkarProblem6.Ports.blModel_I_ne_zero
#print axioms BirkarProblem6.Ports.blModel_Dnef_inter_fibre_val
#print axioms BirkarProblem6.Ports.blModel_polarized_inter_fibre
#print axioms BirkarProblem6.Ports.blModel_hkBF_via_projectionFormula
#print axioms BirkarProblem6.Ports.blPrimeNeronSeveriDirectSumEquiv
#print axioms BirkarProblem6.Ports.blPrimeNeronSeveriDirectSumEquiv_symm_snd
#print axioms BirkarProblem6.Ports.p2Base_proj
#print axioms BirkarProblem6.Ports.p2Base_hdeg_of_curve
#print axioms BirkarProblem6.Ports.p2Base_sharp_line

-- StringTheory.WeierstrassReconstructibility (sec 8.8)
#print axioms BirkarProblem6.StringTheory.numSigma
#print axioms BirkarProblem6.StringTheory.numKB
#print axioms BirkarProblem6.StringTheory.numPolClass
#print axioms BirkarProblem6.StringTheory.weierstrassNumI
#print axioms BirkarProblem6.StringTheory.weierstrassNumI_apply
#print axioms BirkarProblem6.StringTheory.numPolClass_eq
#print axioms BirkarProblem6.StringTheory.numPolClass_inter_sigma
#print axioms BirkarProblem6.StringTheory.weierstrassPullNum
#print axioms BirkarProblem6.StringTheory.weierstrassPullBoundPol
#print axioms BirkarProblem6.StringTheory.weierstrassBoundPolDR
#print axioms BirkarProblem6.StringTheory.weierstrassBound_reconstruction_iff
#print axioms BirkarProblem6.StringTheory.weierstrassBound_reconstructs
#print axioms BirkarProblem6.StringTheory.weierstrassBound_b_eq_inter
#print axioms BirkarProblem6.StringTheory.weierstrassDiscriminant_zero_eq_iff
#print axioms BirkarProblem6.StringTheory.weierstrassDiscriminant_zero_fiber_ncard
#print axioms BirkarProblem6.StringTheory.weierstrassDiscriminant_zero_poly_eq_iff
#print axioms BirkarProblem6.StringTheory.weierstrassDiscriminant_zero_mvPoly_eq_iff
#print axioms BirkarProblem6.StringTheory.weierstrassDiscriminant_zero_ZMod3_counterexample
#print axioms BirkarProblem6.StringTheory.weierstrassDiscriminant_zero_ZMod8_counterexample
#print axioms BirkarProblem6.StringTheory.numDecoupledA
#print axioms BirkarProblem6.StringTheory.weierstrassDecoupledDR
#print axioms BirkarProblem6.StringTheory.numDecoupledA_not_bound
#print axioms BirkarProblem6.StringTheory.weierstrassDecoupled_ne_demarkingCore_A
#print axioms BirkarProblem6.StringTheory.weierstrassDecoupled_reconstruction_iff
#print axioms BirkarProblem6.StringTheory.weierstrassDecoupled_reconstruction_fails

-- TensorGeometry.GeneralHMTCBridge (§8.5 general DVR bridge, PriceInput, order-3 tensors, codim-1 vs codim-2 separation)
#print axioms BirkarProblem6.TensorGeometry.diagGL
#print axioms BirkarProblem6.TensorGeometry.mapGL
#print axioms BirkarProblem6.TensorGeometry.emultiplicity_eq_of_span_eq
#print axioms BirkarProblem6.TensorGeometry.span_prod_unit_mul_pow
#print axioms BirkarProblem6.TensorGeometry.dvr_smith_maxMinorIdeal_and_mult
#print axioms BirkarProblem6.TensorGeometry.dvr_square_smith_det_mult_and_diagLoss_deriv
#print axioms BirkarProblem6.TensorGeometry.dvr_exists_fitting_mult_and_diagLoss_deriv
#print axioms BirkarProblem6.TensorGeometry.dvr_ramification_baseChange_compat
#print axioms BirkarProblem6.TensorGeometry.PriceInput
#print axioms BirkarProblem6.TensorGeometry.PriceInput.toSimultaneousComparisonBound
#print axioms BirkarProblem6.TensorGeometry.UniformFamilyHeightBound
#print axioms BirkarProblem6.TensorGeometry.uniform_family_codim1_klt_threshold
#print axioms BirkarProblem6.TensorGeometry.exists_bounded_weierstrass_priceInput
#print axioms BirkarProblem6.TensorGeometry.Tensor222
#print axioms BirkarProblem6.TensorGeometry.cayleyHyperdet
#print axioms BirkarProblem6.TensorGeometry.cayleyHyperdet_eq_disc
#print axioms BirkarProblem6.TensorGeometry.cayleyHyperdet_swap01
#print axioms BirkarProblem6.TensorGeometry.cayleyHyperdet_swap12
#print axioms BirkarProblem6.TensorGeometry.cayleyHyperdet_actMode0
#print axioms BirkarProblem6.TensorGeometry.cayleyHyperdet_gl2_cube
#print axioms BirkarProblem6.TensorGeometry.frobSq3
#print axioms BirkarProblem6.TensorGeometry.frobSq3_nonneg
#print axioms BirkarProblem6.TensorGeometry.two_mul_abs_cayleyHyperdet_le_frobSq3_sq
#print axioms BirkarProblem6.TensorGeometry.tensor222_hyperdet_simultaneous_comparison
#print axioms BirkarProblem6.TensorGeometry.nondiagTensor3
#print axioms BirkarProblem6.TensorGeometry.nondiagTensor3_beyond_flattenings
#print axioms BirkarProblem6.TensorGeometry.diagTensor3
#print axioms BirkarProblem6.TensorGeometry.diagTensor3_triangle_comparison
#print axioms BirkarProblem6.TensorGeometry.mem_primeFactors_prod_of_exists_pos
#print axioms BirkarProblem6.TensorGeometry.diagLoss_eq_zero_of_not_mem_primeFactors_prod
#print axioms BirkarProblem6.TensorGeometry.int_matrix_all_primes_comparison
#print axioms BirkarProblem6.TensorGeometry.weierstrass_sylvester_all_primes_comparison
#print axioms BirkarProblem6.TensorGeometry.rFoldIIstarG_two_eq_map_iiStarTwoVarG
#print axioms BirkarProblem6.TensorGeometry.iiStarSylvester
#print axioms BirkarProblem6.TensorGeometry.det_iiStarSylvester
#print axioms BirkarProblem6.TensorGeometry.maxMinorIdeal_iiStarSylvester
#print axioms BirkarProblem6.TensorGeometry.iiStarSylvester_slice_det
#print axioms BirkarProblem6.TensorGeometry.iiStarSylvester_slice_poly_comparison
#print axioms BirkarProblem6.TensorGeometry.iiStar_threshold_vs_weighted_blowup
#print axioms BirkarProblem6.TensorGeometry.presentation_slack_12H_vs_30H
#print axioms BirkarProblem6.TensorGeometry.iiStarTwoVar_irred_factors
#print axioms BirkarProblem6.TensorGeometry.emultiplicity_iiStarTwoVarDisc_exact_and_le_ten
#print axioms BirkarProblem6.TensorGeometry.codim1_cannot_imply_codim2_lct
#print axioms BirkarProblem6.TensorGeometry.codim1_lt_one_but_codim2_neg_at_one_twelfth

-- StringTheory.WeierstrassNumericalAlignment (§8.6 numerical and target data alignment)
#print axioms BirkarProblem6.StringTheory.weierstrass_divisor_scale_ratio
#print axioms BirkarProblem6.StringTheory.sectionRule_ample_iff_inv_grid
#print axioms BirkarProblem6.StringTheory.sectionRule_ample_iff_self_inv
#print axioms BirkarProblem6.StringTheory.weierstrassVolCoeff_inv_pos_of_lt_twelve
#print axioms BirkarProblem6.StringTheory.weierstrassVolCoeff_two_inv_iff_lt_twenty_four
#print axioms BirkarProblem6.StringTheory.weierstrass_coefficients_mem_phiSet_inv
#print axioms BirkarProblem6.StringTheory.weierstrassVolPoly
#print axioms BirkarProblem6.StringTheory.weierstrassVolPoly_spec
#print axioms BirkarProblem6.StringTheory.weierstrassTargetNumericalData
#print axioms BirkarProblem6.StringTheory.weierstrassTargetNumericalData_fields
#print axioms BirkarProblem6.StringTheory.weierstrass_cokernelTarget_alignment
#print axioms BirkarProblem6.StringTheory.weierstrass_discriminant_and_sylvester_alignment
#print axioms BirkarProblem6.StringTheory.kodairaLctPoly
#print axioms BirkarProblem6.StringTheory.kodairaLctPoly_eval
#print axioms BirkarProblem6.StringTheory.kodaira_I0_lct_and_grid
#print axioms BirkarProblem6.StringTheory.kodaira_In_lct_and_grid
#print axioms BirkarProblem6.StringTheory.kodaira_II_lct_and_grid
#print axioms BirkarProblem6.StringTheory.kodaira_III_lct_and_grid
#print axioms BirkarProblem6.StringTheory.kodaira_IV_lct_and_grid
#print axioms BirkarProblem6.StringTheory.kodaira_I0_star_lct_and_grid
#print axioms BirkarProblem6.StringTheory.kodaira_In_star_lct_and_grid
#print axioms BirkarProblem6.StringTheory.kodaira_IV_star_lct_and_grid
#print axioms BirkarProblem6.StringTheory.kodaira_III_star_lct_and_grid
#print axioms BirkarProblem6.StringTheory.kodaira_II_star_lct_and_grid
#print axioms BirkarProblem6.StringTheory.weierstrass_ten_delPezzo_target_spec

-- Ports.Kodaira (algebraic Kodaira vanishing / Serre duality on projective space)
#print axioms BirkarProblem6.Ports.moduleTensorLeftIso
#print axioms BirkarProblem6.Ports.kodairaCanonicalPower
#print axioms BirkarProblem6.Ports.canonicalResidueTwistIso
#print axioms BirkarProblem6.Ports.kodairaCanonicalPower_iso_twist
#print axioms BirkarProblem6.Ports.canonicalTwistTensorIso
#print axioms BirkarProblem6.Ports.projectiveSpace_twist_higher_vanishing
#print axioms BirkarProblem6.Ports.projectiveSpace_twist_h0_vanishing_of_neg
#print axioms BirkarProblem6.Ports.kodaira_vanishing_projectiveSpace_omega_twist
#print axioms BirkarProblem6.Ports.subsingleton_H0_canonicalTensorPower_of_pos
#print axioms BirkarProblem6.Ports.subsingleton_H_canonicalTensorPower_of_ne_endpoints
#print axioms BirkarProblem6.Ports.projectiveCohomologyDim_twisting_natCast
#print axioms BirkarProblem6.Ports.projectiveCohomologyDim_twisting_zero_of_neg
#print axioms BirkarProblem6.Ports.projectiveCohomologyDim_top_canonical
#print axioms BirkarProblem6.Ports.canonicalHomSerreLinearEquiv
#print axioms BirkarProblem6.Ports.projectiveCanonicalSerreDuality
#print axioms BirkarProblem6.Ports.projectiveCanonicalSerreDuality_apply
#print axioms BirkarProblem6.Ports.projectiveCanonicalSerrePairing
#print axioms BirkarProblem6.Ports.projectiveCanonicalSerrePairing_apply
#print axioms BirkarProblem6.Ports.projectiveCanonicalSerrePairing_isPerfPair
#print axioms BirkarProblem6.Ports.twistingLineBundle_isAmple_of_pos
#print axioms BirkarProblem6.Ports.kodaira_vanishing_projectiveSpace_ample
#print axioms BirkarProblem6.Ports.p2H0ω
#print axioms BirkarProblem6.Ports.p2H0ω_zero
#print axioms BirkarProblem6.Ports.p2H0ω_succ
#print axioms BirkarProblem6.Ports.p2_h0_twist
#print axioms BirkarProblem6.Ports.weierstrass_fano_h0omega_vanish
#print axioms BirkarProblem6.Ports.weierstrass_fano_h0omega_subsingleton
#print axioms BirkarProblem6.Ports.demarkingCoreKodairaFano
#print axioms BirkarProblem6.Ports.demarkingCoreKodairaFano_h0ω_eq
#print axioms BirkarProblem6.Ports.weierstrass_cy3_demarking_kodaira_fano

-- StringTheory.WeierstrassDemarkingDischarge2 (cohomological h0, Euler intersection, DemarkingCore2)
#print axioms BirkarProblem6.StringTheory.projectiveCohomologyDim_h0_le_of_shortExact
#print axioms BirkarProblem6.StringTheory.p2_h0_twist_hyperplane_le
#print axioms BirkarProblem6.StringTheory.p2CohH0
#print axioms BirkarProblem6.StringTheory.p2CohH0_eq
#print axioms BirkarProblem6.StringTheory.p2CohH0_zero
#print axioms BirkarProblem6.StringTheory.p2CohH0_smul_sigmaD
#print axioms BirkarProblem6.StringTheory.p2CohH0_pos
#print axioms BirkarProblem6.StringTheory.p2CohH0_hLES
#print axioms BirkarProblem6.StringTheory.p2CohH0_eq_one_twist_zero
#print axioms BirkarProblem6.StringTheory.p2CohH0_hlinSys_unique
#print axioms BirkarProblem6.StringTheory.demarkingDischarge2_himage_point
#print axioms BirkarProblem6.StringTheory.blowupSectionFibreIntersectionFacts
#print axioms BirkarProblem6.StringTheory.DemarkingCore2
#print axioms BirkarProblem6.StringTheory.DemarkingCore2.toDemarkingCore
#print axioms BirkarProblem6.StringTheory.DemarkingCore2.ofSectionFibreIntersectionFacts
#print axioms BirkarProblem6.StringTheory.weierstrass_cy3_demarking_core2
#print axioms BirkarProblem6.StringTheory.demarkingCore2BlowupModel
#print axioms BirkarProblem6.StringTheory.demarkingCore2Full
#print axioms BirkarProblem6.StringTheory.demarkingCore2Full_h0_eq
#print axioms BirkarProblem6.StringTheory.demarkingCore2Full_h0ω_eq
#print axioms BirkarProblem6.StringTheory.demarkingCore2Full_I_eq
#print axioms BirkarProblem6.StringTheory.weierstrass_cy3_demarking_discharge2


-- StringTheory.WeierstrassQuasiFinite (sec 3.3 quasi-finiteness / Torelli dimension counts)
#print axioms BirkarProblem6.StringTheory.p2H0Choose
#print axioms BirkarProblem6.StringTheory.monomialDegreeEquivSym
#print axioms BirkarProblem6.StringTheory.homogeneousSubmodule_moduleFinite_p2
#print axioms BirkarProblem6.StringTheory.finrank_homogeneousSubmodule_p2
#print axioms BirkarProblem6.StringTheory.weierstrass_p2_h0_values
#print axioms BirkarProblem6.StringTheory.weierstrass_param_finrank_281
#print axioms BirkarProblem6.StringTheory.weierstrass_param_finrank_lt_target
#print axioms BirkarProblem6.StringTheory.weierstrass_linearMap_not_surjective
#print axioms BirkarProblem6.StringTheory.weierstrass_linearMap_exists_not_injective
#print axioms BirkarProblem6.StringTheory.injective_fibres_quasifinite
#print axioms BirkarProblem6.StringTheory.natTrans_app_fibres_quasifinite
#print axioms BirkarProblem6.StringTheory.functorialRule_assign_fibres_quasifinite
#print axioms BirkarProblem6.StringTheory.functorialRulePoly_toNatTrans_fibres_quasifinite
#print axioms BirkarProblem6.StringTheory.reconstruction_criterion_quasifinite
#print axioms BirkarProblem6.StringTheory.reconstruction_criterion_fibres_ncard_le_one
#print axioms BirkarProblem6.StringTheory.b_eq_inter_sigma_sub
#print axioms BirkarProblem6.StringTheory.secPolBound_fibres_quasifinite
#print axioms BirkarProblem6.StringTheory.demarkingCore_b_eq_inter_sigma_sub
#print axioms BirkarProblem6.StringTheory.weierstrassDiscriminant_isHomogeneous_of_eq
#print axioms BirkarProblem6.StringTheory.weierstrassDiscriminant_isHomogeneous_36
#print axioms BirkarProblem6.StringTheory.weierstrassDiscriminant_totalDegree_le_36
#print axioms BirkarProblem6.StringTheory.weierstrassDiscriminant_isWeightedHomogeneous_of_eq
#print axioms BirkarProblem6.StringTheory.weierstrassDiscriminant_fixed_f_eq_iff
#print axioms BirkarProblem6.StringTheory.weierstrassDiscriminant_fixed_f_fibre_properties
#print axioms BirkarProblem6.StringTheory.weierstrassDiscriminant_fNeZero_not_injective

-- TensorGeometry.ColdPriceWeierstrassBridge (vendored 242-file openai/math ColdPrice.exists_pf closure)
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Price.localProductFormula
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.exists_pf
#print axioms BirkarProblem6.TensorGeometry.oai_soft_coe_eq_softR
#print axioms BirkarProblem6.TensorGeometry.oai_soft_neg_eq_diagLoss
#print axioms BirkarProblem6.TensorGeometry.oaiPlanePt_eq_planePt
#print axioms BirkarProblem6.TensorGeometry.eqTri_semiperimeter
#print axioms BirkarProblem6.TensorGeometry.coldPrice_exists_pf_rat
#print axioms BirkarProblem6.TensorGeometry.coldPrice_exists_pf_alg
#print axioms BirkarProblem6.TensorGeometry.coldPrice_integral_matrix_productFormula
#print axioms BirkarProblem6.TensorGeometry.coldPrice_weierstrass_sylvester_productFormula
#print axioms BirkarProblem6.TensorGeometry.coldPrice_order3_tensor_productFormula
#print axioms BirkarProblem6.TensorGeometry.coldPrice_nondiagTensor3_productFormula

-- TensorGeometry.ColdPriceResidueBridge (vendored Price.Residue + Price.Scale + Price.Tangent)
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.ProductFormulaAt.exists_reduction
#print axioms BirkarProblem6.TensorGeometry.coldPrice_exists_reduction_general
#print axioms BirkarProblem6.TensorGeometry.ratIntToZMod_surjective
#print axioms BirkarProblem6.TensorGeometry.coldPrice_reduction_mod_p
#print axioms BirkarProblem6.TensorGeometry.coldPrice_sylvester_reduction_mod_p
#print axioms BirkarProblem6.TensorGeometry.coldPrice_nondiagTensor3_reduction_mod_five

-- TensorGeometry.Codim2WeightedPrice (§6.5 item 4: rFoldIIstarSylvester, 72m+60, 5/2 slack, ColdPrice)
#print axioms BirkarProblem6.TensorGeometry.det_rFoldIIstarSylvester
#print axioms BirkarProblem6.TensorGeometry.maxMinorIdeal_rFoldIIstarSylvester
#print axioms BirkarProblem6.TensorGeometry.rFoldIIstarSylvester_two_eq_map
#print axioms BirkarProblem6.TensorGeometry.rFoldIIstarG_and_disc_weightedHomogeneous
#print axioms BirkarProblem6.TensorGeometry.rFoldIIstarSylvester_entry_weighted_le
#print axioms BirkarProblem6.TensorGeometry.codim2_weighted_diagLoss_and_sylvester_consistency
#print axioms BirkarProblem6.TensorGeometry.rFoldIIstar_codim1_minimal_vs_codimr_nonMinimal
#print axioms BirkarProblem6.TensorGeometry.coldPrice_rFoldIIstar_specialization_productFormula

-- StringTheory.WeierstrassScalarDiscFamily (§8.8 Δ₀ = h⁶ I₀* counterexample family & Kummer stabilizer)
#print axioms BirkarProblem6.StringTheory.scalarDisc_i0star_family_disc
#print axioms BirkarProblem6.StringTheory.scalarDisc_i0star_family_disc_scaled
#print axioms BirkarProblem6.StringTheory.scalarDisc_i0star_j_invariant
#print axioms BirkarProblem6.StringTheory.scalarDisc_i0star_scaling_preserves_u_cube
#print axioms BirkarProblem6.StringTheory.scalarDisc_i0star_infinite_family_complex
#print axioms BirkarProblem6.StringTheory.scalarDisc_i0star_rat_j0
#print axioms BirkarProblem6.StringTheory.kummer_sixth_root_trivial
#print axioms BirkarProblem6.StringTheory.kummer_sixth_root_trivial_inv

-- TensorGeometry.ColdPriceArchBridge (60/60 ERH/Price, Price.arch Frobenius, s={3,5}, Limit, Tangent, Height, Width, View)
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Model.cold_limit
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.heightObstruction
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.width_eq_angular
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.cost_map_add_le
#print axioms BirkarProblem6.TensorGeometry.price_arch_int_eq_half_log
#print axioms BirkarProblem6.TensorGeometry.sylvesterCubic_frobenius_sq
#print axioms BirkarProblem6.TensorGeometry.price_arch_sylvesterCubic
#print axioms BirkarProblem6.TensorGeometry.price_arch_y2_eq_x3_plus_5
#print axioms BirkarProblem6.TensorGeometry.price_arch_nondiagTensor3
#print axioms BirkarProblem6.TensorGeometry.ratFinPlace_ne_of_ne
#print axioms BirkarProblem6.TensorGeometry.coldPrice_y2_x3_plus_5_at_three_five
#print axioms BirkarProblem6.TensorGeometry.coldPrice_rFoldIIstar_arch_productFormula
#print axioms BirkarProblem6.TensorGeometry.coldPrice_numberField_sylvester_query
#print axioms BirkarProblem6.TensorGeometry.coldPrice_numberField_i0star_family_query
#print axioms BirkarProblem6.TensorGeometry.weierstrass_coldPrice_ultrafilter_limit
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Price.exists_residue
#print axioms BirkarProblem6.TensorGeometry.weierstrass_sylvester_exists_residue
#print axioms BirkarProblem6.TensorGeometry.price_height_obstruction_reexport
#print axioms BirkarProblem6.TensorGeometry.price_cell_width_bounds
#print axioms BirkarProblem6.TensorGeometry.coldPrice_view_subadditive_and_fold

-- TensorGeometry.ATGFiveGaps (tight C=1/4 cayleyHyperdet, codim-1 blind-spot No-Go, WeakSimAdelicInput, Kronecker/tmul/tpow)
#print axioms BirkarProblem6.TensorGeometry.cayleyHyperdet_frobSlice_identity
#print axioms BirkarProblem6.TensorGeometry.four_mul_abs_cayleyHyperdet_le_frobSq3_sq
#print axioms BirkarProblem6.TensorGeometry.cayleyHyperdet_abs_le_mul_frobSq_sq
#print axioms BirkarProblem6.TensorGeometry.cayleyHyperdet_abs_le_mul_frobSq_sq_int
#print axioms BirkarProblem6.TensorGeometry.cayleyHyperdet_sharpness_diagTensor3_one
#print axioms BirkarProblem6.TensorGeometry.price_arch_tensor222_eq_half_log
#print axioms BirkarProblem6.TensorGeometry.cayleyHyperdet_primeFactors_log_le_tight
#print axioms BirkarProblem6.TensorGeometry.cayleyHyperdet_log_le_four_mul_price_arch
#print axioms BirkarProblem6.TensorGeometry.tensor222_hyperdet_diagLoss_tight_comparison
#print axioms BirkarProblem6.TensorGeometry.nondiagTensor3_tight_height_and_diagLoss
#print axioms BirkarProblem6.TensorGeometry.tangentIIstarCodim1Order_nonneg
#print axioms BirkarProblem6.TensorGeometry.tangentIIstarCodim1Order_sum
#print axioms BirkarProblem6.TensorGeometry.tangentIIstar_disc_codim1_factorization
#print axioms BirkarProblem6.TensorGeometry.tangentIIstarCodim1PriceInput_uniform_height
#print axioms BirkarProblem6.TensorGeometry.tangentIIstar_codim1_blind_spot_no_go
#print axioms BirkarProblem6.TensorGeometry.tangentIIstar_codim1_safe_fails_codim2
#print axioms BirkarProblem6.TensorGeometry.not_uniform_codim1_priceInput_implies_codim2_lct
#print axioms BirkarProblem6.TensorGeometry.weakSimAdelic_implies_uniform_codim1_threshold
#print axioms BirkarProblem6.TensorGeometry.diagLoss_one_singleton_eq
#print axioms BirkarProblem6.TensorGeometry.diagLoss_one_le_of_mean_le
#print axioms BirkarProblem6.TensorGeometry.sylvesterCubic_price_arch_eq_and_le
#print axioms BirkarProblem6.TensorGeometry.exists_bounded_weierstrass_weakSimAdelicInput
#print axioms BirkarProblem6.TensorGeometry.kronecker_frobeniusNormSq_mul
#print axioms BirkarProblem6.TensorGeometry.price_arch_int_kronecker_add
#print axioms BirkarProblem6.TensorGeometry.price_arch_int_tmul_add
#print axioms BirkarProblem6.TensorGeometry.price_arch_int_tpow_mul
#print axioms BirkarProblem6.TensorGeometry.kronecker_sylvesterCubic_det
#print axioms BirkarProblem6.TensorGeometry.price_arch_sylvesterCubic_kronecker
#print axioms BirkarProblem6.TensorGeometry.coldPrice_sylvesterCubic_kronecker_productFormula
#print axioms BirkarProblem6.TensorGeometry.coldPrice_sylvesterCubic_tmul_and_tpow
#print axioms BirkarProblem6.TensorGeometry.diagLoss_shift_const
#print axioms BirkarProblem6.TensorGeometry.diagLoss_smul_width_lam
#print axioms BirkarProblem6.TensorGeometry.diagLoss_sylvester_pair_tensor_add

-- TensorGeometry.HMTCSharpness (sharpness of t0=(1-beta)/(b*beta+q*H0) and bad.card<=q*H0, plus Weierstrass slack)
#print axioms BirkarProblem6.TensorGeometry.diagLoss_const
#print axioms BirkarProblem6.TensorGeometry.diagLoss_const_sum
#print axioms BirkarProblem6.TensorGeometry.hmtc_threshold_extremal_witness
#print axioms BirkarProblem6.TensorGeometry.hmtc_threshold_sharp_iff
#print axioms BirkarProblem6.TensorGeometry.hmtc_threshold_isLUB_and_sSup
#print axioms BirkarProblem6.TensorGeometry.hmtc_lc_threshold_isGreatest
#print axioms BirkarProblem6.TensorGeometry.bad_place_bound_sharp
#print axioms BirkarProblem6.TensorGeometry.bad_place_bound_sharp_integral
#print axioms BirkarProblem6.TensorGeometry.weierstrass_iiStar_sylvester_nonsharp
#print axioms BirkarProblem6.TensorGeometry.weierstrass_bounded_family_diag_vs_sylvester_slack
#print axioms BirkarProblem6.TensorGeometry.weierstrass_sylvester_vs_disc_asymptotic_ratio

-- TensorGeometry.FunctionFieldKTPrice (global k(t) product formula, rank-q comparison, P^1 Weierstrass elliptic surfaces)
#print axioms BirkarProblem6.TensorGeometry.mem_normalizedFactors_monic_and_irred
#print axioms BirkarProblem6.TensorGeometry.normalizedFactors_natDegree_sum
#print axioms BirkarProblem6.TensorGeometry.sum_count_mul_natDegree_eq
#print axioms BirkarProblem6.TensorGeometry.emultiplicity_eq_count_normalizedFactors_of_monic_irred
#print axioms BirkarProblem6.TensorGeometry.count_normalizedFactors_eq_emultiplicity_toNat_of_monic_irred
#print axioms BirkarProblem6.TensorGeometry.emultiplicity_eq_count_normalizedFactors_of_mem
#print axioms BirkarProblem6.TensorGeometry.count_normalizedFactors_eq_emultiplicity_toNat
#print axioms BirkarProblem6.TensorGeometry.global_kT_product_formula_poly
#print axioms BirkarProblem6.TensorGeometry.global_kT_product_formula_poly_real
#print axioms BirkarProblem6.TensorGeometry.global_kT_product_formula_poly_emultiplicity
#print axioms BirkarProblem6.TensorGeometry.normalizedFactors_count_mul
#print axioms BirkarProblem6.TensorGeometry.normalizedFactors_count_prod
#print axioms BirkarProblem6.TensorGeometry.normalizedFactors_count_zero_of_not_mem
#print axioms BirkarProblem6.TensorGeometry.ordFiniteRat_mul_left
#print axioms BirkarProblem6.TensorGeometry.ordInfRat_mul_left
#print axioms BirkarProblem6.TensorGeometry.global_kT_product_formula_rat
#print axioms BirkarProblem6.TensorGeometry.global_kT_product_formula_ratFunc
#print axioms BirkarProblem6.TensorGeometry.diagLoss_fin_one
#print axioms BirkarProblem6.TensorGeometry.global_kT_scalar_diagLoss_eq
#print axioms BirkarProblem6.TensorGeometry.global_kT_scalar_all_places_le
#print axioms BirkarProblem6.TensorGeometry.global_kT_scalar_bad_card_le
#print axioms BirkarProblem6.TensorGeometry.poly_matrix_det_natDegree_le
#print axioms BirkarProblem6.TensorGeometry.diagLoss_eq_zero_of_not_mem_normalizedFactors_dvd
#print axioms BirkarProblem6.TensorGeometry.global_kT_matrix_mult_sum_le
#print axioms BirkarProblem6.TensorGeometry.global_kT_matrix_diagLoss_le
#print axioms BirkarProblem6.TensorGeometry.global_kT_matrix_snf_comparison
#print axioms BirkarProblem6.TensorGeometry.exists_polyMatrix_priceInput
#print axioms BirkarProblem6.TensorGeometry.global_weierstrass_disc_natDegree_le
#print axioms BirkarProblem6.TensorGeometry.global_weierstrass_kT_degree_identity
#print axioms BirkarProblem6.TensorGeometry.global_weierstrass_kT_bad_fiber_card_le
#print axioms BirkarProblem6.TensorGeometry.global_weierstrass_kT_rational_and_k3_bad_fiber_card_le
#print axioms BirkarProblem6.TensorGeometry.explicit_k3_global_kT_product_formula
#print axioms BirkarProblem6.TensorGeometry.weierstrassSurfacePriceInput_uniform
#print axioms BirkarProblem6.TensorGeometry.exists_weierstrass_sylvester_surface_priceInput
#print axioms BirkarProblem6.TensorGeometry.weierstrass_kT_presentation_slack
#print axioms BirkarProblem6.TensorGeometry.weierstrass_surface_uniform_codim1_threshold
#print axioms BirkarProblem6.TensorGeometry.weierstrass_surface_uniform_codim1_threshold_zero_boundary

-- TensorGeometry.HMTCNumberFieldInstances (§7 instances: ℚ(i) Gaussian-norm place package, rank-2 pair, non-diagonal 2×2 & 3×3 tensors)
#print axioms BirkarProblem6.TensorGeometry.gaussianNormSq
#print axioms BirkarProblem6.TensorGeometry.gaussianNormSq_cast
#print axioms BirkarProblem6.TensorGeometry.gaussianNormSq_eq_zero_iff
#print axioms BirkarProblem6.TensorGeometry.gaussianNormPlaces
#print axioms BirkarProblem6.TensorGeometry.gaussianPlaceExp
#print axioms BirkarProblem6.TensorGeometry.gaussian_norm_product_formula
#print axioms BirkarProblem6.TensorGeometry.sum_factorization_log_eq_of_subset
#print axioms BirkarProblem6.TensorGeometry.GaussianIntFam
#print axioms BirkarProblem6.TensorGeometry.gaussianPlacePriceInput
#print axioms BirkarProblem6.TensorGeometry.gaussianPlacePriceInput_uniform
#print axioms BirkarProblem6.TensorGeometry.gaussianPlace_uniform_codim1_klt_threshold
#print axioms BirkarProblem6.TensorGeometry.GaussianPairFam
#print axioms BirkarProblem6.TensorGeometry.gaussianPairPlaces
#print axioms BirkarProblem6.TensorGeometry.gaussianPairPlaceExp
#print axioms BirkarProblem6.TensorGeometry.gaussianPair_comparison_le
#print axioms BirkarProblem6.TensorGeometry.gaussianTwoRankPriceInput
#print axioms BirkarProblem6.TensorGeometry.gaussianTwoRank_uniform_threshold
#print axioms BirkarProblem6.TensorGeometry.one_le_frobeniusNorm_of_det_ne_zero
#print axioms BirkarProblem6.TensorGeometry.matrixPriceInputOfSmith
#print axioms BirkarProblem6.TensorGeometry.nondiagMatrix2
#print axioms BirkarProblem6.TensorGeometry.nondiagMatrix2PriceInput
#print axioms BirkarProblem6.TensorGeometry.nondiagMatrix2_threshold
#print axioms BirkarProblem6.TensorGeometry.nondiagMatrix3
#print axioms BirkarProblem6.TensorGeometry.nondiagMatrix3PriceInput
#print axioms BirkarProblem6.TensorGeometry.nondiagMatrix3_threshold

-- StringTheory.ScalarDiscConverse (char-0 Δ₀ ≠ λ h⁶ finiteness converse & exact ↔ boundary over ℂ)
#print axioms BirkarProblem6.StringTheory.const_of_dvd_const_poly
#print axioms BirkarProblem6.StringTheory.const_of_dvd_const_poly_general
#print axioms BirkarProblem6.StringTheory.isHomogeneous_of_dvd
#print axioms BirkarProblem6.StringTheory.isHomogeneous_of_eq_C_mul_pow_six
#print axioms BirkarProblem6.StringTheory.scalarDisc_derivation_converse
#print axioms BirkarProblem6.StringTheory.scalarDisc_derivation_converse_homogeneous
#print axioms BirkarProblem6.StringTheory.scalarDisc_bounded_fiber_finite
#print axioms BirkarProblem6.StringTheory.scalarDisc_homogeneous_fiber_finite
#print axioms BirkarProblem6.StringTheory.scalarDisc_homogeneous_fiber_finite_of_not_sixth_power
#print axioms BirkarProblem6.StringTheory.scalarDisc_i0star_infinite_mvpoly_complex
#print axioms BirkarProblem6.StringTheory.scalarDisc_homogeneous_boundary_iff_complex
#print axioms BirkarProblem6.StringTheory.scalarDisc_bounded_boundary_iff_complex
#print axioms BirkarProblem6.StringTheory.scalarDisc_P1_boundary_iff_complex
#print axioms BirkarProblem6.StringTheory.scalarDisc_P2_boundary_iff_complex
-- StringTheory.ScalarDiscConverseDelPezzo (del Pezzo P1xP1 & Bl_r P2 scalar-discriminant converse: bihomogeneous UFD & linear-system injective pullback)
#print axioms BirkarProblem6.StringTheory.isWeightedHomogeneous_of_dvd
#print axioms BirkarProblem6.StringTheory.p1xP1WeightFst
#print axioms BirkarProblem6.StringTheory.p1xP1WeightSnd
#print axioms BirkarProblem6.StringTheory.IsBihomogeneous
#print axioms BirkarProblem6.StringTheory.IsBihomogeneous.C_mul
#print axioms BirkarProblem6.StringTheory.IsBihomogeneous.mul
#print axioms BirkarProblem6.StringTheory.IsBihomogeneous.pow
#print axioms BirkarProblem6.StringTheory.IsBihomogeneous.add
#print axioms BirkarProblem6.StringTheory.IsBihomogeneous.totalDegree_le
#print axioms BirkarProblem6.StringTheory.isBihomogeneous_of_eq_C_mul_pow_six
#print axioms BirkarProblem6.StringTheory.scalarDisc_p1xP1_fiber_finite
#print axioms BirkarProblem6.StringTheory.scalarDisc_p1xP1_boundary_iff_complex
#print axioms BirkarProblem6.StringTheory.scalarDisc_p1xP1_anticanonical_fiber_finite
#print axioms BirkarProblem6.StringTheory.scalarDisc_p1xP1_anticanonical_boundary_iff_complex
#print axioms BirkarProblem6.StringTheory.scalarDisc_p1xP1_cy3_boundary_iff_complex
#print axioms BirkarProblem6.StringTheory.p1xP1_anticanonical_self_intersection
#print axioms BirkarProblem6.StringTheory.shiftAtPoint
#print axioms BirkarProblem6.StringTheory.shiftAtPoint_X
#print axioms BirkarProblem6.StringTheory.shiftAtPoint_C
#print axioms BirkarProblem6.StringTheory.shiftAtPoint_injective
#print axioms BirkarProblem6.StringTheory.VanishesAtPoint
#print axioms BirkarProblem6.StringTheory.vanishesAtPoint_iff_order
#print axioms BirkarProblem6.StringTheory.vanishesAtPoint_zero
#print axioms BirkarProblem6.StringTheory.vanishesAtPoint_add
#print axioms BirkarProblem6.StringTheory.vanishesAtPoint_C_mul
#print axioms BirkarProblem6.StringTheory.vanishesAtPoint_mul
#print axioms BirkarProblem6.StringTheory.vanishesAtPoint_pow
#print axioms BirkarProblem6.StringTheory.vanishesAtPoint_of_pow_six
#print axioms BirkarProblem6.StringTheory.BlSection
#print axioms BirkarProblem6.StringTheory.blSectionSubmodule
#print axioms BirkarProblem6.StringTheory.mem_blSectionSubmodule
#print axioms BirkarProblem6.StringTheory.BlSection.totalDegree_le
#print axioms BirkarProblem6.StringTheory.blPullbackLinearMap
#print axioms BirkarProblem6.StringTheory.blPullbackLinearMap_injective
#print axioms BirkarProblem6.StringTheory.blPullbackLinearMap_coe
#print axioms BirkarProblem6.StringTheory.BlSection_of_eq_C_mul_pow_six
#print axioms BirkarProblem6.StringTheory.scalarDisc_bl_fiber_finite
#print axioms BirkarProblem6.StringTheory.scalarDisc_bl_boundary_iff_complex
#print axioms BirkarProblem6.StringTheory.scalarDisc_bl_cy3_boundary_iff_complex
#print axioms BirkarProblem6.StringTheory.delPezzoFamily_bl_anticanonicalDeg_bounds
#print axioms BirkarProblem6.StringTheory.scalarDisc_bl_delPezzo_boundary_iff_complex
-- StringTheory.P1xP1Scheme (scheme-level ℙ¹×ℙ¹: four affine charts, cocycle, scheme, 𝒪(a,b) transition units)
#print axioms BirkarProblem6.StringTheory.P1xP1.p1x1Other
#print axioms BirkarProblem6.StringTheory.P1xP1.p1x1Fac
#print axioms BirkarProblem6.StringTheory.P1xP1.p1x1Elem
#print axioms BirkarProblem6.StringTheory.P1xP1.p1x1Phi
#print axioms BirkarProblem6.StringTheory.P1xP1.p1x1Phi_elem
#print axioms BirkarProblem6.StringTheory.P1xP1.p1x1Phi_invSelf
#print axioms BirkarProblem6.StringTheory.P1xP1.p1x1GlueSpec
#print axioms BirkarProblem6.StringTheory.P1xP1.p1x1GlueSpec_hcocycle
#print axioms BirkarProblem6.StringTheory.P1xP1.p1x1Glue
#print axioms BirkarProblem6.StringTheory.P1xP1.p1x1Base
#print axioms BirkarProblem6.StringTheory.P1xP1.p1x1OabUnit
#print axioms BirkarProblem6.StringTheory.P1xP1.p1x1OabUnit_coe

-- StringTheory.ScalarDiscConverseFunctionField (general C(B) Lang-Neron boundary: base-field derivation datum, discriminant rigidity, and the pinned openai/math scope obstruction recorded as a mirror)
#print axioms BirkarProblem6.StringTheory.DiscDerivation
#print axioms BirkarProblem6.StringTheory.ScalarDiscBoundaryAt
#print axioms BirkarProblem6.StringTheory.scalarDiscBoundaryAt_of_discDerivation
#print axioms BirkarProblem6.StringTheory.mvDeriv_eq_zero_of_not_sixth_power
#print axioms BirkarProblem6.StringTheory.mvDeriv_eq_zero_iff_descends
#print axioms BirkarProblem6.StringTheory.derivative_eq_zero_iff_exists_C
#print axioms BirkarProblem6.StringTheory.BaseDerivationInput
#print axioms BirkarProblem6.StringTheory.baseDerivationInput_polynomial
#print axioms BirkarProblem6.StringTheory.CBBaseDerivationInput
#print axioms BirkarProblem6.StringTheory.scalarDiscBoundaryAt_of_cBBaseDerivationInput
#print axioms BirkarProblem6.StringTheory.UpstreamGlobalBaseMirror
#print axioms BirkarProblem6.StringTheory.upstreamGlobalBaseMirror_charP_prime
#print axioms BirkarProblem6.StringTheory.upstreamGlobalBaseMirror_p_pos
#print axioms BirkarProblem6.StringTheory.upstreamGlobalBaseMirror_not_charZero
#print axioms BirkarProblem6.StringTheory.upstreamGlobalBaseMirror_no_injective_ringHom
#print axioms BirkarProblem6.StringTheory.upstreamGlobalBaseMirror_no_injective_complexHom

-- Rules.WeierstrassFamilySlcAndLiteralA3 (proper ℙ^m projection, global (4,6) minimality, I₀ ∪ I₁ literal A3 & fiberwise slc)
#print axioms BirkarProblem6.Rules.projSpaceOver_isProper
#print axioms BirkarProblem6.Rules.projSpaceOver_isClosedMap
#print axioms BirkarProblem6.Rules.projOneOver_isProper
#print axioms BirkarProblem6.Rules.projOneOver_isClosedMap
#print axioms BirkarProblem6.Rules.projSpacePullback_isProper
#print axioms BirkarProblem6.Rules.projSpacePullback_isClosedMap
#print axioms BirkarProblem6.Rules.isClosed_image_proj_toSpecZero
#print axioms BirkarProblem6.Rules.isOpen_compl_image_proj_toSpecZero
#print axioms BirkarProblem6.Rules.isClosed_nonMinimalProj_over_base
#print axioms BirkarProblem6.Rules.isOpen_minimalProj_over_base
#print axioms BirkarProblem6.Rules.isClosed_image_projSpace_toSpec
#print axioms BirkarProblem6.Rules.isOpen_compl_image_projSpace_toSpec
#print axioms BirkarProblem6.Rules.isClosed_image_projOne_toSpec
#print axioms BirkarProblem6.Rules.isOpen_compl_image_projOne_toSpec
#print axioms BirkarProblem6.Rules.projSpace_toSpec_asIdeal
#print axioms BirkarProblem6.Rules.projSpace_map_toSpec_apply
#print axioms BirkarProblem6.Rules.projPointEvalHom_coeff
#print axioms BirkarProblem6.Rules.projPointOfTuple_mem_iff_of_isHomogeneous
#print axioms BirkarProblem6.Rules.projPointOfTuple_toSpec_asIdeal
#print axioms BirkarProblem6.Rules.mvHasseDeriv_coeff
#print axioms BirkarProblem6.Rules.mvHasseDeriv_zero
#print axioms BirkarProblem6.Rules.mvHasseDeriv_add
#print axioms BirkarProblem6.Rules.mvHasseDeriv_C_mul
#print axioms BirkarProblem6.Rules.mvHasseDeriv_map
#print axioms BirkarProblem6.Rules.mvHasseDeriv_isHomogeneous
#print axioms BirkarProblem6.Rules.mvHasseDeriv_eq_zero_of_degree_gt
#print axioms BirkarProblem6.Rules.mvHasseDeriv_exists_isHomogeneous
#print axioms BirkarProblem6.Rules.mvTaylor_coeff
#print axioms BirkarProblem6.Rules.homogeneous_dvd_pow_iff_mvHasseDeriv_zero
#print axioms BirkarProblem6.Rules.nonMinimalProjLocus46_eq_zeroLocus_homogIdeal
#print axioms BirkarProblem6.Rules.isClosed_nonMinimalProjLocus46
#print axioms BirkarProblem6.Rules.isClosed_nonMinimalBaseSet46
#print axioms BirkarProblem6.Rules.minOpens46_isOpen
#print axioms BirkarProblem6.Rules.minOpens46_eq_compl
#print axioms BirkarProblem6.Rules.mem_nonMinimalProjLocus46_P1_iff
#print axioms BirkarProblem6.Rules.nonMinimalProjLocus46_comap_subset
#print axioms BirkarProblem6.Rules.nonMinimalBaseSet46_image_subset
#print axioms BirkarProblem6.Rules.minOpens46_preimage_le
#print axioms BirkarProblem6.Rules.minOpens46_preimage_eq
#print axioms BirkarProblem6.Rules.minOpens46_baseChange_closed
#print axioms BirkarProblem6.Rules.univFormFP1_isHomogeneous
#print axioms BirkarProblem6.Rules.univFormGP1_isHomogeneous
#print axioms BirkarProblem6.Rules.univMinOpens46P1_preimage_eq
#print axioms BirkarProblem6.Rules.minOpens46_s4_t6_eq_top
#print axioms BirkarProblem6.Rules.weierstrassSmoothOrNodalScheme16_isReduced
#print axioms BirkarProblem6.Rules.weierstrassSmoothOrNodalScheme16_isLocallyNoetherian
#print axioms BirkarProblem6.Rules.weierstrassSmoothOpensOver_le_smoothOrNodalOver
#print axioms BirkarProblem6.Rules.weierstrassSmoothParamOpens_le_smoothOrNodal
#print axioms BirkarProblem6.Rules.weierstrassSmoothParamOpens16_le_smoothOrNodal16
#print axioms BirkarProblem6.Rules.weierstrassSmoothOpens16_lt_smoothOrNodal16
#print axioms BirkarProblem6.Rules.weierstrassSmoothOrNodalOpens16_eq_minOpens46
#print axioms BirkarProblem6.Rules.factors_through_smoothOrNodal_iff
#print axioms BirkarProblem6.Rules.smoothOrNodal_baseChange_closed
#print axioms BirkarProblem6.Rules.literal_a3_on_smooth_min_locus
#print axioms BirkarProblem6.Rules.weierstrassSmoothOrNodalRuleNoInput_toNatTrans
#print axioms BirkarProblem6.Rules.weierstrass_smooth_I0_no_singular_prime
#print axioms BirkarProblem6.Rules.weierstrass_smooth_I0_every_point_smooth_chart
#print axioms BirkarProblem6.Rules.nodal_fg_ne_zero
#print axioms BirkarProblem6.Rules.nodal_relations
#print axioms BirkarProblem6.Rules.nodal_cubic_factorization
#print axioms BirkarProblem6.Rules.nodal_point_equation_and_singular
#print axioms BirkarProblem6.Rules.nodal_shifted_equation_and_tangent_cone
#print axioms BirkarProblem6.Rules.nodal_unique_singular_point
#print axioms BirkarProblem6.Rules.weierstrass_infinity_smooth_open
#print axioms BirkarProblem6.Rules.weierstrass_infinity_disjoint_affineChart
#print axioms BirkarProblem6.Rules.weierstrass_infinity_disjoint_nodal_singular
#print axioms BirkarProblem6.Rules.weierstrass_infinity_jacobian_link
#print axioms BirkarProblem6.Rules.I1_discriminant_and_total_space_smooth
#print axioms BirkarProblem6.Rules.smoothOrNodal16_fiber_dichotomy
#print axioms BirkarProblem6.Rules.isFiberSLC_smoothOrNodal
#print axioms BirkarProblem6.Rules.smooth_locus_ampleness_and_stability
#print axioms BirkarProblem6.Rules.nodal_I1_ampleness_and_stability
#print axioms BirkarProblem6.Rules.nodal_I1_inv_grid_stability

-- StringTheory.WeierstrassSchemeDemarkingModel (scheme-level X_{f,g} ⊂ ℙ_{ℙ²_k}(𝒪 ⊕ 𝒪(6) ⊕ 𝒪(9)), 𝒪_P(1) pushforward, σ/π, 3σ, partial DemarkingCore)
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.specAwayPullbackIso
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.AffineGlueSpec.toGlueData
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.AffineGlueSpec.mem_opensRange_ι_iff
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.AffineGlueSpec.quotient
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.AffineGlueSpec.quotientIncl
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.AffineGlueSpec.quotientIncl_isClosedImmersion
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.p2GlueSpec_hcocycle
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.p2GlueToProjectiveSpace_preimage_coordinateOpen
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.p2GlueToProjectiveSpace_isIso
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.p2BaseIsoProjectiveSpace
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.baseTrans_dehomP2_homogeneous
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.bundleGlueSpec_hcocycle
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.bundleProj
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.bundleProjToP2
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.bundleO1TwistGlobalEquiv
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.bundleO1GlobalEquiv
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.bundleO1GlobalEquivField
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.cechTwistGlobal_subsingleton_of_neg
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.cechTwistGlobalEquivHomog
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.cechTwistGlobalEquivH0
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.bundleTrans_weierstrassChartPoly
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassIdeal_compat
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassIncl_isClosedImmersion
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassSigma_comp_pi
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassSigmaP2_comp_piP2
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassPi_surjective
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrassPiP2_surjective
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrass_hsec
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrass_hsecP2
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.p2BasePt_exists_of_overSpec
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.fiberAffPt_comp_pi
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrass_fiber_point_equation
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.fiberAffPt_zero_eq_sigma
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrass_fiber_infinite_and_ne_sigma
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.secV_mul_secH
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.sigmaChartHom_secH
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.secH_transition
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.secU_transition
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.secV_transition
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.sigmaChartHom_ker
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.secLocal_span_V_eq_pow
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.secLocalSigmaHom_surjective
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.secLocalSigmaHom_ker
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.secLocal_u_mem_nonZeroDivisors
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.secLocalDivU_ker_eq
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.secLocalDivV_ker_eq_pow
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.secLocalDivV_ker_eq_sigma_ker_pow
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.WeierstrassCY3DemarkingResidual.toDemarkingCore
#print axioms BirkarProblem6.StringTheory.WeierstrassScheme.weierstrass_cy3_demarking_of_residual
