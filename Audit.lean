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
