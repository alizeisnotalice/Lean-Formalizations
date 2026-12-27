module

public import Caloric.ActualContractionBudget
public import Caloric.ActualJointClockAge
public import Caloric.ActualJointListContact
public import Caloric.ActualNormalizedClockList
public import Caloric.ActualPositiveTransportSchur
public import Caloric.ActualNormalizedRowCell
public import Caloric.ActualNormalizedRowGlobal
public import Caloric.ActualStaticColumnEnvelope
public import Caloric.ActualStaticColumnTimeBudget
public import Caloric.ActualStaticPhaseColumn
public import Caloric.ActualNormalizedColumnGlobal

@[expose] public section


-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_contraction_row1_rational
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_contraction_row2_rational
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_contraction_row1_dimension_slack
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_contraction_row2_dimension_slack
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_contraction_aux_scalars
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_rpow_two_small_lt_c
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_fixed_pole_excess_exact
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_all_pole_excess_exact
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jointListOpen_measurableSet
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jointListSwitch_measurableSet
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jointAgeCandidate_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jointCappedAge_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jointCappedAge_eq_last
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jointActualAgeWeight_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jointActualAgeWeight_finite
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualListDomain_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualListDomain_joint_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_list_exit_joint_closed_by
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualListExitTime_joint_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualListContactPoint_joint_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualListContactPoint_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.normalizedListScale_ge_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.normalizedListLength_power
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.normalizedListLength_ge_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.normalizedListLength_newest
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.normalizedListOnset_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.normalizedListOnset_gap
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.normalizedListOnset_integer_gap
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.normalizedListOnsetAll_source_gap
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.normalizedListDomain_eq_source
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.normalizedList_future_starts
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.normalizedList_past_ends
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.normalizedList_newest_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_positive_transport_energy
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.normalizedNewestOpen_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.normalizedNewestOpen_subset
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.negative_nine_sixteen_half_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_normalized_unit_row_cell
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.fullGroupUnitAction_tsum
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_normalized_unit_row_global
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.static_group_weighted_sum_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_ofReal_double_sum
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_small_static_column
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_large_static_column
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_column_short_power_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.literal_large_delay_tsum
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.separated_large_delays_tsum
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.separated_short_delays_tsum
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_merged_closure_delay_budget
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_column_budget_arithmetic
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.earlyPhaseTest_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_phase_column_density_inequality
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_normalized_early_phase_column
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_future_merged_factor_budget
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_age_future_early_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_normalized_full_column

-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.totalUnitSurvivorDensity_domain_congr
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_static_column_commute
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.killedJointDensity_domain_congr
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_weighted_column_short_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.fullGroupHitTest_fixed_measurable
