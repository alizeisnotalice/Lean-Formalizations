module
public import R532.ActualTimeSummation

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 2000000

namespace ActualTimeFamily

def adjointSumConstant (F:ActualTimeFamily):ℝ:=
  F.constant^F.p*F.summationConstant

theorem adjointSumConstant_nonneg (F:ActualTimeFamily):0≤F.adjointSumConstant:=
  mul_nonneg (Real.rpow_nonneg F.constant_pos.le _) F.summationConstant_nonneg

/-- Theorem 4.2, adjoint summation. Uniform in every selected-time
test with finite support; no size or support condition on the kernel
beyond the two original endpoint hypotheses. -/
theorem actual_adjoint_summation (F:ActualTimeFamily)(hpq:F.v⁻¹<F.p)
    (E:Set ℝ)(hE:MeasurableSet E)(hV:volume E≠⊤)(h:ℝ→ℂ)(hh:ActualSupportedTest E h):
    let L:ℝ:=(volume E).toReal
    let u:ActualL2:=(actualSupportedTest_memLp hh hE hV).toLp h
    (∀j,F.adjointENorm u j≠⊤)∧
    Summable (fun j=>(F.adjointENorm u j).toReal^F.p)∧
    (∑'j,(F.adjointENorm u j).toReal^F.p)≤F.adjointSumConstant*L^(F.v*F.p):=by
  intro L u
  have hFin:∀j,F.adjointENorm u j≠⊤:=fun j=>ne_top_of_le_ne_top ENNReal.ofReal_ne_top (F.full E hE hV h hh j)
  refine ⟨hFin,?_⟩
  by_cases hV0:volume E=0
  · have hu:u=0:=actualSupportedTest_Lp_zero hh hE hV0
    have hz(j):F.adjointENorm u j=0:=by
      unfold adjointENorm
      rw [hu,map_zero,eLpNorm'_congr_ae (Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=volume)),eLpNorm'_zero (zero_lt_one.trans F.hp)]
    have hzero:(fun j=>(F.adjointENorm u j).toReal^F.p)=(fun _=>0):=by
      funext j
      simp [hz,Real.zero_rpow (zero_lt_one.trans F.hp).ne']
    rw [hzero]
    exact ⟨summable_zero,by rw [tsum_zero];exact mul_nonneg F.adjointSumConstant_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)⟩
  have hL:0<L:=ENNReal.toReal_pos hV0 hV
  obtain ⟨hS,hB⟩:=F.actual_normalized_summation hpq E hE hV0 hV h hh
  let A:=F.constant*L^F.v
  have hA:0<A:=mul_pos F.constant_pos (Real.rpow_pos_of_pos hL _)
  have hEq(j): (F.adjointENorm u j).toReal^F.p=A^F.p*(F.normalized u L j)^F.p:=by
    unfold normalized
    rw [←Real.mul_rpow hA.le (div_nonneg ENNReal.toReal_nonneg hA.le)]
    congr 1
    change _=A*((F.adjointENorm u j).toReal/A)
    field_simp
  simp_rw [hEq]
  refine ⟨hS.mul_left _,?_⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg hA.le _)).trans_eq ?_
  dsimp [A,adjointSumConstant]
  rw [Real.mul_rpow F.constant_pos.le (Real.rpow_nonneg hL.le _),←Real.rpow_mul hL.le]
  ring

end ActualTimeFamily
end
end R532
