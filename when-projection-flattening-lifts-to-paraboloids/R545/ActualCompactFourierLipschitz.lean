module
public import R545.ActualGaussianProductAmplitude
public import R543.ActualGroupedMeasure

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000

theorem complex_unit_exp_difference (u v:ℝ):
    ‖Complex.exp (Complex.ofReal u*Complex.I)-Complex.exp (Complex.ofReal v*Complex.I)‖≤2*|u-v|:=by
  let z:=Complex.ofReal (u-v)*Complex.I
  have hZ:‖z‖=|u-v|:=by dsimp[z];rw[norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs]
  by_cases h:|u-v|≤1
  · have hEq:Complex.exp (Complex.ofReal u*Complex.I)-Complex.exp (Complex.ofReal v*Complex.I)=
      Complex.exp (Complex.ofReal v*Complex.I)*(Complex.exp z-1):=by
      rw[mul_sub,←Complex.exp_add,mul_one]
      congr 2
      dsimp[z];push_cast;ring
    rw[hEq,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,←hZ]
    exact Complex.norm_exp_sub_one_le (hZ.symm ▸ h)
  · have hNorm:=norm_sub_le (Complex.exp (Complex.ofReal u*Complex.I)) (Complex.exp (Complex.ofReal v*Complex.I))
    rw[Complex.norm_exp_ofReal_mul_I,Complex.norm_exp_ofReal_mul_I] at hNorm
    exact hNorm.trans (by linarith[le_of_not_ge h])

theorem actual_fourierMeasure_compact_lipschitz {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    {B:ℝ}(hB:0≤B)(hSupp:∀ᵐx∂μ,‖x‖≤B)(ξ η:EVec d):
    ‖fourierMeasure μ ξ-fourierMeasure μ η‖≤4*Real.pi*B*‖ξ-η‖:=by
  rw[fourierMeasure,fourierMeasure,charFun_apply,charFun_apply,
    ←integral_sub (fourierPhase_integrable ξ μ) (fourierPhase_integrable η μ)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hInt:Integrable (fun x:EVec d=>‖Complex.exp (⟪x,-(2*Real.pi)•ξ⟫*Complex.I)-
      Complex.exp (⟪x,-(2*Real.pi)•η⟫*Complex.I)‖) μ:=
    ((fourierPhase_integrable ξ μ).sub (fourierPhase_integrable η μ)).norm
  calc
    _≤∫_:EVec d,4*Real.pi*B*‖ξ-η‖∂μ:=by
      apply integral_mono_ae hInt (integrable_const _)
      filter_upwards[hSupp] with x hx
      have hh:=complex_unit_exp_difference ⟪x,-(2*Real.pi)•ξ⟫ ⟪x,-(2*Real.pi)•η⟫
      refine hh.trans ?_
      rw[←inner_sub_right,←smul_sub,real_inner_smul_right,abs_mul,abs_neg,abs_of_nonneg (by positivity)]
      have hi:=abs_real_inner_le_norm x (ξ-η)
      calc
        _≤2*((2*Real.pi)*(‖x‖*‖ξ-η‖)):=by gcongr
        _≤_:=by rw[show 4*Real.pi*B*‖ξ-η‖=2*((2*Real.pi)*(B*‖ξ-η‖)) by ring];gcongr
    _=_:=by simp

theorem actual_sequence_from_finite_history {A:Type*}(P:∀n:ℕ,(Fin n→A)→A→Prop)
    (h:∀n:ℕ,∀v:Fin n→A,∃b,P n v b):
    ∃v:ℕ→A,∀n,P n (fun i:Fin n=>v i.val) (v n):=by
  let f:(n:ℕ)→((m:ℕ)→m<n→A)→A:=fun n prev=>Classical.choose (h n (fun i=>prev i.val i.isLt))
  let v:ℕ→A:=fun n=>Nat.strongRecOn n f
  refine ⟨v,fun n=>?_⟩
  have hEq:v n=f n (fun m _=>v m):=Nat.strongRecOn_eq f n
  exact hEq ▸ (Classical.choose_spec (h n (fun i:Fin n=>v i.val)))

end
end R545.Actual
