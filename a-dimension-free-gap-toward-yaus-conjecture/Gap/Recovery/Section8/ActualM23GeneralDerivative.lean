module
public import Gap.Recovery.Section8.ActualM20ScalarAnnulusDifference
public import Gap.Recovery.Section10.PhaseDyadicAnnulus
public import Gap.Recovery.Section8.ActualM20VectorComponents
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Rough Components
open scoped ENNReal ContDiff Topology InnerProductSpace Interval TensorProduct
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
def M23GeneralDerivative (A:Amb n→End n)(dg:ℝ→Amb n→Amb n)(t:ℝ)(x:Amb n):RoundBivector n:=
  sphereBivectorCLM n x (A x (dg t x))

set_option maxHeartbeats 1200000 in
theorem M23GeneralDerivative_measurable (pair:SmoothPair ρ A){dg:ℝ→Amb n→Amb n}(hd:Measurable (Function.uncurry dg)):
    Measurable (Function.uncurry (M23GeneralDerivative A dg)):=by
  let arg(q:ℝ×Amb n):Amb n×Amb n:=(q.2,dg q.1 q.2)
  have harg:Measurable arg:=measurable_snd.prodMk hd
  have hA:Continuous (fun q:Amb n×Amb n=>sphereBivectorCLM n q.1 (A q.1 q.2)):=bivec_map_continuous pair.2.1.continuous
  change Measurable ((fun q:Amb n×Amb n=>sphereBivectorCLM n q.1 (A q.1 q.2)) ∘ arg)
  exact hA.measurable.comp harg

set_option maxHeartbeats 1500000 in
theorem M23_general_derivative_annulus_coordinate (hn:0<n)(p:RoundDensityBounds ρ)(pair:SmoothPair ρ A)
    {g:ℝ→Amb n→ℝ}{dg:ℝ→Amb n→Amb n}{t:ℝ}(hg:VolumeHOne (g t) (dg t))
    {a l:ℝ}(ha:0<a)(hal:a≤l)(x:Amb n)(e:RoundBivector n):
    ⟪e,∫v in a..l,fixedSpaceHeat n v (killingCurrent (weakChargeCurrent ρ A (dg t))) x⟫_ℝ=
      ∫v in a..l,∫y,kernel n v x y•⟪e,M23GeneralDerivative A dg t y⟫_ℝ∂weighted ρ:=by
  let R:=killingCurrent (weakChargeCurrent ρ A (dg t))
  have hR:MemLp R 2 (round n):=phase_killingCurrent_memLp hn (weak_current_memLp pair p hg.2.1)
  have hT:IntervalIntegrable (fun v=>fixedSpaceHeat n v R x) volume a l:=
    (phase_fixedSpace_heat_time_continuous hn ha hR x).intervalIntegrable_of_Icc hal
  change (innerSL ℝ e) (∫v in a..l,fixedSpaceHeat n v R x)=_
  rw [←(innerSL ℝ e).intervalIntegral_comp_comm hT]
  apply intervalIntegral.integral_congr
  intro v hv
  have hv':v∈Icc a l:=by simpa only [uIcc_of_le hal] using hv
  dsimp only
  rw [phase_fixedSpaceHeat_probe_weak hn (ha.trans_le hv'.1) (hR.integrable (by norm_num))]
  rw [heatApply,ite_eq_right (ha.trans_le hv'.1).ne',weighted_integral_eq_mul pair]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  unfold R killingCurrent weakChargeCurrent M23GeneralDerivative
  change kernel n v x y*⟪e,sphereBivectorCLM n y (ρ y•A y (dg t y))⟫_ℝ=
    ρ y*(kernel n v x y*⟪e,sphereBivectorCLM n y (A y (dg t y))⟫_ℝ)
  rw [map_smul]
  change kernel n v x y*(innerSL ℝ e) (ρ y•sphereBivectorCLM n y (A y (dg t y)))=ρ y*(kernel n v x y*(innerSL ℝ e) (sphereBivectorCLM n y (A y (dg t y))))
  rw [map_smul,smul_eq_mul]
  ring
end YauGap.Recovery
