module
public import Gap.Recovery.Section10.ActualPhaseScoreIntegrability
public import Gap.Recovery.Section10.ActualPhaseBivectorKernel

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Metric
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Interval

theorem actual_phase_trace_angle_range {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}
    (H:SmoothPair ρ A){x y:Amb n}(hx:‖x‖=Real.sqrt n)(hy:‖y‖=Real.sqrt n):
    roundNormalTraceAngle n A x y∈Icc (0:ℝ) 1:=by
  obtain ⟨p,ν,_,hS⟩:=smoothPair_normal_sampling hn H
  let X:{x:Amb n//‖x‖=Real.sqrt n}:=⟨x,hx⟩
  obtain ⟨hp,hMass,hν,hB⟩:=hS X
  have he:roundNormalTraceAngle n A x y=∑i,p X i*projectedLineGap n A (sphereBivector n x (ν X i)) y:=
    Comparison.exterior_avg (p X) (ν X) hMass hB y
  rw [he]
  constructor
  · exact Finset.sum_nonneg fun i _=>mul_nonneg (hp i)
      (projectedLineGap_and_normal_CS hn H hy (norm_sphereBivector hn hx (hν i).1 (hν i).2) 0).1
  · rw [←hMass]
    exact Finset.sum_le_sum fun i _=>mul_le_of_le_one_right (hp i)
      (projectedLineGap_and_normal_CS hn H hy (norm_sphereBivector hn hx (hν i).1 (hν i).2) 0).2.1

theorem actual_phase_trace_integrable_time {n:ℕ}(hn:0<n)
    {ρ:Amb n→ℝ}{A:Amb n→End n}(H:SmoothPair ρ A){x:Amb n}
    {a b:ℝ}(ha:0<a)(hab:a≤b)
    {W:Amb n→ℝ}(hW:MemLp W 2 (weighted ρ)):
    IntervalIntegrable (fun l=>∫y,kernel n l x y*W y*roundNormalTraceAngle n A x y∂weighted ρ) volume a b:=by
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=H.2.2.1.1
  let S:=sphere (0:Amb n) (Real.sqrt n)
  have hS:∀ᵐy∂τ,y∈S:=H.2.2.1.2.1.mono fun y hy=>mem_sphere_zero_iff_norm.mpr hy
  let W₂:=hW.toLp W
  let K:ℝ×Amb n→ℝ:=fun p=>series n 0 0 (max a p.1) (coord x p.2)
  have hK:Continuous K:=eval_series_continuous hn 0 ha continuous_fst ((coord_smooth x).continuous.comp continuous_snd)
  have hK' : ContinuousOn (Function.uncurry (fun l y=>kernel n l x y*roundNormalTraceAngle n A x y))
      (Icc a b ×ˢ S):=by
    apply (hK.mul ((roundNormalTraceAngle_continuous H.2.1.continuous).comp (continuous_const.prodMk continuous_snd))).continuousOn.congr
    intro p hp
    change _=series n 0 0 (max a p.1) (coord x p.2)*roundNormalTraceAngle n A x p.2
    rw [max_eq_right hp.1.1]
    rfl
  have hC:=continuousOn_moving_kernel_pairing (isCompact_sphere _ _) hS
    (isClosed_Icc (a:=a) (b:=b)) hK' (g:=fun _=>W₂) continuousOn_const
  apply (hC.congr ?_).intervalIntegrable_of_Icc hab
  intro l hl
  apply integral_congr_ae
  filter_upwards [hW.coeFn_toLp] with y hy
  change kernel n l x y*W y*roundNormalTraceAngle n A x y=
      W₂ y • (kernel n l x y*roundNormalTraceAngle n A x y)
  rw [show W₂ y=W y from hy,smul_eq_mul]
  ring

end YauGap.Recovery
