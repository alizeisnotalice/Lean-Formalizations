module

public import Gap.Recovery.Section10.ActualRetainedPhaseAnnulusScore
public import Gap.Moving.MovingKernelContinuity

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Metric
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Interval

/-- Both positive-time kernel factors in M19 are jointly continuous on the
compact physical sphere and on any strict positive time interval.
A bounded/measurable spatial source therefore needs no time-smoothness
hypothesis for these integrals. -/
theorem actual_phase_score_kernel_continuousOn {n:ℕ}(hn:0<n)
    {ρ:Amb n→ℝ}{A:Amb n→End n}(H:SmoothPair ρ A){x:Amb n}(hx:‖x‖=Real.sqrt n)
    {a b:ℝ}(ha:0<a):
    ContinuousOn (Function.uncurry (fun l y=>normalScoreEnergy n A x l y))
      (Icc a b ×ˢ sphere (0:Amb n) (Real.sqrt n)):=by
  let S:=sphere (0:Amb n) (Real.sqrt n)
  let K:ℝ×Amb n→ℝ:=fun p=>series n 0 0 (max a p.1) (coord x p.2)
  let G:ℝ×Amb n→Amb n:=fun p=>series n 0 1 (max a p.1) (coord x p.2) • gradS (coord x) p.2
  have hK:Continuous K:=eval_series_continuous hn 0 ha continuous_fst ((coord_smooth x).continuous.comp continuous_snd)
  have hGv:Continuous (fun p:ℝ×Amb n=>series n 0 1 (max a p.1) (coord x p.2)):=by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (series_continuousAt hn 0 1 (ha.trans_le (le_max_left a p.1)) (coord x p.2)).comp (f:=fun q:ℝ×Amb n=>(max a q.1,coord x q.2))
      (((continuous_const.max continuous_fst).prodMk ((coord_smooth x).continuous.comp continuous_snd)).continuousAt)
  have hG:Continuous G:=hGv.smul ((contDiff_gradS (coord_smooth x)).continuous.comp continuous_snd)
  have hNum:Continuous (fun p:ℝ×Amb n=>⟪complement A p.2 (G p),G p⟫_ℝ):=
    (((continuous_complement H.2.1.continuous).comp continuous_snd).clm_apply hG).inner hG
  have hc:ContinuousOn (fun p:ℝ×Amb n=>⟪complement A p.2 (G p),G p⟫_ℝ/K p) (Icc a b ×ˢ S):=
    hNum.continuousOn.div hK.continuousOn fun p hp=>by
      have hy:‖p.2‖=Real.sqrt n:=mem_sphere_zero_iff_norm.mp hp.2
      change series n 0 0 (max a p.1) (coord x p.2)≠0
      rw [max_eq_right hp.1.1]
      exact (kernel_positive hn (ha.trans_le hp.1.1) hx hy).ne'
  apply hc.congr
  intro p hp
  have hp₀:0<p.1:=ha.trans_le hp.1.1
  change normalScoreEnergy n A x p.1 p.2 = ⟪complement A p.2 (G p),G p⟫_ℝ/K p
  simp only [normalScoreEnergy,G,K,max_eq_right hp.1.1,heatKernel_gradS_zonal hn hp₀]
  rfl

theorem actual_phase_score_integrable_time {n:ℕ}(hn:0<n)
    {ρ:Amb n→ℝ}{A:Amb n→End n}(H:SmoothPair ρ A){x:Amb n}(hx:‖x‖=Real.sqrt n)
    {a b:ℝ}(ha:0<a)(hab:a≤b){W:Amb n→ℝ}(hW:MemLp W 2 (weighted ρ)):
    IntervalIntegrable (fun l=>∫y,normalScoreEnergy n A x l y*W y∂weighted ρ) volume a b:=by
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=H.2.2.1.1
  let S:=sphere (0:Amb n) (Real.sqrt n)
  have hS:∀ᵐy∂τ,y∈S:=H.2.2.1.2.1.mono fun y hy=>mem_sphere_zero_iff_norm.mpr hy
  let W₂:=hW.toLp W
  have hC:=continuousOn_moving_kernel_pairing (isCompact_sphere _ _) hS
    (isClosed_Icc (a:=a) (b:=b)) (actual_phase_score_kernel_continuousOn hn H hx ha)
    (g:=fun _=>W₂) continuousOn_const
  apply (hC.congr ?_).intervalIntegrable_of_Icc hab
  intro l hl
  apply integral_congr_ae
  filter_upwards [hW.coeFn_toLp] with y hy
  change normalScoreEnergy n A x l y*W y=W₂ y • normalScoreEnergy n A x l y
  rw [show W₂ y=W y from hy,smul_eq_mul,mul_comm]

theorem actual_phase_angle_integrable_time {n:ℕ}(hn:0<n)
    {ρ:Amb n→ℝ}{A:Amb n→End n}(H:SmoothPair ρ A){x:Amb n}
    {e:Amb n⊗[ℝ]Amb n}{a b:ℝ}(ha:0<a)(hab:a≤b)
    {W:Amb n→ℝ}(hW:MemLp W 2 (weighted ρ)):
    IntervalIntegrable (fun l=>∫y,kernel n l x y*W y*projectedLineGap n A e y∂weighted ρ) volume a b:=by
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=H.2.2.1.1
  let S:=sphere (0:Amb n) (Real.sqrt n)
  have hS:∀ᵐy∂τ,y∈S:=H.2.2.1.2.1.mono fun y hy=>mem_sphere_zero_iff_norm.mpr hy
  let W₂:=hW.toLp W
  let K:ℝ×Amb n→ℝ:=fun p=>series n 0 0 (max a p.1) (coord x p.2)
  have hK:Continuous K:=eval_series_continuous hn 0 ha continuous_fst ((coord_smooth x).continuous.comp continuous_snd)
  have hK' : ContinuousOn (Function.uncurry (fun l y=>kernel n l x y*projectedLineGap n A e y))
      (Icc a b ×ˢ S):=by
    apply (hK.mul ((continuous_projectedLineGap H.2.1.continuous e).comp continuous_snd)).continuousOn.congr
    intro p hp
    change _=series n 0 0 (max a p.1) (coord x p.2)*projectedLineGap n A e p.2
    rw [max_eq_right hp.1.1]
    rfl
  have hC:=continuousOn_moving_kernel_pairing (isCompact_sphere _ _) hS
    (isClosed_Icc (a:=a) (b:=b)) hK' (g:=fun _=>W₂) continuousOn_const
  apply (hC.congr ?_).intervalIntegrable_of_Icc hab
  intro l hl
  apply integral_congr_ae
  filter_upwards [hW.coeFn_toLp] with y hy
  change kernel n l x y*W y*projectedLineGap n A e y=
      W₂ y • (kernel n l x y*projectedLineGap n A e y)
  rw [show W₂ y=W y from hy,smul_eq_mul]
  ring

end YauGap.Recovery
