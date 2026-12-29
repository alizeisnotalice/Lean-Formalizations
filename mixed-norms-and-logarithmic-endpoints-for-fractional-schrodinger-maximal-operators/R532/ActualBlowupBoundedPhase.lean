module
public import R532.ActualBlowupStationaryScale
public import R532.ActualBesselVaryingEnvelope

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

/-- Uniform bound for the actual spatially normalized rays whenever the
normalized time stays bounded. Both compact smoothness and signed
logarithmic parameters are retained; the unbounded improper tail is
controlled by its genuine first-derivative estimate. -/
theorem actualBlowup_bounded_ray {α slo D K:ℝ}
    (hα:0<α)(hα1:α<1)(hslo:0<slo)(hslo1:slo≤1/2)(hD:0≤D)(hK:0≤K):
    ∃H:ℝ,0<H∧∀s∈Icc slo (1/2),∀γ∈Icc (-D) D,∀κ∈Icc (-D) D,∀τ∈Icc (-D) D,
      ∀N≥1,∀T∈Icc 0 K,∀δ:ℝ,δ=1∨δ= -1→
      ‖actualEnvelopeRay α δ s γ κ τ N T‖≤H:=by
  let ε:=slo/2
  have hε:0<ε:=by dsimp[ε];positivity
  have hε1:ε≤1/4:=by dsimp[ε];linarith
  obtain ⟨C,hC,hEnv⟩:=actualBesselWeight_varying_envelope (D:=D) hslo hslo1 hε
  let B:=max 1 ((2*α*K)^(1/(1-α)):ℝ)
  have hB:1≤B:=le_max_left _ _
  let M:=8*C*(1+(1/2+3*D)/ε)
  have hM:0≤M:=by dsimp[M];positivity
  let H:=C/(1/2-ε)+C*B+M
  have hH:0<H:=by
    dsimp[H]
    have hB0:0<B:=zero_lt_one.trans_le hB
    have hDen:0<(1/2:ℝ)-ε:=by linarith
    positivity
  refine ⟨H,hH,fun s hs γ hγ κ hκ τ hτ N hN T hT δ hδ=>?_⟩
  have hs0:0<s:=hslo.trans_le hs.1
  let v:=actualEnvelopeOscillation α δ s γ κ τ N T
  have hv:=actualEnvelopeOscillation_continuous hα δ s γ κ τ N T
  have hBB:actualEnvelopeRight α T≤B:=by
    unfold actualEnvelopeRight
    exact (Real.rpow_le_rpow (mul_nonneg (by positivity) hT.1)
      (mul_le_mul_of_nonneg_left hT.2 (by positivity)) (one_div_nonneg.mpr (sub_nonneg.mpr hα1.le))).trans (le_max_right _ _)
  have hNear:‖∫y in (0:ℝ)..1,v y‖≤C/(1/2-ε):=by
    have hN' := actualEnvelope_near_zero (s:=s) (ε:=1/2+ε-s) (δ:=δ) (T:=T) (N:=N)
      hα (by linarith) hC γ κ τ (fun y hy=>by
        have h := (hEnv s hs γ hγ κ hκ τ hτ N hN y hy.1).1 hy.2
        rw [show -s-(1/2+ε-s)= -(1/2:ℝ)-ε by ring]
        exact h)
    change ‖∫y in (0:ℝ)..1,v y‖≤C/(1-s-(1/2+ε-s)) at hN'
    rwa [show 1-s-(1/2+ε-s)=1/2-ε by ring] at hN'
  have hTailBound:∀y≥1,actualBesselWeight s γ κ τ N y≤C*y^(-s+(s-ε)):=by
    intro y hy
    rw [show -s+(s-ε)= -ε by ring]
    simpa only [show -slo+ε= -ε by dsimp[ε];ring] using
      (hEnv s hs γ hγ κ hκ τ hτ N hN y (zero_lt_one.trans_le hy)).2 hy
  have hMid:‖∫y in (1:ℝ)..B,v y‖≤C*B:=by
    refine (intervalIntegral.norm_integral_le_integral_norm hB).trans ?_
    have hI:(∫y in (1:ℝ)..B,‖v y‖)≤∫y in (1:ℝ)..B,C:=by
      apply intervalIntegral.integral_mono_on hB (hv.norm.intervalIntegrable _ _) intervalIntegrable_const
      intro y hy
      change ‖v y‖≤C
      unfold v actualEnvelopeOscillation
      rw [norm_mul,actualPhaseExp_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
       abs_of_pos (actualBesselWeight_pos s γ κ τ N y)]
      exact (hTailBound y hy.1).trans (by
        rw [show -s+(s-ε)= -ε by ring]
        exact (mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hy.1 (by linarith)) hC.le).trans_eq (mul_one _))
    refine hI.trans ?_
    rw [intervalIntegral.integral_const,smul_eq_mul]
    nlinarith [hC.le]
  have hErr:=actualEnvelopeRay_error hα hα1 hT.1 hδ hs0
    (show 0<s-ε by dsimp[ε];linarith [hs.1]) (show s-ε<s by linarith)
    hC hN hB hBB γ κ τ hTailBound
  change ‖actualEnvelopeRay α δ s γ κ τ N T-(∫y in 0..B,v y)‖≤
    8*C*(1+(|s|+|γ|+|κ|+|τ|)/(s-(s-ε)))*B^(-s+(s-ε)) at hErr
  have hAbs:|s|+|γ|+|κ|+|τ|≤1/2+3*D:=by
    rw [abs_of_pos hs0]
    linarith [abs_le.2 hγ,abs_le.2 hκ,abs_le.2 hτ,hs.2]
  have hP:0≤8*C*(1+(|s|+|γ|+|κ|+|τ|)/ε):=by positivity
  have hErr':‖actualEnvelopeRay α δ s γ κ τ N T-(∫y in 0..B,v y)‖≤M:=by
    rw [show s-(s-ε)=ε by ring,show -s+(s-ε)= -ε by ring] at hErr
    refine hErr.trans ?_
    calc
      _≤8*C*(1+(|s|+|γ|+|κ|+|τ|)/ε)*1:=
        mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hB (by linarith)) hP
      _≤M:=by
        unfold M
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left (add_le_add_right (div_le_div_of_nonneg_right hAbs hε.le) 1) (by positivity)
  have hSplit:(∫y in 0..B,v y)=(∫y in 0..1,v y)+(∫y in 1..B,v y):=
    (intervalIntegral.integral_add_adjacent_intervals (hv.intervalIntegrable _ _) (hv.intervalIntegrable _ _)).symm
  have hSum:‖∫y in 0..B,v y‖≤C/(1/2-ε)+C*B:=by
    rw [hSplit]
    exact (norm_add_le _ _).trans (add_le_add hNear hMid)
  have hTri:=norm_add_le (actualEnvelopeRay α δ s γ κ τ N T-(∫y in 0..B,v y)) (∫y in 0..B,v y)
  rw [sub_add_cancel] at hTri
  exact hTri.trans ((add_le_add hErr' hSum).trans_eq (by dsimp[H];ring))

end
end R532
