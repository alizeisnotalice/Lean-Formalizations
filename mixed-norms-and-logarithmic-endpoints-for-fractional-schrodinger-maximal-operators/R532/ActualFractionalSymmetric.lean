module
public import R532.ActualFractionalStationaryLiteral

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualFractionalPhysicalRay_neg (α s γ κ τ t x ξ:ℝ):
    actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t x (-ξ)=actualFractionalPhysicalRayIntegrand α (-1) s γ κ τ t x ξ:=by
  unfold actualFractionalPhysicalRayIntegrand actualPhaseExp
  rw [actualJapanese_even,actualLogWeight_even]
  dsimp only
  rw [abs_neg]
  congr 2
  push_cast
  ring

theorem actualFractionalPhysicalRay_xneg (α s γ κ τ t x ξ δ:ℝ):
    actualFractionalPhysicalRayIntegrand α δ s γ κ τ t (-x) ξ=actualFractionalPhysicalRayIntegrand α (-δ) s γ κ τ t x ξ:=by
  unfold actualFractionalPhysicalRayIntegrand actualPhaseExp
  dsimp only
  congr 2
  push_cast
  ring

theorem actualFractionalKernel_even (α s γ κ τ t x:ℝ):
    actualFractionalKernel α s γ κ τ t (-x)=actualFractionalKernel α s γ κ τ t x:=by
  unfold actualFractionalKernel
  have H(δ:ℝ):actualFractionalPhysicalRayIntegrand α δ s γ κ τ t (-x)=
      actualFractionalPhysicalRayIntegrand α (-δ) s γ κ τ t x:=funext (fun ξ=>actualFractionalPhysicalRay_xneg α s γ κ τ t x ξ δ)
  rw [H 1,H (-1),neg_neg,add_comm]

theorem actualFractionalPhysical_symm_split {α:ℝ}(hα:0<α)(s γ κ τ t x:ℝ){R:ℝ}(hR:0<R):
    (∫ξ in -R..R,actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t x ξ)=
      (∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t x ξ)+
      (∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α (-1) s γ κ τ t x ξ):=by
  let g:=actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t x
  have hg:=actualFractionalPhysicalRay_continuous hα 1 s γ κ τ t x
  have H:(∫ξ in -R..0,g ξ)=(∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α (-1) s γ κ τ t x ξ):=by
    rw [show (0:ℝ)= -0 by simp,←intervalIntegral.integral_comp_neg,neg_zero]
    dsimp only [g]
    simp_rw [actualFractionalPhysicalRay_neg]
  change (∫ξ in -R..R,g ξ)=_
  rw [←intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (-R) 0)
    (hg.intervalIntegrable 0 R),H,add_comm]

/-- Genuine physical symmetric inverse Fourier limit of the actual
nonzero-time kernel, in the stationary asymptotic neighborhood. -/
theorem actualFractionalPhysicalKernel_symmetric_limit {α s t r:ℝ}
    (hα:0<α)(hα1:α<1)(hs:0<s)(ht:0<t)(hr:0<r)(hrsmall:r≤α*t)(γ κ τ:ℝ):
    Tendsto (fun R:ℝ=>(∫ξ in -R..R,actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t r ξ)/(2*(Real.pi:ℂ)))
      atTop (𝓝 (actualFractionalKernel α s γ κ τ t r)):=by
  let N:=actualStarFrequency α t r
  let lam:=t*N^α
  have hN0:0<N:=actualStarFrequency_pos hα ht hr
  have hN:1≤N:=by
    unfold N actualStarFrequency
    exact Real.one_le_rpow ((le_div_iff₀ hr).2 (by simpa using hrsmall))
      (one_div_nonneg.mpr (sub_nonneg.mpr hα1.le))
  have hlam:0<lam:=mul_pos ht (Real.rpow_pos_of_pos hN0 _)
  have hX:r*N=α*lam:=actualStarFrequency_phase hα hα1 ht hr
  obtain ⟨C,hC,hEnv⟩:=actualBesselWeight_envelope hs (show 0<s/2 by positivity) γ κ τ
  have H(δ:ℝ)(hδ:δ=1∨δ= -1):
      Tendsto (fun R:ℝ=>∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α δ s γ κ τ t r ξ)
        atTop (𝓝 (actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α δ s γ κ τ t r))) :=by
    have HT:=actualFractionalPhysicalRay_limit hα hα1 hδ hs (show 0<s/2 by positivity)
      (show s/2<s by linarith) hC hN hlam γ κ τ t r rfl hX
      (fun y hy=>(hEnv N hN y (zero_lt_one.trans_le hy)).2 hy)
    unfold actualImproperPositiveRay
    rw [HT.limUnder_eq]
    exact HT
  have HH:=((H 1 (Or.inl rfl)).add (H (-1) (Or.inr rfl))).div_const (2*(Real.pi:ℂ))
  unfold actualFractionalKernel
  apply HH.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  change ((∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t r ξ)+
    (∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α (-1) s γ κ τ t r ξ))/(2*(Real.pi:ℂ))=_
  rw [actualFractionalPhysical_symm_split hα s γ κ τ t r hR]

end
end R532
