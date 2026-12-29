module
public import R532.Gliding.BandpassOriginal

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform Finset
open scoped Classical ENNReal Topology BigOperators FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 1500000

theorem glideBandLowScale_pos {α a c N:ℝ}(hα:0<α)(ha:0<a)(hN:0<N):
    0<glideBandLowScale α a c N:=by unfold glideBandLowScale glideLowBand;positivity

theorem glideBandHighScale_pos {A N:ℝ}(hA:0<A)(hN:0<N):
    0<glideBandHighScale A N:=by unfold glideBandHighScale;positivity

theorem glideFirst_norm_arith {α B A N h R:ℝ}(hα₁:α<1)(hB:1≤B)(hA:0<A)(hN:0<N)(hh:0<h)(hh₁:h≤1)
    (hEq:h=glidePhysicalStep α N)(hReq:R=glideBandHighScale A N):
    let K:ℝ:=∫x,‖glideCutoffKernel 1 (by norm_num) x‖
    let C₂:ℝ:=2*glideGramConstant/(2^(1-α)-1)*(4*A/(2*Real.pi))^(1-α)
    2*h*(glideCenters B h).card*K + (2*glideGramConstant/(2^(1-α)-1))*h^2*((glideCenters B h).card:ℝ)*(4*R)^(1-α) ≤ 4*(2*K+C₂)*(B+1):=by
  let K:ℝ:=∫x,‖glideCutoffKernel 1 (by norm_num) x‖
  let C₂:ℝ:=2*glideGramConstant/(2^(1-α)-1)*(4*A/(2*Real.pi))^(1-α)
  have hK:0≤K:=integral_nonneg (fun _=>norm_nonneg _)
  have hC₂:0≤C₂:=by
    unfold C₂
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) glideGramConstant_nonneg) (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hα₁.le)))) (Real.rpow_nonneg (by positivity) _)
  have hRpow:(4*R)^(1-α)=(4*A/(2*Real.pi))^(1-α)*N^(1-α):=by
    rw [hReq,glideBandHighScale,show 4*(A*N/(2*Real.pi))=(4*A/(2*Real.pi))*N by ring,Real.mul_rpow (by positivity) hN.le]
  have hNpow:h*N^(1-α)=1:=by rw [hEq,glidePhysicalStep,← Real.rpow_add hN,show α-1+(1-α)=0 by ring,Real.rpow_zero]
  have hCount:h*((glideCenters B h).card:ℝ)≤4*(B+1):=by linarith [glideCenters_card hB hh]
  change _≤4*(2*K+C₂)*(B+1)
  rw [hRpow]
  calc
    _ = (2*K+C₂)*(h*((glideCenters B h).card:ℝ))+C₂*h*((glideCenters B h).card:ℝ)*(h*N^(1-α)-1):=by unfold C₂;ring
    _ ≤ _:=by rw [hNpow,sub_self,mul_zero,add_zero];exact (mul_le_mul_of_nonneg_left hCount (show 0≤2*K+C₂ by linarith)).trans_eq (by ring)

theorem glideFirst_scales {α a A c γ κ:ℝ}(hα:0<α)(hα₁:α<1)
    (ha:0<a)(hA:0<A)(hc:0<c)(hc₁:c≤1)
    (hWeight:∀ᶠ x:ℝ in atTop,1≤actualLogWeight 0 γ κ x):
    ∀ᶠ N:ℝ in atTop,0<N ∧
      let h:=glidePhysicalStep α N
      let R:=glideBandHighScale A N
      let S:=glideBandLowScale α a c N
      0<h ∧ h≤1 ∧ 0<S ∧ 0<R ∧ S≤R ∧ 1≤S*h ∧
        ∀η,S≤|η|→1≤actualLogWeight 0 γ κ (2*Real.pi*η):=by
  obtain ⟨W,hW⟩:=eventually_atTop.mp hWeight
  let W₀:=max 1 (W/(2*Real.pi))
  have hW₀:1≤W₀:=le_max_left _ _
  have hWeight':∀η, W₀≤|η|→1≤actualLogWeight 0 γ κ (2*Real.pi*η):=by
    intro η hη
    have h:W≤2*Real.pi*|η|:=by
      have H:W/(2*Real.pi)≤|η|:=(le_max_right _ _).trans hη
      linarith [(div_le_iff₀ (show 0<2*Real.pi by positivity)).mp H]
    have H:=hW _ h
    by_cases hSign:0≤η
    · simpa only [abs_of_nonneg hSign] using H
    · rw [abs_of_neg (lt_of_not_ge hSign),mul_neg,glideLogWeight_even] at H
      exact H
  have hProd:=glideLowBandStep_tends hα hα₁ ha hc hc₁
  filter_upwards [eventually_gt_atTop (0:ℝ),(glidePhysicalStep_tends hα₁).eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)),
    (glideLowBand_tends hα hα₁ ha hc).eventually (eventually_lt_nhds hA),hProd.eventually_ge_atTop W₀] with N hN hh' hlow hsh
  let h:=glidePhysicalStep α N
  let R:=glideBandHighScale A N
  let S:=glideBandLowScale α a c N
  have hh:0<h:=Real.rpow_pos_of_pos hN _
  have hh₁:h≤1:=hh'.le
  have hR:0<R:=glideBandHighScale_pos hA hN
  have hS:0<S:=glideBandLowScale_pos hα ha hN
  have hSR:S≤R:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlow.le hN.le) (by positivity)
  have hScale:1≤S*h:=hW₀.trans hsh
  have hSW:W₀≤S:=hsh.trans (mul_le_of_le_one_right hS.le hh₁)
  exact ⟨hN,hh,hh₁,hS,hR,hSR,hScale,fun η hη=>hWeight' η (hSW.trans hη)⟩

end
end R532
