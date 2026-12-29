module
public import R532.Gliding.FirstCandidate

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform Finset
open scoped Classical ENNReal Topology BigOperators FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 900000

theorem glideFirstCandidate_weighted_bound {α a A c γ κ B N:ℝ}(hN:0<N)(Z:ℤ→ℝ)
    (hR:0<glideBandHighScale A N)(hS:0<glideBandLowScale α a c N):
    let h:=glidePhysicalStep α N
    ‖(SchwartzMap.fourierMultiplierCLM ℂ (glidePaperSymbol (α/2) 0 γ κ)
      (glideFirstCandidate α a A c γ κ B N Z hR hS)).toLp 1‖≤
      2*h*(glideCenters B h).card*(∫x,‖glideCutoffKernel 1 (by norm_num) x‖):=by
  unfold glideFirstCandidate
  exact glideBandpassInput_weighted_L1 _ _ (Real.rpow_nonneg hN.le _) hR hS _ _ _ _

theorem glideFirstCandidate_L2_bound {α a A c γ κ B N:ℝ}(hα:0<α)(hα₁:α<1)(hN:0<N)(Z:ℤ→ℝ)
    (hZ:∀i,Z i∈glideJitterInterval)
    (hR:0<glideBandHighScale A N)(hS:0<glideBandLowScale α a c N)
    (hSR:glideBandLowScale α a c N≤glideBandHighScale A N)
    (hScale:1≤glideBandLowScale α a c N*glidePhysicalStep α N)
    (hW:∀η,glideBandLowScale α a c N≤|η|→1≤actualLogWeight 0 γ κ (2*Real.pi*η)):
    ‖(glideFirstCandidate α a A c γ κ B N Z hR hS).toLp 2‖^2≤
      (2*glideGramConstant/(2^(1-α)-1))*(glidePhysicalStep α N)^2*(glideCenters B (glidePhysicalStep α N)).card*(4*glideBandHighScale A N)^(1-α):=by
  unfold glideFirstCandidate
  exact glideBandpassInput_L2 hα hα₁ (Real.rpow_pos_of_pos hN _) hR hS hSR hScale _ Z hZ hW

theorem glideFirstCandidate_weighted_uniform {α a A c γ κ B:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a)(hA:0<A)(hc:0<c)(hc₁:c≤1)(hB:1≤B)
    (hWeight:∀ᶠ x:ℝ in atTop,1≤actualLogWeight 0 γ κ x):
    ∃C>0,∀ᶠ N:ℝ in atTop,∀Z:ℤ→ℝ,
      ∀(hR:0<glideBandHighScale A N)(hS:0<glideBandLowScale α a c N),
      ‖(SchwartzMap.fourierMultiplierCLM ℂ (glidePaperSymbol (α/2) 0 γ κ)
        (glideFirstCandidate α a A c γ κ B N Z hR hS)).toLp 1‖≤C:=by
  let K:ℝ:=∫x,‖glideCutoffKernel 1 (by norm_num) x‖
  let C:=8*(B+1)*K+1
  have hK:0≤K:=integral_nonneg (fun _=>norm_nonneg _)
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [glideFirst_scales hα hα₁ ha hA hc hc₁ hWeight] with N hN
  obtain ⟨hN,hh,hh₁,_,_,_,_,_⟩:=hN
  intro Z hR hS
  have H:=glideFirstCandidate_weighted_bound (α:=α) (γ:=γ) (κ:=κ) (B:=B) hN Z hR hS
  apply H.trans
  change 2*glidePhysicalStep α N*(glideCenters B (glidePhysicalStep α N)).card*K≤C
  have hCount:glidePhysicalStep α N*(glideCenters B (glidePhysicalStep α N)).card≤4*(B+1):=by linarith [glideCenters_card hB hh]
  unfold C
  nlinarith only [mul_le_mul_of_nonneg_right hCount hK]

theorem glideSquare_le_bound {x v:ℝ}(hx:0≤x)(hv:x^2≤v):x≤v+1:=by nlinarith [sq_nonneg (x-1)]

theorem glideFirstCandidate_L2_uniform {α a A c γ κ B:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a)(hA:0<A)(hc:0<c)(hc₁:c≤1)(hB:1≤B)
    (hWeight:∀ᶠ x:ℝ in atTop,1≤actualLogWeight 0 γ κ x):
    ∃C>0,∀ᶠ N:ℝ in atTop,∀Z:ℤ→ℝ,(∀i,Z i∈glideJitterInterval)→
      ∀(hR:0<glideBandHighScale A N)(hS:0<glideBandLowScale α a c N),
      ‖(glideFirstCandidate α a A c γ κ B N Z hR hS).toLp 2‖≤C:=by
  let C₂:ℝ:=2*glideGramConstant/(2^(1-α)-1)*(4*A/(2*Real.pi))^(1-α)
  let C:=4*C₂*(B+1)+1
  have hC₂:0≤C₂:=by
    unfold C₂
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) glideGramConstant_nonneg) (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hα₁.le)))) (Real.rpow_nonneg (by positivity) _)
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [glideFirst_scales hα hα₁ ha hA hc hc₁ hWeight] with N hN
  obtain ⟨hN,hh,hh₁,_,_,hSR,hScale,hW⟩:=hN
  intro Z hZ hR hS
  let h:=glidePhysicalStep α N
  let R:=glideBandHighScale A N
  let f:=glideFirstCandidate α a A c γ κ B N Z hR hS
  have H:=glideFirstCandidate_L2_bound (B:=B) hα hα₁ hN Z hZ hR hS hSR hScale hW
  have hRpow:(4*R)^(1-α)=(4*A/(2*Real.pi))^(1-α)*N^(1-α):=by
    rw [show 4*R=(4*A/(2*Real.pi))*N by unfold R glideBandHighScale;ring,Real.mul_rpow (by positivity) hN.le]
  have hNpow:h*N^(1-α)=1:=by unfold h glidePhysicalStep;rw [← Real.rpow_add hN,show α-1+(1-α)=0 by ring,Real.rpow_zero]
  have hCount:h*(glideCenters B h).card≤4*(B+1):=by
    have Hc:=glideCenters_card hB hh
    change h*(glideCenters B h).card≤_ at Hc
    change h≤1 at hh₁
    linarith only [Hc,hh₁,hB]
  have hArith:(2*glideGramConstant/(2^(1-α)-1))*h^2*(glideCenters B h).card*(4*R)^(1-α)≤4*C₂*(B+1):=by
    rw [hRpow,show (2*glideGramConstant/(2^(1-α)-1))*h^2*(glideCenters B h).card*((4*A/(2*Real.pi))^(1-α)*N^(1-α))=
      C₂*(h*(glideCenters B h).card)*(h*N^(1-α)) by unfold C₂;ring,hNpow,mul_one]
    calc
      _≤C₂*(4*(B+1)):=mul_le_mul_of_nonneg_left hCount hC₂
      _=_:=by ring
  exact glideSquare_le_bound (norm_nonneg _) (H.trans hArith)

end
end R532
