module
public import R532.Gliding.ShortTimeRatioAlgebra

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval
noncomputable section
set_option maxHeartbeats 3000000


def shortTimeInfinityConstant (α γ T:ℝ):ℝ≥0∞:=
  ⨆f:{f:GlideSchwartz // f≠0},
    shortDifferenceInfinityNorm α T f.val / ENNReal.ofReal ‖(shortWeightedInput 1 γ f.val).toLp 1‖

theorem shortTimeInfinityConstant_asymptotic {α γ:ℝ}(hα:0<α)(hγ:1<γ):
    ∃c>0,∃C>0,∀ᶠ A:ℝ in atTop,
      ENNReal.ofReal (c*(actualLogLevel 1 A)^(1-γ))≤shortTimeInfinityConstant α γ (A^(-α)) ∧
      shortTimeInfinityConstant α γ (A^(-α))≤ENNReal.ofReal (C*(actualLogLevel 1 A)^(1-γ)):=by
  obtain ⟨C,hC,hU⟩:=shortDifferenceInfinity_upper hα hγ
  obtain ⟨c,hc,K,hK,hL⟩:=shortDifferenceInfinity_lower hα hγ
  refine ⟨c/K,by positivity,C,hC,?_⟩
  filter_upwards [hU,hL] with A hU hL
  obtain ⟨f,t,ht,ht',hNorm,hObs,hLower⟩:=hL
  let Q:= (actualLogLevel 1 A)^(1-γ)
  have hQ:0<Q:=Real.rpow_pos_of_pos (actualLogLevel_pos 1 A) _
  have hf:f≠0:=by
    intro h
    rw [h] at hObs
    have H:shortDifferenceObserve α t (0:GlideSchwartz) 0=0:=by rw [shortDifferenceObserve_integral];simp
    rw [H,norm_zero] at hObs
    exact (not_le_of_gt (mul_pos hc hQ)) hObs
  have hN:=shortWeightedInput_nonzero (s:=1) (γ:=γ) hf
  let G: {f:GlideSchwartz // f≠0}→ℝ≥0∞ := fun u=>
    shortDifferenceInfinityNorm α (A^(-α)) u.val / ENNReal.ofReal ‖(shortWeightedInput 1 γ u.val).toLp 1‖
  let u:{f:GlideSchwartz // f≠0}:=⟨f,hf⟩
  change ENNReal.ofReal ((c/K)*Q)≤(⨆u,G u) ∧ (⨆u,G u)≤ENNReal.ofReal (C*Q)
  constructor
  · have H:ENNReal.ofReal ((c/K)*Q)≤G u:=shortRatio_lower hN hK hc hQ hNorm hLower
    exact H.trans (le_iSup G u)
  · apply iSup_le
    intro u
    have hN':0<‖(shortWeightedInput 1 γ u.val).toLp 1‖:=shortWeightedInput_nonzero (s:=1) (γ:=γ) u.property
    have H:G u≤ENNReal.ofReal (C*Q):=shortRatio_upper hN' hC hQ (hU u.val)
    exact H

end
end R532
