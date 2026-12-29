module
public import R532.Gliding.ShortTimeCutoffAmplitude
public import R532.ActualKernelFarGeneralAmplitude

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section

theorem shortHighAmplitude_vanish (s γ N:ℝ):
    shortScaledCutoffAmplitude true s γ N=ᶠ[𝓝 (1:ℝ)] (fun _=>0):=by
  have h:(1:ℝ)∈Metric.ball 0 actualFarBump.rIn:=by change dist (1:ℝ) 0<2;norm_num [Real.dist_eq]
  filter_upwards [actualFarBump.eventuallyEq_one_of_mem_ball h] with y hy
  have hy':actualFarBump y=1:=hy
  simp [shortScaledCutoffAmplitude,shortTimeCutoff,hy']

theorem shortHighAmplitude_zero_jet (s γ N:ℝ):
    shortScaledCutoffAmplitude true s γ N 1=0∧deriv (shortScaledCutoffAmplitude true s γ N) 1=0:=by
  have H:=shortHighAmplitude_vanish s γ N
  exact ⟨H.eq_of_nhds,by rw [H.deriv_eq,deriv_const]⟩

theorem shortHighAmplitude_decay {s:ℝ}(hs:0<s)(γ:ℝ):
    ∃M>0,∀N≥1,∀y≥1,
      let w:=shortScaledCutoffAmplitude true s γ N
      |w y|≤M*y^(-s/2)∧ |deriv w y|≤M*y^(-s/2-1)∧ |deriv (deriv w) y|≤M*y^(-s/2-2):=by
  obtain ⟨C,hC,hB⟩:=shortScaledCutoffAmplitude_deriv_bounds s γ
  obtain ⟨K,hK,hE⟩:=actualBesselWeight_envelope hs (show 0<s/2 by positivity) γ 0 0
  refine ⟨C*K,by positivity,?_⟩
  intro N hN y hy
  dsimp only
  have hy₀:0<y:=zero_lt_one.trans_le hy
  have H:=hB true N hN y hy₀
  have HH:= (hE N hN y hy₀).2 hy
  rw [show -s+s/2= -s/2 by ring] at HH
  have H' := mul_le_mul_of_nonneg_left HH hC.le
  refine ⟨H.1.trans (H'.trans_eq (by ring)),?_,?_⟩
  · exact H.2.1.trans ((div_le_div_of_nonneg_right H' hy₀.le).trans_eq (by rw [Real.rpow_sub hy₀,Real.rpow_one];ring))
  · exact H.2.2.trans ((div_le_div_of_nonneg_right H' (sq_nonneg _)).trans_eq (by rw [Real.rpow_sub hy₀,Real.rpow_two];ring))

end
end R532
