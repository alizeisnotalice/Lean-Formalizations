module
public import R532.Gliding.MainSingularAwayDecay

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem mainSingular_common_L1 {α s γ b:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1≤b)(hκ:actualKernelKappa α s=1/b)(hChoice:1<b ∨ 1<b*γ):
    ∃E:ℝ→ℝ,Integrable E∧(∀x,0≤E x)∧
      ∀t:ℝ,|t|≤1→∀x:ℝ,x≠0→
        ‖actualFractionalKernel α s γ 0 0 t x‖≤E x ∧
        ∀M≥1,‖actualSmoothTruncatedKernel actualEndpointCutoff 4 M α s γ 0 0 t x‖≤E x:=by
  have hb0:0<b:=zero_lt_one.trans_le hb
  rcases eq_or_lt_of_le hb with he|h
  · have hbEq:b=1:=he.symm
    have hγ:1<γ:=by
      rcases hChoice with h|h
      · linarith [hbEq]
      · simpa only [hbEq,one_mul] using h
    have hκ1:actualKernelKappa α s=1:=by rw [hκ,hbEq,one_div_one]
    unfold actualKernelKappa at hκ1
    have H:1-s<1:=by linarith
    have H':(1-s-α/2)/(1-α)=1:=by
      rcases max_choice (1-s) ((1-s-α/2)/(1-α)) with h|h
      · rw [hκ1] at h;linarith
      · exact h.symm.trans hκ1
    have hsEq:s=α/2:=by have HH:1-s-α/2=1*(1-α):=(div_eq_iff (sub_ne_zero.mpr hα1.ne')).mp H';linarith
    rw [hsEq]
    exact actualEndpoint_common_envelope_log hα hα1 hγ
  · have H:(1-s-α/2)/(1-α)≤1/b:=(le_max_right (1-s) ((1-s-α/2)/(1-α))).trans_eq hκ
    have H':1/b<1:=(div_lt_one hb0).mpr h
    have hs':α/2<s:=by have HH:= (div_lt_iff₀ (sub_pos.mpr hα1)).mp (H.trans_lt H');linarith
    exact actualEndpoint_common_envelope_power hα hα1 hs' hs1 γ 0 0

theorem mainSingular_maximal_convolution_bound {α s γ b:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1≤b)(hκ:actualKernelKappa α s=1/b)(hChoice:1<b ∨ 1<b*γ)
    (E:ℝ→ℝ)(hPos:∀x,0≤E x)
    (hB:∀t:ℝ,|t|≤1→∀x:ℝ,x≠0→‖actualFractionalKernel α s γ 0 0 t x‖≤E x)
    (f:GlideSchwartz)(x:ℝ):
    actualEndpointMaximal α s γ 0 0 f x≤∫⁻ y,ENNReal.ofReal (E (x-y))*‖f y‖ₑ:=by
  obtain ⟨D,hD,hDpos,hDall⟩:=mainSingular_common_L1 hα hα1 hs hs1 hb hκ hChoice
  unfold actualEndpointMaximal
  apply iSup_le
  intro q
  let t:=actualEndpointTime (q:ℝ)
  have ht:|t|≤1:=actualEndpointTime_abs (q:ℝ)
  change ENNReal.ofReal ‖actualEndpointMultiplier α s γ 0 0 t x f‖≤_
  rw [actualEndpoint_convolution hα hα1 hs ht γ 0 0 x f hD hDpos (fun r hr=>(hDall t ht r hr).2),ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  apply lintegral_mono_ae
  filter_upwards [(volume:Measure ℝ).ae_ne x] with y hy

  rw [eNorm_mul,←ofReal_norm]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hB t ht _ (sub_ne_zero.mpr hy.symm))) (by positivity)

def mainSingularNear (α s γ:ℝ)(x:ℝ):ℝ:=shortTimeNearEnvelope α s γ 1 x

def mainSingularFar (α C:ℝ)(x:ℝ):ℝ:=C*(1+|x|)^(-1-α)

theorem mainSingularFar_nonneg (α:ℝ){C:ℝ}(hC:0≤C)(x:ℝ):0≤mainSingularFar α C x:=
  mul_nonneg hC (Real.rpow_nonneg (by linarith [abs_nonneg x]) _)

theorem mainSingularFar_measurable (α C:ℝ):Measurable (mainSingularFar α C):=by
  unfold mainSingularFar
  exact measurable_const.mul (shortNonneg_rpow_measurable (show Measurable (fun x:ℝ=>1+|x|) from measurable_const.add continuous_abs.measurable) (fun x=>by linarith [abs_nonneg x]) _)

theorem mainSingularFar_power_integrable {α C b:ℝ}(hα:0<α)(hC:0≤C)(hb:1≤b):
    Integrable (fun x=>mainSingularFar α C x^b):=by
  have hDim:(Module.finrank ℝ ℝ:ℝ)<(1+α)*b:=by simp;nlinarith only [mul_le_mul_of_nonneg_left hb (show 0≤1+α by linarith),hα]
  have H:=integrable_one_add_norm (E:=ℝ) (μ:=volume) hDim
  refine (H.const_mul (C^b)).congr (ae_of_all _ (fun x=>?_))
  unfold mainSingularFar
  dsimp only
  rw [Real.mul_rpow hC (Real.rpow_nonneg (by linarith [abs_nonneg x]) _),←Real.rpow_mul (by linarith [abs_nonneg x]),Real.norm_eq_abs,show (-1-α)*b= -((1+α)*b) by ring]

theorem mainSingular_kernel_majorant {α s γ:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1):
    ∃A>0,∃C>0,∀t:ℝ,|t|≤1→∀x:ℝ,x≠0→
      ‖actualFractionalKernel α s γ 0 0 t x‖≤A*mainSingularNear α s γ x+mainSingularFar α C x:=by
  obtain ⟨A,hA,hNear⟩:=actual_kernel_near_envelope hα hα1 hs hs1 γ 0 0
  obtain ⟨C,hC,hFar⟩:=mainSingular_away_decay hα hα1 hs hs1 γ 0 0 (ε:=1/2) (by norm_num)
  refine ⟨A,hA,C,hC,?_⟩
  intro t ht x hx
  have hN:0≤mainSingularNear α s γ x:=shortTimeNearEnvelope_nonneg zero_lt_one x
  have hF:=mainSingularFar_nonneg α hC.le x
  by_cases H:|x|≤1/2
  · have HH:=hNear t ht x (abs_pos.mpr hx) H
    have HN:mainSingularNear α s γ x=|x|^(-actualKernelKappa α s)/(actualLogLevel 1 (1/|x|))^γ:=by
      unfold mainSingularNear shortTimeNearEnvelope
      rw [if_pos ⟨abs_pos.mpr hx,by linarith⟩,Real.one_rpow,one_mul]
    rw [actualLogWeight,Real.rpow_zero,Real.rpow_zero,mul_one,mul_one] at HH
    rw [HN]
    exact HH.trans (by rw [mul_div_assoc];exact le_add_of_nonneg_right hF)
  · exact (hFar t ht x (le_of_not_ge H)).trans (le_add_of_nonneg_left (mul_nonneg hA.le hN))

end
end R532
