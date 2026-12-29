module
public import R532.CFJLZ36.KernelIntegral
public import R532.ActualKernelTruncatedFar

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def lowpassKernel (α s t x:ℝ):ℂ:=actualSmoothTruncatedKernel actualEndpointCutoff 4 1 α s 0 0 0 t x

def lowpassAdj (α s:ℝ)(T:ℝ→ℝ)(g:ℝ→ℂ)(x:ℝ):ℂ:=
    ∫y,lowpassKernel α s (-T y) (x-y)*g y

theorem lowpassKernel_measurable {α:ℝ}(hα:0<α)(s:ℝ)
    {X:Type*}[MeasurableSpace X]{t x:X→ℝ}(ht:Measurable t)(hx:Measurable x):
    Measurable (fun z=>lowpassKernel α s (t z) (x z)):=
  truncatedKernel_measurable hα _ actualEndpointCutoff_smooth.continuous _ _ _ ht hx (by norm_num)

theorem lowpassAdj_measurable {α:ℝ}(hα:0<α)(s:ℝ){T:ℝ→ℝ}(hT:Measurable T){g:ℝ→ℂ}(hg:Measurable g):
    Measurable (lowpassAdj α s T g):=by
  let F:=fun p:ℝ×ℝ=>lowpassKernel α s (-T p.2) (p.1-p.2)*g p.2
  have hF:Measurable F:=(lowpassKernel_measurable hα s ((hT.comp measurable_snd).neg) (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)
  exact (MeasureTheory.StronglyMeasurable.integral_prod_right (f:=fun x y=>F (x,y)) hF.stronglyMeasurable).measurable

theorem lowpassKernel_trivial {s:ℝ}(hs:0<s)(α:ℝ):
    ∃C>0,∀t x:ℝ,‖lowpassKernel α s t x‖≤C:=by
  obtain ⟨D,hD,hB⟩:=actualEndpointAmplitude_bound hs 0 0 0
  let C:=8*D/(2*Real.pi)
  have hC:0<C:=by dsimp[C];positivity [Real.pi_pos]
  refine ⟨C,hC,?_⟩
  intro t x
  unfold lowpassKernel actualSmoothTruncatedKernel
  rw [one_mul,norm_div, norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
  have H:∀ξ∈uIoc (-(4:ℝ)) 4,‖(actualEndpointCutoff (ξ/1):ℂ)*actualFractionalPhysicalRayIntegrand α 1 s 0 0 0 t x ξ‖≤D:=by
    intro ξ hx
    unfold actualFractionalPhysicalRayIntegrand
    rw [norm_mul,norm_mul,actualPhaseExp_norm,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (actualEndpointCutoff_nonneg _),
       Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (zero_le_one.trans (actualJapanese_ge_one ξ)) _) (actualLogWeight_pos 0 0 0 ξ).le)]
    have H:=mul_le_mul (actualEndpointCutoff_le_one (ξ/1)) (hB ξ) (div_nonneg (Real.rpow_nonneg (zero_le_one.trans (actualJapanese_ge_one ξ)) _) (actualLogWeight_pos 0 0 0 ξ).le) (by norm_num)
    simpa only [one_mul] using H
  exact div_le_div_of_nonneg_right ((intervalIntegral.norm_integral_le_of_norm_le_const H).trans_eq (by norm_num;ring)) (by positivity [Real.pi_pos])

theorem lowpassKernel_envelope {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s):
    ∃E:ℝ→ℝ,Measurable E∧Integrable E∧(∀x,0≤E x)∧∀t:ℝ,|t| ≤1→∀x,‖lowpassKernel α s t x‖≤E x:=by
  obtain ⟨C,hC,hC'⟩:=lowpassKernel_trivial hs α
  obtain ⟨D,hD,hD'⟩:=actual_kernel_smooth_far hα hα1 hs 0 0 0 actualEndpointCutoff
    actualEndpointCutoff_smooth actualEndpointCutoff_even (S:=3) (by norm_num) actualEndpointCutoff_zero
  let P:ℝ→ℝ:=(Ioi 1).indicator (fun x:ℝ=>D*x^(-1-α))
  let Q:ℝ→ℝ:=(Icc (-1:ℝ) 1).indicator (fun _=>C)
  let E:=fun x=>Q x+P x+P (-x)
  have hP:Measurable P:=((measurable_id.pow_const _).const_mul D).indicator measurableSet_Ioi
  have hQ:Measurable Q:=measurable_const.indicator measurableSet_Icc
  have hPI':IntegrableOn (fun x:ℝ=>D*x^(-1-α)) (Ioi 1):=(integrableOn_Ioi_rpow_of_lt (by linarith: -1-α< -1) (by norm_num:0<(1:ℝ))).const_mul D
  have hPI:Integrable P:=hPI'.integrable_indicator measurableSet_Ioi
  have hQI':IntegrableOn (fun _ :ℝ=>C) (Icc (-1:ℝ) 1):=integrableOn_const measure_Icc_lt_top.ne
  have hQI:Integrable Q:=hQI'.integrable_indicator measurableSet_Icc
  -- Use explicit membership, including all negative arguments.
  have hPn':∀x,0≤P x:=by
    intro x
    by_cases hx:x∈Ioi (1:ℝ)
    · dsimp [P];rw [indicator_of_mem hx];exact mul_nonneg hD.le (Real.rpow_nonneg (zero_le_one.trans hx.le) _)
    · dsimp [P];rw [indicator_of_notMem hx]
  have hQn:∀x,0≤Q x:=fun x=>indicator_nonneg (fun _ _=>hC.le) _
  refine ⟨E,(hQ.add hP).add (hP.comp measurable_id.neg), (hQI.add hPI).add ((Measure.measurePreserving_neg volume).integrable_comp_of_integrable hPI),
    fun x=>add_nonneg (add_nonneg (hQn x) (hPn' x)) (hPn' (-x)),?_⟩
  intro t ht x
  by_cases hx:|x|≤1
  · exact (hC' t x).trans (by unfold E Q;rw [indicator_of_mem (abs_le.mp hx)];linarith [hPn' x,hPn' (-x)])
  · have hX:1< |x|:=lt_of_not_ge hx
    have H:=hD' 1 le_rfl t ht x hX.le
    rw [show (3:ℝ)+1=4 by norm_num] at H
    change ‖lowpassKernel α s t x‖≤D*|x|^(-1-α) at H
    rcases le_or_gt 0 x with h|h
    · rw [abs_of_nonneg h] at hX H
      have hQ':0≤Q x:=hQn _
      have hP':0≤P (-x):=hPn' _
      have he:P x=D*x^(-1-α):=by dsimp [P];rw [indicator_of_mem (show x∈Ioi (1:ℝ) from hX)]
      exact H.trans (by change _≤Q x+P x+P (-x);rw [he];linarith)
    · rw [abs_of_neg h] at hX H
      have he:P (-x)=D*(-x)^(-1-α):=by dsimp [P];rw [indicator_of_mem (show -x∈Ioi (1:ℝ) from hX)]
      exact H.trans (by change _≤Q x+P x+P (-x);rw [he];linarith [hQn x,hPn' x])

end
end R532.CFJLZ36
