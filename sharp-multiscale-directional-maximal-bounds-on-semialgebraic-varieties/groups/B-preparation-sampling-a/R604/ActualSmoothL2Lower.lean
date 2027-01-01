module
public import R604.ActualSmoothL2Upper

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section

def ambientAbsFun {n:ℕ} (f:AmbientL2 n):Ambient n→ℂ:=fun x=>(‖f x‖:ℂ)

theorem ambientAbsFun_memLp {n:ℕ} (f:AmbientL2 n):MemLp (ambientAbsFun f) 2 volume:=by
  apply (Lp.memLp f).of_le_mul (c:=1) (Complex.continuous_ofReal.measurable.comp (Lp.stronglyMeasurable f).measurable.norm).aestronglyMeasurable
  -- direct a.e. norm identity
  filter_upwards [] with x
  simp [ambientAbsFun,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]

def ambientAbsLp {n:ℕ} (f:AmbientL2 n):AmbientL2 n:=(ambientAbsFun_memLp f).toLp _

theorem ambientAbsLp_ae {n:ℕ} (f:AmbientL2 n):(ambientAbsLp f:Ambient n→ℂ)=ᵐ[volume]ambientAbsFun f:=
  MemLp.coeFn_toLp _

theorem ambientAbsLp_norm {n:ℕ} (f:AmbientL2 n):‖ambientAbsLp f‖=‖f‖:=by
  rw [Lp.norm_def,Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [ambientAbsLp_ae f] with x hx
  rw [hx,ambientAbsFun,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]

theorem smoothTensorKernel_mul_abs_real {n s:ℕ} (f:AmbientL2 n) (x:Ambient n) (t:Ambient s)
    (v:Fin s→Ambient n):
    (smoothTensorKernel s t*ambientAbsFun f (x-formalLinear v t)).re=
      (smoothTensorKernel s t).re*‖f (x-formalLinear v t)‖:=by
  simp [ambientAbsFun,Complex.mul_re]

theorem actualSmoothGroup_lower (n s:ℕ):
    ∃c:ℝ,0<c∧∀(v:Fin s→Ambient (n+1)) (r:Fin s→ℝ) (f:AmbientL2 (n+1)),
      ∀ᵐx:Ambient (n+1)∂volume,
      c*groupAverage v r f x≤‖actualBoundedMultiplier (actualSmoothGroupSymbol v r) (ambientAbsLp f) x‖:=by
  obtain ⟨c,hc,hK⟩:=smoothTensorKernel_lower s
  refine ⟨c*(2:ℝ)^s,by positivity,fun v r f=>?_⟩
  let w:=fun i=>r i • v i
  let K:=smoothTensorKernel s
  let g:=ambientAbsLp f
  let D:=groupRadiusBox (fun _:Fin s=>1)
  have hG:formalPhysicalConv w K g=ᵐ[volume]formalPhysicalConv w K (ambientAbsFun f):=
    formalPhysicalConv_ae_eq w K (ambientAbsLp_ae f)
  have hShift:=group_shift_ae w (ambientAbsLp_ae f)
  have hf:Measurable (f:Ambient (n+1)→ℂ):=(Lp.stronglyMeasurable f).measurable
  filter_upwards [actualSmoothGroup_L2_physical v r g,hG,hShift,formalKernel_l2_integrable_bound w K g,
    groupLocal_integrable w f hf (memLp_two_power_finite (Lp.memLp f))] with x hA hG hShift hInt hF
  rw [hA,hG]
  have hInt':Integrable (fun t=>K t*ambientAbsFun f (x-formalLinear w t)):=by
    apply hInt.1.congr
    filter_upwards [hShift] with t ht
    rw [formalLinear_apply,ht]
  let F:=fun t:Ambient s=>(K t).re*‖f (x-formalLinear w t)‖
  have hEq:∀t:Ambient s,(K t*ambientAbsFun f (x-formalLinear w t)).re=F t:=
    fun t=>smoothTensorKernel_mul_abs_real f x t w
  have hFint:Integrable F:=by
    have H:=hInt'.re
    exact H.congr (Filter.Eventually.of_forall hEq)
  have hNon:∀t,0≤F t:=fun t=>mul_nonneg (smoothTensorKernel_nonnegative t) (norm_nonneg _)
  have hD:MeasurableSet D:=groupRadiusBox_measurable _
  have hGInt:IntegrableOn (fun t=>c*‖f (x-formalLinear w t)‖) D:=
    (hF (fun _=>1) (fun _=>zero_lt_one)).const_mul c
  have hMono:(∫t in D,c*‖f (x-formalLinear w t)‖)≤∫t,F t:=by
    apply (setIntegral_mono_on hGInt hFint.integrableOn hD
      (fun t ht=>mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _))).trans
    exact setIntegral_le_integral hFint (Filter.Eventually.of_forall hNon)
  have hRadius:∀t:Ambient s,formalLinear w t=∑i:Fin s,(r i*t i) • v i:=by
    intro t
    rw [formalLinear_apply]
    apply Finset.sum_congr rfl
    intro i hi
    simp [w,smul_smul,mul_comm]
  have hL:c*(2:ℝ)^s*groupAverage v r f x=∫t in D,c*‖f (x-formalLinear w t)‖:=by
    rw [integral_const_mul]
    simp_rw [hRadius]
    unfold groupAverage
    change _*(((2:ℝ)^s)⁻¹*∫t in D,‖f (x-∑i:Fin s,(r i*t i) • v i)‖)=_
    field_simp
  rw [hL]
  apply hMono.trans
  unfold formalPhysicalConv
  have hRe:(∫t,F t)=(∫t,K t*ambientAbsFun f (x-formalLinear w t)).re:=by
    change (∫t,F t)=RCLike.re (∫t,K t*ambientAbsFun f (x-formalLinear w t))
    rw [←integral_re hInt']
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t=>(hEq t).symm)
  rw [hRe]
  exact Complex.re_le_norm _

end
end R604
