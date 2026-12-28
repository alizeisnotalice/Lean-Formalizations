module
public import R545.ActualSharpFrequencyDilation
public import R545.ActualFejerLowerMoment
public import Mathlib.Analysis.Convex.Integral

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 7000000

theorem actual_fourier_real_average {d n:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ]
    (F:EVec d → EVec n)(hF:Measurable F)(ω:Measure (EVec n))[IsFiniteMeasure ω]:
    (∫ξ,(fourierMeasure (μ.map F) ξ).re ∂ω)=∫x,inverseKernel ω (fun _=>1) (F x) ∂μ:=by
  let G:=fun (ξ:EVec n)(x:EVec d)=> (phase ξ (F x)).re
  have hG:Measurable (Function.uncurry G):=by
    have hF':Measurable (fun z:EVec n×EVec d=>F z.2):=hF.comp measurable_snd
    have hξ:Measurable (fun z:EVec n×EVec d=> (-(2*Real.pi))•z.1):=by fun_prop
    have hIn:Measurable (fun z:EVec n×EVec d=>⟪F z.2,-(2*Real.pi)•z.1⟫):=
      hF'.inner (𝕜:=ℝ) hξ
    have hC:Measurable (fun z:EVec n×EVec d=>(⟪F z.2,-(2*Real.pi)•z.1⟫:ℂ)):=
      Complex.continuous_ofReal.measurable.comp hIn
    have hI:Measurable (fun z:EVec n×EVec d=> (⟪F z.2,-(2*Real.pi)•z.1⟫:ℂ)*Complex.I):=
      hC.mul (measurable_const (a:=Complex.I))
    exact Complex.continuous_re.measurable.comp (Complex.continuous_exp.measurable.comp hI)
  have hGI:Integrable (Function.uncurry G) (ω.prod μ):=by
    apply (integrable_const (1:ℝ)).mono hG.aestronglyMeasurable
    filter_upwards with z
    dsimp[G,phase,Function.uncurry]
    rw[abs_one]
    exact (Complex.abs_re_le_norm _).trans_eq (Complex.norm_exp_ofReal_mul_I _)
  have hX(ξ:EVec n):(fourierMeasure (μ.map F) ξ).re=∫x,G ξ x ∂μ:=by
    rw[fourierMeasure,charFun_apply]
    change RCLike.re (∫x:EVec n,Complex.exp (⟪x,-(2*Real.pi)•ξ⟫*Complex.I) ∂(μ.map F))=_
    rw[←integral_re (fourierPhase_integrable ξ (μ.map F))]
    rw[integral_map hF.aemeasurable (by fun_prop)]
    rfl
  have hY(x:EVec d):inverseKernel ω (fun _=>1) (F x)=∫ξ,G ξ x ∂ω:=by
    unfold inverseKernel G
    simp
  simp_rw[hX,hY]
  exact integral_integral_swap hGI

theorem actual_sharp_law_moment {d:ℕ}{r p:ℝ}(hr:0 < r)(hr1:r ≤ 1)(hp:1 ≤ p)
    (μ:Measure (EVec d))[IsProbabilityMeasure μ]:
    ((μ.real (closedBall 0 r))/4)^p≤
      (sharpFreqTestConst d*r^(d+2))*actualOpenRealMoment (μ.map (paraboloidMap (d:=d))) p (r⁻¹^2):=by
  let P:=paraboloidMap (d:=d)
  let σ:=μ.map P
  let ω:=sharpFreqTest d r
  letI:IsProbabilityMeasure ω:=sharpFreqTest_probability d r
  have hPm:Measurable P:=(paraboloidMap_continuous d).measurable
  letI:IsProbabilityMeasure σ:=(Measure.isProbabilityMeasure_map_iff hPm.aemeasurable).2 inferInstance
  let N:=fun ξ:EVec (d+1)=>‖fourierMeasure σ ξ‖
  have hN(x:EVec (d+1)):0 ≤ N x:=norm_nonneg _
  have hNb(x:EVec (d+1)):N x ≤ 1:=by
    dsimp[N,fourierMeasure]
    exact norm_charFun_le_one _
  have hNm:Continuous N:=(continuous_charFun.comp (by fun_prop)).norm
  let K:=inverseKernel ω (fun _=>1)
  have hKm:Measurable (K∘P):=by
    unfold K inverseKernel
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    unfold phase Function.uncurry
    fun_prop
  have hK0(x:EVec d):0 ≤ K (P x):=sharpFreqTest_kernel_nonneg d r (P x)
  have hK1(x:EVec d):K (P x)≤1:=by
    dsimp[K,inverseKernel]
    simp only[one_mul]
    refine (integral_mono (by unfold phase;apply (integrable_const (1:ℝ)).mono (by fun_prop);filter_upwards with y;rw[Real.norm_eq_abs,Real.norm_eq_abs,abs_one];exact (Complex.abs_re_le_norm _).trans_eq (Complex.norm_exp_ofReal_mul_I _)) (integrable_const (1:ℝ)) (fun ξ=>?_)).trans_eq (by simp)
    exact (Complex.re_le_norm _).trans_eq (Complex.norm_exp_ofReal_mul_I _)
  have hKI:Integrable (K∘P) μ:=(integrable_const (1:ℝ)).mono hKm.aestronglyMeasurable
    (Eventually.of_forall fun x=>by rw[Function.comp_apply,Real.norm_of_nonneg (hK0 x),Real.norm_eq_abs,abs_one];exact hK1 x)
  have hKlower:μ.real (closedBall 0 r)/4≤ ∫x,K (P x) ∂μ:=by
    have hPoint(x:EVec d): (closedBall 0 r).indicator (fun _=>(1/4:ℝ)) x ≤ K (P x):=by
      by_cases hx:x∈closedBall (0:EVec d) r
      · rw[indicator_of_mem hx]
        exact sharpFreqTest_kernel_graph hr hr1 x (by simpa[mem_closedBall,dist_zero_right] using hx)
      · rw[indicator_of_notMem hx];exact hK0 x
    have H:=integral_mono ((integrable_const (1/4:ℝ)).indicator measurableSet_closedBall) hKI hPoint
    rw[integral_indicator measurableSet_closedBall,integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter] at H
    simpa [Measure.real,Function.comp_def,div_eq_mul_inv] using H
  have hNI:Integrable N ω:=(integrable_const (1:ℝ)).mono hNm.aestronglyMeasurable
    (Eventually.of_forall fun ξ=>by rw[Real.norm_of_nonneg (hN ξ),norm_one];exact hNb ξ)
  have hNP:∀ (ν:Measure (EVec (d+1)))[IsFiniteMeasure ν],Integrable (fun ξ=>N ξ^p) ν:=by
    intro ν _
    apply (integrable_const (1:ℝ)).mono (hNm.rpow_const (fun _=>Or.inr (by linarith))).aestronglyMeasurable
    filter_upwards with ξ
    rw[Real.norm_of_nonneg (Real.rpow_nonneg (hN ξ) _),norm_one]
    exact Real.rpow_le_one (hN ξ) (hNb ξ) (by linarith)
  have hAvg:μ.real (closedBall 0 r)/4≤ ∫ξ,N ξ ∂ω:=by
    refine hKlower.trans ?_
    rw[←actual_fourier_real_average μ P hPm ω]
    exact integral_mono ((integrable_const (1:ℝ)).mono (continuous_charFun.comp (by fun_prop) |>.re.aestronglyMeasurable)
      (Eventually.of_forall fun ξ=>by rw[Real.norm_eq_abs,Real.norm_eq_abs,abs_one];exact (Complex.abs_re_le_norm _).trans (hNb ξ))) hNI
      (fun ξ=>Complex.re_le_norm _)
  have hJ: (∫ξ,N ξ ∂ω)^p≤ ∫ξ,N ξ^p ∂ω:=
    (convexOn_rpow hp).map_integral_le
      ((Real.continuous_rpow_const (by linarith)).continuousOn) isClosed_Ici
      (Eventually.of_forall hN) hNI (hNP ω)
  have hP:((μ.real (closedBall 0 r))/4)^p≤ ∫ξ,N ξ^p ∂ω:=
    (Real.rpow_le_rpow (by positivity) hAvg (by linarith)).trans hJ
  let τ:Measure (EVec (d+1)):=volume.restrict (ball 0 (r⁻¹^2))
  let c:ℝ:=sharpFreqTestConst d*r^(d+2)
  have hc:0 < c:=mul_pos (sharpFreqTestConst_pos d) (by positivity)
  letI:IsFiniteMeasure τ:=⟨by dsimp[τ];rw[Measure.restrict_apply MeasurableSet.univ,univ_inter];exact measure_ball_lt_top⟩
  letI:IsFiniteMeasure (ENNReal.ofReal c•τ):=τ.smul_finite ENNReal.ofReal_ne_top
  refine hP.trans ((integral_mono_measure (sharpFreqTest_dominated hr hr1)
    (Eventually.of_forall fun ξ=>Real.rpow_nonneg (hN ξ) _) (hNP (ENNReal.ofReal c•τ))).trans_eq ?_)
  rw[integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal hc.le]
  rfl

end
end R545.Actual
