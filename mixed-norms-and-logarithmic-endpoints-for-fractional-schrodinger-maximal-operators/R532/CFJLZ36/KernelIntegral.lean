module
public import R532.CFJLZ36.KernelBounds
public import R532.CFJLZ36.TailBall

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal Topology ContDiff Interval
noncomputable section
set_option maxHeartbeats 3000000

theorem truncatedKernel_measurable {α:ℝ}(hα:0<α)(χ:ℝ→ℝ)(hχ:Continuous χ)(s S N:ℝ)
    {X:Type*}[MeasurableSpace X]{t x:X→ℝ}(ht:Measurable t)(hx:Measurable x)
    (hS:0≤S*N):
    Measurable (fun z=>actualSmoothTruncatedKernel χ S N α s 0 0 0 (t z) (x z)):=by
  let f:=fun p:X×ℝ=>(χ (p.2/N):ℂ)*actualFractionalPhysicalRayIntegrand α 1 s 0 0 0 (t p.1) (x p.1) p.2
  have hA:Measurable (fun p:X×ℝ=>(χ (p.2/N):ℂ)):=Complex.continuous_ofReal.measurable.comp (hχ.measurable.comp (measurable_snd.div_const N))
  have hB:Measurable (fun p:X×ℝ=>(((actualJapanese p.2)^(-s)/actualLogWeight 0 0 0 p.2:ℝ):ℂ)):=by
    apply Complex.continuous_ofReal.measurable.comp
    exact (((actualJapanese_smooth.continuous.measurable.comp measurable_snd).pow_const _).div
      ((actualLogWeight_smooth 0 0 0).continuous.measurable.comp measurable_snd))
  have hPhase:Measurable (fun p:X×ℝ=>x p.1*p.2+t p.1*|p.2|^α):=
    ((hx.comp measurable_fst).mul measurable_snd).add ((ht.comp measurable_fst).mul (measurable_snd.abs.pow_const _))
  have hC:Measurable (fun p:X×ℝ=>actualPhaseExp (fun y=>1*x p.1*y+t p.1*|y|^α) p.2):=by
    unfold actualPhaseExp
    simp only [one_mul]
    exact Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp hPhase).mul measurable_const)
  have hF:Measurable f:=hA.mul (hB.mul hC)
  have hI:Measurable (fun z=>∫ξ,f (z,ξ)∂volume.restrict (Ioc (-(N*S)) (N*S))):=
    MeasureTheory.StronglyMeasurable.integral_prod_right (f:=fun z ξ=>f (z,ξ)) hF.stronglyMeasurable |>.measurable
  have HH:-(N*S)≤N*S:=by rw [mul_comm S N] at hS;linarith
  unfold actualSmoothTruncatedKernel
  simp_rw [intervalIntegral.integral_of_le HH]
  exact hI.div_const _

theorem annulusKernel_measurable {α:ℝ}(hα:0<α)(s:ℝ){N:ℝ}(hN:1≤N)
    {X:Type*}[MeasurableSpace X]{t x:X→ℝ}(ht:Measurable t)(hx:Measurable x):
    Measurable (fun z=>annulusKernel α s N (t z) (x z)):=
  truncatedKernel_measurable hα _ dyadicCutoff_smooth.continuous _ _ _ ht hx (by positivity)

def annulusAdj (α s σ N:ℝ)(T:ℝ→ℝ)(g:ℝ→ℂ)(x:ℝ):ℂ:=
    ((N^(s-σ):ℝ):ℂ)*(∫y,annulusKernel α s N (-T y) (x-y)*g y)

theorem annulusAdj_measurable {α:ℝ}(hα:0<α)(s σ:ℝ){N:ℝ}(hN:1≤N)
    {T:ℝ→ℝ}(hT:Measurable T){g:ℝ→ℂ}(hg:Measurable g):
    Measurable (annulusAdj α s σ N T g):=by
  let F:=fun p:ℝ×ℝ=>annulusKernel α s N (-T p.2) (p.1-p.2)*g p.2
  have hF:Measurable F:=(annulusKernel_measurable hα s hN ((hT.comp measurable_snd).neg)
    (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)
  exact (MeasureTheory.StronglyMeasurable.integral_prod_right (f:=fun x y=>F (x,y)) hF.stronglyMeasurable).measurable.const_mul _

theorem annulusAdj_integrable {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)
    {N:ℝ}(hN:1≤N){T:ℝ→ℝ}(hT:Measurable T){g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g)(x:ℝ):
    Integrable (fun y=>annulusKernel α s N (-T y) (x-y)*g y):=by
  obtain ⟨C,hC,K,hK,H⟩:=annulusKernel_bounds hα hα1 hs
  apply Integrable.mono' (hI.norm.const_mul (C*N^(1-s)))
  · exact ((annulusKernel_measurable hα s hN hT.neg (measurable_const.sub measurable_id)).mul hg).aestronglyMeasurable
  · exact ae_of_all _ (fun y=>by rw [norm_mul];exact mul_le_mul_of_nonneg_right (H N hN 1 le_rfl _ _).1 (norm_nonneg _))

theorem annulusAdj_lintegral {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(σ:ℝ)
    {N:ℝ}(hN:1≤N){T:ℝ→ℝ}(hT:Measurable T){g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g)(x:ℝ):
    ENNReal.ofReal ‖annulusAdj α s σ N T g x‖≤ENNReal.ofReal (N^(s-σ))*
      ∫⁻y,ENNReal.ofReal ‖annulusKernel α s N (-T y) (x-y)‖*ENNReal.ofReal ‖g y‖:=by
  have hInt:=annulusAdj_integrable hα hα1 hs hN hT hg hI x
  unfold annulusAdj
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)]
  apply mul_le_mul_right
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hInt.norm (ae_of_all _ (fun _=>norm_nonneg _))]
  apply lintegral_congr
  intro y
  rw [norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]

end
end R532.CFJLZ36
