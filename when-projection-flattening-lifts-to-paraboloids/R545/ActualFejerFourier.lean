module
public import R545.ActualFejerBlocks
public import R545.ActualFejerDifferenceBudget
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 8000000

def complexSchwartzCutoff {d:ℕ}(a:SchwartzMap (EVec d) ℝ):SchwartzMap (EVec d) ℂ:=
  SchwartzMap.postcompCLM Complex.ofRealCLM a

def actualChirpFourier {d:ℕ}(a:SchwartzMap (EVec d) ℝ)(t:ℝ)(ξ:EVec d):ℂ:=
  𝓕 (fun x=>complexSchwartzCutoff a x*chirpGaussian 1 t x) ξ

def paraboloidMap {d:ℕ}:EVec d→EVec (d+1):=graphMap (fun x=>‖x‖^2)

theorem actualChirpFourier_weighted {d:ℕ}(a:SchwartzMap (EVec d) ℝ){α:ℝ}
    (hα:0≤α)(hd:α≤(d:ℝ)/2):
    ∃C>0,∀t ξ,(1+‖ξ‖)^α*‖actualChirpFourier a t ξ‖≤C*(max 1 |t|)^(α-(d:ℝ)/2):=
  actual_cutoff_chirp_weighted_all (complexSchwartzCutoff a) hα hd

theorem complexSchwartzCutoff_apply {d:ℕ}(a:SchwartzMap (EVec d) ℝ)(x:EVec d):
    complexSchwartzCutoff a x=(a x:ℂ):=by rw[complexSchwartzCutoff,SchwartzMap.postcompCLM_apply,Complex.ofRealCLM_apply]

theorem actualChirpFourier_integral {d:ℕ}(a:SchwartzMap (EVec d) ℝ)(t:ℝ)(ξ:EVec d):
    actualChirpFourier a t ξ=∫x,chirpPhase x ξ*complexSchwartzCutoff a x*chirpGaussian 1 t x:=by
  unfold actualChirpFourier
  rw[Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  change chirpPhase x ξ*(complexSchwartzCutoff a x*chirpGaussian 1 t x)=_
  ring

theorem actualChirpFourier_integrable {d:ℕ}(a:SchwartzMap (EVec d) ℝ)(t:ℝ)(ξ:EVec d):
    Integrable (fun x=>chirpPhase x ξ*complexSchwartzCutoff a x*chirpGaussian 1 t x):=by
  apply (complexSchwartzCutoff a).integrable.mono
  · unfold chirpPhase chirpGaussian
    exact ((by fun_prop:Continuous (fun x:EVec d=>Complex.exp (Complex.ofReal (-2*Real.pi*⟪x,ξ⟫)*Complex.I))).mul
      (complexSchwartzCutoff a).continuous |>.mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards with x
    rw[norm_mul,norm_mul,chirpPhase_norm,one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (chirpGaussian_norm (by norm_num) x)

theorem graphAppend_inner_both {d:ℕ}(x y:EVec d)(a b:ℝ):
    ⟪graphAppend x a,graphAppend y b⟫=⟪x,y⟫+a*b:=by
  rw[EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
  simp only[dotProduct,star_trivial]
  rw[Fin.sum_univ_castSucc]
  simp[graphAppend]
  ring

theorem paraboloidMap_continuous (d:ℕ):Continuous (paraboloidMap (d:=d)):=by
  unfold paraboloidMap
  rw[graphMap_linear_sum]
  exact (graphBaseCLM d).continuous.add ((graphVerticalCLM d).continuous.comp (continuous_norm.pow 2))

theorem fejerDensity_nonneg {d:ℕ}(a:SchwartzMap (EVec d) ℝ)(ha:∀x,0≤a x)(M:ℕ)(N:ℝ)(x:EVec d):
    0≤fejerDensity a M N x:=by
  unfold fejerDensity gaussianRealCutoff
  exact mul_nonneg (mul_nonneg (ha x) (Real.exp_nonneg _)) (fejerQuadratic_nonneg M N x)

theorem actualChirpFourier_zero {d:ℕ}(a:SchwartzMap (EVec d) ℝ):
    actualChirpFourier a 0 0=(∫x,gaussianRealCutoff a x:ℝ):=by
  rw[actualChirpFourier_integral,←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  rw[complexSchwartzCutoff_apply,chirpGaussian_factor]
  simp[chirpPhase,quadraticChirp,gaussianRealCutoff]

theorem actual_fejer_integrand_expand {d:ℕ}(a:SchwartzMap (EVec d) ℝ)(M:ℕ)(N t:ℝ)(x ξ:EVec d):
    chirpPhase x ξ*quadraticChirp (-t) x*(fejerDensity a M N x:ℂ)=
    (∑i:Fin M,∑j:Fin M,chirpPhase x ξ*complexSchwartzCutoff a x*
      chirpGaussian 1 (N*((i:ℝ)-(j:ℝ))-t) x)/(M:ℂ):=by
  rw[fejerDensity,Complex.ofReal_mul,fejerQuadratic_expand]
  rw[show chirpPhase x ξ*quadraticChirp (-t) x*((gaussianRealCutoff a x:ℂ)*
      ((∑i:Fin M,∑j:Fin M,quadraticChirp (N*((i:ℝ)-(j:ℝ))) x)/(M:ℂ)))=
      (chirpPhase x ξ*quadraticChirp (-t) x*(gaussianRealCutoff a x:ℂ)*
      (∑i:Fin M,∑j:Fin M,quadraticChirp (N*((i:ℝ)-(j:ℝ))) x))/(M:ℂ) by ring]
  apply congrArg (fun z:ℂ=>z/(M:ℂ))
  rw[Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw[Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw[chirpGaussian_factor,complexSchwartzCutoff_apply,gaussianRealCutoff,Complex.ofReal_mul]
  have h:quadraticChirp (-t) x*quadraticChirp (N*((i:ℝ)-(j:ℝ))) x=
      quadraticChirp (N*((i:ℝ)-(j:ℝ))-t) x:=by rw[quadraticChirp_mul];congr 1;ring
  rw[←h]
  ring

/-- Exact true Fourier transform of each finite positive chirp block
after lifting to the physical paraboloid. -/
theorem actual_fejer_lift_transform {d:ℕ}(a:SchwartzMap (EVec d) ℝ)(ha:∀x,0≤a x)
    (M:ℕ)(N t:ℝ)(ξ:EVec d):
    fourierMeasure ((fejerMeasure a M N).map (paraboloidMap (d:=d))) (graphAppend ξ t)=
      (∑i:Fin M,∑j:Fin M,actualChirpFourier a (N*((i:ℝ)-(j:ℝ))-t) ξ)/(M:ℂ):=by
  unfold fourierMeasure
  rw[charFun_apply,integral_map (paraboloidMap_continuous d).measurable.aemeasurable (by fun_prop)]
  unfold fejerMeasure
  rw[integral_withDensity_eq_integral_toReal_smul
    ((fejerDensity_continuous a M N).measurable.ennreal_ofReal) (Filter.Eventually.of_forall fun x=>ENNReal.ofReal_lt_top)]
  have hh:(fun x:EVec d=>(ENNReal.ofReal (fejerDensity a M N x)).toReal •
      Complex.exp (⟪paraboloidMap x,-(2*Real.pi)•graphAppend ξ t⟫*Complex.I))=
      (fun x=>chirpPhase x ξ*quadraticChirp (-t) x*(fejerDensity a M N x:ℂ)):=by
    funext x
    rw[ENNReal.toReal_ofReal (fejerDensity_nonneg a ha M N x),real_inner_smul_right,
      paraboloidMap,graphMap,graphAppend_inner_both]
    unfold chirpPhase quadraticChirp
    rw[←Complex.exp_add]
    have he:Complex.ofReal (-2*Real.pi*⟪x,ξ⟫)*Complex.I+
      Complex.ofReal (2*Real.pi*(-t)*‖x‖^2)*Complex.I=
        Complex.ofReal (-(2*Real.pi)*(⟪x,ξ⟫+‖x‖^2*t))*Complex.I:=by
      rw[←add_mul,←Complex.ofReal_add]
      congr 2
      ring
    rw[he]
    simp[Algebra.smul_def,mul_comm]
  rw[hh]
  simp_rw[actual_fejer_integrand_expand]
  rw[integral_div,integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw[integral_finsetSum]
    · simp_rw[actualChirpFourier_integral]
    · intro j _
      exact actualChirpFourier_integrable a _ _
  · intro i _
    exact integrable_finsetSum _ fun j _=>actualChirpFourier_integrable a _ _

theorem actual_fejer_base_transform {d:ℕ}(a:SchwartzMap (EVec d) ℝ)(ha:∀x,0≤a x)
    (M:ℕ)(N:ℝ)(ξ:EVec d):
    fourierMeasure (fejerMeasure a M N) ξ=
      (∑i:Fin M,∑j:Fin M,actualChirpFourier a (N*((i:ℝ)-(j:ℝ))) ξ)/(M:ℂ):=by
  have h:=actual_fejer_lift_transform a ha M N 0 ξ
  rw[show fourierMeasure ((fejerMeasure a M N).map (paraboloidMap (d:=d))) (graphAppend ξ 0)=
      fourierMeasure (fejerMeasure a M N) ξ from by
    unfold fourierMeasure
    rw[charFun_apply,charFun_apply]
    have hm : AEStronglyMeasurable
        (fun x:EVec (d+1)=>Complex.exp (⟪x,-(2*Real.pi)•graphAppend ξ 0⟫*Complex.I))
        (Measure.map paraboloidMap (fejerMeasure a M N)) :=
      (by fun_prop : Continuous (fun x:EVec (d+1)=>Complex.exp (⟪x,-(2*Real.pi)•graphAppend ξ 0⟫*Complex.I))).aestronglyMeasurable
    rw[integral_map (paraboloidMap_continuous d).measurable.aemeasurable hm]
    apply integral_congr_ae
    filter_upwards with x
    rw[real_inner_smul_right,real_inner_smul_right,paraboloidMap,graphMap,graphAppend_inner_both]
    simp] at h
  simpa using h

end
end R545.Actual
