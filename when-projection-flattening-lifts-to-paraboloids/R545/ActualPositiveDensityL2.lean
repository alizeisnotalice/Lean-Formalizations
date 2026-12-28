module
public import R545.ActualGaussianFresnel
public import R543.ActualANCDyadicFourier
public import R543.ActualGroupedLocal
public import Mathlib.MeasureTheory.Group.LIntegral

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 8000000

def actualPositiveDensity {d:ℕ}(f:EVec d→ℝ):Measure (EVec d):=
  volume.withDensity (fun x=>ENNReal.ofReal (f x))

theorem actualPositiveDensity_finite {d:ℕ}(f:EVec d→ℝ)(hf:Integrable f)(h0:∀x,0≤f x):
    IsFiniteMeasure (actualPositiveDensity f):=by
  constructor
  rw[actualPositiveDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall h0)]
  exact ENNReal.ofReal_lt_top

def actualGaussianPairK {d:ℕ}(R:ℝ)(z:EVec d):ℝ:=
  Real.exp (-(R^2*(2*Real.pi)^2*‖z‖^2)/2)

theorem actualGaussianPairK_integrable {d:ℕ}{R:ℝ}(hR:0<R):Integrable (actualGaussianPairK (d:=d) R):=by
  let b:ℝ:=R^2*(2*Real.pi)^2/(2*Real.pi)
  have hb:0<b:=by positivity
  have H:Integrable (chirpGaussian (d:=d) b 0):=chirpGaussian_integrable hb
  have hNorm:(fun x:EVec d=>‖chirpGaussian b 0 x‖)=actualGaussianPairK R:=by
    funext x
    rw[chirpGaussian,Complex.norm_exp]
    unfold actualGaussianPairK
    simp only[Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
      pow_two,mul_zero,zero_mul,sub_zero,zero_add,add_zero,neg_zero,chirpDamp_re]
    dsimp[b]
    congr 1
    field_simp [Real.pi_ne_zero] <;> ring
  rw[←hNorm];exact H.norm

def actualGaussianPairConstant (d:ℕ):ℝ:=(1/(2*Real.pi))^((d:ℝ)/2)
theorem actualGaussianPairConstant_pos (d:ℕ):0<actualGaussianPairConstant d:=by
  unfold actualGaussianPairConstant;positivity

theorem actualGaussianPairK_integral {d:ℕ}{R:ℝ}(hR:0<R):
    (∫x,actualGaussianPairK (d:=d) R x)=actualGaussianPairConstant d*(R^d)⁻¹:=by
  let b:=R^2*(2*Real.pi)^2/2
  have hb:0<b:=by positivity
  have he:actualGaussianPairK (d:=d) R=(fun x=>Real.exp (-b*‖x‖^2)):=by
    funext x;unfold actualGaussianPairK b;congr 1;ring
  rw[he,GaussianFourier.integral_rexp_neg_mul_sq_norm hb,finrank_euclideanSpace_fin]
  have hC:Real.pi/b=(1/(2*Real.pi))*R⁻¹^2:=by
    dsimp[b];field_simp [hR.ne',Real.pi_ne_zero] <;> ring
  rw[hC,Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast,←Real.rpow_mul (by positivity),
    show ((2:ℕ):ℝ)*((d:ℝ)/2)=d by push_cast;ring,Real.rpow_natCast,inv_pow]
  rfl

theorem actualGaussianPairK_lintegral_translate {d:ℕ}{R:ℝ}(hR:0<R)(x:EVec d):
    (∫⁻y,ENNReal.ofReal (actualGaussianPairK R (x-y)))=
      ENNReal.ofReal (actualGaussianPairConstant d*(R^d)⁻¹):=by
  calc
    _ = ∫⁻y,ENNReal.ofReal (actualGaussianPairK R y) :=
      lintegral_sub_left_eq_self (μ:=volume) (fun z:EVec d=>ENNReal.ofReal (actualGaussianPairK R z)) x
    _ = _ := by rw[←ofReal_integral_eq_lintegral_ofReal (actualGaussianPairK_integrable hR)
      (Eventually.of_forall fun _=>Real.exp_nonneg _),actualGaussianPairK_integral hR]

theorem actual_positive_density_pair_energy {d:ℕ}(f:EVec d→ℝ)(hf:Measurable f)(h0:∀x,0≤f x)
    (hI:Integrable f)(h2:Integrable (fun x=>f x^2)){R:ℝ}(hR:0<R):
    weightedFourierEnergy (frequencyGaussian d R) (fun _=>1) (actualPositiveDensity f)≤
      actualGaussianPairConstant d*(R^d)⁻¹*(∫x,f x^2):=by
  let ν:=actualPositiveDensity f
  letI:IsFiniteMeasure ν:=actualPositiveDensity_finite f hI h0
  let K:=fun p:EVec d×EVec d=>ENNReal.ofReal (actualGaussianPairK R (p.1-p.2))
  have hK:Measurable K:=by unfold K actualGaussianPairK;fun_prop
  let F:=fun x:EVec d=>ENNReal.ofReal (f x)
  have hF:Measurable F:=hf.ennreal_ofReal
  have hE:ENNReal.ofReal (weightedFourierEnergy (frequencyGaussian d R) (fun _=>1) ν)=∫⁻p,K p∂ν.prod ν:=by
    rw[weighted_fourier_energy_eq_integral_kernel _ _ (integrable_const _) ν]
    simp_rw[frequencyGaussian_inverseKernel]
    have hIK:Integrable (fun p:EVec d×EVec d=>actualGaussianPairK R (p.1-p.2)) (ν.prod ν):=
      (inverse_kernel_integrable_prod (frequencyGaussian d R) (fun _=>1) (integrable_const _) ν).congr
        (Eventually.of_forall fun p=>frequencyGaussian_inverseKernel d R (p.1-p.2))
    change ENNReal.ofReal (∫p,actualGaussianPairK R (p.1-p.2) ∂ν.prod ν)=_
    rw[ofReal_integral_eq_lintegral_ofReal hIK (Eventually.of_forall fun _=>Real.exp_nonneg _)]
  have hQ:Measurable (fun x:EVec d=>F x^2):=hF.pow_const _
  let V:=ENNReal.ofReal (actualGaussianPairConstant d*(R^d)⁻¹)
  let E:=∫⁻x,F x^2
  have hPoint(x y:EVec d):F x*F y* K (x,y)≤(F x^2+F y^2)/2*K (x,y):=by
    apply mul_le_mul_left
    have H:f x*f y≤(f x^2+f y^2)/2:=by nlinarith [sq_nonneg (f x-f y)]
    dsimp[F]
    rw[←ENNReal.ofReal_mul (h0 x),←ENNReal.ofReal_pow (h0 x),←ENNReal.ofReal_pow (h0 y),
      ←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_div_of_pos (by norm_num)]
    exact ENNReal.ofReal_le_ofReal H
  have hSwap:
      (∫⁻p,K p∂ν.prod ν)=∫⁻x,∫⁻y,F x*F y*K (x,y):=by
    rw[lintegral_prod _ hK.aemeasurable]
    have hMeas:Measurable (fun x:EVec d=>∫⁻y,K (x,y) ∂ν):=hK.lintegral_prod_right
    change (∫⁻x,(∫⁻y,K (x,y) ∂ν) ∂volume.withDensity F)=_
    rw [lintegral_withDensity_eq_lintegral_mul volume hF hMeas]
    apply lintegral_congr
    intro x
    change F x*(∫⁻y,K (x,y) ∂volume.withDensity F)=_
    have hKx:Measurable (fun y:EVec d=>K (x,y)):=hK.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_withDensity_eq_lintegral_mul volume hF hKx]
    rw [←lintegral_const_mul'' _ (hF.mul hKx).aemeasurable]
    apply lintegral_congr
    intro y
    change F x*(F y*K (x,y))=F x*F y*K (x,y)
    ac_rfl
  rw[hSwap] at hE
  have hBound:(∫⁻x,∫⁻y,F x*F y*K (x,y))≤V*E:=by
    refine (lintegral_mono fun x=>lintegral_mono (hPoint x)).trans ?_
    have hKsym(x y:EVec d):K (x,y)=K (y,x):=by dsimp[K,actualGaussianPairK];rw[norm_sub_rev]
    have hInner (x:EVec d):(∫⁻y,F x^2*K (x,y))=F x^2*V:=by
      have hkx:AEMeasurable (fun y:EVec d=>K (x,y)) volume:=(hK.comp (measurable_const.prodMk measurable_id)).aemeasurable
      calc
        _=F x^2*(∫⁻y,K (x,y)):=lintegral_const_mul'' _ hkx
        _=_:=by rw [show (∫⁻y,K (x,y))=V from actualGaussianPairK_lintegral_translate hR x]
    have h1:(∫⁻x,∫⁻y,F x^2*K (x,y))=V*E:=by
      simp_rw [hInner]
      calc
        _=(∫⁻x,F x^2)*V:=lintegral_mul_const'' _ hQ.aemeasurable
        _=_:=by change E*V=V*E;ac_rfl
    have h2':(∫⁻x,∫⁻y,F y^2*K (x,y))=V*E:=by
      rw [lintegral_lintegral_swap (((hQ.comp measurable_snd).mul hK).aemeasurable)]
      calc
        _ = ∫⁻y,∫⁻x,F y^2*K (y,x) := by
          apply lintegral_congr;intro y;apply lintegral_congr;intro x;rw [hKsym x y]
        _ = _ := h1
    have hA:Measurable (fun x:EVec d=>∫⁻y,F x^2*K (x,y)):=
      ((hQ.comp measurable_fst).mul hK).lintegral_prod_right
    have hB:Measurable (fun x:EVec d=>∫⁻y,F y^2*K (x,y)):=
      ((hQ.comp measurable_snd).mul hK).lintegral_prod_right
    have hEq (x:EVec d) : (∫⁻y,(F x^2+F y^2)/2*K (x,y)) =
        (2:ℝ≥0∞)⁻¹*((∫⁻y,F x^2*K (x,y))+(∫⁻y,F y^2*K (x,y))) := by
      have hKx:Measurable (fun y:EVec d=>K (x,y)):=hK.comp (measurable_const.prodMk measurable_id)
      calc
        _ = ∫⁻y,(2:ℝ≥0∞)⁻¹*(F x^2*K (x,y)+F y^2*K (x,y)) := by
          apply lintegral_congr;intro y;rw [div_eq_mul_inv];ring
        _ = _ := by
          have hm:AEMeasurable (fun y:EVec d=>F x^2*K (x,y)+F y^2*K (x,y)) volume:=((measurable_const.mul hKx).add (hQ.mul hKx)).aemeasurable
          have hmy:Measurable (fun y:EVec d=>F y^2*K (x,y)):=hQ.mul hKx
          rw [lintegral_const_mul'' _ hm,lintegral_add_right _ hmy]
    simp_rw [hEq]
    have hm:AEMeasurable (fun x:EVec d=>(∫⁻y,F x^2*K (x,y))+(∫⁻y,F y^2*K (x,y))) volume:=(hA.add hB).aemeasurable
    rw [lintegral_const_mul'' _ hm,lintegral_add_right _ hB,h1,h2']
    rw [←two_mul,←mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by simp),one_mul]
  rw[←hE] at hBound
  have hEreal:E=ENNReal.ofReal (∫x,f x^2):=by
    calc
      E=∫⁻x,ENNReal.ofReal (f x^2):=by
        apply lintegral_congr;intro x;exact (ENNReal.ofReal_pow (h0 x) 2).symm
      _=_:=(ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun _=>sq_nonneg _)).symm
  rw[hEreal,←ENNReal.ofReal_mul (by have H:=actualGaussianPairConstant_pos d;positivity)] at hBound
  exact (ENNReal.ofReal_le_ofReal_iff (by have H:=actualGaussianPairConstant_pos d;positivity)).1 hBound

/-- A dimension-dependent upper Plancherel bound for actual nonnegative
L1∩L2 density, proved by the true Gaussian pair energy. -/
theorem actual_positive_density_localL2 {d:ℕ}(f:EVec d→ℝ)(hf:Measurable f)(h0:∀x,0≤f x)
    (hI:Integrable f)(h2:Integrable (fun x=>f x^2)){R:ℝ}(hR:0<R):
    localFourierMoment (actualPositiveDensity f) 1 R≤
      (actualGaussianPairConstant d/gaussianFloor d)*(∫x,f x^2):=by
  let ν:=actualPositiveDensity f
  letI:IsFiniteMeasure ν:=actualPositiveDensity_finite f hI h0
  let c:ℝ:=gaussianFloor d*(R^d)⁻¹
  have hc:0<c:=mul_pos (gaussianFloor_pos _) (by positivity)
  have hDom:=frequencyGaussian_lower d hR
  have hAux:=integral_mono_measure hDom (Eventually.of_forall fun ξ: EVec d=>sq_nonneg ‖fourierMeasure ν ξ‖)
    (fourierMoment_integrable (frequencyGaussian d R) ν 2)
  change (∫ξ,‖fourierMeasure ν ξ‖^2∂(ENNReal.ofReal c•volume.restrict (closedBall 0 R)))≤
    ∫ξ,‖fourierMeasure ν ξ‖^2∂frequencyGaussian d R at hAux
  rw[integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal hc.le] at hAux
  have H:c*localFourierMoment ν 1 R≤actualGaussianPairConstant d*(R^d)⁻¹*(∫x,f x^2):=
    hAux.trans (by simpa [weightedFourierEnergy,ν] using actual_positive_density_pair_energy f hf h0 hI h2 hR)
  have H':localFourierMoment ν 1 R≤(actualGaussianPairConstant d*(R^d)⁻¹*(∫x,f x^2))/c:=
    (le_div_iff₀ hc).2 (by simpa [mul_comm] using H)
  refine H'.trans_eq ?_
  dsimp[c]
  field_simp [(gaussianFloor_pos d).ne',hR.ne']
  <;> ring


end
end R545.Actual
