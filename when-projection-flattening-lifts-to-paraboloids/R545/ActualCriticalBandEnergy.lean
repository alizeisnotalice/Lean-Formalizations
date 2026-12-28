module
public import R545.ActualCriticalBandTTstar

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace FourierTransform ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

def criticalGaussianWeight {d:ℕ}(h:ℝ)(x:EVec d):ℝ:=Real.exp (-Real.pi*h*‖x‖^2)

theorem criticalGaussianWeight_pos {d:ℕ}(h:ℝ)(x:EVec d):0<criticalGaussianWeight h x:=Real.exp_pos _

theorem chirpGaussian_zero_eq {d:ℕ}(h:ℝ)(x:EVec d):
    chirpGaussian h 0 x=Complex.ofReal (criticalGaussianWeight h x):=by
  unfold chirpGaussian chirpDamp criticalGaussianWeight
  rw[Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem actual_extension_test_uniform_bound {d:ℕ}{R A:ℝ}(hA:0≤A)
    (G:EVec d×ℝ→ℂ)(hG:Measurable G)(hB:∀p,‖G p‖≤A)
    (hSupp:∀p∉graphFrequencyBox d R,G p=0)(x:EVec d):
    ‖actualExtensionTest G x‖≤(2*max R 0)*(A*(volume (closedBall (0:EVec d) R)).toReal):=by
  let B:=A*(volume (closedBall (0:EVec d) R)).toReal
  have hI:Integrable ((Icc (-R) R).indicator (fun _=>B)):=
    (integrableOn_const (C:=B) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  unfold actualExtensionTest
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (actual_extension_row_time_integrable hA G hG hB hSupp x).norm hI
    (fun t=>actual_extension_row_bound hA G hG hB hSupp t x)).trans_eq ?_)
  rw[integral_indicator measurableSet_Icc,integral_const,smul_eq_mul,Measure.real,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc]
  simp only[ENNReal.toReal_ofReal']
  congr 1
  rcases le_total R 0 with H|H
  · rw[max_eq_right H,max_eq_right (by linarith: R - -R ≤ 0)];ring
  · rw[max_eq_left H,max_eq_left (by linarith:0≤R - -R)];ring

theorem actual_extension_test_weighted_integrable {d:ℕ}{R A h:ℝ}(hA:0≤A)(hh:0<h)
    (G:EVec d×ℝ→ℂ)(hG:Measurable G)(hB:∀p,‖G p‖≤A)
    (hSupp:∀p∉graphFrequencyBox d R,G p=0):
    Integrable (fun x=>criticalGaussianWeight h x*‖actualExtensionTest G x‖^2):=by
  let B:ℝ:=(2*max R 0)*(A*(volume (closedBall (0:EVec d) R)).toReal)
  have hWI:Integrable (criticalGaussianWeight (d:=d) h):=by
    apply (chirpGaussian_integrable (d:=d) (t:=0) hh).norm.congr
    filter_upwards with x
    rw[chirpGaussian_zero_eq,Complex.norm_of_nonneg (criticalGaussianWeight_pos h x).le]
  apply (hWI.mul_const (B^2)).mono ((by unfold criticalGaussianWeight;fun_prop:Measurable (criticalGaussianWeight (d:=d) h)).mul
    ((actual_extension_test_measurable G hG).norm.pow_const (2:ℕ))).aestronglyMeasurable
  filter_upwards with x
  change ‖criticalGaussianWeight h x*‖actualExtensionTest G x‖^2‖≤‖criticalGaussianWeight h x*B^2‖
  rw[Real.norm_of_nonneg (mul_nonneg (criticalGaussianWeight_pos h x).le (sq_nonneg _)),Real.norm_of_nonneg (mul_nonneg (criticalGaussianWeight_pos h x).le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (actual_extension_test_uniform_bound hA G hG hB hSupp x) 2)
    (criticalGaussianWeight_pos h x).le

theorem actual_extension_band_row_energy {d:ℕ}(G:EVec d×ℝ→ℂ)(hG:Measurable G){r:ℝ}(hr:0<r):
    (∫⁻t,(actualTestBandRow G r t)^r)=
    ∫⁻p,ENNReal.ofReal (‖G p‖^r)∂volume.prod volume:=by
  unfold actualTestBandRow
  simp only[←ENNReal.rpow_mul,show (1/r)*r=1 by field_simp,ENNReal.rpow_one]
  exact (lintegral_prod_symm' _ ((hG.norm.pow_const _).ennreal_ofReal)).symm

theorem actual_extension_band_weighted_energy {d:ℕ}(hd:0<d){R L a:ℝ}(hR:1≤R)(hL:1≤L)(ha:0<a)
    (G:EVec d×ℝ→ℂ)(hG:Measurable G)
    (hSupp:∀p∉graphFrequencyBox d R,G p=0)
    (hBand:∀p,G p=0∨(a≤‖G p‖∧‖G p‖≤2*a)):
    (∫⁻x,ENNReal.ofReal (criticalGaussianWeight (2/L^2) x*‖actualExtensionTest G x‖^2))≤
      ENNReal.ofReal (4*actualSpatialPairConst d)*
        (∫⁻p,ENNReal.ofReal (‖G p‖^(paraboloidCriticalExponent d/(paraboloidCriticalExponent d-1)))∂volume.prod volume)^
          (2*(paraboloidCriticalExponent d-1)/paraboloidCriticalExponent d)*
        (ENNReal.ofReal (2*(1+Real.log (2*R*L^2))))^(2/paraboloidCriticalExponent d):=by
  let q:=paraboloidCriticalExponent d
  let r:=q/(q-1)
  have hq:2<q:=by
    have hdR:0<(d:ℝ):=by exact_mod_cast hd
    dsimp[q,paraboloidCriticalExponent]
    linarith [show 0<4/(d:ℝ) by positivity]
  have hr:0<r:=div_pos (by linarith) (by linarith)
  have hB(p:EVec d×ℝ):‖G p‖≤2*a:=by
    rcases hBand p with H|H
    · rw[H,norm_zero];positivity
    · exact H.2
  have hh:0<2/L^2:=by positivity
  have hInt:=actual_extension_test_weighted_integrable (by positivity:0≤2*a) hh G hG hB hSupp
  have H:=actual_extension_test_TTstar (by positivity:0≤2*a) hh G hG hB hSupp
  simp_rw[chirpGaussian_zero_eq,←Complex.ofReal_mul] at H
  rw[integral_complex_ofReal] at H
  have hNN:0≤∫x,criticalGaussianWeight (2/L^2) x*‖actualExtensionTest G x‖^2:=
    integral_nonneg fun x=>mul_nonneg (criticalGaussianWeight_pos _ x).le (sq_nonneg _)
  rw[←ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun x=>mul_nonneg (criticalGaussianWeight_pos _ x).le (sq_nonneg _))]
  let K:=fun p:ℝ×ℝ=>actualSpatialPairBilinear (2/L^2) (p.1-p.2) (fun ξ=>G (ξ,p.1)) (fun ξ=>G (ξ,p.2))
  let A:=ENNReal.ofReal (4*actualSpatialPairConst d)
  let U:=actualTestBandRow G r
  let V:=criticalTimeKernel L R q
  let J:=fun p:ℝ×ℝ=>U p.1*U p.2*V (p.1-p.2)
  let μ:Measure (ℝ×ℝ):=volume.prod volume
  have hU:Measurable U:=actualTestBandRow_measurable G hG r
  have hV:Measurable V:=criticalTimeKernel_measurable L R q
  have hJ:Measurable J:=(hU.comp measurable_fst).mul (hU.comp measurable_snd) |>.mul (hV.comp (measurable_fst.sub measurable_snd))
  have hNorm:=eNorm_integral_le_lintegral_eNorm (μ:=μ) K
  have hK:(↑(∫x,criticalGaussianWeight (2/L^2) x*‖actualExtensionTest G x‖^2):ℂ)=∫p,K p∂μ:=H
  rw[←hK,←ofReal_norm,Complex.norm_of_nonneg hNN] at hNorm
  have hKbound:∀p:ℝ×ℝ,‖K p‖ₑ≤A*J p:=by
    intro p
    rw[←ofReal_norm]
    change ENNReal.ofReal ‖K p‖ ≤ A*(U p.1*U p.2*V (p.1-p.2))
    have h:=actual_critical_band_row_pair hd hL ha G hG hSupp hBand p.1 p.2
    change ENNReal.ofReal ‖K p‖≤A*U p.1*U p.2*V (p.1-p.2) at h
    exact h.trans_eq (by ac_rfl)
  have hI:(∫⁻p,‖K p‖ₑ∂μ)≤A*(∫⁻p,J p∂μ):=by
    rw[←lintegral_const_mul'' A hJ.aemeasurable]
    exact lintegral_mono hKbound
  have hYoung:=actual_critical_time_Young U V hU hV hq
  change (∫⁻p,J p∂μ)≤ (∫⁻t,U t^r)^(2*(q-1)/q)*(∫⁻t,V t^(q/2))^(2/q) at hYoung
  have h1: (∫⁻t,U t^r)=∫⁻p,ENNReal.ofReal (‖G p‖^r)∂volume.prod volume:=actual_extension_band_row_energy G hG hr
  have h2: (∫⁻t,V t^(q/2))=ENNReal.ofReal (2*(1+Real.log (2*R*L^2))):=actual_critical_time_kernel_energy hL hR hq
  rw[h1,h2] at hYoung
  exact hNorm.trans (hI.trans ((mul_le_mul_right hYoung A).trans_eq (by rw[←mul_assoc])))

end
end R545.Actual
