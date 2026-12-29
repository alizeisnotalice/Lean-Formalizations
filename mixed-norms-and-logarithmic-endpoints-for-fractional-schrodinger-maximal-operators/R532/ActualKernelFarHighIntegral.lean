module
public import R532.ActualKernelFarHighAmplitude

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualFarHighWave (α δ s γ κ τ t r x:ℝ):ℂ:=
  (actualFarHigh s γ κ τ x:ℂ)*actualPhaseExp (actualEnvelopePhase α (δ*r) t) x

theorem actualFarHighWave_continuous {α:ℝ}(hα:0<α)(δ s γ κ τ t r:ℝ):
    Continuous (actualFarHighWave α δ s γ κ τ t r):=by
  unfold actualFarHighWave actualPhaseExp
  exact (Complex.continuous_ofReal.comp (actualFarHigh_smooth s γ κ τ).continuous).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (actualEnvelopePhase_continuous hα (δ*r) t)).mul continuous_const))

/-- The actual high-frequency improper ray is O(r⁻²), proved by two
nonstationary integrations by parts and the true zero jet at x=1. -/
theorem actualFarHigh_ray {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(γ κ τ:ℝ):
    ∃C:ℝ,0<C∧∀δ:ℝ,δ=1∨δ= -1→∀t:ℝ,|t| ≤ 1→∀r≥1,
      Tendsto (fun R:ℝ=>∫x in 0..R,actualFarHighWave α δ s γ κ τ t r x)
        atTop (𝓝 (actualImproperPositiveRay (actualFarHighWave α δ s γ κ τ t r))) ∧
      ‖actualImproperPositiveRay (actualFarHighWave α δ s γ κ τ t r)‖≤C/r^2:=by
  obtain ⟨M,hM,hBound⟩:=actualFarHigh_decay_bounds hs γ κ τ
  let l:=(1-α)⁻¹
  let D:=M*(l^2+5*l^3+3*l^4)
  let C:=D/(s/2+1)
  have hl:0<l:=inv_pos.mpr (sub_pos.mpr hα1)
  have hD:0<D:=by dsimp[D];positivity
  have hC:0<C:=by dsimp[C];positivity
  refine ⟨C,hC,fun δ hδ t ht r hr=>?_⟩
  have hr0:0<r:=zero_lt_one.trans_le hr
  let w:=actualFarHigh s γ κ τ
  let A:ℝ→ℂ:=fun x=>(w x:ℂ)
  let dA:ℝ→ℂ:=fun x=>((deriv w x:ℝ):ℂ)
  let ddA:ℝ→ℂ:=fun x=>((deriv (deriv w) x:ℝ):ℂ)
  let f:=actualEnvelopePhase α (δ*r) t
  let u:=actualEnvelopeSlope α (δ*r) t
  let du:=actualEnvelopeCurvature α t
  let ddu:=actualFarCurvatureD α t
  let B:=actualIBPAmplitude A dA u du
  let dB:=actualIBPAmplitude_deriv A dA ddA u du ddu
  let J:=actualIBPTwiceAmplitude A dA ddA u du ddu
  let P:=actualPhaseExp f
  let F:=actualFarHighWave α δ s γ κ τ t r
  let W (V:ℝ→ℂ) (x:ℝ):ℂ:=(-Complex.I)*(V x/(u x:ℂ))*P x
  have hw:ContDiff ℝ ∞ w:=actualFarHigh_smooth s γ κ τ
  have hdw:= (contDiff_infty_iff_deriv.mp hw).2
  have hA:Continuous A:=Complex.continuous_ofReal.comp hw.continuous
  have hdA:Continuous dA:=Complex.continuous_ofReal.comp hdw.continuous
  have hddA:Continuous ddA:=Complex.continuous_ofReal.comp (contDiff_infty_iff_deriv.mp hdw).2.continuous
  have hf:Continuous f:=actualEnvelopePhase_continuous hα _ _
  have hF:Continuous F:=actualFarHighWave_continuous hα δ s γ κ τ t r
  have hP:Continuous P:=Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hf).mul continuous_const)
  have hNZ (x:ℝ)(hx:1≤x):u x≠0:=abs_pos.mp ((mul_pos (sub_pos.mpr hα1) hr0).trans_le
    (actualFarPhase_bounds hα hα1 hδ hr ht hx).1)
  have hDA (x:ℝ):HasDerivAt A (dA x) x:=(hw.differentiable (by simp) x).hasDerivAt.ofReal_comp
  have hdDA (x:ℝ):HasDerivAt dA (ddA x) x:=(hdw.differentiable (by simp) x).hasDerivAt.ofReal_comp
  have hBD (x:ℝ)(hx:1≤x):HasDerivAt B (dB x) x:=
    actualIBPAmplitude_hasDeriv A dA ddA u du ddu (hDA x) (hdDA x)
      (actualEnvelopeSlope_hasDeriv α (δ*r) t (zero_lt_one.trans_le hx))
      (actualFarCurvature_hasDeriv α t (zero_lt_one.trans_le hx)) (hNZ x hx)
  have hNorm (x:ℝ)(hx:1≤x):‖B x‖≤M*(l+l^2)/r*x^(-s/2-1) ∧ ‖J x‖≤D/r^2*x^(-s/2-2):=
    actualFar_two_amplitudes hα hα1 hδ hr ht hx hM hBound
  have hZ:=actualFarHigh_zero_jet s γ κ τ
  have hA1:A 1=0:=by change (w 1:ℂ)=0;exact_mod_cast hZ.1
  have hdA1:dA 1=0:=by change ((deriv w 1:ℝ):ℂ)=0;exact_mod_cast hZ.2
  have hB1:B 1=0:=by unfold B actualIBPAmplitude;rw [hA1,hdA1,zero_div,zero_mul,zero_div,sub_zero,mul_zero]
  have hJcont:ContinuousOn J (Ioi (1:ℝ)):=by
    have H (x:ℝ)(hx:x∈Ioi (1:ℝ)):ContinuousAt J x:=by
      have hu:ContinuousAt u x:= (actualEnvelopeSlope_continuousOn α (δ*r) t (a:=1) (b:=x+1) zero_lt_one).continuousAt
        (Icc_mem_nhds hx (by linarith))
      have hdu:ContinuousAt du x:= (actualEnvelopeCurvature_continuousOn α t (a:=1) (b:=x+1) zero_lt_one).continuousAt
        (Icc_mem_nhds hx (by linarith))
      have hddu:ContinuousAt ddu x:= (actualFarCurvatureD_continuousOn α t (a:=1) (b:=x+1) zero_lt_one).continuousAt
        (Icc_mem_nhds hx (by linarith))
      have HH:=Complex.continuous_ofReal.continuousAt.comp hu
      have HD:=Complex.continuous_ofReal.continuousAt.comp hdu
      have HDD:=Complex.continuous_ofReal.continuousAt.comp hddu
      have hz:(u x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (hNZ x hx.le)
      unfold J actualIBPTwiceAmplitude
      exact ((((hddA.continuousAt.div (HH.pow 2) (pow_ne_zero _ hz)).sub
        (((continuousAt_const.mul hdA.continuousAt).mul HD).div (HH.pow 3) (pow_ne_zero _ hz))).sub
        ((hA.continuousAt.mul HDD).div (HH.pow 3) (pow_ne_zero _ hz))).add
        (((continuousAt_const.mul hA.continuousAt).mul (HD.pow 2)).div (HH.pow 4) (pow_ne_zero _ hz))).neg
    exact fun x hx=>(H x hx).continuousWithinAt
  let Q:ℝ→ℂ:=J*P
  have hQ:IntegrableOn Q (Ioi (1:ℝ)):=by
    have hPow:IntegrableOn (fun x:ℝ=>x^(-s/2-2)) (Ioi 1):=integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hMeas:ContinuousOn Q (Ioi (1:ℝ)):=hJcont.mul hP.continuousOn
    exact (hPow.const_mul (D/r^2)).mono' (hMeas.aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
          change ‖J x*P x‖≤_
          rw [norm_mul,show ‖P x‖=1 from actualPhaseExp_norm _ _,mul_one]
          exact (hNorm x hx.le).2)
  have hLimit:=intervalIntegral_tendsto_integral_Ioi 1 hQ (tendsto_id: Tendsto id atTop (atTop:Filter ℝ))
  have hIntBound:‖∫x in Ioi (1:ℝ),Q x‖≤C/r^2:=by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hPow:IntegrableOn (fun x:ℝ=>x^(-s/2-2)) (Ioi 1):=integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hI:(∫x in Ioi (1:ℝ),‖Q x‖)≤∫x in Ioi (1:ℝ),(D/r^2)*x^(-s/2-2):=by
      apply integral_mono_ae hQ.norm (hPow.const_mul _)
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
      change ‖J x*P x‖≤_
      rw [norm_mul,show ‖P x‖=1 from actualPhaseExp_norm _ _,mul_one]
      exact (hNorm x hx.le).2
    refine hI.trans_eq ?_
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -s/2-2 < -1) zero_lt_one,
      Real.one_rpow]
    unfold C
    rw [show -s/2-2+1= -(s/2+1) by ring,div_neg,neg_div,neg_neg]
    ring
  have hWNorm (V:ℝ→ℂ)(x:ℝ)(hx:1≤x):‖W V x‖≤‖V x‖*(l/r):=by
    have hU:=actualFarPhase_bounds hα hα1 hδ hr ht hx
    have hUI:|u x|⁻¹≤l/r:=by
      calc
        _≤((1-α)*r)⁻¹:=inv_anti₀ (mul_pos (sub_pos.mpr hα1) hr0) hU.1
        _=_:=by dsimp[l];rw [mul_inv_rev,div_eq_mul_inv,mul_comm]
    unfold W
    rw [norm_mul,show ‖P x‖=1 from actualPhaseExp_norm _ _,mul_one,norm_mul,norm_neg,Complex.norm_I,one_mul,
      norm_div,Complex.norm_real,Real.norm_eq_abs,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hUI (norm_nonneg _)
  have hWA:Tendsto (W A) atTop (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun x=>norm_nonneg _)) _ (by
      simpa using (tendsto_rpow_neg_atTop (show 0<s/2 by positivity)).const_mul (M*(l/r)))
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have H:‖A x‖≤M*x^(-s/2):=by simpa only [A,Complex.norm_real,Real.norm_eq_abs] using (hBound x hx).1
    refine (hWNorm A x hx).trans ((mul_le_mul_of_nonneg_right H (by positivity)).trans_eq ?_)
    ring
  have hWB:Tendsto (W B) atTop (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun x=>norm_nonneg _)) _ (by
      simpa only [show -(s/2+1)= -s/2-1 by ring,mul_zero] using
        (tendsto_rpow_neg_atTop (show 0<s/2+1 by positivity)).const_mul ((M*(l+l^2)/r)*(l/r)))
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    refine (hWNorm B x hx).trans ((mul_le_mul_of_nonneg_right (hNorm x hx).1 (by positivity)).trans_eq ?_)
    ring
  have hEq(R:ℝ)(hR:1≤R): (∫x in 0..R,F x)=W A R+W B R+∫x in 1..R,Q x:=by
    have hU:=actualEnvelopeSlope_continuousOn α (δ*r) t (a:=1) (b:=R) zero_lt_one
    have hDU:=actualEnvelopeCurvature_continuousOn α t (a:=1) (b:=R) zero_lt_one
    have hDDU:=actualFarCurvatureD_continuousOn α t (a:=1) (b:=R) zero_lt_one
    have hfD (x:ℝ)(hx:x∈Icc (1:ℝ) R):HasDerivAt f (u x) x:=
      actualEnvelopePhase_hasDeriv α (δ*r) t (zero_lt_one.trans_le hx.1)
    have huD (x:ℝ)(hx:x∈Icc (1:ℝ) R):HasDerivAt u (du x) x:=
      actualEnvelopeSlope_hasDeriv α (δ*r) t (zero_lt_one.trans_le hx.1)
    have hN (x:ℝ)(hx:x∈Icc (1:ℝ) R):u x≠0:=hNZ x hx.1
    have hE1:=actualOscillation_IBP_boundary hR f u du hf.continuousOn hU hDU hfD huD hN A dA
      hA.continuousOn hdA.continuousOn (fun x _=>hDA x)
    have hE2:=actualOscillation_IBP_boundary hR f u du hf.continuousOn hU hDU hfD huD hN B dB
      (actualIBPAmplitude_continuousOn A dA u du hA.continuousOn hdA.continuousOn hU hDU hN)
      (actualIBPAmplitude_deriv_continuousOn A dA ddA u du ddu hA.continuousOn hdA.continuousOn hddA.continuousOn hU hDU hDDU hN)
      (fun x hx=>hBD x hx.1)
    have hE3:(∫x in 1..R,actualIBPAmplitude B dB u du x*P x)=∫x in 1..R,Q x:=by
      apply intervalIntegral.integral_congr
      intro x hx
      change actualIBPAmplitude B dB u du x*P x=J x*P x
      rw [show B=actualIBPAmplitude A dA u du from rfl,show dB=actualIBPAmplitude_deriv A dA ddA u du ddu from rfl,
        actualIBPAmplitude_twice_eq A dA ddA u du ddu x (hN x (by simpa [uIcc_of_le hR] using hx))]
    have h0:(∫x in (0:ℝ)..1,F x)=0:=by
      rw [intervalIntegral.integral_of_le zero_le_one]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      have hx':x∈Icc (0:ℝ) 1:=Ioc_subset_Icc_self hx
      have hball:x∈Metric.ball 0 actualFarBump.rIn:=by
        change dist x 0 < 2
        rw [Real.dist_eq,sub_zero,abs_of_nonneg hx'.1]
        linarith [hx'.2]
      have hbump:actualFarBump x=1:=(actualFarBump.eventuallyEq_one_of_mem_ball hball).eq_of_nhds
      simp [F,actualFarHighWave,actualFarHigh,hbump]
    rw [←intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable 0 1) (hF.intervalIntegrable 1 R),h0,zero_add]
    change (∫x in 1..R,A x*actualPhaseExp f x)=_
    rw [hE1,hA1]
    change W A R - ((-Complex.I)*(0/(u 1:ℂ)))*P 1+∫x in 1..R,B x*actualPhaseExp f x=_
    simp only [zero_div,mul_zero,zero_mul,sub_zero]
    rw [hE2,hB1,hE3]
    simp only [zero_div,mul_zero,zero_mul,sub_zero]
    change W A R+(W B R+∫x in 1..R,Q x)=_
    ring
  have hT:Tendsto (fun R:ℝ=>∫x in 0..R,F x) atTop (𝓝 (∫x in Ioi (1:ℝ),Q x)):=by
    refine (by simpa only [zero_add,id_eq] using (hWA.add hWB).add hLimit :
       Tendsto (fun R:ℝ=>W A R+W B R+∫x in 1..R,Q x) atTop (𝓝 (∫x in Ioi (1:ℝ),Q x))).congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    exact (hEq R hR).symm
  have hE:actualImproperPositiveRay F=∫x in Ioi (1:ℝ),Q x:=hT.limUnder_eq
  exact ⟨hE.symm ▸ hT,hE.symm ▸ hIntBound⟩

end
end R532
