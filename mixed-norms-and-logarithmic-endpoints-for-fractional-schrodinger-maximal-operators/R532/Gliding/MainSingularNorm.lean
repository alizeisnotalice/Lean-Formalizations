module
public import R532.Gliding.MainSingularKernelShell
public import R532.ActualMixedNecessary

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

/-- Exact unit-time strong norm of the weighted-input maximal operator. -/
def mainSingularStrongNorm (α s γ:ℝ)(q:ℝ≥0∞)(U:Set ℝ)(f:GlideSchwartz):ℝ≥0∞:=
  eLpNorm (actualEndpointMaximal α s γ 0 0 f) q (volume.restrict U)

def mainSingularStrongBound (α s γ:ℝ)(p q:ℝ≥0∞)(U:Set ℝ):Prop:=
  ∃C:ℝ,0<C ∧ ∀f:GlideSchwartz,mainSingularStrongNorm α s γ q U f≤ENNReal.ofReal C*eLpNorm f p volume

theorem mainSingularStrongNorm_finite {α s:ℝ}(hα:0<α)(hs:0<s)(γ:ℝ){b:ℝ}(hb:0<b)(U:Set ℝ)(f:GlideSchwartz):
    mainSingularStrongNorm α s γ (ENNReal.ofReal b) U f=
      (∫⁻ x in U,(actualEndpointMaximal α s γ 0 0 f x)^b)^(1/b):=by
  unfold mainSingularStrongNorm
  have hM:=actualEndpointMaximal_measurable hα hs γ 0 0 f
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top hM.aestronglyMeasurable,ENNReal.toReal_ofReal hb.le]
  simp only [eNorm_eq_self,one_div]

theorem mainSingularStrongNorm_infty {α s:ℝ}(hα:0<α)(hs:0<s)(γ:ℝ)(U:Set ℝ)(f:GlideSchwartz):
    mainSingularStrongNorm α s γ ∞ U f=essSup (actualEndpointMaximal α s γ 0 0 f) (volume.restrict U):=by
  unfold mainSingularStrongNorm
  rw [eLpNorm_exponent_top (actualEndpointMaximal_measurable hα hs γ 0 0 f).aestronglyMeasurable,eLpNormEssSup_eq_essSup_eNorm]
  simp

theorem mainSingularWeak_of_strong_finite {α s γ b:ℝ}(hα:0<α)(hs:0<s)(hb:0<b){p:ℝ≥0∞}{U:Set ℝ}
    (H:mainSingularStrongBound α s γ p (ENNReal.ofReal b) U):
    actualMixedWeakBound α s γ 0 0 p (ENNReal.ofReal b) U:=by
  obtain ⟨C,hC,hB⟩:=H
  refine ⟨C,hC,?_⟩
  intro f E hE hEU hE0 hEfin ell hell hL
  have h:=hB f
  rw [mainSingularStrongNorm_finite hα hs γ hb] at h
  have hP:(∫⁻ _x:ℝ in E,ENNReal.ofReal ell^b)≤∫⁻ x in U,(actualEndpointMaximal α s γ 0 0 f x)^b:=by
    refine (lintegral_mono_ae (hL.mono (fun _ h=>ENNReal.rpow_le_rpow h hb.le))).trans ?_
    exact lintegral_mono' (Measure.restrict_mono hEU le_rfl) le_rfl
  have hQ:((∫⁻ _x:ℝ in E,ENNReal.ofReal ell^b)^(1/b))≤ENNReal.ofReal C*eLpNorm f p volume:=
    (ENNReal.rpow_le_rpow hP (by positivity:0≤1/b)).trans h
  rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ←ENNReal.rpow_mul,show b*(1/b)=1 by field_simp,ENNReal.rpow_one] at hQ
  simpa only [one_div,ENNReal.toReal_inv,ENNReal.toReal_ofReal hb.le] using hQ

theorem mainSingularWeak_of_strong_infty {α s γ:ℝ}(hα:0<α)(hs:0<s){p:ℝ≥0∞}{U:Set ℝ}
    (H:mainSingularStrongBound α s γ p ∞ U):
    actualMixedWeakBound α s γ 0 0 p ∞ U:=by
  obtain ⟨C,hC,hB⟩:=H
  refine ⟨C,hC,?_⟩
  intro f E hE hEU hE0 hEfin ell hell hL
  have h:=hB f
  rw [mainSingularStrongNorm_infty hα hs γ] at h
  have hAE₀:∀ᵐ x∂volume.restrict U,actualEndpointMaximal α s γ 0 0 f x≤essSup (actualEndpointMaximal α s γ 0 0 f) (volume.restrict U):=ENNReal.ae_le_essSup _
  have hAE₁:∀ᵐ x∂volume.restrict E,actualEndpointMaximal α s γ 0 0 f x≤essSup (actualEndpointMaximal α s γ 0 0 f) (volume.restrict U):=ae_mono (Measure.restrict_mono hEU le_rfl) hAE₀
  have hAE:∀ᵐ x∂volume.restrict E,actualEndpointMaximal α s γ 0 0 f x≤ENNReal.ofReal C*eLpNorm f p volume:=hAE₁.mono (fun _ hx=>hx.trans h)
  haveI:NeZero (volume.restrict E):=⟨fun he=>hE0.ne' (by simpa [he] using (Measure.restrict_apply (μ:=volume) (s:=E) MeasurableSet.univ).symm)⟩
  obtain ⟨x,hx⟩:=(hL.and hAE).exists
  simpa using hx.1.trans hx.2

theorem mainSingularWeak_point {α s γ t:ℝ}(hα:0<α)(hs:0<s)(ht:|t|≤1){p:ℝ≥0∞}{U:Set ℝ}
    (hU:IsOpen U)(H:actualMixedWeakBound α s γ 0 0 p ∞ U):
    ∃C>0,∀f:GlideSchwartz,∀x∈U,‖actualEndpointMultiplier α s γ 0 0 t x f‖ₑ≤ENNReal.ofReal C*eLpNorm f p volume:=by
  obtain ⟨C,hC,hB⟩:=actualMixedWeak_real_test H
  refine ⟨C,hC,?_⟩
  intro f x hx
  have hN:eLpNorm f p volume<∞:=f.eLpNorm_lt_top p volume
  let L:=C*(eLpNorm f p volume).toReal
  have hL:0≤L:=by unfold L;positivity
  have hEq:ENNReal.ofReal L=ENNReal.ofReal C*eLpNorm f p volume:=by
    unfold L
    rw [ENNReal.ofReal_mul hC.le,ENNReal.ofReal_toReal hN.ne]
  rw [←hEq,←ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  by_contra! h
  let ell:ℝ:=(L+‖actualEndpointMultiplier α s γ 0 0 t x f‖)/2
  have hell:0<ell:=by unfold ell;linarith
  have hell':L<ell:=by unfold ell;linarith
  have hcont:Continuous (fun y:ℝ=>‖actualEndpointMultiplier α s γ 0 0 t y f‖):=
    (((actualEndpoint_multiplier_continuous hα hs γ 0 0 f).comp (continuous_const.prodMk continuous_id))).norm
  let V:=U∩{y:ℝ|ell<‖actualEndpointMultiplier α s γ 0 0 t y f‖}
  have hV:IsOpen V:=hU.inter (isOpen_lt continuous_const hcont)
  have hxV:x∈V:=⟨hx,by change ell<‖actualEndpointMultiplier α s γ 0 0 t x f‖;unfold ell;linarith⟩
  obtain ⟨r,hr,hBall⟩:=Metric.isOpen_iff.mp hV x hxV
  let E:=Metric.ball x r
  have hE:MeasurableSet E:=measurableSet_ball
  have hE0:0<volume E:=by
    unfold E
    rw [Real.volume_ball]
    positivity
  have hEf:volume E<∞:=by unfold E;rw [Real.volume_ball];exact ENNReal.ofReal_lt_top
  have hMass:ell*(volume.real E)^((1/(∞:ℝ≥0∞)).toReal)≤C*(eLpNorm f p volume).toReal:=
    hB f E hE (fun y hy=>(hBall hy).1) hE0 hEf ell hell (fun y hy=>
      (ENNReal.ofReal_le_ofReal (hBall hy).2.le).trans (actualEndpoint_maximal_norm_le hα hs ht γ 0 0 y f))
  simp only [one_div,ENNReal.inv_top,ENNReal.toReal_zero,Real.rpow_zero,mul_one] at hMass
  exact (not_le_of_gt hell') hMass

theorem mainSingularCritical_eq_output {α b:ℝ}(hα:0<α)(hb:1≤b):
    actualMixedCriticalOrder α 1 (ENNReal.ofReal b)=shortRatesEndpointCritical α b:=by
  have H:(1/ENNReal.ofReal b).toReal=1/b:=by rw [one_div,ENNReal.toReal_inv,ENNReal.toReal_ofReal (zero_le_one.trans hb),one_div]
  unfold actualMixedCriticalOrder actualMixedD actualMixedP actualMixedF
  have H₁:(1/(1:ℝ≥0∞)).toReal=1:=by norm_num
  rw [H,H₁]
  change shortRatesCritical α 1 (1/b)=shortRatesEndpointCritical α b
  exact (shortRatesEndpointCritical_eq hα hb).1

theorem mainSingularCritical_eq_input {α b:ℝ}(hα:0<α)(hb:1≤b){p:ℝ≥0∞}[ENNReal.HolderConjugate (ENNReal.ofReal b) p]:
    actualMixedCriticalOrder α p ∞=shortRatesEndpointCritical α b:=by
  have hp:p≠0:=ENNReal.HolderConjugate.ne_zero p (ENNReal.ofReal b)
  have hb0:ENNReal.ofReal b≠0:=by positivity
  have H:=ENNReal.HolderConjugate.inv_add_inv_eq_one (ENNReal.ofReal b) p
  have H':(1/p).toReal=1-1/b:=by
    have E:=congrArg ENNReal.toReal H
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hb0) (ENNReal.inv_ne_top.mpr hp),ENNReal.toReal_inv,ENNReal.toReal_ofReal (zero_le_one.trans hb),ENNReal.toReal_one] at E
    simp only [one_div]
    exact eq_sub_of_add_eq (by simpa only [add_comm] using E)
  unfold actualMixedCriticalOrder actualMixedD actualMixedP actualMixedF
  rw [H']
  have H₀:(1/(∞:ℝ≥0∞)).toReal=0:=by simp
  rw [H₀]
  change shortRatesCritical α (1-1/b) 0=shortRatesEndpointCritical α b
  exact (shortRatesEndpointCritical_eq hα hb).2

end
end R532
