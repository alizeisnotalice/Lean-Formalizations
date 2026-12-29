module
public import R532.ActualCFJLZDyadicPowerBudget

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology Interval

theorem stieltjes_complex_with_boundary {a b A:ℝ}(hab:a ≤ b)(hA:0 ≤ A)(f m:ℝ → ℂ)
    (hf:IntervalIntegrable f volume a b)(hm:ContDiff ℝ 1 m)
    (hP:∀x ∈ Icc a b,‖∫t in a..x,f t‖ ≤ A):
    ‖∫t in a..b,m t*f t‖ ≤ (‖m b‖+4*(∫t in a..b,‖deriv m t‖))*A:=by
  let g:=fun t=>m t-m b
  have hg:ContDiff ℝ 1 g:=hm.sub contDiff_const
  have hgb:g b=0:=sub_self _
  have hEq:deriv g=deriv m:=by
    funext t
    exact (((hm.differentiable (by norm_num) t).hasDerivAt).sub_const (m b)).deriv
  have H:=stieltjes_complex_bound hab hA f g hf hg hgb hP
  rw [hEq] at H
  have he:(∫t in a..b,m t*f t)=(∫t in a..b,g t*f t)+m b*(∫t in a..b,f t):=by
    have hgI:IntervalIntegrable (fun t=>g t*f t) volume a b:=hf.continuousOn_mul hg.continuous.continuousOn
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add hgI (hf.const_mul _)]
    apply intervalIntegral.integral_congr
    intro x hx
    unfold g
    ring
  rw [he]
  calc
    _ ≤ ‖∫t in a..b,g t*f t‖+‖m b*(∫t in a..b,f t)‖:=norm_add_le _ _
    _ ≤ 4*A*(∫t in a..b,‖deriv m t‖)+‖m b‖*A:=by
      rw [norm_mul]
      exact add_le_add H (mul_le_mul_of_nonneg_left (hP b ⟨hab,le_rfl⟩) (norm_nonneg _))
    _=_:=by ring

theorem affine_test_derivative (m:ℝ → ℂ)(hm:ContDiff ℝ 1 m)(ν:ℝ){S:ℝ}(hS:0<S):
    deriv (fun ξ=>m (S*(ξ-ν)))=fun ξ=>(S:ℂ)*deriv m (S*(ξ-ν)):=by
  funext x
  have hL:HasDerivAt (fun ξ:ℝ=>S*(ξ-ν)) S x:=by
    simpa using ((hasDerivAt_id x).sub_const ν).const_mul S
  have H:HasDerivAt m (deriv m (S*(x-ν))) (S*(x-ν)):=(hm.differentiable (by norm_num) _).hasDerivAt
  have hh:=H.scomp x hL
  simpa [Function.comp_def,Complex.real_smul] using hh.deriv

theorem affine_test_variation (m:ℝ → ℂ)(hm:ContDiff ℝ 1 m)(hInt:Integrable (deriv m))(ν:ℝ){S:ℝ}(hS:0<S):
    Integrable (deriv (fun ξ=>m (S*(ξ-ν))))∧
    (∫ξ,‖deriv (fun ξ=>m (S*(ξ-ν))) ξ‖)=∫ξ,‖deriv m ξ‖:=by
  rw [affine_test_derivative m hm ν hS]
  have hEq:(fun ξ=>deriv m (S*(ξ-ν)))=(fun ξ=>deriv m (-(S*ν)+ξ/(1/S))):=by
    funext ξ
    congr 1
    field_simp [hS.ne']
    ring
  have hInt₁:Integrable (fun ξ=>deriv m (-(S*ν)+ξ)):=by
    simpa [Function.comp_def,add_comm] using
      (measurePreserving_add_right (volume:Measure ℝ) (-(S*ν))).integrable_comp_of_integrable hInt
  have hInt₂:Integrable (fun ξ=>deriv m (-(S*ν)+ξ/(1/S))):=
    (integrable_comp_div_iff (fun ξ=>deriv m (-(S*ν)+ξ)) (by positivity : 1/S≠0)).2 hInt₁
  refine ⟨by rw [←hEq] at hInt₂;exact hInt₂.const_mul _,?_⟩
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hS.le]
  rw [integral_const_mul]
  have HH:(fun ξ=>‖deriv m (S*(ξ-ν))‖)=(fun ξ=>‖deriv m (-(S*ν)+ξ/(1/S))‖):=congrArg (fun f:ℝ→ℂ=>fun ξ=>‖f ξ‖) hEq
  rw [HH,real_affine_frequency_integral (fun ξ=>‖deriv m ξ‖) (-(S*ν)) (S:=1/S) (div_pos (by norm_num) hS),smul_eq_mul]
  field_simp [hS.ne']

/-- Genuine smaller-scale broad test on the actual rescaled, unlocalized
function, by the dyadic interval maximality. -/
theorem scaled_test_from_dyadic_comparison (φ:ℝ → ℝ)(h:ℝ → ℂ)
    (hφ:Measurable φ)(hh:Measurable h)(hLp:MemLp h 2 volume)
    {a b ν S C ε P:ℝ}(hab:a<b)(hS:0<S)(hWidth:S*(b-a)=1)
    (hC:0 ≤ C)(hε:0<ε)(hP:0 ≤ P)(z:Plane)
    (hMax:∀c d,a ≤ c → c ≤ d → d ≤ b → physicalIntervalAmplitude φ h z c d ≤ C*(d-c)^ε*P/(b-a)^ε)
    (m:ℝ → ℂ)(hm:ContDiff ℝ 1 m)(hInt:Integrable (deriv m))
    {r L D:ℝ}(hr:0<r)(hD:0 ≤ D)(hSup:∀x,‖m x‖ ≤ D)(hVar:(∫x,‖deriv m x‖) ≤ D)
    (hSupp:Function.support m⊆Icc L (L+r)):
    ‖actualPhaseEvolution (actualScaledPhase φ ν S) (actualScaledFrequency h a b ν S) m
      (projectionMap (deriv φ ν) S z)‖ ≤ 5*D*C*r^ε*P:=by
  rw [actualScaledFrequency_evolution φ h a b ν hS z m,norm_mul,Complex.norm_exp]
  have he:(-(Complex.I*((z.1*ν+z.2*φ ν:ℝ):ℂ))).re=0:=by simp [Complex.mul_re]
  rw [he,Real.exp_zero,one_mul]
  let c:=max a (ν+L/S)
  let d:=min b (ν+(L+r)/S)
  let m':=fun ξ=>m (S*(ξ-ν))
  let f:=physicalPhaseDensity φ h z
  have hOutside:∀ξ ∈ Ico a b,ξ∉Icc c d → m' ξ=0:=by
    intro ξ hξ hx
    by_contra! h
    have H:=hSupp h
    have hLow:L ≤ S*(ξ-ν):=H.1
    have hHigh:S*(ξ-ν) ≤ L+r:=H.2
    have hh:ν+L/S ≤ ξ:=by
      have H: L/S ≤ ξ-ν:=(div_le_iff₀ hS).mpr (by linarith only [hLow,show (ξ-ν)*S=S*(ξ-ν) by ring])
      linarith
    have hh':ξ ≤ ν+(L+r)/S:=by
      have H:ξ-ν ≤ (L+r)/S:=(le_div_iff₀ hS).mpr (by linarith only [hHigh,show (ξ-ν)*S=S*(ξ-ν) by ring])
      linarith
    exact hx ⟨max_le hξ.1 hh,le_min hξ.2.le hh'⟩
  by_cases hcd:c ≤ d
  · have hCa:a ≤ c:=le_max_left _ _
    have hDb:d ≤ b:=min_le_left _ _
    have hEq:(∫ξ in Ico a b,m' ξ*f ξ)=(∫ξ in c..d,m' ξ*f ξ):=by
      rw [intervalIntegral.integral_of_le hcd,←integral_Ico_eq_integral_Ioc]
      rw [←integral_indicator measurableSet_Ico,←integral_indicator measurableSet_Ico]
      apply integral_congr_ae
      have hneA : ∀ᵐ ξ:ℝ ∂volume,ξ≠d:=by
        rw [ae_iff]
        simp
      filter_upwards [hneA] with ξ hne
      by_cases hs:ξ ∈ Ico c d
      · have hs':ξ ∈ Ico a b:=⟨hCa.trans hs.1,hs.2.trans_le hDb⟩
        simp [hs,hs']
      · by_cases ht:ξ ∈ Ico a b
        · have hnot:ξ∉Icc c d:=fun H=>hs ⟨H.1,lt_of_le_of_ne H.2 hne⟩
          simp [hs,ht,hOutside ξ ht hnot]
        · simp [hs,ht]
    have hCd:d-c ≤ r/S:=by
      have h₁:ν+L/S ≤ c:=le_max_right _ _
      have h₂:d ≤ ν+(L+r)/S:=min_le_right _ _
      linarith only [h₁,h₂,show (L+r)/S=L/S+r/S by ring]
    have hwidth:r/S=r*(b-a):=by
      have H:1/S=b-a:=(div_eq_iff hS.ne').mpr (by linarith only [hWidth,show (b-a)*S=S*(b-a) by ring])
      rw [div_eq_mul_one_div,H]
    have hA:0 ≤ C*r^ε*P:=by positivity
    have hPrim:∀x ∈ Icc c d,‖∫t in c..x,f t‖ ≤ C*r^ε*P:=by
      intro x hx
      rw [intervalIntegral.integral_of_le hx.1,←integral_Ico_eq_integral_Ioc]
      have HH:=hMax c x hCa hx.1 (hx.2.trans hDb)
      have hL:x-c ≤ r*(b-a):=by rw [←hwidth];linarith only [hCd,hx.2]
      change ‖∫t in Ico c x,f t‖ ≤ _
      change physicalIntervalAmplitude φ h z c x ≤ _
      calc
        _ ≤ C*(x-c)^ε*P/(b-a)^ε:=HH
        _ ≤ C*(r*(b-a))^ε*P/(b-a)^ε:=div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr hx.1) hL hε.le) hC) hP)
          (Real.rpow_nonneg (sub_nonneg.mpr hab.le) _)
        _=_:=by rw [Real.mul_rpow hr.le (sub_nonneg.mpr hab.le)];field_simp [ne_of_gt (Real.rpow_pos_of_pos (sub_pos.mpr hab) ε)]
    have hm'S:ContDiff ℝ 1 m':=hm.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    have hV:=affine_test_variation m hm hInt ν hS
    have hVar':(∫ξ in c..d,‖deriv m' ξ‖) ≤ D:=by
      rw [intervalIntegral.integral_of_le hcd]
      exact (setIntegral_le_integral hV.1.norm (ae_of_all _ fun _=>norm_nonneg _)).trans (hV.2.le.trans hVar)
    have H:=stieltjes_complex_with_boundary hcd hA f m' (physicalPhaseIntervalIntegrable φ h hφ hh hLp z c d) hm'S hPrim
    change ‖∫ξ in Ico a b,m' ξ*f ξ‖ ≤ _
    rw [hEq]
    apply H.trans
    have hCoef:‖m' d‖+4*(∫t in c..d,‖deriv m' t‖) ≤ 5*D:=by linarith only [hSup (S*(d-ν)),hVar']
    exact (mul_le_mul_of_nonneg_right hCoef hA).trans_eq (by ring)
  · have hZero:∀ξ ∈ Ico a b,m' ξ*f ξ=0:=by
      intro ξ hξ
      have hnot:ξ∉Icc c d:=fun hx=>hcd (hx.1.trans hx.2)
      rw [hOutside ξ hξ hnot,zero_mul]
    have hZ:(∫ξ in Ico a b,m' ξ*f ξ)=0:=setIntegral_eq_zero_of_forall_eq_zero hZero
    change ‖∫ξ in Ico a b,m' ξ*f ξ‖ ≤ _
    rw [hZ,norm_zero]
    positivity

end R532.CFJLZSelection
