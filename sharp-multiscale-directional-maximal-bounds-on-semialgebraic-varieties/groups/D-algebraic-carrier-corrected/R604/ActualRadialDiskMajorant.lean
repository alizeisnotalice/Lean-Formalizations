module
public import R604.ActualRadialCutoff
public import R604.ActualSmoothL2Lower
@[expose] public section
namespace R604
open Set Metric MeasureTheory Filter FourierTransform
open scoped ENNReal FourierTransform SchwartzMap Pointwise
noncomputable section
set_option maxHeartbeats 1500000

theorem actual_radial_disk_majorant (n d:ℕ):
    ∃Ψ:AmbientPacket d,∃c:ℝ,0<c∧JointPsiRadial Ψ∧JointPsiUnitSupport Ψ∧
      (∀P:PlaneMatrix (n+1),∀hP:IsPlaneProjection d P,∀v:Fin d→Ambient (n+1),
      Orthonormal ℝ v→(∀i,v i∈planeRange P)→∀R:ℝ,0<R→∀f:AmbientL2 (n+1),
      ∀ᵐx:Ambient (n+1)∂volume,c*planeAverage d P R f x≤
        ‖actualBoundedMultiplier (actualJointPsiSymbol Ψ v (fun _=>R)) (ambientAbsLp f) x‖):=by
  obtain ⟨Ψ,c,hc,hRad,hUnit,hSupport,hPos,hLower⟩:=actual_radial_disk_cutoff d
  refine ⟨Ψ,c,hc,hRad,hUnit,?_⟩
  intro P hP v hv hV R hR f
  let w:=fun i=>R • v i
  let K:=𝓕⁻ Ψ
  let g:=ambientAbsLp f
  let D:=ball (0:Ambient d) 1
  have hG:formalPhysicalConv w K g=ᵐ[volume]formalPhysicalConv w K (ambientAbsFun f):=
    formalPhysicalConv_ae_eq w K (ambientAbsLp_ae f)
  have hShift:=group_shift_ae w (ambientAbsLp_ae f)
  have hf:Measurable (f:Ambient (n+1)→ℂ):=(Lp.stronglyMeasurable f).measurable
  filter_upwards [actualJointPsi_physical Ψ v (fun _=>R) g,hG,hShift,formalKernel_l2_integrable_bound w K g,
    groupLocal_integrable w f hf (memLp_two_power_finite (Lp.memLp f))] with x hA hG hShift hInt hF
  rw [hA,hG]
  have hInt':Integrable (fun t=>K t*ambientAbsFun f (x-formalLinear w t)):=by
    apply hInt.1.congr
    filter_upwards [hShift] with t ht
    rw [formalLinear_apply,ht]
  let F:=fun t:Ambient d=>(K t).re*‖f (x-formalLinear w t)‖
  have hEq:∀t:Ambient d,(K t*ambientAbsFun f (x-formalLinear w t)).re=F t:=by
    intro t;simp [F,ambientAbsFun,Complex.mul_re]
  have hFint:Integrable F:=hInt'.re.congr (ae_of_all _ hEq)
  have hNon:∀t,0≤F t:=fun t=>mul_nonneg (hPos t).2 (norm_nonneg _)
  have hD:MeasurableSet D:=measurableSet_ball
  have hSub:D⊆groupRadiusBox (fun _:Fin d=>1):=by
    intro t ht i
    have H:‖t‖<1:=by simpa [D,Metric.mem_ball,dist_zero_right] using ht
    have hi:|t i|≤‖t‖:=by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le t i
    exact ⟨by have :=(abs_le.mp (hi.trans H.le)).1;linarith,by have :=(abs_le.mp (hi.trans H.le)).2;linarith⟩
  have hGInt:IntegrableOn (fun t=>c*‖f (x-formalLinear w t)‖) D:=
    IntegrableOn.mono_set ((hF (fun _=>1) (fun _=>zero_lt_one)).const_mul c) hSub
  have hMono:(∫t in D,c*‖f (x-formalLinear w t)‖)≤∫t,F t:=by
    apply (setIntegral_mono_on hGInt hFint.integrableOn hD
      (fun t ht=>mul_le_mul_of_nonneg_right (hLower t (le_of_lt (by simpa [D,Metric.mem_ball,dist_zero_right] using ht : ‖t‖<1)) ) (norm_nonneg _))).trans
    exact setIntegral_le_integral hFint (ae_of_all _ hNon)
  have hRadius:∀t:Ambient d,formalLinear w t=formalLinear v (R•t):=by
    intro t;rw [formalLinear_apply,formalLinear_apply]
    apply Finset.sum_congr rfl
    intro i hi;simp [w,smul_smul,mul_comm]
  have hL:planeAverage d P R f x=∫t in D,‖f (x-formalLinear w t)‖:=by
    simp_rw [hRadius]
    rw [actualPlaneAverage_arbitrary_frame P hP v hv hV]
    have H:=Measure.setIntegral_comp_smul_of_pos (volume:Measure (Ambient d)) (fun t=>‖f (x-formalLinear v t)‖) D hR
    rw [ambient_finrank,smul_eq_mul] at H
    have hdil:R • D=ball (0:Ambient d) R:=by
      ext z;rw [mem_smul_set_iff_inv_smul_mem₀ hR.ne']
      simp only [D,Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
      rw [inv_mul_lt_iff₀ hR,mul_one]
    rw [hdil] at H;exact H.symm
  rw [hL,←integral_const_mul]
  apply hMono.trans
  unfold formalPhysicalConv
  have hRe:(∫t,F t)=(∫t,K t*ambientAbsFun f (x-formalLinear w t)).re:=by
    change (∫t,F t)=RCLike.re (∫t,K t*ambientAbsFun f (x-formalLinear w t))
    rw [←integral_re hInt']
    apply integral_congr_ae
    exact ae_of_all _ (fun t=>(hEq t).symm)
  rw [hRe]
  exact Complex.re_le_norm _
end
end R604
