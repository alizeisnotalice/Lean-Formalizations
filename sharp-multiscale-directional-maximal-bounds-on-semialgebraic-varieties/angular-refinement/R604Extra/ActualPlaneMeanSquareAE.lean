module
public import R604.ActualPlaneMeanSquare

@[expose] public section
namespace R604
open Set MeasureTheory Metric
open scoped Classical ENNReal
noncomputable section

/-- Cauchy--Schwarz and Tonelli supply the same constant as
Minkowski for a uniform L² bound on a joint positive line
maximal family on one finite-measure parameter ball. -/
theorem actual_plane_mean_square_ae {d n:ℕ}
    (H:Ambient d→Ambient n→ℝ≥0∞)(hH:Measurable fun p:Ambient d×Ambient n=>H p.1 p.2)
    (B:ℝ≥0∞)(hB:∀ᵐ z:Ambient d ∂volume.restrict (ball (0:Ambient d) 1),∫⁻x:Ambient n,(H z x)^2≤B):
    (∫⁻x:Ambient n,(∫⁻z in ball (0:Ambient d) 1,H z x)^2)≤
      ((volume:Measure (Ambient d)) (ball 0 1))^2*B:=by
  let ν:Measure (Ambient d):=volume.restrict (ball (0:Ambient d) 1)
  let M:ℝ≥0∞:=ν Set.univ
  have hM:M=volume (ball (0:Ambient d) 1):=Measure.restrict_apply_univ _
  have hp:(2:ℝ).HolderConjugate 2:=by norm_num [Real.holderConjugate_iff]
  have hPt:∀x:Ambient n,(∫⁻z,H z x∂ν)^2≤M*(∫⁻z,(H z x)^2∂ν):=by
    intro x
    have hm:Measurable (fun z:Ambient d=>H z x):=hH.comp (by fun_prop:Measurable (fun z:Ambient d=>(z,x)))
    have A:=ENNReal.lintegral_mul_le_Lp_mul_Lq ν hp (f:=fun z=>H z x) (g:=fun _=>1)
      hm.aemeasurable measurable_const.aemeasurable
    simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,one_mul,one_div] at A
    have A':(∫⁻z,H z x∂ν)≤(∫⁻z,(H z x)^2∂ν)^(1/2:ℝ)*M^(1/2:ℝ):=by
      simpa only [one_div,M,show (2:ℝ)=(2:ℕ) by norm_num,ENNReal.rpow_natCast] using A
    have hs (a:ℝ≥0∞):(a^(1/2:ℝ))^2=a:=by
      rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show (1/2:ℝ)*(2:ℕ)=1 by norm_num,ENNReal.rpow_one]
    have Hsq:=pow_le_pow_left' A' 2
    rw [mul_pow,hs,hs,mul_comm] at Hsq
    exact Hsq
  change (∫⁻x,(∫⁻z,H z x∂ν)^2)≤_
  calc
    _≤∫⁻x,M*(∫⁻z,(H z x)^2∂ν):=lintegral_mono hPt
    _=M*(∫⁻x,∫⁻z,(H z x)^2∂ν):=lintegral_const_mul'' _ ((hH.pow_const 2).lintegral_prod_left').aemeasurable
    _=M*(∫⁻z:Ambient d,∫⁻x:Ambient n,(H z x)^2∂volume∂ν):=by
      rw [lintegral_lintegral_swap (f:=fun x:Ambient n=>fun z:Ambient d=>(H z x)^2) ((hH.pow_const 2).comp measurable_swap).aemeasurable]
    _≤M*(∫⁻z:Ambient d,B∂ν):=mul_le_mul' le_rfl (lintegral_mono_ae hB)
    _=_:=by rw [lintegral_const,←hM,pow_two];ac_rfl

end
end R604
