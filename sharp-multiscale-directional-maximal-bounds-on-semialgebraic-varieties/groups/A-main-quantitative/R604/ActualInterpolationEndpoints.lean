module
public import R604.ActualInterpolationStrong
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000

theorem actual_interp_strong_endpoint_from_norm {n:ℕ}(M:MaxOperator n)(B:ℝ)
    (hB:0<B)(hNorm:strongOperatorNorm 2 M≤ENNReal.ofReal B)
    (hMeas:∀g:Ambient n→ℂ,Measurable g→(∫⁻x,ENNReal.ofReal (‖g x‖^2))≠⊤→AEMeasurable (M g) volume)
    (hCongr:∀{f g:Ambient n→ℂ},f=ᵐ[volume]g→M f=ᵐ[volume]M g)
    (hZero:M 0=0)
    (g:Ambient n→ℂ)(hg:Measurable g)(hG:(∫⁻x,ENNReal.ofReal (‖g x‖^2))≠⊤):
    AEMeasurable (M g) volume∧(∫⁻x,(M g x)^2)≤(ENNReal.ofReal B)^2*(∫⁻x,ENNReal.ofReal (‖g x‖^2)):=by
  have hm:=hMeas g hg hG
  refine ⟨hm,?_⟩
  have hG2:MemLp g 2 volume:=by simpa using memLp_of_finite_power hg (p:=2) (by norm_num) (by simpa using hG)
  by_cases h0:eLpNorm g 2 volume=0
  · have hZ:g=ᵐ[volume]0:=(eLpNorm_eq_zero_iff (by norm_num: (2:ℝ≥0∞)≠0)).mp h0
    have hO:M g=ᵐ[volume]0:=by have H:=hCongr hZ;rw [hZero] at H;exact H
    have hI:(∫⁻x,(M g x)^2)=0:=by
      have Heq:(fun x=>(M g x)^2)=ᵐ[volume]fun _=>0:=hO.mono (fun x hx=>by change M g x ^ 2=0;rw [hx,Pi.zero_apply,zero_pow (by norm_num:2≠0)])
      rw [lintegral_congr_ae Heq,lintegral_zero]
    rw [hI];exact zero_le
  · have H':eLpNorm (M g) 2 volume/eLpNorm g 2 volume≤strongOperatorNorm 2 M:=by
      unfold strongOperatorNorm
      exact le_iSup_of_le g (le_iSup_of_le hG2 (le_iSup_of_le h0 le_rfl))
    have H:=H'.trans hNorm
    have HH: eLpNorm (M g) 2 volume≤ENNReal.ofReal B*eLpNorm g 2 volume:=
      (ENNReal.div_le_iff h0 hG2.eLpNorm_ne_top).mp H
    have HP:=pow_le_pow_left' HH 2
    rw [mul_pow,eLpNorm_ennreal_two_sq hm,eLpNorm_complex_two_sq hg.aestronglyMeasurable] at HP
    exact HP

theorem actual_line_weak_endpoint (n:ℕ)(V:Finset (Ambient (n+1)))(N:ℕ)(hN:V.card≤N)
    (g:Ambient (n+1)→ℂ)(hg:Measurable g)(hG:(∫⁻x,ENNReal.ofReal ‖g x‖)≠⊤)(t:ℝ)(ht:0<t):
    ENNReal.ofReal t*volume {x|ENNReal.ofReal t<lineMaximal V g x}≤
      ENNReal.ofReal (3*(N:ℝ))*(∫⁻x,ENNReal.ofReal ‖g x‖):=by
  have H:=line_finite_weak_one n V g hg.aestronglyMeasurable hG (ENNReal.ofReal_pos.mpr ht) ENNReal.ofReal_ne_top
  have H':volume {x|ENNReal.ofReal t<lineMaximal V g x}*ENNReal.ofReal t≤_
    :=(ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ht).ne') (Or.inl ENNReal.ofReal_ne_top)).mp H
  rw [mul_comm] at H'
  apply H'.trans
  rw [ENNReal.ofReal_mul (by norm_num:0≤(3:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast,mul_comm (3:ℝ≥0∞)]
  exact mul_le_mul' (mul_le_mul' (by exact_mod_cast hN) le_rfl) le_rfl

theorem actual_hilbert_weak_endpoint (n:ℕ)(V:Finset (Ambient (n+1)))(hV:∀v∈V,v≠0)(N:ℕ)(hN:V.card≤N)
    (g:Ambient (n+1)→ℂ)(hg:Measurable g)(hG:(∫⁻x,ENNReal.ofReal ‖g x‖)≠⊤)(t:ℝ)(ht:0<t):
    ENNReal.ofReal t*volume {x|ENNReal.ofReal t<lineHilbertMaximal V g x}≤
      ENNReal.ofReal (400000*(N:ℝ))*(∫⁻x,ENNReal.ofReal ‖g x‖):=by
  have H:=lineHilbert_finite_weak_one n V hV g hg.aestronglyMeasurable hG (t:=t/4) (by positivity)
  rw [show 4*(t/4)=t by ring] at H
  have h4:ENNReal.ofReal t=4*ENNReal.ofReal (t/4):=by rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ)),show 4*(t/4)=t by ring]
  nth_rw 1 [h4]
  rw [mul_assoc]
  apply (mul_le_mul' le_rfl H).trans
  rw [ENNReal.ofReal_mul (by norm_num:0≤(400000:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast]
  have hC:4*((V.card:ℝ≥0∞)*100000*(∫⁻x,ENNReal.ofReal ‖g x‖))=
    400000*(V.card:ℝ≥0∞)*(∫⁻x,ENNReal.ofReal ‖g x‖):=by ring
  rw [hC]
  exact mul_le_mul' (mul_le_mul' le_rfl (by exact_mod_cast hN)) le_rfl
end
end R604
