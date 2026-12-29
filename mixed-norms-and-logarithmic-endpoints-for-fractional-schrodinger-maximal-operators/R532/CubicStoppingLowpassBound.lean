module
public import R532.CubicStoppingLowpass
public import R532.CubicStoppingHLKernel

@[expose] public section
namespace R532
open MeasureTheory Set Metric
open scoped SchwartzMap FourierTransform Convolution ENNReal
noncomputable section

theorem cubicLowpass_kernel_uniform:
    ∃ C:ℝ,0<C ∧ ∀s:ℝ,∀hs:0<s,∀x y:ℝ,
      ‖cubicLowpassKernel s hs (x-y)‖ ≤ C*cubicHLKernel s x y:=by
  let K:𝓢(ℝ,ℂ):=𝓕⁻ cubicLowpassCutoff
  obtain ⟨C₀,hC₀,h₀⟩:=K.decay 0 0
  obtain ⟨C₂,hC₂,h₂⟩:=K.decay 2 0
  simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero] at h₀ h₂
  refine ⟨2*(C₀+C₂),by positivity,?_⟩
  intro s hs x y
  let u:=s⁻¹*(x-y)
  have hU:‖u‖=dist x y/s:=by
    rw [Real.norm_eq_abs,show u=s⁻¹*(x-y) by rfl,abs_mul,abs_of_pos (inv_pos.mpr hs),Real.dist_eq];ring
  have hS:(1+‖u‖)^2 ≤ 2*(1+‖u‖^2):=by nlinarith [sq_nonneg (‖u‖-1)]
  have H:(1+‖u‖)^2*‖K u‖≤2*(C₀+C₂):=calc
    _ ≤ (2*(1+‖u‖^2))*‖K u‖:=mul_le_mul_of_nonneg_right hS (norm_nonneg _)
    _ = 2*(‖K u‖+‖u‖^2*‖K u‖):=by ring
    _ ≤ _:=by linarith [h₀ u,h₂ u]
  rw [cubicLowpassKernel_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
  change s⁻¹*‖K u‖ ≤ 2*(C₀+C₂)*cubicHLKernel s x y
  unfold cubicHLKernel
  rw [←hU,mul_one_div]
  apply (le_div_iff₀ (show 0<s*(1+‖u‖)^2 by positivity)).mpr
  calc
    _=(1+‖u‖)^2*‖K u‖:=by field_simp [hs.ne']
    _≤_ := H

theorem cubicHLBad_norm_of_square (f:ℝ→ℂ)(hf:Measurable f){t:ℝ}(ht:0<t){x:ℝ}
    (hx:x∉cubicHLBad (fun y=>ENNReal.ofReal (‖f y‖^2)) (t^2)):
    x∉cubicHLBad (fun y=>ENNReal.ofReal ‖f y‖) t:=by
  rintro ⟨r,hr,hBad⟩
  have hM:Measurable (fun y=>ENNReal.ofReal (‖f y‖^2)):= (hf.norm.pow_const 2).ennreal_ofReal
  have H:(∫⁻y in ball x r,ENNReal.ofReal (‖f y‖^2))≤ENNReal.ofReal (t^2)*volume (ball x r):=by
    by_contra! h
    exact hx ⟨r,hr,h⟩
  have hPoint:∀y,ENNReal.ofReal ‖f y‖ ≤
      ENNReal.ofReal ((2*t)⁻¹)*ENNReal.ofReal (‖f y‖^2)+ENNReal.ofReal (t/2):=by
    intro y
    rw [←ENNReal.ofReal_mul (by positivity:0≤(2*t)⁻¹),←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have HH: ‖f y‖≤(2*t)⁻¹*‖f y‖^2+t/2:=by
      rw [inv_mul_eq_div]
      have hP:0<2*t:=by positivity
      rw [←sub_le_iff_le_add]
      apply (le_div_iff₀ hP).mpr
      nlinarith [sq_nonneg (‖f y‖-t)]
    exact HH
  have hBound:(∫⁻y in ball x r,ENNReal.ofReal ‖f y‖)≤ENNReal.ofReal t * volume (ball x r):=calc
    _ ≤ ∫⁻y in ball x r,ENNReal.ofReal ((2*t)⁻¹)*ENNReal.ofReal (‖f y‖^2)+ENNReal.ofReal (t/2):=lintegral_mono hPoint
    _ = ENNReal.ofReal ((2*t)⁻¹)*(∫⁻y in ball x r,ENNReal.ofReal (‖f y‖^2))+ENNReal.ofReal (t/2)*volume (ball x r):=by
      rw [lintegral_add_left (f:=fun y:ℝ=>ENNReal.ofReal ((2*t)⁻¹)*ENNReal.ofReal (‖f y‖^2)) (measurable_const.mul hM),lintegral_const_mul _ hM,lintegral_const,Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal ((2*t)⁻¹)*(ENNReal.ofReal (t^2)*volume (ball x r))+ENNReal.ofReal (t/2)*volume (ball x r):=by gcongr
    _=_:=by
      rw [←mul_assoc,←add_mul,←ENNReal.ofReal_mul (by positivity:0≤(2*t)⁻¹),←ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2
      field_simp [ht.ne'] <;> norm_num
  exact (not_lt_of_ge hBound) hBad

theorem cubicLowpass_prefix_uniform:
    ∃C:ℝ,0<C ∧ ∀s:ℝ,∀hs:0<s,∀f g:𝓢(ℝ,ℂ),∀t:ℝ,0<t→∀x:ℝ,
      (∀ξ,1 < |s*ξ|→(𝓕 f) ξ=0) →
      (∀ξ,|s*ξ| < 2→(𝓕 g) ξ=0) →
      x∉cubicHLBad (fun y=>ENNReal.ofReal (‖(f+g) y‖^2)) (t^2) →
      ‖f x‖≤C*t:=by
  obtain ⟨C,hC,hK⟩:=cubicLowpass_kernel_uniform
  refine ⟨16*C,by positivity,?_⟩
  intro s hs f g t ht x hF hG hx
  have hMeas:Measurable (fun y=>ENNReal.ofReal ‖(f+g) y‖):=(f+g).continuous.measurable.norm.ennreal_ofReal
  have hA:=cubicHLBad_norm_of_square (f+g) (f+g).continuous.measurable ht hx
  have H:=cubicHLKernel_majorization _ hMeas hs ht x hA
  rw [←cubicLowpass_prefix s hs f g hF hG]
  rw [SchwartzMap.convolution_apply]
  change ‖∫ y:ℝ,(f+g) y*cubicLowpassKernel s hs (x-y)‖ ≤ _
  have hL:(∫⁻y:ℝ,ENNReal.ofReal ‖(f+g) y*cubicLowpassKernel s hs (x-y)‖) ≤ ENNReal.ofReal (16*C*t):=calc
    _ ≤ ∫⁻y:ℝ, ENNReal.ofReal C*(ENNReal.ofReal (cubicHLKernel s x y)*ENNReal.ofReal ‖(f+g) y‖):=by
      apply lintegral_mono
      intro y
      dsimp only
      rw [norm_mul,←ENNReal.ofReal_mul (by unfold cubicHLKernel; positivity:0≤cubicHLKernel s x y),←ENNReal.ofReal_mul hC.le]
      apply ENNReal.ofReal_le_ofReal
      rw [←mul_assoc,mul_comm (C*cubicHLKernel s x y)]
      exact mul_le_mul_of_nonneg_left (hK s hs x y) (norm_nonneg _)
    _ = ENNReal.ofReal C*(∫⁻y:ℝ,ENNReal.ofReal (cubicHLKernel s x y)*ENNReal.ofReal ‖(f+g) y‖):=by
      exact lintegral_const_mul (f:=fun y:ℝ=>ENNReal.ofReal (cubicHLKernel s x y)*ENNReal.ofReal ‖(f+g) y‖) _ ((by unfold cubicHLKernel;fun_prop:Measurable (fun y:ℝ=>cubicHLKernel s x y)).ennreal_ofReal.mul hMeas)
    _ ≤ ENNReal.ofReal C*ENNReal.ofReal (16*t):=by gcongr
    _ = _:=by rw [←ENNReal.ofReal_mul hC.le];congr 1;ring
  have hTop:(∫⁻y:ℝ,ENNReal.ofReal ‖(f+g) y*cubicLowpassKernel s hs (x-y)‖)≠∞:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top hL
  exact (norm_integral_le_lintegral_norm _).trans (by
    simpa [ENNReal.toReal_ofReal (by positivity:0≤16*C*t)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hL)

end
end R532
