module
public import R532.ShortInteriorHighSymbol

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorRealDilation (A:ℝ)(hA:0<A):ℝ≃L[ℝ] ℝ where
  toLinearEquiv:={
    toFun:=fun x=>A*x
    invFun:=fun x=>A⁻¹*x
    left_inv:=fun x=>by field_simp
    right_inv:=fun x=>by field_simp
    map_add':=fun x y=>by ring
    map_smul':=fun c x=>by simp [smul_eq_mul];ring }
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop

def shortInteriorDilation (A:ℝ)(hA:0<A)(f:GlideSchwartz):GlideSchwartz:=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (shortInteriorRealDilation A hA) f

theorem shortInteriorDilation_apply {A:ℝ}(hA:0<A)(f:GlideSchwartz)(x:ℝ):
    shortInteriorDilation A hA f x=f (A*x):=rfl

theorem shortInteriorDilation_fourier {A:ℝ}(hA:0<A)(f:GlideSchwartz)(η:ℝ):
    (𝓕 (shortInteriorDilation A hA f)) η=((A⁻¹:ℝ):ℂ)*(𝓕 f) (η/A):=by
  simp only [←SchwartzMap.fourier_coe]
  rw [Real.fourier_eq',Real.fourier_eq']
  have H:(fun x:ℝ=>Complex.exp (((-2)*Real.pi*(inner ℝ x η):ℝ)*Complex.I)•
      shortInteriorDilation A hA f x)=(fun x:ℝ=>
      Complex.exp (((-2)*Real.pi*(inner ℝ x (η/A)):ℝ)*Complex.I)•f x) ∘ (fun x:ℝ=>A*x):=by
    funext x
    simp only [shortInteriorDilation_apply,Function.comp_apply,Real.inner_apply]
    congr 2
    push_cast
    field_simp
    <;> ring
  rw [H]
  have h:=Measure.integral_comp_mul_left (fun v:ℝ=>Complex.exp (((-2)*Real.pi*(inner ℝ v (η/A)):ℝ)*Complex.I)•f v) A
  rw [abs_of_pos (inv_pos.mpr hA),Complex.real_smul] at h
  exact h

theorem shortInteriorLIntegral_scale {A:ℝ}(hA:0<A){f:ℝ→ℝ≥0∞}(hf:Measurable f):
    (∫⁻x,f (A*x))=ENNReal.ofReal (A⁻¹)*(∫⁻x,f x):=by
  have hM:Measurable (fun x:ℝ=>A*x):=by fun_prop
  rw [←lintegral_map hf hM,Real.map_volume_mul_left hA.ne',abs_of_pos (inv_pos.mpr hA),lintegral_smul_measure,smul_eq_mul]

theorem shortInteriorLpNorm_dilate {A p:ℝ}(hA:0<A)(hp:0<p){f:ℝ→ℂ}(hf:Measurable f):
    shortInteriorLpNorm p (fun x=>f (A*x))=ENNReal.ofReal (A^(-1/p))*shortInteriorLpNorm p f:=by
  unfold shortInteriorLpNorm
  rw [shortInteriorLIntegral_scale hA (hf.enorm.pow_const p),ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),←Real.rpow_neg_one,←Real.rpow_mul hA.le,
    show (-1:ℝ)*(1/p)= -1/p by ring]

theorem shortInteriorLpNorm_dilation {A p:ℝ}(hA:0<A)(hp:0<p)(f:GlideSchwartz):
    shortInteriorLpNorm p (shortInteriorDilation A hA f)=ENNReal.ofReal (A^(-1/p))*shortInteriorLpNorm p f:=
  shortInteriorLpNorm_dilate hA hp f.continuous.measurable

theorem shortInteriorLpNorm_scalar (p:ℝ)(hp:0<p)(a:ℂ)(f:ℝ→ℂ)(hf:Measurable f):
    shortInteriorLpNorm p (fun x=>a*f x)=ENNReal.ofReal ‖a‖*shortInteriorLpNorm p f:=by
  unfold shortInteriorLpNorm
  simp_rw [eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul _ (hf.enorm.pow_const p),ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp,ENNReal.rpow_one,ofReal_norm]

theorem shortInteriorDilation_observe {α A t:ℝ}(hA:0<A)(f:GlideSchwartz)(x:ℝ):
    shortDifferenceObserve α t (shortInteriorDilation A hA f) x=
      shortDifferenceObserve α (t*A^α) f (A*x):=by
  rw [shortDifferenceObserve_integral,shortDifferenceObserve_integral]
  let F:=fun η:ℝ=>Complex.exp ((2*Real.pi*η*(A*x):ℝ)*Complex.I)*
      ((glidePhase α (t*A^α) η-1)*(𝓕 f) η)
  have hE:(fun η:ℝ=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*((glidePhase α t η-1)*(𝓕 (shortInteriorDilation A hA f)) η))=
    fun η=>((A⁻¹:ℝ):ℂ)*F (A⁻¹*η):=by
    funext η
    rw [shortInteriorDilation_fourier hA,show η/A=A⁻¹*η by ring]
    unfold F
    have hP:glidePhase α t η=glidePhase α (t*A^α) (A⁻¹*η):=by
      unfold glidePhase
      congr 2
      push_cast
      have he: |2*Real.pi*(A⁻¹*η)|=A⁻¹*|2*Real.pi*η|:=by rw [show 2*Real.pi*(A⁻¹*η)=A⁻¹*(2*Real.pi*η) by ring,abs_mul,abs_of_pos (inv_pos.mpr hA)]
      rw [he,Real.mul_rpow (inv_nonneg.mpr hA.le) (abs_nonneg _),Real.inv_rpow hA.le]
      push_cast
      field_simp [show ((A^α:ℝ):ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hA α).ne']
    rw [hP]
    have he:((2*Real.pi*(A⁻¹*η)*(A*x):ℝ):ℂ)=((2*Real.pi*η*x:ℝ):ℂ):=by push_cast;field_simp <;> ring
    rw [he]
    ring
  rw [hE,integral_const_mul,Measure.integral_comp_inv_mul_left,abs_of_pos hA,Complex.real_smul]
  change _=∫η,F η
  rw [←mul_assoc,←Complex.ofReal_mul,inv_mul_cancel₀ hA.ne',Complex.ofReal_one,one_mul]

end
end R532
