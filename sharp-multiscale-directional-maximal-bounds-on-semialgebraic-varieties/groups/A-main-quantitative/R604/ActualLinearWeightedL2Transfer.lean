module
public import R604.ActualLinearFiniteFamilyTransfer

@[expose] public section
namespace R604
open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal Topology
noncomputable section

theorem eLpNorm_ennreal_two_sq {X:Type*}[MeasurableSpace X]{μ:Measure X}
    {f:X→ℝ≥0∞}(hf:AEMeasurable f μ):
    (eLpNorm f 2 μ)^2=∫⁻x,(f x)^2∂μ:=by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
  norm_num

theorem eLpNorm_complex_two_sq {X:Type*}[MeasurableSpace X]{μ:Measure X}
    {f:X→ℂ}(hf:AEStronglyMeasurable f μ):
    (eLpNorm f 2 μ)^2=∫⁻x,ENNReal.ofReal (‖f x‖^2)∂μ:=by
  rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,
    eLpNorm_ofReal_power hf (by norm_num)]
  rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
  norm_num

/-- Generic scalar integration transfers a measurable compact-output
witness through the same arbitrary surjective linear map. The
operator hypotheses are the previously proved pointwise and
measurability inputs, not a norm-transfer premise. -/
theorem actual_linear_weighted_L2_test {n k:ℕ}
    {L:Ambient (n+1)→ₗ[ℝ] Ambient k}(hL:Function.Surjective L)
    (V:Finset (Ambient (n+1)))(R₀:Finset ℝ)(hV:∀v∈V,L v≠0)
    (g:Ambient k→ℂ)(hg:Measurable g)
    {B K:ℝ}(hB:0≤B)(hK:0≤K)
    (hSupport:∀y:Ambient k,B<‖y‖→g y=0)
    {E:Set (Ambient k)}(hE:MeasurableSet E)(hBound:∀y∈E,‖y‖≤K)
    (w:Ambient k→ℝ≥0∞)(hw:Measurable w)
    (hWitness:∀y∈E,w y≤finiteRadiusLineMax (V.image L) R₀ g y∧
      w y≤lineHilbertMaximal (V.image L) g y)
    (hInputPos:0<∫⁻y,ENNReal.ofReal (‖g y‖^2)∂volume)
    (hInputFin:(∫⁻y,ENNReal.ofReal (‖g y‖^2)∂volume)≠⊤):
    ((∫⁻y in E,(w y)^2∂volume)/(∫⁻y,ENNReal.ofReal (‖g y‖^2)∂volume))^(1/2:ℝ)≤
      strongOperatorNorm 2 (lineMaximal V)∧
    ((∫⁻y in E,(w y)^2∂volume)/(∫⁻y,ENNReal.ofReal (‖g y‖^2)∂volume))^(1/2:ℝ)≤
      strongOperatorNorm 2 (lineHilbertMaximal V):=by
  classical
  obtain ⟨e,c,hc,hcf,he,hMeasure⟩:=actual_linear_split L hL
  obtain ⟨A,hA,hTransfer⟩:=actual_linear_finite_family_transfer e V R₀ hV g hB hK hSupport
  let U:=∫⁻y in E,(w y)^2∂volume
  let G:=∫⁻y,ENNReal.ofReal (‖g y‖^2)∂volume
  let μ:= (Measure.addHaar:Measure (LinearMap.ker L))
  have hV0:∀v∈V,v≠0:=by
    intro v hv h
    exact hV v hv (by rw [h,map_zero])
  have H:∀R:ℝ,A<R→
      (μ (ball 0 (R-A))/μ (ball 0 R))*(U/G)≤(strongOperatorNorm 2 (lineMaximal V))^2∧
      (μ (ball 0 (R-A))/μ (ball 0 R))*(U/G)≤(strongOperatorNorm 2 (lineHilbertMaximal V))^2:=by
    intro R hR
    have hR0:0<R:=hA.trans_lt hR
    let f:=liftedGeneralInput e R g
    have hf:Measurable f:=liftedGeneralInput_measurable e R hg
    have hMass:∫⁻x,ENNReal.ofReal (‖f x‖^2)∂volume=c*μ (ball 0 R)*G:=by
      simpa [f,μ,G] using liftedGeneralInput_mass e he hMeasure R hg (p:=2) (by norm_num)
    have hMF:(∫⁻x,ENNReal.ofReal (‖f x‖^2)∂volume)≠⊤:=by
      rw [hMass]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hcf measure_ball_lt_top.ne) hInputFin
    have hMPos:0<∫⁻x,ENNReal.ofReal (‖f x‖^2)∂volume:=by
      rw [hMass]
      exact ENNReal.mul_pos (mul_ne_zero hc.ne' (measure_ball_pos _ _ hR0).ne') hInputPos.ne'
    have hLp:MemLp f 2 volume:=by simpa using memLp_of_finite_power hf (p:=2) (by norm_num) (by simpa using hMF)
    have hNonzero:eLpNorm f 2 volume≠0:=by
      intro h
      have hh:=eLpNorm_complex_two_sq (μ:=volume) hf.aestronglyMeasurable
      rw [h,zero_pow (by norm_num:2≠0)] at hh
      exact hMPos.ne' hh.symm
    let S:=e ⁻¹' (ball 0 (R-A)×ˢE)
    have hS:MeasurableSet S:=(measurableSet_ball.prod hE).preimage e.toContinuousLinearEquiv.continuous.measurable
    have hPt:∀x∈S,w (L x)≤lineMaximal V f x∧w (L x)≤lineHilbertMaximal V f x:=by
      intro x hx
      have hLx:L x∈E:=by rw [←he];exact hx.2
      have ht:=hTransfer R hR x (by simpa [Metric.mem_ball,dist_zero_right] using hx.1) (hBound _ hLx)
      exact ⟨(hWitness _ hLx).1.trans ht.1,(hWitness _ hLx).2.trans ht.2⟩
    have hM {F:MaxOperator (n+1)}(hm:AEMeasurable (F f) volume)
        (hPt':∀x∈S,w (L x)≤F f x):
        (μ (ball 0 (R-A))/μ (ball 0 R))*(U/G)≤(strongOperatorNorm 2 F)^2:=by
      have hI:c*μ (ball 0 (R-A))*U≤∫⁻x,(F f x)^2∂volume:=by
        rw [←split_lintegral_weight e he hMeasure measurableSet_ball hE (w:=fun y=>(w y)^2) (hw.pow_const 2)]
        rw [←lintegral_indicator hS]
        apply lintegral_mono
        intro x
        by_cases hx:x∈S
        · rw [indicator_of_mem hx]
          exact pow_le_pow_left' (hPt' x hx) _
        · rw [indicator_of_notMem hx]
          exact zero_le
      have hNorm:eLpNorm (F f) 2 volume / eLpNorm f 2 volume≤strongOperatorNorm 2 F:=
        le_iSup_of_le f (le_iSup_of_le hLp (le_iSup_of_le hNonzero le_rfl))
      have hNormSq:=pow_le_pow_left' hNorm 2
      simp only [←ENNReal.rpow_natCast] at hNormSq
      rw [ENNReal.div_rpow_of_nonneg _ _ (by positivity)] at hNormSq
      simp only [ENNReal.rpow_natCast] at hNormSq
      rw [eLpNorm_ennreal_two_sq hm,eLpNorm_complex_two_sq hf.aestronglyMeasurable,hMass] at hNormSq
      have hDiv:=(ENNReal.div_le_div_right hI (c*μ (ball 0 R)*G)).trans hNormSq
      rw [mul_assoc,mul_assoc,ENNReal.mul_div_mul_left _ _ hc.ne' hcf] at hDiv
      have heq:(μ (ball 0 (R-A))*U)/(μ (ball 0 R)*G)=(μ (ball 0 (R-A))/μ (ball 0 R))*(U/G):=by
        simp only [div_eq_mul_inv]
        rw [ENNReal.mul_inv (Or.inl (measure_ball_pos μ _ hR0).ne') (Or.inl measure_ball_lt_top.ne)]
        ac_rfl
      exact heq ▸ hDiv
    exact ⟨hM (line_finite_strong_two n V f hf.aestronglyMeasurable hMF).1 (fun x hx=>(hPt x hx).1),
      hM (lineHilbert_finite_strong_two n V hV0 f hf.aestronglyMeasurable hMF).1 (fun x hx=>(hPt x hx).2)⟩
  have hLim:Tendsto (fun R:ℝ=>(μ (ball 0 (R-A))/μ (ball 0 R))*(U/G)) atTop (𝓝 (U/G)):=by
    simpa using ENNReal.Tendsto.mul_const (b:=U/G) (actual_kernel_ball_collar_tendsto L A) (Or.inl one_ne_zero)
  have hM₁:U/G≤(strongOperatorNorm 2 (lineMaximal V))^2:=
    le_of_tendsto hLim ((eventually_gt_atTop A).mono (fun R hR=>(H R hR).1))
  have hM₂:U/G≤(strongOperatorNorm 2 (lineHilbertMaximal V))^2:=
    le_of_tendsto hLim ((eventually_gt_atTop A).mono (fun R hR=>(H R hR).2))
  constructor
  · have h:=ENNReal.rpow_le_rpow hM₁ (by norm_num:0≤(1/2:ℝ))
    rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul] at h
    norm_num at h
    exact h
  · have h:=ENNReal.rpow_le_rpow hM₂ (by norm_num:0≤(1/2:ℝ))
    rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul] at h
    norm_num at h
    exact h

end
end R604
