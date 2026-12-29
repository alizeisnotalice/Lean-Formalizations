module
public import R532.OtherEdge.CZWeak
public import R532.CFJLZ36.HardyTail

@[expose] public section
namespace R532.OtherEdge
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

def lpClip (f:ℝ→ℂ)(t:ℝ)(x:ℝ):ℂ:=(t/max t ‖f x‖:ℝ) • f x

def lpExcess (f:ℝ→ℂ)(t:ℝ):ℝ→ℂ:=f-lpClip f t

theorem lpClip_continuous {f:ℝ→ℂ}(hf:Continuous f){t:ℝ}(ht:0<t):Continuous (lpClip f t):=by
  unfold lpClip
  exact (continuous_const.div (continuous_const.max hf.norm) (fun x=>ne_of_gt (ht.trans_le (le_max_left _ _)))).smul hf

theorem lpClip_norm {f:ℝ→ℂ}{t:ℝ}(ht:0<t)(x:ℝ):‖lpClip f t x‖=min t ‖f x‖:=by
  unfold lpClip
  rw [norm_smul,Real.norm_of_nonneg (div_nonneg ht.le (ht.le.trans (le_max_left _ _)))]
  rcases le_total t ‖f x‖ with h|h
  · rw [max_eq_right h,min_eq_left h,div_mul_cancel₀ _ (ne_of_gt (ht.trans_le h))]
  · rw [max_eq_left h,min_eq_right h,div_self ht.ne',one_mul]

theorem lpExcess_continuous {f:ℝ→ℂ}(hf:Continuous f){t:ℝ}(ht:0<t):Continuous (lpExcess f t):=
  hf.sub (lpClip_continuous hf ht)

theorem lpExcess_norm {f:ℝ→ℂ}{t:ℝ}(ht:0<t)(x:ℝ):
    ‖lpExcess f t x‖≤({x:ℝ|t<‖f x‖}).indicator (fun x=>‖f x‖) x:=by
  by_cases h: t<‖f x‖
  · rw [indicator_of_mem h]
    unfold lpExcess lpClip
    change ‖f x-(t/max t ‖f x‖:ℝ) • f x‖≤_
    rw [show f x-(t/max t ‖f x‖:ℝ) • f x=(1-t/max t ‖f x‖:ℝ) • f x by rw [sub_smul,one_smul],norm_smul]
    have hu:0≤t/max t ‖f x‖:=div_nonneg ht.le (ht.le.trans (le_max_left _ _))
    have hv:t/max t ‖f x‖≤1:=(div_le_iff₀ (ht.trans_le (le_max_left _ _))).2 (by simpa using le_max_left t ‖f x‖)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hv)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  · rw [indicator_of_notMem h]
    unfold lpExcess lpClip
    change ‖f x-(t/max t ‖f x‖:ℝ) • f x‖≤0
    rw [max_eq_left (le_of_not_gt h),div_self ht.ne',one_smul,sub_self,norm_zero]

theorem lpClip_integrable {f:ℝ→ℂ}(hf:Continuous f)(hI:Integrable f){t:ℝ}(ht:0<t):Integrable (lpClip f t):=
  hI.norm.mono' (lpClip_continuous hf ht).aestronglyMeasurable (ae_of_all _ (fun x=>by rw [lpClip_norm ht];exact min_le_right _ _))

theorem lpClip_memLp {f:ℝ→ℂ}(hf:Continuous f)(h2:MemLp f 2){t:ℝ}(ht:0<t):MemLp (lpClip f t) 2:=
  h2.norm.mono' (lpClip_continuous hf ht).aestronglyMeasurable (ae_of_all _ (fun x=>by rw [lpClip_norm ht];exact min_le_right _ _))

theorem lpExcess_integrable {f:ℝ→ℂ}(hf:Continuous f)(hI:Integrable f){t:ℝ}(ht:0<t):Integrable (lpExcess f t):=
  hI.sub (lpClip_integrable hf hI ht)

theorem lpExcess_mass {f:ℝ→ℂ}(hf:Continuous f){t:ℝ}(ht:0<t):
    (∫⁻x,ENNReal.ofReal ‖lpExcess f t x‖)≤∫⁻x in {x:ℝ|t<‖f x‖},ENNReal.ofReal ‖f x‖:=by
  rw [←lintegral_indicator (measurableSet_lt measurable_const hf.norm.measurable)]
  apply lintegral_mono
  intro x
  dsimp only
  have H:=lpExcess_norm (f:=f) ht x
  by_cases h:t<‖f x‖
  · rw [indicator_of_mem h] at H ⊢
    exact ENNReal.ofReal_le_ofReal H
  · rw [indicator_of_notMem h] at H ⊢
    simp [ENNReal.ofReal_eq_zero.mpr H]

theorem lpDistribution_clip {s:ℝ}(hs:0<s):
    ∃C>0,∀(I:Finset ℕ){f:ℝ→ℂ},Continuous f→Integrable f→MemLp f 2→∀t>0,
      volume {x:ℝ|4*t<lpMagnitude s I f x}≤
        ENNReal.ofReal (C/t)*(∫⁻x in {x:ℝ|t<‖f x‖},ENNReal.ofReal ‖f x‖)+
        ENNReal.ofReal (C/t^2)*(∫⁻x,ENNReal.ofReal ((min t ‖f x‖)^2)):=by
  obtain ⟨D,hD,H⟩:=lpMagnitude_weakOne hs
  let L:=4*((2:ℝ)^s)^2
  have hL:0<L:=by unfold L;positivity
  let C:=D+L
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro I f hf hI h2 t ht
  let g:=lpClip f t
  let b:=lpExcess f t
  have hg:=lpClip_integrable hf hI ht
  have hb:=lpExcess_integrable hf hI ht
  have hEq:f=g+b:=by unfold g b lpExcess;abel
  have hSubset:{x:ℝ|4*t<lpMagnitude s I f x}⊆{x:ℝ|t<lpMagnitude s I g x}∪{x:ℝ|2*t<lpMagnitude s I b x}:=by
    intro x hx
    change 4*t<lpMagnitude s I f x at hx
    have hx':2*(2*t)<lpMagnitude s I (g+b) x:=by rw [←hEq];exact (by simpa only [show 2*(2*t)=4*t by ring] using hx)
    rcases lpMagnitude_large_split hs I hg hb (by positivity:0<2*t) hx' with H1|H2
    · exact Or.inl (show t<lpMagnitude s I g x from by change t<lpMagnitude s I (lpClip f t) x;linarith)
    · exact Or.inr H2
  have hG:volume {x:ℝ|t<lpMagnitude s I g x}≤
      ENNReal.ofReal (C/t^2)*(∫⁻x,ENNReal.ofReal ((min t ‖f x‖)^2)):=by
    have h:= (lpMeasure_square hs I (lpClip_continuous hf ht).measurable ht).trans
      (lpMagnitude_L2 hs I (lpClip_continuous hf ht).measurable hg (lpClip_memLp hf h2 ht))
    have hh:=mul_le_mul_right h (ENNReal.ofReal (1/t^2))
    rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity),show 1/t^2*t^2=1 by field_simp,ENNReal.ofReal_one,one_mul,
      ←mul_assoc,←ENNReal.ofReal_mul (by positivity)] at hh
    simp_rw [lpClip_norm ht] at hh
    refine hh.trans ?_
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    change 1/t^2*L≤C/t^2
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (by dsimp [C];linarith) (sq_nonneg _)
  have hB:volume {x:ℝ|2*t<lpMagnitude s I b x}≤
      ENNReal.ofReal (C/t)*(∫⁻x in {x:ℝ|t<‖f x‖},ENNReal.ofReal ‖f x‖):=by
    have h:=(H I (lpExcess_continuous hf ht) hb t ht).trans (mul_le_mul_right (lpExcess_mass hf ht) _)
    have hh:=mul_le_mul_right h (ENNReal.ofReal (1/t))
    rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity),one_div_mul_cancel ht.ne',ENNReal.ofReal_one,one_mul,
      ←mul_assoc,←ENNReal.ofReal_mul (by positivity),one_div_mul_eq_div] at hh
    refine hh.trans (mul_le_mul_left ?_ _)
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by dsimp [C];linarith) ht.le)
  refine ((measure_mono hSubset).trans (measure_union_le _ _)).trans ?_
  rw [add_comm]
  exact add_le_add hB hG

end
end R532.OtherEdge
