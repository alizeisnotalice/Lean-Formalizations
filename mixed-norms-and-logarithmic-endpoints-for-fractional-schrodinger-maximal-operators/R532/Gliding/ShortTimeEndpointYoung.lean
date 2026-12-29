module
public import R532.Gliding.ShortTimeFiniteConvolution
public import R532.Gliding.ShortTimeInfinityRate
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem shortWeighted_Holder {E g:ℝ→ℝ≥0∞}(hE:Measurable E)(hg:Measurable g){b:ℝ}(hb:1≤b):
    (∫⁻ y,E y*g y)^b≤(∫⁻ y,E y^b*g y)*(∫⁻ y,g y)^(b-1):=by
  rcases eq_or_lt_of_le hb with h|h
  · rw [←h,ENNReal.rpow_one,sub_self,ENNReal.rpow_zero,mul_one]
    simp only [ENNReal.rpow_one]
    exact le_rfl
  let c:=Real.conjExponent b
  have hc:Real.HolderConjugate b c:=Real.HolderConjugate.conjExponent h
  let μ:Measure ℝ:=volume.withDensity g
  have H:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc (f:=E) (g:=fun _=>1) hE.aemeasurable measurable_const.aemeasurable
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow] at H
  have HI (f:ℝ→ℝ≥0∞)(hf:Measurable f):(∫⁻ y,f y ∂μ)=∫⁻ y,f y*g y:=by
    rw [lintegral_withDensity_eq_lintegral_mul _ hg hf]
    exact lintegral_congr (fun y=>mul_comm _ _)
  rw [HI E hE,HI _ (hE.pow_const b),HI _ measurable_const] at H
  simp only [one_mul] at H
  have H':=(ENNReal.rpow_le_rpow H (zero_le_one.trans hb))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hb),←ENNReal.rpow_mul,←ENNReal.rpow_mul,
    one_div_mul_cancel (ne_of_gt hc.pos),ENNReal.rpow_one] at H'
  have hExp:1/c*b=b-1:=by
    rw [one_div,←hc.one_sub_inv,sub_mul,one_mul,inv_mul_cancel₀ hc.ne_zero]
  rw [hExp] at H'
  exact H'

theorem shortLIntegral_translate (E:ℝ→ℝ≥0∞)(hE:Measurable E)(y:ℝ):
    (∫⁻ x,E (x-y))=∫⁻ x,E x:=by
  simpa only [sub_eq_add_neg] using (measurePreserving_add_right (volume:Measure ℝ) (-y)).lintegral_comp hE

theorem shortEndpoint_Young_power {E g:ℝ→ℝ≥0∞}(hE:Measurable E)(hg:Measurable g){b:ℝ}(hb:1≤b):
    (∫⁻ x,(∫⁻ y,E (x-y)*g y)^b)≤(∫⁻ x,E x^b)*(∫⁻ y,g y)^b:=by
  let G:=∫⁻ y,g y
  have H (x:ℝ): (∫⁻ y,E (x-y)*g y)^b≤(∫⁻ y,E (x-y)^b*g y)*G^(b-1):=
    shortWeighted_Holder (hE.comp (measurable_const.sub measurable_id)) hg hb
  have hP:Measurable (fun p:ℝ×ℝ=>E (p.1-p.2)^b*g p.2):=
    ((hE.comp (measurable_fst.sub measurable_snd)).pow_const _).mul (hg.comp measurable_snd)
  calc
    _≤∫⁻ x,(∫⁻ y,E (x-y)^b*g y)*G^(b-1):=lintegral_mono H
    _=(∫⁻ x,∫⁻ y,E (x-y)^b*g y)*G^(b-1):=lintegral_mul_const _ hP.lintegral_prod_right
    _=(∫⁻ y,∫⁻ x,E (x-y)^b*g y)*G^(b-1):=by rw [lintegral_lintegral_swap hP.aemeasurable]
    _=(∫⁻ y,(∫⁻ x,E x^b)*g y)*G^(b-1):=by
      congr 1
      apply lintegral_congr
      intro y
      have hM:Measurable (fun x:ℝ=>E (x-y)^b):=(hE.comp (measurable_id.sub measurable_const)).pow_const b
      rw [lintegral_mul_const _ hM]
      rw [shortLIntegral_translate (fun x=>E x^b) (hE.pow_const _) y]
    _=_:=by
      rw [lintegral_const_mul _ hg,mul_assoc]
      have HG:G*G^(b-1)=G^b:=by
        conv_lhs=>lhs;rw [←ENNReal.rpow_one G]
        rw [←ENNReal.rpow_add_of_nonneg (1:ℝ) (b-1) (by norm_num) (sub_nonneg.mpr hb),show 1+(b-1)=b by ring]
      change (∫⁻ x,E x^b)*(G*G^(b-1))=_
      rw [HG]

theorem shortDifferenceMaximal_le_convolution {α s b γ A:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1≤b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b)(hA:1≤A)
    (E:ℝ→ℝ)(hPos:∀x,0≤E x)
    (hB:∀t:ℝ,|t| ≤A^(-α)→∀x:ℝ,x≠0→‖actualFractionalKernel α s γ 0 0 t x-actualFractionalKernel α s γ 0 0 0 x‖≤E x)
    (f:GlideSchwartz)(x:ℝ):
    shortDifferenceMaximal α (A^(-α)) f x≤∫⁻ y,ENNReal.ofReal (E (x-y))*‖shortWeightedInput s γ f y‖ₑ:=by
  unfold shortDifferenceMaximal
  apply iSup_le
  intro t
  have ht:|t.val| ≤1:=t.property.trans (Real.rpow_le_one_of_one_le_of_nonpos hA (by linarith))
  rw [shortDifferenceObserve_convolution hα hα1 hs hs1 hb hγ hκ ht f x]
  let K:=fun y:ℝ=>(actualFractionalKernel α s γ 0 0 t.val (x-y)-actualFractionalKernel α s γ 0 0 0 (x-y))*shortWeightedInput s γ f y
  rw [ofReal_norm]
  change ‖∫y,K y‖ₑ≤_
  refine (eNorm_integral_le_lintegral_eNorm K).trans ?_
  apply lintegral_mono_ae
  filter_upwards [(volume:Measure ℝ).ae_ne x] with y hy
  unfold K
  rw [eNorm_mul]
  exact mul_le_mul_of_nonneg_right (show ‖actualFractionalKernel α s γ 0 0 t.val (x-y)-actualFractionalKernel α s γ 0 0 0 (x-y)‖ₑ≤ENNReal.ofReal (E (x-y)) by rw [←ofReal_norm];exact ENNReal.ofReal_le_ofReal (hB t.val t.property _ (sub_ne_zero.mpr hy.symm))) (by positivity)

/-- The finite output norm of the actual pointwise maximal (all real t). -/
def shortDifferenceFiniteNorm (α T b:ℝ)(f:GlideSchwartz):ℝ≥0∞:=
  (∫⁻ x,shortDifferenceMaximal α T f x^b)^(1/b)

theorem shortEndpoint_envelope_Lb {E:ℝ→ℝ}(hE:Measurable E)(hPos:∀x,0≤E x){b:ℝ}(hb:0<b)
    (hI:Integrable (fun x=>E x^b)):
    (∫⁻ x,ENNReal.ofReal (E x)^b)=ENNReal.ofReal (∫x,E x^b):=by
  rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun x=>Real.rpow_nonneg (hPos x) _))]
  apply lintegral_congr
  intro x
  rw [ENNReal.ofReal_rpow_of_nonneg (hPos x) hb.le]

theorem shortEndpoint_Young_maximal {α s b γ A:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1≤b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b)(hA:1≤A)
    (E:ℝ→ℝ)(hE:Measurable E)(hPos:∀x,0≤E x)
    (hB:∀t:ℝ,|t| ≤A^(-α)→∀x:ℝ,x≠0→‖actualFractionalKernel α s γ 0 0 t x-actualFractionalKernel α s γ 0 0 0 x‖≤E x)
    (f:GlideSchwartz):
    (∫⁻ x,shortDifferenceMaximal α (A^(-α)) f x^b)≤
      (∫⁻ x,ENNReal.ofReal (E x)^b)*(eLpNorm (shortWeightedInput s γ f) 1 volume)^b:=by
  let g:=shortWeightedInput s γ f
  let M:=fun x=>ENNReal.ofReal (E x)
  let G:=fun y=>‖g y‖ₑ
  have hG:Measurable G:=g.continuous.measurable.eNorm
  have H:=shortEndpoint_Young_power (ENNReal.continuous_ofReal.measurable.comp hE) hG hb
  rw [eLpNorm_one_eq_lintegral_eNorm g.continuous.aestronglyMeasurable]
  refine (lintegral_mono (fun x=>ENNReal.rpow_le_rpow
    (shortDifferenceMaximal_le_convolution hα hα1 hs hs1 hb hγ hκ hA E hPos hB f x) (zero_le_one.trans hb))).trans H

end
end R532
