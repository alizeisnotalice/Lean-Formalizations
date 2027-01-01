module
public import R604.ActualHilbertSmoothDiff

@[expose] public section
namespace R604
open MeasureTheory Set Metric Filter CZ
open scoped ENNReal
noncomputable section

def conjugateConvolution (a:ℝ) (f:ℝ→ℂ) (x:ℝ):ℂ:=
  ∫y,conjugateKernel a (x-y)*f y

def badPotential (f:ℝ→ℂ) (lam x:ℝ):ℝ≥0∞:=
  ∑'Q:BadIndex f lam,
    (10*ENNReal.ofReal (radialEnvelope (dyadicWidth Q.val) (x-dyadicCenter Q.val)))*
      (∫⁻y in dyadicCell Q.val,ENNReal.ofReal ‖badPart f lam y‖)

theorem badPotential_measurable (f:ℝ→ℂ) (lam:ℝ):Measurable (badPotential f lam):=by
  unfold badPotential
  apply Measurable.tsum
  intro Q
  have h:Measurable (fun x=>radialEnvelope (dyadicWidth Q.val) (x-dyadicCenter Q.val)):=by
    unfold radialEnvelope
    fun_prop
  exact (measurable_const.mul h.ennreal_ofReal).mul_const _

theorem badPotential_L1 {f:ℝ→ℂ} (hf:Measurable f) (hI:Integrable f) (lam:ℝ):
    (∫⁻x,badPotential f lam x)≤320*(∫⁻x,ENNReal.ofReal ‖f x‖):=by
  unfold badPotential
  have hM(Q:BadIndex f lam):Measurable (fun x=>ENNReal.ofReal (radialEnvelope (dyadicWidth Q.val) (x-dyadicCenter Q.val))):=by
    apply Measurable.ennreal_ofReal
    unfold radialEnvelope
    fun_prop
  have hMe(Q:BadIndex f lam):Measurable (fun x=>(10*ENNReal.ofReal (radialEnvelope (dyadicWidth Q.val) (x-dyadicCenter Q.val)))*(∫⁻y in dyadicCell Q.val,ENNReal.ofReal ‖badPart f lam y‖)):= (measurable_const.mul (hM Q)).mul_const _
  rw [lintegral_tsum (fun Q=>(hMe Q).aemeasurable)]
  have hQ(Q:BadIndex f lam):
      (∫⁻x,(10*ENNReal.ofReal (radialEnvelope (dyadicWidth Q.val) (x-dyadicCenter Q.val)))*
      (∫⁻y in dyadicCell Q.val,ENNReal.ofReal ‖badPart f lam y‖)) ≤
      160*(∫⁻y in dyadicCell Q.val,ENNReal.ofReal ‖badPart f lam y‖):=by
    simp_rw [mul_assoc]
    rw [lintegral_const_mul _ ((hM Q).mul_const _),lintegral_mul_const _ (hM Q)]
    apply (mul_le_mul' le_rfl (mul_le_mul' (radialEnvelope_integral_uniform (dyadicWidth_pos _) _) le_rfl)).trans_eq
    rw [←mul_assoc]
    norm_num
  apply (tsum_le_tsum hQ).trans
  rw [ENNReal.tsum_mul_left,←lintegral_iUnion (s:=fun Q:BadIndex f lam=>dyadicCell Q.val)
    (fun Q=>dyadicCell_measurable Q.val) (badIndex_disjoint f lam)]
  apply (mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)).trans
  apply (mul_le_mul' le_rfl (badPart_mass hf hI lam)).trans_eq
  rw [←mul_assoc]
  norm_num

theorem conjugateBad_local {a:ℝ} (ha:0<a) {f:ℝ→ℂ} (hf:Measurable f)
    (hI:Integrable f) (lam:ℝ) (Q:BadIndex f lam) (x:ℝ) (hx:x∉enlargedCell Q.val):
    ‖∫y in dyadicCell Q.val,conjugateKernel a (x-y)*badPart f lam y‖ₑ ≤
      (10*ENNReal.ofReal (radialEnvelope (dyadicWidth Q.val) (x-dyadicCenter Q.val)))*
      (∫⁻y in dyadicCell Q.val,ENNReal.ofReal ‖badPart f lam y‖) := by
  let b:=badPart f lam
  let c:=dyadicCenter Q.val
  let w:=dyadicWidth Q.val
  have hBI:Integrable b:=badPart_integrable hf hI _
  have hI1:IntegrableOn (fun y=>conjugateKernel a (x-y)*b y) (dyadicCell Q.val):=(conjugateKernel_integrand ha hBI x).integrableOn
  have hI2:IntegrableOn (fun y=>conjugateKernel a (x-c)*b y) (dyadicCell Q.val):=(hBI.const_mul _).integrableOn
  have he:(∫y in dyadicCell Q.val,conjugateKernel a (x-y)*b y)=
      ∫y in dyadicCell Q.val,(conjugateKernel a (x-y)-conjugateKernel a (x-c))*b y:=by
    simp_rw [sub_mul]
    rw [integral_sub hI1 hI2,integral_const_mul,badPart_mean_zero hf hI Q,mul_zero,sub_zero]
  change ‖∫y in dyadicCell Q.val,conjugateKernel a (x-y)*b y‖ₑ≤_
  rw [he]
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  rw [←lintegral_const_mul _ (badPart_measurable hf lam).norm.ennreal_ofReal]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (dyadicCell_measurable Q.val)] with y hy
  have hNear:|(x-y)-(x-c)|≤w:=by
    rw [show x-y-(x-c)=c-y by ring]
    change y∈Ico (dyadicLeft Q.val) (dyadicLeft Q.val+dyadicWidth Q.val) at hy
    change |dyadicLeft Q.val+dyadicWidth Q.val/2-y|≤dyadicWidth Q.val
    exact abs_le.mpr ⟨by linarith [hy.2,dyadicWidth_pos Q.val],by linarith [hy.1,dyadicWidth_pos Q.val]⟩
  have hFar:2*w≤|x-c|:=by
    simpa [enlargedCell,c,w,Metric.mem_ball,Real.dist_eq,not_lt] using hx
  have H:=conjugateKernel_diff_bound ha (dyadicWidth_pos Q.val) hNear hFar 
  change ‖(conjugateKernel a (x-y)-conjugateKernel a (x-c))*b y‖ₑ≤_
  rw [←ofReal_norm,norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
  apply mul_le_mul' _ le_rfl
  rw [show (10:ℝ≥0∞)=ENNReal.ofReal 10 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal H

theorem conjugateBad_pointwise {a:ℝ} (ha:0<a) {f:ℝ→ℂ} (hf:Measurable f)
    (hI:Integrable f) (lam x:ℝ) (hx:x∉enlargedBadSet f lam):
    ‖conjugateConvolution a (badPart f lam) x‖ₑ≤badPotential f lam x:=by
  unfold conjugateConvolution badPotential
  have hB:=badPart_integrable hf hI lam
  have hBI:=conjugateKernel_integrand ha hB x
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=maximalBadSet f lam)
    (fun y hy=>by rw [badPart_off hy,mul_zero])]
  unfold maximalBadSet
  rw [integral_iUnion (fun Q:BadIndex f lam=>dyadicCell_measurable Q.val) (badIndex_disjoint f lam) hBI.integrableOn]
  exact eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum (fun Q=>conjugateBad_local ha hf hI lam Q x
    (fun hQ=>hx (mem_iUnion.mpr ⟨Q,hQ⟩))))

theorem sharpKernel_bounded {a:ℝ} (ha:0<a) (t:ℝ):‖sharpHilbertKernel a t‖≤1/a:=by
  by_cases h:a < |t|
  · unfold sharpHilbertKernel
    rw [if_pos h,Complex.norm_real,Real.norm_eq_abs,abs_inv,abs_mul,abs_of_pos Real.pi_pos]
    have hp:1≤Real.pi:=by linarith [Real.pi_gt_three]
    have hP:a≤Real.pi*|t|:=h.le.trans (by simpa using mul_le_mul_of_nonneg_right hp (abs_nonneg t))
    rw [one_div]
    exact (inv_le_inv₀ (mul_pos Real.pi_pos (ha.trans h)) ha).mpr hP
  · simp only [sharpHilbertKernel,if_neg h,norm_zero]
    positivity

theorem sharpHilbert_integrand {a:ℝ} (ha:0<a) {f:ℝ→ℂ} (hf:Integrable f) (x:ℝ):
    Integrable (fun y=>sharpHilbertKernel a (x-y)*f y):=by
  apply (hf.norm.const_mul (1/a)).mono'
    (((sharpHilbertKernel_measurable a).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with y
  change ‖sharpHilbertKernel a (x-y)*f y‖≤(1/a)*‖f y‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (sharpKernel_bounded ha _) (norm_nonneg _)

theorem sharpBad_pointwise {f:ℝ→ℂ} (hf:Measurable f) (hI:Integrable f) (lam x:ℝ)
    (hx:x∉enlargedBadSet f lam):
    realHilbertMax (badPart f lam) x≤
      badPotential f lam x+16*realCenteredHL (fun y=>ENNReal.ofReal ‖badPart f lam y‖) x:=by
  let b:=badPart f lam
  have hb:=badPart_integrable hf hI lam
  unfold realHilbertMax
  refine iSup_le fun a=>iSup_le fun ha=>?_
  have he:realHilbertAt a b x=conjugateConvolution a b x+
      ∫y,(sharpHilbertKernel a (x-y)-conjugateKernel a (x-y))*b y:=by
    unfold realHilbertAt conjugateConvolution
    simp_rw [sub_mul]
    rw [integral_sub (sharpHilbert_integrand ha hb _) (conjugateKernel_integrand ha hb _)]
    abel
  change ENNReal.ofReal ‖realHilbertAt a b x‖≤_
  rw [he]
  apply (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),ofReal_norm]
  exact add_le_add (conjugateBad_pointwise ha hf hI lam x hx)
    (integral_kernel_envelope ha x _ (fun y=>hilbertKernel_error_le ha _) b (badPart_measurable hf lam))

end
end R604
