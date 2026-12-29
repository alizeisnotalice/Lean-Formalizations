module
public import R532.ActualFocusingRowPower

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem actualFocusingKernel_scaling {N:ℝ}(hN:0<N)(α t z:ℝ):
    actualFocusingKernel hN α t z=(N:ℂ)*actualFocusingKernel zero_lt_one α (N^α*t) (N*z):=by
  rw [actualFocusingKernel_integral,actualFocusingKernel_integral]
  simp only [one_mul,Real.one_rpow]
  push_cast
  ring

theorem actualFocusingKernel_scaled_power {N r:ℝ}(hN:0<N)(hr:0<r)(α t:ℝ):
    (∫⁻z,‖actualFocusingKernel hN α t z‖ₑ^r)=
      ENNReal.ofReal (N^(r-1))*(∫⁻z,‖actualFocusingKernel zero_lt_one α (N^α*t) z‖ₑ^r):=by
  let F:=actualFocusingKernel zero_lt_one α (N^α*t)
  let G:ℝ→ℝ≥0∞:=fun z=>‖F z‖ₑ^r
  have hG:Measurable G:=F.continuous.measurable.eNorm.pow_const r
  have hMap:(∫⁻z,G (N*z))=ENNReal.ofReal N⁻¹*(∫⁻z,G z):=by
    rw [←lintegral_map (g:=fun z:ℝ=>N*z) hG (measurable_const.mul measurable_id),Real.map_volume_mul_left hN.ne',abs_of_pos (inv_pos.mpr hN),
      lintegral_smul_measure,smul_eq_mul]
  simp_rw [actualFocusingKernel_scaling hN α t,eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  rw [show ‖(N:ℂ)‖ₑ=ENNReal.ofReal N by rw [←ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN]]
  change (∫⁻z,(ENNReal.ofReal N)^r*G (N*z))=_
  rw [lintegral_const_mul _ (show Measurable (fun z:ℝ=>G (N*z)) from hG.comp (measurable_const.mul measurable_id)),hMap,←mul_assoc,ENNReal.ofReal_rpow_of_nonneg hN.le hr.le,
    ←ENNReal.ofReal_mul (Real.rpow_nonneg hN.le _),←Real.rpow_neg_one,←Real.rpow_add hN,sub_eq_add_neg]

theorem actualFocusingKernel_power {α r:ℝ}(hα:0<α)(hα1:α<1)(hr:1≤r)(hr2:r<2):
    ∃J:ℝ≥0∞,J≠⊤∧∀(N:ℝ)(hN:1≤N),∀t:ℝ,|t|≤1→
      (∫⁻z,‖actualFocusingKernel (zero_lt_one.trans_le hN) α t z‖ₑ^r)≤
        J*ENNReal.ofReal (N^(r-1)*(N^α)^(1-r/2)):=by
  obtain ⟨J,hJ,H⟩:=actualFocusingKernel_unit_power hα hα1 hr hr2
  refine ⟨J,hJ,?_⟩
  intro N hN t ht
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hT:|N^α*t|≤N^α:=by rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hN0.le _)];exact mul_le_of_le_one_right (Real.rpow_nonneg hN0.le _) ht
  rw [actualFocusingKernel_scaled_power hN0 (zero_lt_one.trans_le hr)]
  exact (mul_le_mul_right (H (N^α) (Real.one_le_rpow hN hα.le) (N^α*t) hT) _).trans_eq (by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hN0.le _)];ac_rfl)

theorem actualFocusing_annular_sup {α p:ℝ}(hα:0<α)(hα1:α<1)(hp:2<p):
    ∃J:ℝ≥0∞,J≠⊤∧∀N≥1,∀T:ℝ→ℝ,(∀x,|T x|≤1)→∀(g:SchwartzMap ℝ ℂ)(x:ℝ),
      ‖actualPhysicalAnnularOperator α N T actualFocusingCutoff g x‖ₑ≤
        J*ENNReal.ofReal (N^(1/p)*(N^α)^(1/2-1/p))*(∫⁻y,‖g y‖ₑ^p)^(1/p):=by
  let r:=p/(p-1)
  have hpq:p.HolderConjugate r:=(Real.holderConjugate_iff_eq_conjExponent (by linarith:1<p)).2 rfl
  have hr:1<r:=hpq.symm.lt
  have hr2:r<2:=by unfold r;apply (div_lt_iff₀ (by linarith)).2;linarith
  obtain ⟨J,hJ,H⟩:=actualFocusingKernel_power hα hα1 hr.le hr2
  refine ⟨J^(1/r),ENNReal.rpow_ne_top_of_nonneg (by positivity) hJ,?_⟩
  intro N hN T hT g x
  have hN0:0<N:=zero_lt_one.trans_le hN
  let K:=actualFocusingKernel hN0 α (T x)
  have he:actualPhysicalAnnularOperator α N T actualFocusingCutoff g x=
    actualPhysicalAnnularOperator α N (fun _=>T x) actualFocusingCutoff g x:=rfl
  rw [he,actualFocusingKernel_convolution hN0]
  refine (eNorm_integral_le_lintegral_eNorm (μ:=volume) _).trans ?_
  simp only [eNorm_mul]
  change (∫⁻y,‖K (x-y)‖ₑ*‖g y‖ₑ)≤_
  have hL:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq.symm
    (show Continuous (fun y:ℝ=>‖K (x-y)‖ₑ) from K.continuous.eNorm.comp (continuous_const.sub continuous_id)).aemeasurable
    g.continuous.eNorm.aemeasurable
  rw [show (∫⁻y,‖K (x-y)‖ₑ^r)=(∫⁻y,‖K y‖ₑ^r) from
    ((volume:Measure ℝ).measurePreserving_sub_left x).lintegral_comp (K.continuous.measurable.eNorm.pow_const r)] at hL
  refine hL.trans (mul_le_mul_left (ENNReal.rpow_le_rpow (H N hN (T x) (hT x)) (by positivity)) _ |>.trans_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤1/r),ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hN0.le _) (Real.rpow_nonneg (Real.rpow_nonneg hN0.le _) _),
    ←Real.rpow_mul hN0.le,←Real.rpow_mul (Real.rpow_nonneg hN0.le _)]
  have h1:(r-1)*(1/r)=1/p:=by unfold r;field_simp [show p≠0 by linarith,show p-1≠0 by linarith];ring
  have h2:(1-r/2)*(1/r)=1/2-1/p:=by unfold r;field_simp [show p≠0 by linarith,show p-1≠0 by linarith];ring
  rw [h1,h2,mul_assoc]

end
end R532
