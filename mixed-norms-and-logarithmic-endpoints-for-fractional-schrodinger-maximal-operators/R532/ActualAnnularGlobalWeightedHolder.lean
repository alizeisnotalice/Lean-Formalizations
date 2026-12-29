module
public import R532.ActualAnnularGlobalWeight
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function R532.CFJLZSelection
open scoped ENNReal NNReal BigOperators Classical Topology
noncomputable section

/-- The genuine far-weight Jensen estimate; this uses the weighted
Lebesgue measure, not pointwise values of an abstract coefficient. -/
theorem cubic_weighted_holder (w:ℝ→ℝ)(hw:Measurable w)(hwn:∀y,0≤w y)(hw1:∀y,w y≤1)
    (hI:Integrable w)(f:LineL2)(hf:MemLp (f:ℝ→ℂ) 3):
    Integrable (fun y=>w y*‖f y‖)∧Integrable (fun y=>w y*‖f y‖^3)∧
    (∫y,w y*‖f y‖)≤(∫y,w y)^(2/3:ℝ)*(∫y,w y*‖f y‖^3)^(1/3:ℝ):=by
  let a:=fun y=>Real.toNNReal (w y)
  have ha:Measurable a:=hw.real_toNNReal
  have haR:∀y,(a y:ℝ)=w y:=fun y=>Real.coe_toNNReal _ (hwn y)
  let μ:=volume.withDensity (fun y=>(a y:ℝ≥0∞))
  have hμ:μ≤volume:=by
    calc
      _≤volume.withDensity 1:=withDensity_mono (ae_of_all _ (fun y=>by
        have hh:(a y:ℝ)≤1:=by rw[haR];exact hw1 y
        change (a y:ℝ≥0∞)≤1
        exact_mod_cast hh))
      _=_:=withDensity_one
  have hμU:μ univ=ENNReal.ofReal (∫y,w y):=by
    unfold μ
    rw[withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hwn)]
    apply lintegral_congr
    intro y
    rw[←ENNReal.ofReal_coe_nnreal,haR]
  haveI:IsFiniteMeasure μ:=⟨by rw[hμU];exact ENNReal.ofReal_lt_top⟩
  have hμR:μ.real univ=∫y,w y:=by rw[Measure.real,hμU,ENNReal.toReal_ofReal (integral_nonneg hwn)]
  have hF:MemLp (f:ℝ→ℂ) 3 μ:=hf.mono_measure hμ
  have hL1:Integrable (fun y=>‖f y‖) μ:=(hF.integrable (by norm_num)).norm
  have hL3:Integrable (fun y=>‖f y‖^3) μ:=hF.integrable_norm_pow (by norm_num)
  have hSI(g:ℝ→ℝ)(hg:Integrable g μ):Integrable (fun y=>w y*g y):=by
    have H:Integrable (fun y=>a y • g y):=(integrable_withDensity_iff_integrable_smul ha).1 hg
    simpa only[NNReal.smul_def,smul_eq_mul,haR] using H
  have hInt(g:ℝ→ℝ):(∫y,g y∂μ)=∫y,w y*g y:=by
    unfold μ
    rw[integral_withDensity_eq_integral_smul ha]
    simp only[NNReal.smul_def,smul_eq_mul,haR]
  refine ⟨hSI _ hL1,hSI _ hL3,?_⟩
  have H:=integral_mul_norm_le_Lp_mul_Lq (p:=3) (q:=3/2) (μ:=μ) (by norm_num[Real.holderConjugate_iff])
    (show MemLp (f:ℝ→ℂ) (ENNReal.ofReal 3) μ by simpa using hF) (show MemLp (fun _:ℝ=>(1:ℂ)) (ENNReal.ofReal (3/2)) μ from memLp_const _)
  simp only[Real.norm_eq_abs,abs_one,norm_one,mul_one,Real.rpow_natCast,Real.one_rpow,integral_const,smul_eq_mul] at H
  rw[hInt,hInt,hμR] at H
  convert H using 1 <;> norm_num <;> ring

theorem cubic_weighted_mass_sum (R:ℝ)(hR:0<R)(T:Finset ℤ)(f:LineL2)(hf:MemLp (f:ℝ→ℂ) 3)
    (B:ℝ)(hB:∀y,∑l∈T,cubicFarWeight R (cubicGridCenter R l) y≤B):
    ∑l∈T,∫y,cubicFarWeight R (cubicGridCenter R l) y*‖f y‖^3≤B*cubicInputMass f:=by
  have hI(l:ℤ):Integrable (fun y=>cubicFarWeight R (cubicGridCenter R l) y*‖f y‖^3):=
    (cubic_weighted_holder _ (cubicFarWeight_measurable _ _) (cubicFarWeight_nonneg _ _) (cubicFarWeight_le_one _ _)
      (cubicFarWeight_integral R _ hR).1 f hf).2.1
  rw[←integral_finsetSum _ (fun l _=>hI l),←show ∫y,B*‖f y‖^3=B*cubicInputMass f by rw[integral_const_mul,cubicInputMass]]
  apply integral_mono (integrable_finsetSum _ (fun l _=>hI l)) ((hf.integrable_norm_pow (by norm_num:3≠0)).const_mul B)
  intro y
  dsimp
  rw[←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hB y) (by positivity)

end
end R532
