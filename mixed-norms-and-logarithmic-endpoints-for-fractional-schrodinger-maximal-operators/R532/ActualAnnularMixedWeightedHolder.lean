module
public import R532.ActualAnnularGlobalWeight
public import R532.ActualAnnularMixedHolder
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function R532.CFJLZSelection
open scoped ENNReal NNReal BigOperators Classical Topology
noncomputable section

/-- The genuine far-weight Jensen estimate; this uses the weighted
Lebesgue measure, not pointwise values of an abstract coefficient. -/
theorem mixed_weighted_holder (w:ℝ→ℝ)(hw:Measurable w)(hwn:∀y,0≤w y)(hw1:∀y,w y≤1)
    (hI:Integrable w)(f:LineL2)(p:ℝ)(hp:1<p)(hf:MemLp (f:ℝ→ℂ) (ENNReal.ofReal p)):
    Integrable (fun y=>w y*‖f y‖)∧Integrable (fun y=>w y*‖f y‖^p)∧
    (∫y,w y*‖f y‖)≤(∫y,w y)^(1-1/p)*(∫y,w y*‖f y‖^p)^(1/p):=by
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
  have hF:MemLp (f:ℝ→ℂ) (ENNReal.ofReal p) μ:=hf.mono_measure hμ
  have hL1:Integrable (fun y=>‖f y‖) μ:=(hF.integrable (by simpa using ENNReal.ofReal_le_ofReal hp.le)).norm
  have hL3:Integrable (fun y=>‖f y‖^p) μ:=by simpa [ENNReal.toReal_ofReal (by linarith:0≤p)] using hF.integrable_norm_rpow (by simpa [ENNReal.ofReal_eq_zero] using (show 0<p by linarith)) ENNReal.ofReal_ne_top
  have hSI(g:ℝ→ℝ)(hg:Integrable g μ):Integrable (fun y=>w y*g y):=by
    have H:Integrable (fun y=>a y • g y):=(integrable_withDensity_iff_integrable_smul ha).1 hg
    simpa only[NNReal.smul_def,smul_eq_mul,haR] using H
  have hInt(g:ℝ→ℝ):(∫y,g y∂μ)=∫y,w y*g y:=by
    unfold μ
    rw[integral_withDensity_eq_integral_smul ha]
    simp only[NNReal.smul_def,smul_eq_mul,haR]
  refine ⟨hSI _ hL1,hSI _ hL3,?_⟩
  let q:=p/(p-1)
  have hc:Real.HolderConjugate p q:=Real.holderConjugate_iff.mpr ⟨hp,by dsimp[q];field_simp;ring⟩
  have H:=integral_mul_norm_le_Lp_mul_Lq (p:=p) (q:=q) (μ:=μ) hc
    (show MemLp (f:ℝ→ℂ) (ENNReal.ofReal p) μ by simpa using hF) (show MemLp (fun _:ℝ=>(1:ℂ)) (ENNReal.ofReal q) μ from memLp_const _)
  simp only[Real.norm_eq_abs,abs_one,norm_one,mul_one,Real.rpow_natCast,Real.one_rpow,integral_const,smul_eq_mul] at H
  rw[hInt,hInt,hμR] at H
  have he:1/q=1-1/p:=by dsimp[q];field_simp
  rw[he] at H
  simpa only [mul_comm] using H

theorem mixed_weighted_mass_sum (R:ℝ)(hR:0<R)(T:Finset ℤ)(f:LineL2)(p:ℝ)(hp:1<p)(hf:MemLp (f:ℝ→ℂ) (ENNReal.ofReal p))
    (B:ℝ)(hB:∀y,∑l∈T,cubicFarWeight R (cubicGridCenter R l) y≤B):
    ∑l∈T,∫y,cubicFarWeight R (cubicGridCenter R l) y*‖f y‖^p≤B*physicalPMass p f:=by
  have hI(l:ℤ):Integrable (fun y=>cubicFarWeight R (cubicGridCenter R l) y*‖f y‖^p):=
    (mixed_weighted_holder _ (cubicFarWeight_measurable _ _) (cubicFarWeight_nonneg _ _) (cubicFarWeight_le_one _ _)
      (cubicFarWeight_integral R _ hR).1 f p hp hf).2.1
  rw[←integral_finsetSum _ (fun l _=>hI l),←show ∫y,B*‖f y‖^p=B*physicalPMass p f by rw[integral_const_mul,physicalPMass]]
  apply integral_mono (integrable_finsetSum _ (fun l _=>hI l)) ((show Integrable (fun y=>‖f y‖^p) by simpa [ENNReal.toReal_ofReal (by linarith:0≤p)] using hf.integrable_norm_rpow (by simpa [ENNReal.ofReal_eq_zero] using (show 0<p by linarith)) ENNReal.ofReal_ne_top).const_mul B)
  intro y
  dsimp
  rw[←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hB y) (by positivity)

end
end R532
