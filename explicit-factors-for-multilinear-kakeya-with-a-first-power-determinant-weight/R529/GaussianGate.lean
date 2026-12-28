module
public import R529.GaussianRowMoments

@[expose] public section
namespace R529
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 500000

def gaussianGateMass:ℝ≥0∞:=gaussianReal 0 1 (Set.Icc (-1:ℝ) 1)

lemma gaussianGateMass_pos:0<gaussianGateMass:=by
  apply bot_lt_iff_ne_bot.mpr
  intro h
  have H:volume (Set.Icc (-1:ℝ) 1)=0:=(gaussianReal_absolutelyContinuous' 0 one_ne_zero) h
  rw [Real.volume_Icc] at H
  norm_num at H

lemma gaussianGateMass_le_one:gaussianGateMass≤1:=prob_le_one

theorem gaussian_gradient_gate {n d:ℕ}(A:RadialMatrix n d)(hA:IsUnit A)(x:Space n)
    (f:Space n→ℝ≥0∞)(hf:Measurable f):
    (∫⁻z:CoeffSpace n d,
      ({z:CoeffSpace n d| |inner ℝ (radialEval A x) z|≤1}).indicator
        (fun z=>f ((fderiv ℝ (radialEval A) x).adjoint z)) z ∂stdGaussian (CoeffSpace n d))=
      gaussianGateMass*(∫⁻z:CoeffSpace n d,f ((fderiv ℝ (radialEval A) x).adjoint z) ∂stdGaussian (CoeffSpace n d)):=by
  let D:=fderiv ℝ (radialEval A) x
  let h:ℝ→ℝ≥0∞:=(Set.Icc (-1:ℝ) 1).indicator 1
  have hh:Measurable h:=measurable_const.indicator measurableSet_Icc
  let p:CoeffSpace n d→ℝ≥0∞:=fun z=>h (inner ℝ (radialEval A x) z)
  let q:CoeffSpace n d→ℝ≥0∞:=fun z=>f (D.adjoint z)
  have hp:Measurable p:=hh.comp (by fun_prop)
  have hq:Measurable q:=hf.comp D.adjoint.continuous.measurable
  have hind:IndepFun p q (stdGaussian (CoeffSpace n d)):=
    (gaussian_value_gradient_independent A hA x).comp hh hf
  have he(z:CoeffSpace n d):({z:CoeffSpace n d| |inner ℝ (radialEval A x) z|≤1}).indicator q z=p z*q z:=by
    have hmem:|inner ℝ (radialEval A x) z|≤1↔inner ℝ (radialEval A x) z∈Set.Icc (-1:ℝ) 1:=abs_le
    by_cases hz:|inner ℝ (radialEval A x) z|≤1
    · rw [indicator_of_mem (show z∈{z:CoeffSpace n d| |inner ℝ (radialEval A x) z|≤1} from hz)]
      unfold p h
      rw [indicator_of_mem (hmem.mp hz),Pi.one_apply,one_mul]
    · rw [indicator_of_notMem (show z∉{z:CoeffSpace n d| |inner ℝ (radialEval A x) z|≤1} from hz)]
      unfold p h
      rw [indicator_of_notMem (fun H=>hz (hmem.mpr H)),zero_mul]
  change (∫⁻z,({z:CoeffSpace n d| |inner ℝ (radialEval A x) z|≤1}).indicator q z ∂stdGaussian (CoeffSpace n d))=_
  simp_rw [he]
  change (∫⁻z,(p*q) z ∂stdGaussian (CoeffSpace n d))=gaussianGateMass*(∫⁻z,q z ∂stdGaussian (CoeffSpace n d))
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hp hq hind]
  have hP:∫⁻z,p z ∂stdGaussian (CoeffSpace n d)=gaussianGateMass:=by
    rw [(gaussian_unit_scalar_law (radialEval A x) (radialEval_norm A hA x)).lintegral_comp hh]
    exact lintegral_indicator_one measurableSet_Icc
  rw [hP]

end
end R529
