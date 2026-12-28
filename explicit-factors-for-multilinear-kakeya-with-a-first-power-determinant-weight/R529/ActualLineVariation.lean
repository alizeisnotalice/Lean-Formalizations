module
public import R529.SmoothLength

@[expose] public section
namespace R529
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section

variable {n d:ℕ}

def directionalSpeed (A:RadialMatrix n d)(x v:Space n):ℝ:=‖fderiv ℝ (radialEval A) x v‖

lemma directionalSpeed_continuous (A:RadialMatrix n d)(hA:IsUnit A):
    Continuous (fun p:Space n×Space n=>directionalSpeed A p.1 p.2):=by
  unfold directionalSpeed
  have h:= (radialEval_contDiff A hA).continuous_fderiv (by simp)
  exact ((h.comp continuous_fst).clm_apply continuous_snd).norm

lemma radial_line_derivative (A:RadialMatrix n d)(hA:IsUnit A)(x v:Space n)(t:ℝ):
    HasDerivAt (fun s:ℝ=>radialEval A (x+s•v)) (fderiv ℝ (radialEval A) (x+t•v) v) t:=by
  have h:HasDerivAt (fun s:ℝ=>x+s•v) v t:=by
    convert (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v) using 1
    · rfl
    · simp
  exact ((radialEval_contDiff A hA).differentiable (by simp) (x+t•v)).hasFDerivAt.comp_hasDerivAt t h

/-- Original Lemma 3.1, in fact for all line parameter vectors. -/
theorem actual_line_variation (A:RadialMatrix n d)(hA:IsUnit A)(x v:Space n):
    Integrable (fun t:ℝ=>directionalSpeed A (x+t•v) v) volume ∧
    (∫t:ℝ,directionalSpeed A (x+t•v) v)≤Real.pi*d:=by
  have hc:Continuous (fun t:ℝ=>fderiv ℝ (radialEval A) (x+t•v) v):=by
    exact (((radialEval_contDiff A hA).continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
  have h:=global_speed_bound (radial_line_derivative A hA x v) hc (fun N t ht=>radialEval_partition_chords A hA x v t ht)
  change (∫⁻t,ENNReal.ofReal (directionalSpeed A (x+t•v) v))≤ENNReal.ofReal (Real.pi*d) at h
  have hm:Integrable (fun t:ℝ=>directionalSpeed A (x+t•v) v) volume:=by
    refine ⟨hc.norm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    change (∫⁻t:ℝ,ENNReal.ofReal |directionalSpeed A (x+t•v) v|)<∞
    have hn (t:ℝ):0≤directionalSpeed A (x+t•v) v:=norm_nonneg _
    simp_rw [abs_of_nonneg (hn _)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hm,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hm (Eventually.of_forall fun _=>norm_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity:0≤Real.pi*d)).mp h

end
end R529
