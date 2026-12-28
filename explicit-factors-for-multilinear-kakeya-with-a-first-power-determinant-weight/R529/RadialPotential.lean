module

public import R529.RadialSpectrum

@[expose] public section
namespace R529
open Set MeasureTheory Filter Finset Matrix
open scoped Topology NNReal ENNReal BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

variable {n d:ℕ} {ι:Type*}[Fintype ι]

lemma cubeMixture_ae_box (a:ι→Fin n→ℝ)(w:ι→ℝ){s R:ℝ}(hs:0<s)
    (ha:∀i j,-R≤a i j)(hb:∀i j,a i j+s≤R):
    ∀ᵐx ∂cubeMixture a w s,∀j,x j∈Icc (-R) R:=by
  unfold cubeMixture
  rw [ae_finsetSum_measure_iff]
  intro i hi
  apply (cubeProb_ae_box (a i) hs).filter_mono (Measure.ae_smul_measure_le _) |>.mono
  intro x hx j
  exact ⟨(ha i j).trans (hx j).1.le,(hx j).2.trans (hb i j)⟩

lemma cubeMixture_continuous_integrable (a:ι→Fin n→ℝ)(w:ι→ℝ){s R:ℝ}(hs:0<s)
    (hR:0≤R)(ha:∀i j,-R≤a i j)(hb:∀i j,a i j+s≤R)
    (hw:∀i,0≤w i)(hw1:∑i,w i=1)
    (f:(Fin n→ℝ)→ℝ)(hf:Continuous f):Integrable f (cubeMixture a w s):=by
  letI:=cubeMixture_probability a w hs hw hw1
  let K:Set (Fin n→ℝ):=Set.pi univ (fun _=>Icc (-R) R)
  have hK:IsCompact K:=isCompact_univ_pi (fun i=>isCompact_Icc)
  have hN:K.Nonempty:=⟨fun _=>0,fun _ _=>⟨by linarith,hR⟩⟩
  obtain ⟨x,hx,hMax⟩:=hK.exists_isMaxOn hN hf.norm.continuousOn
  apply (integrable_const ‖f x‖).mono' hf.aestronglyMeasurable
  filter_upwards [cubeMixture_ae_box a w hs ha hb] with y hy
  exact hMax (fun i _=>hy i)

def transformedLog {n d:ℕ}(A:RadialMatrix n d)(x:Fin n→ℝ):ℝ:=
  Real.log (‖transformedEval A (WithLp.toLp 2 x)‖^2)

lemma transformedLog_continuous {n d:ℕ}(A:RadialMatrix n d)(hA:IsUnit A):
    Continuous (transformedLog A):=by
  have hC:Continuous (fun x:Fin n→ℝ=>‖transformedEval A (WithLp.toLp 2 x)‖^2):=
    (((transformedEval_contDiff A).continuous.comp (PiLp.continuous_toLp 2 (fun _:Fin n=>ℝ))).norm).pow 2
  apply continuous_iff_continuousAt.mpr
  intro x
  unfold transformedLog
  apply (Real.continuousAt_log ?_).comp hC.continuousAt
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (transformedEval_ne A hA _))

def radialPotential {n d:ℕ}(A:RadialMatrix n d)(μ:Measure (Fin n→ℝ)):ℝ:=
  (∫x,transformedLog A x ∂μ)-(2/(monoCount n d:ℝ))*Real.log |A.det|

theorem radialPotential_lower (A:RadialMatrix n d)(hA:IsUnit A)
    (a:ι→Fin n→ℝ)(w:ι→ℝ){s R:ℝ}(hs:0<s)(hR:0≤R)(hw:∀i,0≤w i)(hw1:∑i,w i=1)
    (ha:∀i j,-R≤a i j)(hb:∀i j,a i j+s≤R):
    -Real.log (monoCount n d:ℝ)-2*n*d*logScale s R≤radialPotential A (cubeMixture a w s):=by
  let μ:=cubeMixture a w s
  letI:IsProbabilityMeasure μ:=cubeMixture_probability a w hs hw hw1
  have hD:0<(monoCount n d:ℝ):=by exact_mod_cast monoCount_pos n d
  obtain ⟨v,lam,hv,hlam,hL,hDet⟩:=gram_max_eigenvector A hA
  obtain ⟨hNZ,hI,hLow⟩:=cubeMixture_unit_coeff_log v hv a w hs hR hw hw1 ha hb
  have hPoint:∀ᵐx ∂μ,Real.log lam+2*Real.log |inner ℝ v (evalVector n d (WithLp.toLp 2 x))|≤transformedLog A x:=by
    filter_upwards [hNZ] with x hx
    have H:=hL (evalVector n d (WithLp.toLp 2 x))
    have hp:0<lam*|inner ℝ v (evalVector n d (WithLp.toLp 2 x))|^2:=
      mul_pos hlam (sq_pos_of_pos (abs_pos.mpr hx))
    have hlog:=Real.log_le_log hp H
    rw [Real.log_mul hlam.ne' (pow_ne_zero _ (abs_pos.mpr hx).ne'),Real.log_pow] at hlog
    change Real.log lam+2*Real.log |inner ℝ v (evalVector n d (WithLp.toLp 2 x))|≤Real.log (‖R450.matCLM A (evalVector n d (WithLp.toLp 2 x))‖^2)
    simpa only [Nat.cast_ofNat] using hlog
  have hT:Integrable (transformedLog A) μ:=cubeMixture_continuous_integrable a w hs hR ha hb hw hw1 _ (transformedLog_continuous A hA)
  have hInt:=integral_mono_ae ((integrable_const (Real.log lam)).add (hI.const_mul 2)) hT hPoint
  change (∫x,Real.log lam+2*Real.log |inner ℝ v (evalVector n d (WithLp.toLp 2 x))| ∂μ)≤_ at hInt
  rw [integral_add (integrable_const _) (hI.const_mul _),integral_const,integral_const_mul,
    measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hInt
  have hDet' : (2/(monoCount n d:ℝ))*Real.log |A.det|≤Real.log lam:=by
    -- divide the original inequality by the positive dimension
    have H:(2*Real.log |A.det|)/(monoCount n d:ℝ)≤Real.log lam:=
      (div_le_iff₀ hD).mpr (by linarith [hDet])
    convert H using 1 <;> ring
  unfold radialPotential
  change -Real.log (monoCount n d:ℝ)-2*n*d*logScale s R≤(∫x,transformedLog A x ∂μ)-(2/(monoCount n d:ℝ))*Real.log |A.det|
  linarith

theorem radialPotential_upper (a:ι→Fin n→ℝ)(w:ι→ℝ){s R:ℝ}(hs:0<s)(hR:0≤R)
    (hw:∀i,0≤w i)(hw1:∑i,w i=1)(ha:∀i j,-R≤a i j)(hb:∀i j,a i j+s≤R):
    radialPotential (1:RadialMatrix n d) (cubeMixture a w s)≤Real.log (monoCount n d:ℝ)+
      2*d*Real.log (1+R+s):=by
  let μ:=cubeMixture a w s
  letI:IsProbabilityMeasure μ:=cubeMixture_probability a w hs hw hw1
  have hD:0<(monoCount n d:ℝ):=by exact_mod_cast monoCount_pos n d
  have hL:1≤1+R+s:=by linarith
  have hT:Integrable (transformedLog (1:RadialMatrix n d)) μ:=
    cubeMixture_continuous_integrable a w hs hR ha hb hw hw1 _ (transformedLog_continuous _ isUnit_one)
  have hPoint:∀ᵐx ∂μ,transformedLog (1:RadialMatrix n d) x≤Real.log (monoCount n d:ℝ)+2*d*Real.log (1+R+s):=by
    filter_upwards [cubeMixture_ae_box a w hs ha hb] with x hx
    unfold transformedLog transformedEval
    rw [radial_matCLM_one]
    have hB:=evalVector_norm_bound (d:=d) (WithLp.toLp 2 x) hL (fun i=>
      (abs_le.mpr (hx i)).trans (by linarith))
    have H:=Real.log_le_log (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (evalVector_norm_ge_one n d _))) hB
    rw [Real.log_mul hD.ne' (by positivity),Real.log_pow] at H
    rw [Real.log_pow] at H
    push_cast at H
    rw [Real.log_pow]
    norm_num at H
    exact H
  have hI:=integral_mono_ae hT (integrable_const _) hPoint
  rw [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hI
  unfold radialPotential
  simp [Matrix.det_one] 
  exact hI

end
end R529
