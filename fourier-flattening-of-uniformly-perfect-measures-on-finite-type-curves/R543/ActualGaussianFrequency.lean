module

public import R543.FourierEnergy
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric ProbabilityTheory
open R543.GroupedConvolution
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Pointwise Classical
noncomputable section
set_option maxHeartbeats 5000000

abbrev CVec (d:ℕ) := Fin d → ℝ
abbrev EVec (d:ℕ) := EuclideanSpace ℝ (Fin d)

def coordGaussianPDF (d:ℕ)(x:CVec d) : ℝ :=
  ∏i:Fin d,gaussianPDFReal 0 1 (x i)

theorem coordGaussianPDF_nonneg (d:ℕ)(x:CVec d) : 0 ≤ coordGaussianPDF d x :=
  Finset.prod_nonneg fun _ _=>gaussianPDFReal_nonneg _ _ _

theorem coordGaussianPDF_integrable (d:ℕ) : Integrable (coordGaussianPDF d) volume :=
  Integrable.fintype_prod fun _=>integrable_gaussianPDFReal 0 1

theorem coordGaussian_density (d:ℕ) :
    Measure.pi (fun _ : Fin d=>gaussianReal 0 1) =
      (volume : Measure (CVec d)).withDensity (fun x=>ENNReal.ofReal (coordGaussianPDF d x)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  rw [←ofReal_integral_eq_lintegral_ofReal (coordGaussianPDF_integrable d).restrict
    (Filter.Eventually.of_forall (coordGaussianPDF_nonneg d))]
  unfold coordGaussianPDF
  change ENNReal.ofReal (∫x:(Fin d → ℝ), ∏i:Fin d,gaussianPDFReal 0 1 (x i)
      ∂((Measure.pi (fun _:Fin d=>volume:Fin d → Measure ℝ)).restrict (Set.univ.pi s))) = _
  rw [Measure.restrict_pi_pi _ s,integral_fintype_prod_eq_prod]
  simp_rw [gaussianReal_apply_eq_integral _ (by norm_num : (1:ℝ≥0)≠0)]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _=>integral_nonneg (gaussianPDFReal_nonneg _ _))

def gaussianFloor (d:ℕ) : ℝ := (gaussianPDFReal 0 1 1)^d

theorem gaussianFloor_pos (d:ℕ) : 0 < gaussianFloor d :=
  pow_pos (gaussianPDFReal_pos _ _ _ (by norm_num)) _

theorem coordGaussianPDF_lower {d:ℕ} (x:CVec d)(hx:∀i,|x i| ≤ 1) :
    gaussianFloor d ≤ coordGaussianPDF d x := by
  unfold gaussianFloor coordGaussianPDF
  have hc : (∏_i:Fin d,gaussianPDFReal 0 1 1)=gaussianPDFReal 0 1 1^d := by simp
  rw [←hc]
  apply Finset.prod_le_prod₀
  · intro i hi
    exact gaussianPDFReal_nonneg _ _ _
  · intro i hi
    unfold gaussianPDFReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hh := abs_le.mp (hx i)
    simp
    nlinarith [sq_nonneg (x i),mul_nonneg (sub_nonneg.mpr hh.2) (by linarith : 0 ≤ 1+x i)]

theorem coordGaussian_lower (d:ℕ) (T:Set (CVec d)) (hT:MeasurableSet T)
    (hB:∀x∈T,∀i,|x i| ≤ 1):
    ENNReal.ofReal (gaussianFloor d)*volume T  ≤  (Measure.pi (fun _:Fin d=>gaussianReal 0 1)) T := by
  rw [coordGaussian_density,withDensity_apply _ hT]
  have he : (volume : Measure (CVec d)).restrict T Set.univ=volume T := by simp
  rw [←he,←lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hT] with x hx
  exact ENNReal.ofReal_le_ofReal (coordGaussianPDF_lower x (hB x hx))

theorem coordLift_norm_ge {d:ℕ}(x:CVec d) : ‖x‖ ≤ ‖(WithLp.toLp 2 x : EVec d)‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  change |x i| ≤ ‖(WithLp.toLp 2 x : EVec d)‖
  have h : (x i)^2 ≤ ∑j:Fin d,(x j)^2 := Finset.single_le_sum (fun j _=>sq_nonneg (x j)) (Finset.mem_univ i)
  have hh : ‖(WithLp.toLp 2 x : EVec d)‖^2=∑j:Fin d,(x j)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [←hh,←sq_abs (x i)] at h
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp h

theorem stdGaussian_local_lower (d:ℕ)(T:Set (EVec d))(hT:MeasurableSet T)
    (hB:T ⊆ closedBall 0 1) :
    ENNReal.ofReal (gaussianFloor d)*volume T ≤ stdGaussian (EVec d) T := by
  rw [←ProbabilityTheory.map_pi_eq_stdGaussian (ι:=Fin d),
    Measure.map_apply (PiLp.volume_preserving_toLp (Fin d)).measurable hT]
  have hm := PiLp.volume_preserving_toLp (Fin d)
  have hvol := congrArg (fun μ:Measure (EVec d)=>μ T) hm.map_eq
  rw [Measure.map_apply hm.measurable hT] at hvol
  rw [←hvol]
  apply coordGaussian_lower _ _ (hm.measurable hT)
  intro x hx i
  have h := hB hx
  have hn : ‖(WithLp.toLp 2 x : EVec d)‖ ≤ 1 := by simpa [mem_closedBall,dist_zero_right] using h
  exact (norm_le_pi_norm x i).trans ((coordLift_norm_ge x).trans hn)

def frequencyGaussian (d:ℕ)(R:ℝ) : Measure (EVec d) :=
  (stdGaussian (EVec d)).map (fun x=>R•x)

instance frequencyGaussian_probability (d:ℕ)(R:ℝ) : IsProbabilityMeasure (frequencyGaussian d R) :=
  inferInstanceAs (IsProbabilityMeasure ((stdGaussian (EVec d)).map (fun x=>R•x)))

theorem frequencyGaussian_lower (d:ℕ){R:ℝ}(hR:0 < R) :
    ENNReal.ofReal (gaussianFloor d*(R^d)⁻¹) • (volume : Measure (EVec d)).restrict (closedBall 0 R)
       ≤  frequencyGaussian d R := by
  apply Measure.le_iff.mpr
  intro T hT
  let f : EVec d → EVec d := fun x=>R•x
  have hf : Measurable f := by unfold f;fun_prop
  let S := f⁻¹' (T∩closedBall 0 R)
  have hS : MeasurableSet S := hf (hT.inter measurableSet_closedBall)
  have hSub : S ⊆ closedBall 0 1 := by
    intro x hx
    have hh : ‖R•x‖ ≤ R := by simpa [mem_closedBall,dist_zero_right,f] using hx.2
    rw [norm_smul,Real.norm_of_nonneg hR.le] at hh
    exact mem_closedBall.mpr (by rw [dist_zero_right];exact (mul_le_mul_iff_right₀ hR).mp (hh.trans_eq (mul_one R).symm))
  have hvol : volume S=ENNReal.ofReal ((R^d)⁻¹)*volume (T∩closedBall 0 R) := by
    have hh := congrArg (fun μ:Measure (EVec d)=>μ (T∩closedBall 0 R))
      (Measure.map_addHaar_smul (volume:Measure (EVec d)) hR.ne')
    rw [Measure.map_apply (by fun_prop) (hT.inter measurableSet_closedBall),
      smul_apply,smul_eq_mul] at hh
    simpa [S,f,finrank_euclideanSpace_fin,abs_of_nonneg (show 0 ≤ (R^d)⁻¹ by positivity)] using hh
  rw [smul_apply,smul_eq_mul,Measure.restrict_apply hT,
    ENNReal.ofReal_mul (gaussianFloor_pos d).le, mul_assoc,←hvol]
  refine (stdGaussian_local_lower d S hS hSub).trans ?_
  unfold frequencyGaussian
  rw [Measure.map_apply hf hT]
  exact measure_mono (Set.preimage_mono inter_subset_left)

theorem frequencyGaussian_char (d:ℕ)(R:ℝ)(t:EVec d) :
    charFun (frequencyGaussian d R) t = Complex.exp (-(R^2*‖t‖^2)/2) := by
  unfold frequencyGaussian
  rw [charFun_apply,integral_map (by fun_prop) (by fun_prop)]
  have he : (fun x:EVec d=>Complex.exp (⟪R•x,t⟫ *Complex.I)) =
      (fun x:EVec d=>Complex.exp (⟪x,R•t⟫ *Complex.I)) := by
    funext x
    rw [real_inner_smul_left,real_inner_smul_right]
  rw [he,←charFun_apply,charFun_stdGaussian,norm_smul]
  push_cast
  rw [mul_pow,←Complex.ofReal_pow,Real.norm_eq_abs,sq_abs,Complex.ofReal_pow]

theorem frequencyGaussian_inverseKernel (d:ℕ)(R:ℝ)(z:EVec d) :
    inverseKernel (frequencyGaussian d R) (fun _=>1) z =
      Real.exp (-(R^2*(2*Real.pi)^2*‖z‖^2)/2) := by
  unfold inverseKernel phase
  simp only [one_mul]
  have hEq : (fun ξ:EVec d => (Complex.exp (⟪z,-(2*Real.pi)•ξ⟫ *Complex.I)).re) =
      (fun ξ:EVec d => (Complex.exp (⟪ξ,-(2*Real.pi)•z⟫ *Complex.I)).re) := by
    funext ξ
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm ξ z]
  rw [hEq]
  change (∫ ξ, RCLike.re (Complex.exp (⟪ξ,-(2*Real.pi)•z⟫ *Complex.I)) ∂frequencyGaussian d R) = _
  rw [integral_re (by
    apply (integrable_const (1:ℝ)).mono (by fun_prop)
    exact Filter.Eventually.of_forall fun x=>by
      rw [Complex.norm_exp_ofReal_mul_I];norm_num),←charFun_apply,frequencyGaussian_char]
  have hnorm : ‖(-(2*Real.pi))•z‖^2=(2*Real.pi)^2*‖z‖^2 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,neg_sq]
  have hcast : (-((R:ℂ)^2*(‖(-(2*Real.pi))•z‖:ℂ)^2)/2) =
      Complex.ofReal (-(R^2*‖(-(2*Real.pi))•z‖^2)/2) := by push_cast;ring
  rw [hcast,←Complex.ofReal_exp]
  change Real.exp (-(R^2*‖(-(2*Real.pi))•z‖^2)/2)=_
  rw [hnorm]
  congr 1
  ring

end
end R543.Actual
