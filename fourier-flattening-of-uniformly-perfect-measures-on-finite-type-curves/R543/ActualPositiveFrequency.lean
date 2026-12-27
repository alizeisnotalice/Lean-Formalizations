module

public import R543.ActualANCTranslation

@[expose] public section

namespace R543.Actual
open MeasureTheory Set Metric R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000

def freqBall (d:ℕ)(R:ℝ):Measure (EVec d) :=
  volume.restrict (ball 0 (2*R))

instance freqBall_finite (d:ℕ)(R:ℝ):IsFiniteMeasure (freqBall d R) :=
  ⟨by unfold freqBall;rw [Measure.restrict_apply MeasurableSet.univ,univ_inter];exact measure_ball_lt_top⟩

def freqMass (d:ℕ)(R:ℝ):ℝ≥0∞ := volume (ball (0:EVec d) R)

theorem freqMass_pos (d:ℕ){R:ℝ}(hR:0 < R):0 < freqMass d R := measure_ball_pos _ _ hR

theorem freqMass_ne_top (d:ℕ)(R:ℝ):freqMass d R≠∞ := measure_ball_lt_top.ne

def rawDifference (d:ℕ)(R:ℝ):Measure (EVec d) :=
  Measure.map (fun p:EVec d×EVec d=>p.1-p.2) ((freqBall d R).prod (freqBall d R))

def positiveFrequency (d:ℕ)(R:ℝ):Measure (EVec d) :=
  (freqMass d R)⁻¹ • rawDifference d R

instance rawDifference_finite (d:ℕ)(R:ℝ):IsFiniteMeasure (rawDifference d R) :=
  inferInstanceAs (IsFiniteMeasure (Measure.map (fun p:EVec d×EVec d=>p.1-p.2) ((freqBall d R).prod (freqBall d R))))

theorem positiveFrequency_finite {d:ℕ}{R:ℝ}(hR:0 < R):IsFiniteMeasure (positiveFrequency d R) :=
  (rawDifference d R).smul_finite (ENNReal.inv_ne_top.mpr (freqMass_pos d hR).ne')

theorem rawDifference_apply (d:ℕ)(R:ℝ)(S:Set (EVec d))(hS:MeasurableSet S) :
    rawDifference d R S =
      ∫⁻x in ball 0 (2*R),volume (((fun y:EVec d=>x-y)⁻¹' S)∩ball 0 (2*R)) := by
  unfold rawDifference
  rw [Measure.map_apply (by fun_prop) hS,Measure.prod_apply (measurable_sub hS)]
  apply lintegral_congr
  intro x
  change (freqBall d R) ((fun y:EVec d=>x-y)⁻¹' S)=_
  exact Measure.restrict_apply (show MeasurableSet ((fun y:EVec d=>x-y)⁻¹' S) from (show Measurable (fun y:EVec d=>x-y) from by fun_prop) hS)

theorem volume_sub_left_preimage {d:ℕ}(x:EVec d)(S:Set (EVec d))(hS:MeasurableSet S):
    volume ((fun y:EVec d=>x-y)⁻¹' S)=volume S := by
  have hh := (Measure.measurePreserving_sub_left (volume:Measure (EVec d)) x).map_eq
  exact (Measure.map_apply (show Measurable (fun y:EVec d=>x-y) by fun_prop) hS).symm.trans (congrArg (fun ν:Measure (EVec d)=>ν S) hh)

theorem rawDifference_lower (d:ℕ){R:ℝ}(hR:0 < R):
    freqMass d R • (volume:Measure (EVec d)).restrict (closedBall 0 R)  ≤  rawDifference d R := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [rawDifference_apply d R S hS,smul_apply,smul_eq_mul,Measure.restrict_apply hS]
  have hlocal : ∀x∈ball (0:EVec d) R,volume (S∩closedBall 0 R) ≤ 
        volume (((fun y:EVec d=>x-y)⁻¹' S)∩ball 0 (2*R)) := by
    intro x hx
    rw [←volume_sub_left_preimage x (S∩closedBall 0 R) (hS.inter measurableSet_closedBall)]
    apply measure_mono
    intro y hy
    refine ⟨hy.1,?_⟩
    have hxy : ‖x-y‖ ≤ R := by simpa [mem_closedBall,dist_zero_right] using hy.2
    have hx':‖x‖ < R:=by simpa [mem_ball,dist_zero_right] using hx
    have hb := norm_sub_le x (x-y)
    rw [show x-(x-y)=y by abel] at hb
    exact mem_ball.mpr (by rw [dist_zero_right];linarith)
  calc
    _ = ∫⁻ x:EVec d in ball 0 R,volume (S∩closedBall 0 R) := by
      rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,freqMass,mul_comm]
    _  ≤  ∫⁻ x in ball 0 R,volume (((fun y:EVec d=>x-y)⁻¹' S)∩ball 0 (2*R)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hlocal x hx
    _  ≤  _ := lintegral_mono' (Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl) le_rfl

theorem rawDifference_upper (d:ℕ){R:ℝ}(hR:0 < R):
    rawDifference d R  ≤  freqMass d (2*R) • (volume:Measure (EVec d)).restrict (closedBall 0 (4*R)) := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [rawDifference_apply d R S hS,smul_apply,smul_eq_mul,Measure.restrict_apply hS]
  have hlocal : ∀x∈ball (0:EVec d) (2*R),volume (((fun y:EVec d=>x-y)⁻¹' S)∩ball 0 (2*R))  ≤ 
      volume (S∩closedBall 0 (4*R)) := by
    intro x hx
    rw [←volume_sub_left_preimage x (S∩closedBall 0 (4*R)) (hS.inter measurableSet_closedBall)]
    apply measure_mono
    rintro y ⟨hyS,hyB⟩
    have hx':‖x‖ < 2*R:=by simpa [mem_ball,dist_zero_right] using hx
    have hy':‖y‖ < 2*R:=by simpa [mem_ball,dist_zero_right] using hyB
    refine ⟨hyS,?_⟩
    exact mem_closedBall.mpr (by rw [dist_zero_right];linarith [norm_sub_le x y])
  calc
    _  ≤  ∫⁻ x:EVec d in ball 0 (2*R),volume (S∩closedBall 0 (4*R)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hlocal x hx
    _ = _ := by rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,freqMass,mul_comm]

theorem positiveFrequency_lower (d:ℕ){R:ℝ}(hR:0 < R):
    (volume:Measure (EVec d)).restrict (closedBall 0 R) ≤ positiveFrequency d R := by
  apply Measure.le_iff.mpr
  intro S hS
  have hh := Measure.le_iff.mp (rawDifference_lower d hR) S hS
  rw [smul_apply,smul_eq_mul] at hh
  have hm := mul_le_mul_right hh ((freqMass d R)⁻¹)
  rw [←mul_assoc,ENNReal.inv_mul_cancel (freqMass_pos d hR).ne' (freqMass_ne_top d R),one_mul] at hm
  exact hm

theorem positiveFrequency_upper (d:ℕ){R:ℝ}(hR:0 < R):
    positiveFrequency d R  ≤  (2:ℝ≥0∞)^d • (volume:Measure (EVec d)).restrict (closedBall 0 (4*R)) := by
  apply Measure.le_iff.mpr
  intro S hS
  have hh := Measure.le_iff.mp (rawDifference_upper d hR) S hS
  rw [smul_apply,smul_eq_mul] at hh
  have hm := mul_le_mul_right hh ((freqMass d R)⁻¹)
  have he : freqMass d (2*R)=(2:ℝ≥0∞)^d*freqMass d R := by
    unfold freqMass
    rw [Measure.addHaar_ball_mul_of_pos (volume:Measure (EVec d)) 0 (by norm_num : 0 < (2:ℝ)) R,
      finrank_euclideanSpace_fin,ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [he] at hm
  change (freqMass d R)⁻¹ * rawDifference d R S ≤ (2:ℝ≥0∞)^d * ((volume:Measure (EVec d)).restrict (closedBall 0 (4*R))) S
  have hcancel : (freqMass d R)⁻¹*freqMass d R=1 :=
    ENNReal.inv_mul_cancel (freqMass_pos d hR).ne' (freqMass_ne_top d R)
  calc
    _ ≤ (freqMass d R)⁻¹*((2:ℝ≥0∞)^d*freqMass d R*((volume:Measure (EVec d)).restrict (closedBall 0 (4*R))) S) := hm
    _ = (2:ℝ≥0∞)^d*((freqMass d R)⁻¹*freqMass d R)*
      ((volume:Measure (EVec d)).restrict (closedBall 0 (4*R))) S := by ac_rfl
    _ = _ := by rw [hcancel,mul_one]

/-- Exact positive inverse kernel of a difference-frequency law.
No monotonicity of an unweighted Fourier transform is asserted. -/
theorem rawDifference_inverseKernel (d:ℕ)(R:ℝ)(z:EVec d):
    inverseKernel (rawDifference d R) (fun _=>1) z = ‖fourierMeasure (freqBall d R) z‖^2 := by
  unfold inverseKernel rawDifference
  simp only [one_mul]
  rw [integral_map (by fun_prop) (by unfold phase;fun_prop)]
  let t:=-(2*Real.pi)•z
  have hEq : (fun p:EVec d×EVec d=>(phase (p.1-p.2) z).re)=
      (fun p:EVec d×EVec d=>RCLike.re (Complex.exp (⟪p.1,t⟫ *Complex.I)*
        Complex.exp (⟪p.2,-t⟫ *Complex.I))) := by
    funext p
    unfold phase
    have he : ⟪z,-(2*Real.pi)•(p.1-p.2)⟫ = ⟪p.1,t⟫+⟪p.2,-t⟫ := by
      unfold t
      rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,inner_neg_right,
        real_inner_smul_right,real_inner_comm z p.1,real_inner_comm z p.2]
      ring
    rw [he,Complex.ofReal_add,add_mul,Complex.exp_add]
    rfl
  rw [hEq,integral_re (by
    apply (integrable_const (1:ℝ)).mono (by fun_prop)
    exact Filter.Eventually.of_forall fun p=>by
      rw [norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_exp_ofReal_mul_I,one_mul];norm_num)]
  rw [integral_prod_mul (fun p:EVec d=>Complex.exp (⟪p,t⟫ *Complex.I))
    (fun p:EVec d=>Complex.exp (⟪p,-t⟫ *Complex.I)),←charFun_apply,←charFun_apply,charFun_neg,Complex.mul_conj]
  simp only [Complex.normSq_eq_norm_sq,RCLike.re_to_complex,Complex.ofReal_re]
  rfl

theorem positiveFrequency_inverseKernel (d:ℕ)(R:ℝ)(z:EVec d):
    inverseKernel (positiveFrequency d R) (fun _=>1) z =
      ((freqMass d R)⁻¹).toReal*‖fourierMeasure (freqBall d R) z‖^2 := by
  unfold inverseKernel positiveFrequency
  rw [integral_smul_measure,smul_eq_mul]
  exact congrArg (fun x:ℝ=>((freqMass d R)⁻¹).toReal*x) (rawDifference_inverseKernel d R z)

theorem positiveFrequency_kernel_nonneg (d:ℕ)(R:ℝ)(z:EVec d):
    0 ≤ inverseKernel (positiveFrequency d R) (fun _=>1) z := by
  rw [positiveFrequency_inverseKernel]
  positivity

end
end R543.Actual
