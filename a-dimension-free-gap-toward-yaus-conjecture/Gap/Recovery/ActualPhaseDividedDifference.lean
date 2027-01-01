module
public import Gap.Endpoint.VolumeHOneTimeGraph
public import Gap.Endpoint.PhaseResidualSplit
public import Gap.Recovery.PhysicalRecoveryBoundedChain

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace Interval
set_option maxHeartbeats 3000000
variable {n : ℕ}

def phaseUnitIntervalMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

instance phaseUnitIntervalProbability : IsProbabilityMeasure phaseUnitIntervalMeasure := by
  constructor
  simp [phaseUnitIntervalMeasure,Real.volume_Ioc]

/-- The genuine divided difference is integrated over one real parameter.
No singular reciprocal of the residual F-w is used. -/
def phaseDividedDifference (χ : ℝ→ℝ) (u v : ℝ) : ℝ :=
  ∫ r,deriv χ ((1-r)*u+r*v) ∂phaseUnitIntervalMeasure

def phaseDividedGradient (χ : ℝ→ℝ) (u v : ℝ) (du dv : Amb n) : Amb n :=
  ∫ r,deriv (deriv χ) ((1-r)*u+r*v) • ((1-r) • du+r • dv) ∂phaseUnitIntervalMeasure

theorem phase_divided_difference_slope (χ : ℝ→ℝ) (u v : ℝ) :
    phaseDividedDifference χ u v=phaseCutoffSlope χ u v := by
  unfold phaseDividedDifference phaseCutoffSlope phaseUnitIntervalMeasure
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  apply integral_congr_ae
  exact ae_of_all _ fun r=>congrArg (deriv χ) (by ring)

theorem phase_divided_difference_eq {χ : ℝ→ℝ} (hχ : ContDiff ℝ ∞ χ) (u v : ℝ) :
    χ v-χ u=(v-u)*phaseDividedDifference χ u v := by
  rw [phase_divided_difference_slope]
  exact phaseCutoffSlope_factor hχ u v

theorem phase_divided_difference_bound {χ : ℝ→ℝ} (hχ : ContDiff ℝ ∞ χ)
    {D : ℝ} (hD : 0≤D) (hB : ∀ x,|deriv χ x|≤D) (u v : ℝ) :
    |phaseDividedDifference χ u v|≤D := by
  rw [phase_divided_difference_slope]
  exact phaseCutoffSlope_bounded hB u v

theorem phase_divided_gradient_bound {χ : ℝ→ℝ} {D : ℝ} (hD : 0≤D)
    (hB : ∀ x,|deriv (deriv χ) x|≤D) (u v : ℝ) (du dv : Amb n) :
    ‖phaseDividedGradient χ u v du dv‖≤D*(‖du‖+‖dv‖) := by
  unfold phaseDividedGradient
  have hBound : ∀ᵐ r ∂phaseUnitIntervalMeasure,
      ‖deriv (deriv χ) ((1-r)*u+r*v) • ((1-r) • du+r • dv)‖≤D*(‖du‖+‖dv‖) := by
    filter_upwards [(ae_restrict_mem measurableSet_Ioc : ∀ᵐ r ∂phaseUnitIntervalMeasure,r∈Ioc (0:ℝ) 1)] with r hr
    rw [norm_smul,Real.norm_eq_abs]
    refine mul_le_mul (hB _) ((norm_add_le _ _).trans ?_) (norm_nonneg _) hD
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hr.2),abs_of_nonneg hr.1.le]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hr.1.le))
      (mul_le_of_le_one_left (norm_nonneg _) hr.2)
  simpa using norm_integral_le_of_norm_le_const hBound

/-- Exact weak first jet of the scalar divided difference on the genuine
physical sphere. Uses the already verified closed-round-H¹ integral graph
with the probability measure on [0,1]. -/
theorem volumeHOne_phase_divided_difference {χ : ℝ→ℝ} (hχ : ContDiff ℝ ∞ χ)
    {D E : ℝ} (hD : 0≤D) (hE : 0≤E) (hB : ∀ v,|deriv χ v|≤D)
    (hB' : ∀ v,|deriv (deriv χ) v|≤E)
    {u v : Amb n→ℝ} {du dv : Amb n→Amb n}
    (hu : VolumeHOne u du) (hv : VolumeHOne v dv)
    (hum : Measurable u) (hvm : Measurable v) (hdum : Measurable du) (hdvm : Measurable dv) :
    VolumeHOne (fun x=>phaseDividedDifference χ (u x) (v x))
      (fun x=>phaseDividedGradient χ (u x) (v x) (du x) (dv x)) := by
  let ν := phaseUnitIntervalMeasure
  let μ := round n
  let ζ (z : Amb n×ℝ) := (1-z.2)*u z.1+z.2*v z.1
  let dζ (z : Amb n×ℝ) := (1-z.2) • du z.1+z.2 • dv z.1
  let F z := deriv χ (ζ z)
  let G z := deriv (deriv χ) (ζ z) • dζ z
  have hχ' : ContDiff ℝ ∞ (deriv χ) := (show ContDiff ℝ ((∞:ℕ∞ω)+1) χ by simpa using hχ).deriv'
  have hχ'' : ContDiff ℝ ∞ (deriv (deriv χ)) :=
    (show ContDiff ℝ ((∞:ℕ∞ω)+1) (deriv χ) by simpa using hχ').deriv'
  have hζm : Measurable ζ := ((measurable_const.sub measurable_snd).mul (hum.comp measurable_fst)).add
    (measurable_snd.mul (hvm.comp measurable_fst))
  have hdm : Measurable dζ := ((measurable_const.sub measurable_snd).smul (hdum.comp measurable_fst)).add
    (measurable_snd.smul (hdvm.comp measurable_fst))
  have hFm : Measurable F := hχ'.continuous.measurable.comp hζm
  have hGm : Measurable G := (hχ''.continuous.measurable.comp hζm).smul hdm
  have hF : MemLp F 2 (μ.prod ν) := MemLp.of_bound hFm.aestronglyMeasurable D
    (Eventually.of_forall fun z=>by rw [Real.norm_eq_abs];exact hB _)
  have hdu : MemLp (fun z:Amb n×ℝ=>du z.1) 2 (μ.prod ν) :=
    hu.2.1.comp_measurePreserving measurePreserving_fst
  have hdv : MemLp (fun z:Amb n×ℝ=>dv z.1) 2 (μ.prod ν) :=
    hv.2.1.comp_measurePreserving measurePreserving_fst
  have hG : MemLp G 2 (μ.prod ν) := by
    have hP := (hdu.norm.add hdv.norm).const_mul E
    apply hP.mono' hGm.aestronglyMeasurable
    have htime : ∀ᵐ z : Amb n×ℝ ∂μ.prod ν,z.2∈Ioc (0:ℝ) 1 :=
      measurePreserving_snd.quasiMeasurePreserving.ae
        (ae_restrict_mem measurableSet_Ioc : ∀ᵐ r ∂ν,r∈Ioc (0:ℝ) 1)
    filter_upwards [htime] with z hz
    change ‖deriv (deriv χ) (ζ z) • dζ z‖≤E*(‖du z.1‖+‖dv z.1‖)
    rw [norm_smul,Real.norm_eq_abs]
    refine mul_le_mul (hB' _) ((norm_add_le _ _).trans ?_) (norm_nonneg _) hE
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hz.2),abs_of_nonneg hz.1.le]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hz.1.le))
      (mul_le_of_le_one_left (norm_nonneg _) hz.2)
  have hSlice (r : ℝ) : VolumeHOne (fun x=>F (x,r)) (fun x=>G (x,r)) := by
    have hw := volumeHOne_add (volumeHOne_smul (1-r) hu) (volumeHOne_smul r hv)
    exact volumeHOne_comp_scalar_bounded hw hχ' hB hE hB'
  let q (r : ℝ) := (hSlice r).1.toLp (fun x=>F (x,r))
  let d (r : ℝ) := (hSlice r).2.1.toLp (fun x=>G (x,r))
  have hq : ∀ᵐ r ∂ν,⇑(q r)=ᵐ[μ] fun x=>F (x,r) :=
    Eventually.of_forall fun r=>(hSlice r).1.coeFn_toLp
  have hd : ∀ᵐ r ∂ν,⇑(d r)=ᵐ[μ] fun x=>G (x,r) :=
    Eventually.of_forall fun r=>(hSlice r).2.1.coeFn_toLp
  have hS : ∀ᵐ r ∂ν,VolumeHOne (q r) (d r) := Eventually.of_forall fun r=>
    volumeHOne_congr_ae (hSlice r) ((hSlice r).1.coeFn_toLp).symm ((hSlice r).2.1.coeFn_toLp).symm
  have hO : ∀ᵐ x ∂μ,ν {r : ℝ | (x,r)∈(univ : Set (Amb n×ℝ))}≤ENNReal.ofReal 1 :=
    Eventually.of_forall fun x=>by simp
  exact volumeHOne_overlap_time ν hF hG q d hq hd hS univ MeasurableSet.univ (by norm_num : (0:ℝ)≤1)
    hO (Eventually.of_forall fun _ hx=>False.elim (hx (mem_univ _)))
    (Eventually.of_forall fun _ hx=>False.elim (hx (mem_univ _)))

end YauGap.Recovery
