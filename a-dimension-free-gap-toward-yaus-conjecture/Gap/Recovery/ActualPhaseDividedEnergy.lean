module
public import Gap.Recovery.ActualPhaseDividedDifference
public import Gap.Geometry.GraphContractions
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint InnerProductSpace Moving Selection
open scoped ContDiff Topology InnerProductSpace
set_option maxHeartbeats 2000000

/-- A globally bounded second jet for the fixed transition, and a
value bound which retains the actual support of the original markers. -/
theorem phase_ramp_divided_bounds :
    ∃ D E : ℝ,0≤D ∧ 0≤E ∧
      (∀ x,|deriv (risingCutoff (1/3) (2/3)) x|≤D) ∧
      (∀ x,|deriv (deriv (risingCutoff (1/3) (2/3))) x|≤E) ∧
      (∀ u v,0≤u→0≤v→
        |phaseDividedDifference (risingCutoff (1/3) (2/3)) u v|≤4*D*(u+v)) := by
  obtain ⟨D,hD,hDb⟩ := risingCutoff_deriv_bound (show (1/3:ℝ)<2/3 by norm_num)
  have hχ := risingCutoff_smooth (1/3) (2/3)
  have hχ' : ContDiff ℝ ∞ (deriv (risingCutoff (1/3) (2/3))) :=
    (show ContDiff ℝ ((∞:ℕ∞ω)+1) _ by simpa using hχ).deriv'
  have hχ'' : Continuous (deriv (deriv (risingCutoff (1/3) (2/3)))) :=
    ((show ContDiff ℝ ((∞:ℕ∞ω)+1) _ by simpa using hχ').deriv').continuous
  obtain ⟨E,hE,hEb⟩ := exists_abs_bound_of_compact_support hχ''
    (risingCutoff_deriv_compact (show (1/3:ℝ)<2/3 by norm_num)).deriv
  refine ⟨D,E,hD,hE,hDb,hEb,?_⟩
  intro u v hu hv
  by_cases hl : u+v≤1/4
  · have hz (y : ℝ) (hy : y≤1/4) : deriv (risingCutoff (1/3) (2/3)) y=0 := by
      have h : risingCutoff (1/3) (2/3) =ᶠ[𝓝 y] fun _ => (0:ℝ) :=
        (show ∀ᶠ z in 𝓝 y,z∈Iio (1/3:ℝ) from Iio_mem_nhds (by linarith only [hy])).mono
          fun z hz => risingCutoff_zero (by norm_num) hz.le
      rw [h.deriv_eq,deriv_const]
    rw [phase_divided_difference_slope,phaseCutoffSlope_of_upper_level hz (by linarith only [hl,hv]) (by linarith only [hl,hu]),abs_zero]
    positivity
  · exact (phase_divided_difference_bound hχ hD hDb u v).trans (by
      have hh : 1≤4*(u+v) := by linarith only [lt_of_not_ge hl]
      nlinarith only [mul_le_mul_of_nonneg_left hh hD])

/-- The physical derivative lies in the actual two-vector span, with
each coefficient bounded by the second derivative of the cutoff.
This preserves arbitrary positive stress forms, rather than replacing
them by the Euclidean norm. -/
theorem phase_divided_gradient_linear {n : ℕ} {χ : ℝ→ℝ}
    (hχ : ContDiff ℝ ∞ χ) {E : ℝ} (hE : 0≤E)
    (hB : ∀ x,|deriv (deriv χ) x|≤E) (u v : ℝ) (du dv : Amb n) :
    ∃ a b : ℝ, |a|≤E ∧ |b|≤E ∧ phaseDividedGradient χ u v du dv=a • du+b • dv := by
  let g (r : ℝ) := deriv (deriv χ) ((1-r)*u+r*v)
  let ν := phaseUnitIntervalMeasure
  have hg : Continuous g := ((show ContDiff ℝ ((∞:ℕ∞ω)+1) (deriv χ) by
    have hh : ContDiff ℝ ∞ (deriv χ) :=
      (show ContDiff ℝ ((∞:ℕ∞ω)+1) χ by simpa using hχ).deriv'
    simpa using hh).deriv').continuous.comp (by fun_prop)
  let a r := g r*(1-r)
  let b r := g r*r
  have haC : Continuous a := hg.mul (continuous_const.sub continuous_id)
  have hbC : Continuous b := hg.mul continuous_id
  have ha : ∀ᵐ r ∂ν, ‖a r‖≤E := by
    filter_upwards [(ae_restrict_mem measurableSet_Ioc : ∀ᵐ r ∂ν,r ∈ Ioc (0:ℝ) 1)] with r hr
    rw [Real.norm_eq_abs,show a r=g r*(1-r) by rfl,abs_mul,abs_of_nonneg (sub_nonneg.mpr hr.2)]
    exact (mul_le_mul_of_nonneg_right (hB _) (sub_nonneg.mpr hr.2)).trans
      (mul_le_of_le_one_right hE (sub_le_self _ hr.1.le))
  have hb : ∀ᵐ r ∂ν, ‖b r‖≤E := by
    filter_upwards [(ae_restrict_mem measurableSet_Ioc : ∀ᵐ r ∂ν,r ∈ Ioc (0:ℝ) 1)] with r hr
    rw [Real.norm_eq_abs,show b r=g r*r by rfl,abs_mul,abs_of_nonneg hr.1.le]
    exact (mul_le_mul_of_nonneg_right (hB _) hr.1.le).trans (mul_le_of_le_one_right hE hr.2)
  have hai : Integrable a ν := Integrable.of_bound haC.aestronglyMeasurable E ha
  have hbi : Integrable b ν := Integrable.of_bound hbC.aestronglyMeasurable E hb
  refine ⟨∫r,a r ∂ν,∫r,b r ∂ν,?_,?_,?_⟩
  · simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const ha
  · simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hb
  unfold phaseDividedGradient
  change (∫ r,g r • ((1-r) • du+r • dv) ∂ν)=_
  have he : (fun r=>g r • ((1-r) • du+r • dv))=(fun r=>a r • du+b r • dv) := by
    funext r
    simp only [smul_add,smul_smul,a,b]
  rw [he,integral_add (hai.smul_const _) (hbi.smul_const _),integral_smul_const,integral_smul_const]

end YauGap.Recovery
