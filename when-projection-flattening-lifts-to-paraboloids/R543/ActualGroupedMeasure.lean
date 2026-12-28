module

public import R543.ActualPositiveFrequency
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

instance finiteMeasurePower {G:Type*}[AddCommGroup G][MeasurableSpace G][MeasurableAdd₂ G]
    (μ:Measure G)[IsFiniteMeasure μ](n:ℕ):IsFiniteMeasure (measurePower μ n) := by
  induction n with
  | zero => unfold measurePower;infer_instance
  | succ n ih => letI:=ih;unfold measurePower;infer_instance

theorem measureConv_mono {G:Type*}[AddCommGroup G][MeasurableSpace G][MeasurableAdd₂ G]
    {μ ν ρ τ:Measure G}[IsFiniteMeasure ν][IsFiniteMeasure τ]
    (h:μ ≤ ρ)(h':ν ≤ τ):μ∗ν ≤ ρ∗τ := by
  change (μ.prod ν).map (fun p:G×G=>p.1+p.2) ≤ (ρ.prod τ).map _
  apply Measure.map_mono _ (by fun_prop)
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.prod_apply hS,Measure.prod_apply hS]
  exact lintegral_mono' h (fun x=>h' _)

theorem measurePower_mono {G:Type*}[AddCommGroup G][MeasurableSpace G][MeasurableAdd₂ G]
    {μ ρ:Measure G}[IsFiniteMeasure μ][IsFiniteMeasure ρ](h:μ ≤ ρ)(n:ℕ):
    measurePower μ n ≤ measurePower ρ n := by
  induction n with
  | zero => rfl
  | succ n ih => exact measureConv_mono ih h

theorem fourierMeasure_finitePower {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ](n:ℕ)(ξ:EVec d):
    fourierMeasure (measurePower μ n) ξ=(fourierMeasure μ ξ)^n := by
  induction n with
  | zero => simp [measurePower,fourierMeasure,charFun_dirac]
  | succ n ih =>
    simp only [measurePower,fourierMeasure,charFun_conv] at *
    rw [ih,pow_succ]

theorem measurePower_mul {G:Type*}[AddCommGroup G][MeasurableSpace G][MeasurableAdd₂ G]
    (μ:Measure G)[IsFiniteMeasure μ](b n:ℕ):
    measurePower (measurePower μ b) n=measurePower μ (b*n) := by
  have hadd (a b:ℕ):measurePower μ (a+b)=measurePower μ a∗measurePower μ b := by
    induction b with
    | zero => simp [measurePower]
    | succ b ih =>
      rw [Nat.add_succ,measurePower,ih,measurePower,Measure.conv_assoc]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [measurePower,ih,Nat.mul_succ,hadd]

theorem fourierPhase_integrable {d:ℕ}(ξ:EVec d)(μ:Measure (EVec d))[IsFiniteMeasure μ]:
    Integrable (fun x:EVec d=>Complex.exp (⟪x,-(2*Real.pi)•ξ⟫*Complex.I)) μ := by
  apply (integrable_const (1:ℝ)).mono (by fun_prop)
  exact Filter.Eventually.of_forall fun x=>by rw [Complex.norm_exp_ofReal_mul_I,norm_one]

theorem fourierMeasure_add {d:ℕ}(μ ν:Measure (EVec d))[IsFiniteMeasure μ][IsFiniteMeasure ν](ξ:EVec d):
    fourierMeasure (μ+ν) ξ=fourierMeasure μ ξ+fourierMeasure ν ξ := by
  simp only [fourierMeasure,charFun_apply]
  exact integral_add_measure (fourierPhase_integrable ξ μ) (fourierPhase_integrable ξ ν)

theorem fourierMeasure_smul {d:ℕ}(μ:Measure (EVec d))(c:ℝ≥0∞)(ξ:EVec d):
    fourierMeasure (c•μ) ξ=(c.toReal:ℂ)*fourierMeasure μ ξ := by
  simp only [fourierMeasure,charFun_apply]
  rw [integral_smul_measure]
  rfl

theorem fourierMoment_integrable {d:ℕ}(ω μ:Measure (EVec d))[IsFiniteMeasure ω][IsFiniteMeasure μ](n:ℕ):
    Integrable (fun ξ=>‖fourierMeasure μ ξ‖^n) ω := by
  have hm:Measurable (fourierMeasure μ):=measurable_charFun.comp (by fun_prop)
  apply (integrable_const (μ.real univ^n)).mono ((hm.norm.pow_const _).aestronglyMeasurable)
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le _) n

theorem finite_measure_mass_real_le_one {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ]
    (h:μ univ ≤ 1): μ.real univ ≤ 1 := by
  unfold Measure.real
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using h)

theorem positiveFourierMoment_mono {d:ℕ}{R:ℝ}(hR:0<R)
    (μ ν:Measure (EVec d))[IsFiniteMeasure μ][IsFiniteMeasure ν](h:μ ≤ ν)(n:ℕ):
    (∫ξ,‖fourierMeasure μ ξ‖^(2*n) ∂positiveFrequency d R) ≤
    ∫ξ,‖fourierMeasure ν ξ‖^(2*n) ∂positiveFrequency d R := by
  letI :=positiveFrequency_finite (d:=d) hR
  have hh:=weighted_fourier_energy_mono (positiveFrequency d R) (fun _=>1) (integrable_const _)
    (positiveFrequency_kernel_nonneg d R) (measurePower μ n) (measurePower ν n) (measurePower_mono h n)
  unfold weightedFourierEnergy at hh
  simpa only [one_mul,fourierMeasure_finitePower,norm_pow,←pow_mul,mul_comm n 2] using hh

/-- A direct high/low Fourier split after the actual positive measure split.
This avoids an unnecessary expansion of the physical convolution words. -/
theorem actual_group_split {d:ℕ}(ω μ G E:Measure (EVec d))
    [IsFiniteMeasure ω][IsFiniteMeasure μ][IsFiniteMeasure G][IsFiniteMeasure E]
    (hs:μ=G+E)(hm:μ univ≤1){h M:ℕ}(hord:h≤M)(e:ℝ)(he:0≤e)(heM:E.real univ≤e):
    (∫ξ,‖fourierMeasure μ ξ‖^(2*M) ∂ω) ≤
      (2:ℝ)^(2*M)*((∫ξ,‖fourierMeasure G ξ‖^(2*h) ∂ω)+ω.real univ*e^(2*M)) := by
  have hG:G ≤ μ:=by rw [hs];exact le_add_of_nonneg_right bot_le
  have hGE:G.real univ≤1:=finite_measure_mass_real_le_one G ((hG _).trans hm)
  have hPoint (ξ:EVec d):‖fourierMeasure μ ξ‖^(2*M) ≤
      (2:ℝ)^(2*M)*(‖fourierMeasure G ξ‖^(2*h)+e^(2*M)) := by
    let A:=‖fourierMeasure G ξ‖
    let B:=‖fourierMeasure E ξ‖
    have hA:0≤A:=norm_nonneg _
    have hB:0≤B:=norm_nonneg _
    have hA1:A≤1:=(norm_charFun_le _).trans hGE
    have hBe:B≤e:=(norm_charFun_le _).trans heM
    have hμ:‖fourierMeasure μ ξ‖ ≤ A+B :=by rw [hs,fourierMeasure_add];exact norm_add_le _ _
    have hmax:A+B≤2*max A B:=by linarith [le_max_left A B,le_max_right A B]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hμ.trans hmax) _).trans ?_
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases le_total A B with H|H
    · rw [max_eq_right H]
      exact (pow_le_pow_left₀ hB hBe _).trans (le_add_of_nonneg_left (by positivity))
    · rw [max_eq_left H]
      have he:2*M=2*h+(2*M-2*h):=by omega
      have hPow:A^(2*M)≤A^(2*h) :=by
        rw [he,pow_add]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hA hA1)
      exact hPow.trans (le_add_of_nonneg_right (by positivity))
  calc
    _ ≤ ∫ ξ,(2:ℝ)^(2*M)*(‖fourierMeasure G ξ‖^(2*h)+e^(2*M)) ∂ω := by
      apply integral_mono (fourierMoment_integrable ω μ _)
        (((fourierMoment_integrable ω G _).add (integrable_const _)).const_mul _)
      exact hPoint
    _ = _ := by
      rw [integral_const_mul,integral_add (fourierMoment_integrable ω G _) (integrable_const _),
        integral_const,smul_eq_mul]

end
end R543.Actual
