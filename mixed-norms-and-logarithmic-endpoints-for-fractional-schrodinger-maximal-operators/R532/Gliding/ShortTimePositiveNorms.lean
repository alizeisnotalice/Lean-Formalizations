module
public import R532.Gliding.ShortTimeFiniteAll

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval
noncomputable section
set_option maxHeartbeats 3000000

def shortPositiveDifferenceMaximal (α T:ℝ)(f:GlideSchwartz)(x:ℝ):ℝ≥0∞:=
  ⨆t : {t:ℝ // 0<t ∧ t≤T}, ENNReal.ofReal ‖shortDifferenceObserve α t.val f x‖

def shortPositiveDifferenceInfinityNorm (α T:ℝ)(f:GlideSchwartz):ℝ≥0∞:=
  essSup (shortPositiveDifferenceMaximal α T f) volume

theorem shortPositiveDifferenceInfinity_point {α T t:ℝ}(ht:0<t ∧ t≤T)(f:GlideSchwartz)(x:ℝ):
    ENNReal.ofReal ‖shortDifferenceObserve α t f x‖≤shortPositiveDifferenceInfinityNorm α T f:=by
  let M:=shortPositiveDifferenceInfinityNorm α T f
  have hAE:∀ᵐ y : ℝ ∂volume,ENNReal.ofReal ‖shortDifferenceObserve α t f y‖≤M:=by
    filter_upwards [ENNReal.ae_le_essSup (shortPositiveDifferenceMaximal α T f) (μ:=volume)] with y hy
    exact (le_iSup (fun t:{t:ℝ // 0<t ∧ t≤T}=>ENNReal.ofReal ‖shortDifferenceObserve α t.val f y‖) ⟨t,ht⟩).trans hy
  have hC:Continuous (shortDifferenceObserve α t f):=(glideObserve_continuous α t f).sub f.continuous
  have hClosed:IsClosed {y:ℝ|ENNReal.ofReal ‖shortDifferenceObserve α t f y‖≤M}:=
    isClosed_le (ENNReal.continuous_ofReal.comp hC.norm) continuous_const
  have H:= (hClosed.dense_iff).mp (Measure.dense_of_ae hAE)
  exact show x∈{y:ℝ|ENNReal.ofReal ‖shortDifferenceObserve α t f y‖≤M} by rw [H];exact mem_univ _

def shortPositiveDifferenceFiniteNorm (α T b:ℝ)(f:GlideSchwartz):ℝ≥0∞:=
  (∫⁻ x,shortPositiveDifferenceMaximal α T f x^b)^(1/b)

theorem shortPositiveAvgObserve_le_maximal {α A:ℝ}(hA:0<A)(f:GlideSchwartz)(x:ℝ):
    ‖shortAvgObserve α A f x‖ₑ≤shortPositiveDifferenceMaximal α (A^(-α)) f x:=by
  unfold shortAvgObserve
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  let M:=shortPositiveDifferenceMaximal α (A^(-α)) f x
  have H:∀u:ℝ,‖(shortTimeBump u:ℂ)*shortDifferenceObserve α (A^(-α)*u) f x‖ₑ≤ENNReal.ofReal (shortTimeBump u)*M:=by
    intro u
    rw [eNorm_mul,←ofReal_norm ((shortTimeBump u:ℝ):ℂ),Complex.norm_real,Real.norm_of_nonneg (shortTimeBump_nonneg u)]
    by_cases h:u∈Icc (1/2:ℝ) 1
    · have hu: |A^(-α)*u| ≤A^(-α):=by
        rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hA.le _),abs_of_nonneg (by linarith [h.1])]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hA.le _) h.2
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold M shortPositiveDifferenceMaximal
      rw [←ofReal_norm]
      exact le_iSup (fun t:{t:ℝ // 0<t ∧ t≤A^(-α)}=>ENNReal.ofReal ‖shortDifferenceObserve α t.val f x‖) ⟨A^(-α)*u,mul_pos (Real.rpow_pos_of_pos hA _) (by linarith [h.1]), (le_abs_self _).trans hu⟩
    · rw [shortTimeBump_zero h,ENNReal.ofReal_zero,zero_mul,zero_mul]
  refine (lintegral_mono H).trans_eq ?_
  have hW:Measurable (fun u:ℝ=>ENNReal.ofReal (shortTimeBump u)):=ENNReal.continuous_ofReal.measurable.comp shortTimeBump_smooth.continuous.measurable
  rw [lintegral_mul_const _ hW,
    ←ofReal_integral_eq_lintegral_ofReal shortTimeBump_integrable (ae_of_all _ shortTimeBump_nonneg),shortTimeBump_mass,ENNReal.ofReal_one,one_mul]


end
end R532
