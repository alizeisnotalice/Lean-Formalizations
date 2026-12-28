module
public import R545.ActualSharpCompactDensity
public import R545.ActualFullSecondMomentInterface
public import R545.ActualPositiveDensityL2

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

theorem sharpUnnormalizedLaw_density (d:ℕ):
    sharpUnnormalizedLaw d=volume.withDensity (sharpDensityENN (d:=d)):=by
  apply Measure.ext
  intro S hS
  rw[sharpUnnormalizedLaw,Measure.sum_apply _ hS,withDensity_apply _ hS]
  unfold sharpDensityENN
  have hMeas(n:ℕ):Measurable (fun x:EVec d=>ENNReal.ofReal (sharpOuterWeight n)*sharpDensityAtom n x):=
    measurable_const.mul (sharpDensityAtom_measurable n)
  rw[lintegral_tsum (fun n=>(hMeas n).aemeasurable)]
  apply tsum_congr
  intro n
  have hI:Measurable ((closedBall (0:EVec d) (sharpRadius n)).indicator (fun _=>(1:ℝ≥0∞))):=
    measurable_const.indicator measurableSet_closedBall
  rw[actualUniformBall,smul_apply,smul_eq_mul,smul_apply,smul_eq_mul,Measure.restrict_apply hS,
    lintegral_const_mul'' _ (sharpDensityAtom_measurable n).aemeasurable]
  unfold sharpDensityAtom
  rw[lintegral_const_mul'' _ hI.aemeasurable,
    lintegral_indicator measurableSet_closedBall,setLIntegral_const,one_mul,
    Measure.restrict_apply measurableSet_closedBall]
  rw[inter_comm]
  dsimp[sharpBallWeight]
  rw[ENNReal.ofReal_mul (by unfold sharpOuterWeight;positivity)]
  ac_rfl

def sharpNormalizedDensityENN (d:ℕ)(x:EVec d):ℝ≥0∞:=
  (ENNReal.ofReal (sharpTotalWeight d))⁻¹*sharpDensityENN x
def sharpNormalizedDensity (d:ℕ)(x:EVec d):ℝ:=(sharpNormalizedDensityENN d x).toReal

theorem sharpCompactLaw_densityENN (d:ℕ):
    sharpCompactLaw d=volume.withDensity (sharpNormalizedDensityENN d):=by
  rw[sharpCompactLaw,sharpUnnormalizedLaw_density,←withDensity_smul _ sharpDensityENN_measurable]
  rfl

theorem sharpNormalizedDensityENN_measurable (d:ℕ):Measurable (sharpNormalizedDensityENN d):=
  measurable_const.mul sharpDensityENN_measurable
theorem sharpNormalizedDensity_measurable (d:ℕ):Measurable (sharpNormalizedDensity d):=
  (sharpNormalizedDensityENN_measurable d).ennreal_toReal

theorem sharpNormalizedDensityENN_integral (d:ℕ):
    ∫⁻x,sharpNormalizedDensityENN d x=1:=by
  have H:= (sharpCompactLaw_probability d).measure_univ
  rw[sharpCompactLaw_densityENN,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at H
  exact H

theorem sharpNormalizedDensityENN_ae_finite (d:ℕ):
    ∀ᵐx∂(volume:Measure (EVec d)),sharpNormalizedDensityENN d x≠∞:=
  (ae_lt_top' (sharpNormalizedDensityENN_measurable d).aemeasurable
    (by rw[sharpNormalizedDensityENN_integral];exact ENNReal.one_ne_top)).mono fun _ h=>h.ne

theorem sharpCompactLaw_realDensity (d:ℕ):
    sharpCompactLaw d=actualPositiveDensity (sharpNormalizedDensity d):=by
  rw[sharpCompactLaw_densityENN,actualPositiveDensity]
  apply withDensity_congr_ae
  filter_upwards[sharpNormalizedDensityENN_ae_finite d] with x hx
  rw[sharpNormalizedDensity,ENNReal.ofReal_toReal hx]

theorem sharpNormalizedDensity_integrable (d:ℕ):Integrable (sharpNormalizedDensity d):=by
  refine ⟨(sharpNormalizedDensity_measurable d).aestronglyMeasurable,?_⟩
  rw[hasFiniteIntegral_iff_norm]
  have H:(fun x:EVec d=>ENNReal.ofReal ‖sharpNormalizedDensity d x‖)=ᵐ[volume]
      sharpNormalizedDensityENN d:=by
    filter_upwards[sharpNormalizedDensityENN_ae_finite d] with x hx
    rw[sharpNormalizedDensity,Real.norm_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hx]
  rw[lintegral_congr_ae H,sharpNormalizedDensityENN_integral]
  exact ENNReal.one_lt_top

theorem sharpNormalizedDensity_square_integrable {d:ℕ}(hd:0 < d):
    Integrable (fun x=>sharpNormalizedDensity d x^2):=by
  refine ⟨((sharpNormalizedDensity_measurable d).pow_const _).aestronglyMeasurable,?_⟩
  rw[hasFiniteIntegral_iff_norm]
  have H:(fun x:EVec d=>ENNReal.ofReal ‖sharpNormalizedDensity d x^2‖)=ᵐ[volume]
      (fun x=> (sharpNormalizedDensityENN d x)^2):=by
    filter_upwards[sharpNormalizedDensityENN_ae_finite d] with x hx
    rw[Real.norm_of_nonneg (sq_nonneg _),sharpNormalizedDensity,ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx]
  rw[lintegral_congr_ae H]
  unfold sharpNormalizedDensityENN
  simp_rw[mul_pow]
  rw[lintegral_const_mul'' _ (sharpDensityENN_measurable.pow_const _).aemeasurable]
  apply ENNReal.mul_lt_top
  · exact ENNReal.pow_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (sharpTotalWeight_pos d)))
  · exact (sharpDensityENN_square_finite hd).trans_lt ENNReal.ofReal_lt_top

/-- Genuine compact L² density, and actual base all-frequency local
second-moment uniformly bounded. Its small-ball mass is retained at each
super-geometric scale, ready for the anisotropic positive Fourier test. -/
theorem actual_sharp_compact_base {d:ℕ}(hd:0 < d):
    IsProbabilityMeasure (sharpCompactLaw d) ∧ sharpCompactLaw d (closedBall 0 1)ᶜ=0 ∧
      sharpCompactLaw d=actualPositiveDensity (sharpNormalizedDensity d) ∧
      MemLp (sharpNormalizedDensity d) 2 volume ∧
      fullProjectionSecondMoment (sharpCompactLaw d) ∧
      ∀n,ENNReal.ofReal (sharpBallWeight d n/sharpTotalWeight d)≤ sharpCompactLaw d (closedBall 0 (sharpRadius n)):=by
  have hI:=sharpNormalizedDensity_integrable d
  have h2:=sharpNormalizedDensity_square_integrable hd
  have hM:MemLp (sharpNormalizedDensity d) 2 volume:=by
    rw[←integrable_norm_rpow_iff (sharpNormalizedDensity_measurable d).aestronglyMeasurable (by norm_num) (by simp)]
    simpa only[ENNReal.toReal_ofNat,Real.rpow_two,sq_abs,Real.norm_eq_abs] using h2
  refine ⟨sharpCompactLaw_probability d,sharpCompactLaw_supported d,sharpCompactLaw_realDensity d,hM,?_,sharpCompactLaw_ball_mass d⟩
  intro η hη
  let C:ℝ:=actualGaussianPairConstant d/gaussianFloor d*(∫x,sharpNormalizedDensity d x^2)
  have hC:0 ≤ C:=by dsimp[C];have h1:=actualGaussianPairConstant_pos d;have h2:=gaussianFloor_pos d;have h3:0 ≤ ∫x,sharpNormalizedDensity d x^2:=integral_nonneg fun x=>sq_nonneg (sharpNormalizedDensity d x);positivity
  refine ⟨C,hC,fun R hR=>?_⟩
  rw[sharpCompactLaw_realDensity d]
  have H:=actual_positive_density_localL2 (sharpNormalizedDensity d) (sharpNormalizedDensity_measurable d)
    (fun _=>ENNReal.toReal_nonneg) hI h2 (show 0 < R by linarith)
  exact H.trans (by simpa using mul_le_mul_of_nonneg_left (Real.one_le_rpow hR hη.le) hC)

end
end R545.Actual
