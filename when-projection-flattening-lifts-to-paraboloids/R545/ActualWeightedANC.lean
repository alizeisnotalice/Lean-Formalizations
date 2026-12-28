module
public import R545.ActualLocalPerturbation
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

def exponentialWeight {d:ℕ}(z x:EVec d):ℝ≥0∞:=ENNReal.ofReal (Real.exp (-dist x z))
def exponentialLocal {d:ℕ}(μ:Measure (EVec d)) (z:EVec d):Measure (EVec d):=
  μ.withDensity (exponentialWeight z)

theorem exponentialWeight_measurable {d:ℕ}(z:EVec d):Measurable (exponentialWeight z):=by
  unfold exponentialWeight;fun_prop

theorem exponentialWeight_pos {d:ℕ}(z x:EVec d):0 < exponentialWeight z x:=by
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

theorem exponentialWeight_le_one {d:ℕ}(z x:EVec d):exponentialWeight z x ≤ 1:=by
  unfold exponentialWeight
  simpa using ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr dist_nonneg))

theorem exponentialLocal_ball_upper {d:ℕ}(μ:Measure (EVec d)) (z x:EVec d) (r:ℝ)
    (S:Set (EVec d)) (hS:MeasurableSet S) (hSub:S⊆ball x r):
    exponentialLocal μ z S ≤ ENNReal.ofReal (Real.exp (r-dist x z))*μ S:=by
  rw[exponentialLocal,withDensity_apply _ hS]
  calc
    _  ≤  ∫⁻_ : EVec d,ENNReal.ofReal (Real.exp (r-dist x z)) ∂μ.restrict S:=by
      apply lintegral_mono_ae
      filter_upwards[ae_restrict_mem hS] with y hy
      unfold exponentialWeight
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have h:=dist_triangle x y z
      have hh:dist x y < r:=by rw[dist_comm];exact hSub hy
      linarith
    _ = _:=by simp [Measure.restrict_apply MeasurableSet.univ]

theorem exponentialLocal_ball_lower {d:ℕ}(μ:Measure (EVec d)) (z x:EVec d) (r:ℝ):
    μ (ball x r) ≤ ENNReal.ofReal (Real.exp (r+dist x z))*exponentialLocal μ z (ball x r):=by
  rw[exponentialLocal,withDensity_apply _ measurableSet_ball,
    ←lintegral_const_mul _ (exponentialWeight_measurable z)]
  calc
    _ = ∫⁻_ : EVec d,1 ∂μ.restrict (ball x r):=by simp [Measure.restrict_apply MeasurableSet.univ]
    _  ≤  _:=by
      apply lintegral_mono_ae
      filter_upwards[ae_restrict_mem measurableSet_ball] with y hy
      rw[exponentialWeight,←ENNReal.ofReal_mul (Real.exp_nonneg _),←Real.exp_add]
      have h:=dist_triangle y x z
      have hh:dist y x < r:=hy
      simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by linarith : 0  ≤  r+dist x z+-dist y z))

/-- Genuine exponential localization on the whole input space preserves
an enlarged-ball ANC with a uniform multiplicative modulus. -/
theorem actual_exponential_ANC {d:ℕ}(μ:Measure (EVec d)) (z:EVec d)
    {c r₀:ℝ}(hc:0 ≤ c) (φ:ℝ → ℝ) (hANC:wideEuclideanANC μ c r₀ φ):
    wideEuclideanANC (exponentialLocal μ z) c r₀
      (fun t=>Real.exp ((1+c)*r₀)*max 0 (φ t)):=by
  intro x r hr hr₀ t ht ht1 e he a
  let S:=ball x r∩euclideanSlab e a (t*r)
  have hS:MeasurableSet S:=measurableSet_ball.inter (euclideanSlab_measurable _ _ _)
  have h1:=exponentialLocal_ball_upper μ z x r S hS inter_subset_left
  have h2:=hANC x r hr hr₀ t ht ht1 e he a
  have h3:=exponentialLocal_ball_lower μ z x (c*r)
  let A:=ENNReal.ofReal (Real.exp (r-dist x z))
  let B:=ENNReal.ofReal (Real.exp (c*r+dist x z))
  let P:=ENNReal.ofReal (φ t)
  change exponentialLocal μ z S ≤ _
  calc
    _  ≤  A*μ S:=h1
    _  ≤  A*(P*μ (ball x (c*r))):=mul_le_mul_right h2 _
    _  ≤  A*(P*(B*exponentialLocal μ z (ball x (c*r)))):=
      mul_le_mul_right (mul_le_mul_right h3 _) _
    _ = (A*B*P)*exponentialLocal μ z (ball x (c*r)):=by ac_rfl
    _  ≤  _:=by
      apply mul_le_mul_left
      have hAB:A*B=ENNReal.ofReal (Real.exp ((1+c)*r)):=by
        dsimp[A,B];rw[←ENNReal.ofReal_mul (Real.exp_nonneg _),←Real.exp_add]
        congr 2;ring
      rw[hAB,←ENNReal.ofReal_mul (Real.exp_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      change Real.exp ((1+c)*r)*φ t ≤ Real.exp ((1+c)*r₀)*max 0 (φ t)
      by_cases hφ:0 ≤ φ t
      · rw[max_eq_right hφ]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr₀ (by linarith))) hφ
      · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (le_of_not_ge hφ)).trans (by positivity)

end
end R545.Actual
