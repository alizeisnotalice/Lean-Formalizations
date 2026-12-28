module

public import R543.ActualArcExtension
public import R543.ActualPerturbedProduct

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

theorem separated_of_support_diam {X:Type*}[MetricSpace X][MeasurableSpace X](μ:Measure X)
    {a:ℝ}(ha:0<a)(hDiam:a≤Metric.diam μ.support):
    supportSeparated μ (a/2) :=by
  by_contra! h
  unfold supportSeparated at h
  push_neg at h
  have hD:Metric.diam μ.support≤a/2:=Metric.diam_le_of_forall_dist_le (by positivity)
    (fun x hx y hy=>(h x hx y hy).le)
  linarith

/-- The UP ball power estimate for every radius, with the larger radii
paid only by the probability mass. -/
theorem uniformlyPerfect_ball_all {X:Type*}[MetricSpace X][MeasurableSpace X](μ:Measure X)[IsProbabilityMeasure μ]
    {D β a r₀:ℝ}(ha:0<a)(hr₀:0<r₀)(hcut:2*r₀≤a)
    (hD:1<D)(hβ:0<β)(hβ1:β<1)(hUP:uniformlyPerfect μ D β)(hSep:supportSeparated μ a):
    ∀x:X,∀r>0,μ (ball x r)≤ENNReal.ofReal (β⁻¹*r₀^(-reverseExponent D β)*r^(reverseExponent D β)) :=by
  intro x r hr
  by_cases h:r≤r₀
  · exact uniformlyPerfect_ball_small μ ha hr₀ hcut hD hβ hβ1 hUP hSep x r hr h
  · have hδ:0<reverseExponent D β:=reverseExponent_pos hD hβ hβ1
    have hβi:1≤β⁻¹:=one_le_inv₀ hβ |>.mpr hβ1.le
    have hPow:=Real.rpow_le_rpow hr₀.le (le_of_not_ge h) hδ.le
    have hZ:1≤r₀^(-reverseExponent D β)*r^(reverseExponent D β):=by
      rw [Real.rpow_neg hr₀.le]
      exact (one_le_inv_mul₀ (Real.rpow_pos_of_pos hr₀ _)).mpr hPow
    have hfac:1≤β⁻¹*r₀^(-reverseExponent D β)*r^(reverseExponent D β):=by
      rw [mul_assoc]
      exact one_le_mul_of_one_le_of_one_le hβi hZ
    exact prob_le_one.trans (by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal hfac)

theorem lineWideDecay_weaken (ν:Measure ℝ){c c' r₀ C C' α α':ℝ}
    (hc:c≤c')(hC:0≤C)(hCC:C≤C')(hα:α'≤α)
    (h:lineWideDecay ν c r₀ C α):lineWideDecay ν c' r₀ C' α' :=by
  intro b r hr hrr t ht ht1
  refine (h b r hr hrr t ht ht1).trans ?_
  apply mul_le_mul
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul hCC (Real.rpow_le_rpow_of_exponent_ge ht ht1.le hα)
        (Real.rpow_nonneg ht.le _) (hC.trans hCC))
  · exact measure_mono (ball_subset_ball (mul_le_mul_of_nonneg_right hc hr.le))
  · exact bot_le
  · exact bot_le

theorem arcExtension_ae_bounded {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    (A:Set (EVec d))(v z:EVec d)(hz:z∈A)(hv:‖v‖=1){R:ℝ}(hR:0≤R)
    (hμ:∀ᵐy∂μ,‖y‖≤R):
    ∀ᵐx∂arcExtension μ A v,|x|≤2*R+‖z‖ :=by
  unfold arcExtension
  have hMeas:MeasurableSet {x:ℝ| |x| ≤ 2*R+‖z‖}:=measurableSet_le measurable_abs measurable_const
  rw [ae_map_iff (arcExtension_map_measurable A v).aemeasurable hMeas]
  have hpair:∀ᵐp∂μ.prod uniformSegmentInput,‖p.1‖≤R ∧ |p.2|≤1:=by
    have hm:MeasurableSet {p:EVec d×ℝ|‖p.1‖≤R ∧ |p.2|≤1}:=
      (measurableSet_le (continuous_fst.norm.measurable) measurable_const).inter
        (measurableSet_le (measurable_abs.comp measurable_snd) measurable_const)
    rw [Measure.ae_prod_iff_ae_ae hm]
    filter_upwards [hμ] with y hy
    filter_upwards [uniformSegmentInput_ae] with x hx
    exact ⟨hy,hx⟩
  filter_upwards [hpair] with p hp
  change |scalarProjection v p.1+infDist p.1 A*p.2|≤_
  have hProj:|scalarProjection v p.1| ≤ R:=by
    unfold scalarProjection
    have hh:=abs_real_inner_le_norm v p.1
    rw [hv,one_mul] at hh
    exact hh.trans hp.1
  have hD:infDist p.1 A≤R+‖z‖:=by
    have hd:=infDist_le_dist_of_mem (x:=p.1) hz
    rw [dist_eq_norm] at hd
    exact hd.trans ((norm_sub_le _ _).trans (by linarith [hp.1]))
  exact (abs_add_le _ _).trans (by
    rw [abs_mul,abs_of_nonneg infDist_nonneg]
    have h:infDist p.1 A*|p.2| ≤ infDist p.1 A:=mul_le_of_le_one_right infDist_nonneg hp.2
    linarith)

theorem perturbedProduct_uniform_bounded {d:ℕ}(hd:0<d)
    (ν:Fin d→Measure ℝ)[∀i,IsProbabilityMeasure (ν i)]{R:ℝ}(hR:0≤R)
    (hν:∀i,∀ᵐx∂ν i,|x|≤R)
    (E:Fin d→ℝ→EVec d)(hE:∀i x y,‖E i x-E i y‖≤perturbationSize d*|x-y|):
    ∀ᵐy∂(Measure.pi ν).map (perturbedProduct E),dist y (perturbedProduct E 0)≤2*(d:ℝ)*R :=by
  have hMeas:MeasurableSet {y:EVec d|dist y (perturbedProduct E 0)≤2*(d:ℝ)*R}:=measurableSet_le (by fun_prop) measurable_const
  rw [ae_map_iff (perturbedProduct_continuous hd E hE).measurable.aemeasurable hMeas]
  have hAll:∀ᵐz∂Measure.pi ν,∀i,|z i|≤R :=by
    rw [Filter.eventually_all]
    intro i
    have he:(Measure.pi ν).map (fun z=>z i)=ν i:=by
      rw [Measure.pi_map_eval]
      simp
    have hm:Measurable (fun z:Fin d→ℝ=>z i):=measurable_pi_apply i
    have hh:∀ᵐx∂(Measure.pi ν).map (fun z=>z i),|x|≤R:=by rw [he];exact hν i
    rwa [ae_map_iff hm.aemeasurable (measurableSet_le measurable_abs measurable_const)] at hh
  filter_upwards [hAll] with z hz
  change dist (perturbedProduct E z) (perturbedProduct E 0)≤_
  rw [dist_eq_norm,perturbedProduct,perturbedProduct,←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑i:Fin d,2*R:=by
      apply Finset.sum_le_sum
      intro i hi
      simpa using (perturbedRow_upper hd E hE i (z i) 0).trans (mul_le_mul_of_nonneg_left (show |z i-0|≤R by simpa using hz i) (by norm_num))
    _ = _ :=by simp [Finset.sum_const,nsmul_eq_mul];ring

end
end R543.Actual
