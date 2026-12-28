module
public import R545.ActualCriticalExponent
public import R543.ActualGroupedLocal
public import R545.ActualParaboloidFar
public import R545.ActualFejerLowerMoment
public import R545.ActualGaussianWeightedFresnel

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

def paraboloidLargePower (d:ℕ):ℝ:=4*(d+2:ℝ)

theorem actual_subprob_real_moment_integrable {d:ℕ}(σ:Measure (EVec d))[IsFiniteMeasure σ]
    (hMass:σ univ ≤ 1){p:ℝ}(hp:0 ≤ p)(c:EVec d)(R:ℝ):
    IntegrableOn (fun ξ=>‖fourierMeasure σ ξ‖^p) (closedBall c R):=by
  letI:IsFiniteMeasure (volume.restrict (closedBall c R)):=⟨by
    rw[Measure.restrict_apply MeasurableSet.univ,univ_inter];exact measure_closedBall_lt_top⟩
  have hN(ξ:EVec d):‖fourierMeasure σ ξ‖≤1:=(norm_charFun_le _).trans (finite_measure_mass_real_le_one σ hMass)
  apply (integrable_const (1:ℝ)).mono
  · have hc:Continuous (fourierMeasure σ):=continuous_charFun.comp (by fun_prop)
    exact (hc.norm.rpow_const (fun _=>Or.inr hp)).aestronglyMeasurable
  · exact Eventually.of_forall fun ξ=>by
      rw[Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),norm_one]
      exact Real.rpow_le_one (norm_nonneg _) (hN ξ) hp

theorem actual_subprob_real_moment_gaussian {d:ℕ}(σ:Measure (EVec d))[IsFiniteMeasure σ]
    (hMass:σ univ ≤ 1){p R:ℝ}(hp:2 ≤ p)(hR:0 < R):
    actualOpenRealMoment σ p R≤(R^d)/(gaussianFloor d)*
      weightedFourierEnergy (frequencyGaussian d R) (fun _=>1) σ:=by
  have hN(ξ:EVec d):‖fourierMeasure σ ξ‖≤1:=(norm_charFun_le _).trans (finite_measure_mass_real_le_one σ hMass)
  have hI := actual_subprob_real_moment_integrable σ hMass (show 0 ≤ p by linarith) 0 R
  letI:IsFiniteMeasure (volume.restrict (closedBall (0:EVec d) R)):=⟨by
    rw[Measure.restrict_apply MeasurableSet.univ,univ_inter];exact measure_closedBall_lt_top⟩
  have hP:actualOpenRealMoment σ p R ≤ ballFourierMoment σ 2 R:=by
    calc
      _≤∫ξ in closedBall 0 R,‖fourierMeasure σ ξ‖^p:=
        setIntegral_mono_set hI (Eventually.of_forall fun _=>Real.rpow_nonneg (norm_nonneg _) _)
          (Eventually.of_forall fun _ h=>ball_subset_closedBall h)
      _≤_:=by
        unfold ballFourierMoment
        apply integral_mono hI (fourierMoment_integrable _ _ _)
        intro ξ
        change ‖fourierMeasure σ ξ‖^p≤‖fourierMeasure σ ξ‖^(2:ℕ)
        rw[←Real.rpow_natCast]
        norm_num only[Nat.cast_ofNat]
        by_cases h:‖fourierMeasure σ ξ‖=0
        · rw[h,Real.zero_rpow (by linarith),Real.zero_rpow (by norm_num)]
        · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)) (hN ξ) hp
  refine hP.trans ?_
  let c:=gaussianFloor d*(R^d)⁻¹
  have hc:0 < c:=mul_pos (gaussianFloor_pos _) (by positivity)
  have hm:=integral_mono_measure (frequencyGaussian_lower d hR)
    (Eventually.of_forall (fun ξ:EVec d=>sq_nonneg ‖fourierMeasure σ ξ‖)) (fourierMoment_integrable (frequencyGaussian d R) σ 2)
  change (∫ξ,‖fourierMeasure σ ξ‖^2∂(ENNReal.ofReal c•volume.restrict (closedBall 0 R)))≤
    ∫ξ,‖fourierMeasure σ ξ‖^2∂frequencyGaussian d R at hm
  rw[integral_smul_measure,ENNReal.toReal_ofReal hc.le,smul_eq_mul] at hm
  change c*ballFourierMoment σ 2 R≤_ at hm
  rw[mul_comm c] at hm
  have H:ballFourierMoment σ 2 R≤(∫ξ,‖fourierMeasure σ ξ‖^2∂frequencyGaussian d R)/c:=(le_div_iff₀ hc).2 hm
  have hinv:c⁻¹=R^d/gaussianFloor d:=by dsimp[c];field_simp[(gaussianFloor_pos d).ne',hR.ne']
  rw[div_eq_mul_inv,hinv,mul_comm] at H
  simpa [weightedFourierEnergy] using H

theorem actual_paraboloid_far_moment {d:ℕ}(hd:0 < d)(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    (hM:fullProjectionSecondMoment μ):
    ∃C≥0,∀R≥1,∀ν:Measure (EVec d),ν≤μ → 
      (∀ᵐx∂ν,R^(paraboloidLargePower d)≤‖x‖) → 
      ∀p:ℝ,2 ≤ p → actualOpenRealMoment (ν.map (paraboloidMap (d:=d))) p R ≤ C:=by
  obtain ⟨B,hB,HB⟩:=actual_global_absolute_slab hd μ hM
  obtain ⟨P,hP,HP⟩:=actual_gaussian_polynomial_bound (α:=(d+1:ℝ)) (c:=1) (by positivity) zero_lt_one
  let C:ℝ:=(B+P)/(gaussianFloor (d+1))
  refine ⟨C,by dsimp[C];have h:=gaussianFloor_pos (d+1);positivity,fun R hR ν hν hFar p hp=>?_⟩
  have hRp:0 < R:=by linarith
  let L:=R^(paraboloidLargePower d)
  have hL:1 ≤ L:=Real.one_le_rpow hR (by unfold paraboloidLargePower;positivity)
  letI:IsFiniteMeasure ν:=⟨(hν univ).trans_lt (measure_lt_top μ _)⟩
  let σ:=ν.map (paraboloidMap (d:=d))
  have hσ:σ univ ≤ 1:=by
    dsimp only[σ]
    rw[Measure.map_apply (paraboloidMap_continuous d).measurable MeasurableSet.univ,preimage_univ]
    exact (hν univ).trans_eq measure_univ
  have H:=actual_subprob_real_moment_gaussian σ hσ hp hRp
  have Hfar:=actual_paraboloid_far_gaussian μ hB HB ν hν hL hR hFar
  refine H.trans ((mul_le_mul_of_nonneg_left Hfar (by have h:=gaussianFloor_pos (d+1);positivity)).trans ?_)
  have hPow:R^(d+1)*(L⁻¹)^(1/4:ℝ)≤1:=by
    dsimp[L,paraboloidLargePower]
    rw[←Real.rpow_neg hRp.le,←Real.rpow_mul hRp.le,←Real.rpow_natCast,←Real.rpow_add hRp]
    have hExp:((d+1:ℕ):ℝ)+(-(4*(d+2:ℝ)))*(1/4:ℝ)=-1:=by push_cast;ring
    rw[hExp]
    exact Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num)
  have hTail:R^(d+1)*Real.exp (-R^2)≤P:=by
    refine (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)).trans (by simpa using HP R hRp.le)
    rw[←Real.rpow_natCast,show ((d+1:ℕ):ℝ)=(d+1:ℝ) by push_cast;ring]
    exact Real.rpow_le_rpow hRp.le (by linarith) (by positivity)
  have hsum:R^(d+1)*(B*(L⁻¹)^(1/4:ℝ)+Real.exp (-R^2))≤B+P:=by
    rw[mul_add,mul_left_comm _ B]
    exact add_le_add ((mul_le_mul_of_nonneg_left hPow (by linarith)).trans_eq (mul_one _)) hTail
  dsimp[C]
  rw[div_mul_eq_mul_div,mul_comm (R^(d+1)) _]
  exact div_le_div_of_nonneg_right (by simpa [mul_comm] using hsum) (gaussianFloor_pos _).le

end
end R545.Actual
