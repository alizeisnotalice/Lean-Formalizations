module

public import R543.ActualGroupedAffine
public import R543.ActualGroupedJensen

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

def ballFourierMoment {d:ℕ}(μ:Measure (EVec d))(n:ℕ)(R:ℝ):ℝ :=
  ∫ξ in closedBall 0 R,‖fourierMeasure μ ξ‖^n

def ballVolumeConstant (d:ℕ):ℝ := (volume:Measure (EVec d)).real (closedBall 0 1)

theorem ballVolumeConstant_nonneg (d:ℕ):0≤ballVolumeConstant d:=ENNReal.toReal_nonneg

theorem ballVolume_real_scale (d:ℕ){R:ℝ}(hR:0<R):
    (volume:Measure (EVec d)).real (closedBall 0 R)=ballVolumeConstant d*R^d := by
  unfold ballVolumeConstant Measure.real
  have he:=Measure.addHaar_closedBall_mul_of_pos (volume:Measure (EVec d)) (0:EVec d) hR 1
  rw [mul_one,finrank_euclideanSpace_fin] at he
  rw [he,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  ring

theorem positiveFrequency_mass_bound (d:ℕ){R:ℝ}(hR:0<R):
    (positiveFrequency d R).real univ ≤ ((8:ℝ)^d*ballVolumeConstant d)*R^d := by
  have h:=positiveFrequency_upper d hR univ
  rw [smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter] at h
  have hfin : (2:ℝ≥0∞)^d*volume (closedBall (0:EVec d) (4*R))≠∞:=
    ENNReal.mul_ne_top (by simp) measure_closedBall_lt_top.ne
  have hh:=ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat] at hh
  change (positiveFrequency d R).real univ≤_
  refine hh.trans_eq ?_
  change (2:ℝ)^d * (volume:Measure (EVec d)).real (closedBall 0 (4*R))=_
  rw [ballVolume_real_scale d (by positivity),mul_pow,show (8:ℝ)=2*4 by norm_num,mul_pow]
  ring

theorem ballFourierMoment_bound {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ](hm:μ univ≤1)
    (n:ℕ){R:ℝ}(hR:0<R):
    ballFourierMoment μ n R≤ballVolumeConstant d*R^d := by
  let ω:Measure (EVec d):=volume.restrict (closedBall 0 R)
  letI:IsFiniteMeasure ω:=⟨by unfold ω;rw [Measure.restrict_apply MeasurableSet.univ,univ_inter];exact measure_closedBall_lt_top⟩
  have hh:∀ξ,‖fourierMeasure μ ξ‖^n≤1 :=fun ξ=>pow_le_one₀ (norm_nonneg _) ((norm_charFun_le _).trans (finite_measure_mass_real_le_one μ hm))
  change (∫ξ,‖fourierMeasure μ ξ‖^n ∂ω)≤_
  refine (integral_mono (fourierMoment_integrable _ _ _) (integrable_const (1:ℝ)) hh).trans_eq ?_
  rw [integral_const,smul_eq_mul,mul_one]
  change (ω univ).toReal=_
  rw [show ω univ=volume (closedBall (0:EVec d) R) by unfold ω;rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]]
  exact ballVolume_real_scale d hR

theorem positiveFrequency_moment_lower {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ](n:ℕ){R:ℝ}(hR:0<R):
    ballFourierMoment μ n R ≤ ∫ξ,‖fourierMeasure μ ξ‖^n ∂positiveFrequency d R := by
  letI:=positiveFrequency_finite (d:=d) hR
  exact integral_mono_measure (positiveFrequency_lower d hR)
    (Filter.Eventually.of_forall fun _=>by positivity) (fourierMoment_integrable _ _ _)

theorem positiveFrequency_moment_upper {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ](n:ℕ){R:ℝ}(hR:0<R):
    (∫ξ,‖fourierMeasure μ ξ‖^n ∂positiveFrequency d R)≤(2:ℝ)^d*ballFourierMoment μ n (4*R) := by
  let τ:Measure (EVec d):=volume.restrict (closedBall 0 (4*R))
  letI:IsFiniteMeasure τ:=⟨by unfold τ;rw [Measure.restrict_apply MeasurableSet.univ,univ_inter];exact measure_closedBall_lt_top⟩
  letI:IsFiniteMeasure ((2:ℝ≥0∞)^d•τ):=τ.smul_finite (by simp)
  calc
    _ ≤ ∫ξ,‖fourierMeasure μ ξ‖^n ∂((2:ℝ≥0∞)^d•τ) := by
      exact integral_mono_measure (positiveFrequency_upper d hR)
        (Filter.Eventually.of_forall fun _=>by positivity) (fourierMoment_integrable _ _ _)
    _ = _ := by rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat];rfl

theorem measurePower_univ {G:Type*}[AddCommGroup G][MeasurableSpace G][MeasurableAdd₂ G]
    (μ:Measure G)[IsFiniteMeasure μ](n:ℕ):
    measurePower μ n univ=(μ univ)^n := by
  induction n with
  | zero => simp [measurePower]
  | succ n ih =>
    change ((measurePower μ n).prod μ).map (fun p:G×G=>p.1+p.2) univ=_
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,←Set.univ_prod_univ,Measure.prod_prod,ih,pow_succ]

/-- Actual one-scale estimate, with all physical regrouping and Fourier
positive-frequency steps verified separately. -/
theorem actual_grouped_one_scale {d:ℕ}(μ G E:Measure (EVec d))
    [IsFiniteMeasure μ][IsFiniteMeasure G][IsFiniteMeasure E](hMass:μ univ≤1)
    {b h M:ℕ}(hs:measurePower μ b=G+E)(hh:0<h)(hord:h≤M)
    {ι:Type*}(S:Finset ι)(c:ι→ℝ)(ν:ι→Measure (EVec d))[∀i,IsFiniteMeasure (ν i)]
    (hc:∀i∈S,0≤c i)(hDom:G≤groupedPositiveSum S c ν)
    {e L Q R:ℝ}(he:0≤e)(hE:E.real univ≤e)(hL:∑i∈S,c i≤L)
    (hQ:0≤Q)(hR:0<R)
    (hMoment:∀i∈S,(∫ξ,‖fourierMeasure (ν i) ξ‖^(2*h) ∂positiveFrequency d R)≤Q):
    ballFourierMoment μ (2*b*M) R≤
      (2:ℝ)^(2*M)*(L^(2*h)*Q+((8:ℝ)^d*ballVolumeConstant d)*R^d*e^(2*M)) := by
  let ω:=positiveFrequency d R
  letI:IsFiniteMeasure ω:=positiveFrequency_finite hR
  have hPower:(measurePower μ b) univ≤1:=by rw [measurePower_univ];exact pow_le_one₀ bot_le hMass
  have hUpper:=actual_group_split ω (measurePower μ b) G E hs hPower hord e he hE
  have hGood:=positiveFourierMoment_mono hR G (groupedPositiveSum S c ν) hDom h
  have hJ:=actual_grouped_sum_moment ω S c ν hc (show 0<2*h by omega) hQ hL hMoment
  have hB:=positiveFrequency_moment_lower (measurePower μ b) (2*M) hR
  have heq:ballFourierMoment (measurePower μ b) (2*M) R=ballFourierMoment μ (2*b*M) R:=by
    unfold ballFourierMoment
    simp_rw [fourierMeasure_finitePower,norm_pow,←pow_mul]
    congr 1
    ring_nf
  rw [heq] at hB
  refine hB.trans (hUpper.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (hGood.trans hJ) (mul_le_mul_of_nonneg_right (positiveFrequency_mass_bound d hR) (pow_nonneg he _))

end
end R543.Actual
