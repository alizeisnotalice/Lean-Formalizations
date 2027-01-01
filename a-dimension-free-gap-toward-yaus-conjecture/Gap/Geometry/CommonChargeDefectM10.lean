module

public import Gap.Geometry.CommonFisherBaseBudget

/-! # The actual normal-defect term for localized common charges -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Recovery YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def chargeDefectDensity (ρ g : Amb n → ℝ) (A : Amb n → End n) (x : Amb n) : ℝ :=
  ρ x^2*g x^2*(1-hsSq (complement A x))

theorem chargeDefectDensity_nonneg (hn : 0 < n) (pair : SmoothPair ρ A) (g : Amb n → ℝ) :
    0 ≤ᵐ[round n] chargeDefectDensity ρ g A := (round_support n).mono fun x hx =>
  mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (sub_nonneg.mpr (complement_hsSq_le_one hn hx (pair.2.2.2 x hx).2.1))

set_option maxHeartbeats 1100000 in
theorem actual_common_defect_density_le (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {M : ℝ} (hUpper : ∀ᵐ x ∂round n, S.weight x ≤ M) :
    ∀ᵐ x ∂round n, chargeDefectDensity ρ S.weight A x ≤
      M*∑ i ∈ S.indices,S.c i*(S.component i).M^2*
        chargeDefectDensity ρ (weightedH2Value p (S.component i).q) A x := by
  classical
  let τ := weighted ρ
  let μ := round n
  let W i := (S.component i).weight
  let Q i := weightedH2Value p (S.component i).q
  have hAC : μ ≪ τ := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hW (i : ι) (hi : i ∈ S.indices) : ∀ᵐ x ∂μ, W i x ≤ (S.component i).M^2*(Q i x)^2 := by
    let O := S.component i
    apply hAC
    filter_upwards [obstacle_solution_below hn p pair hs.le O.ε_pos.le O.obstacle_eq,O.source_bound] with x hx hq
    let v := max (weightedH2Value p O.u x-O.b) 0
    have hv : 0 ≤ v := le_max_right _ _
    have hqv : v ≤ |Q i x| := max_le (by linarith only [hx,O.b_nonneg,le_abs_self (Q i x)]) (abs_nonneg _)
    have hMv : v ≤ O.M := hqv.trans hq
    have hQ₂ := pow_le_pow_left₀ hv hqv 2
    rw [sq_abs] at hQ₂
    have hM₂ := pow_le_pow_left₀ hv hMv 2
    change v^4 ≤ O.M^2*(Q i x)^2
    rw [show v^4 = v^2*v^2 by ring]
    exact mul_le_mul hM₂ hQ₂ (sq_nonneg _) (sq_nonneg _)
  have hAll : ∀ᵐ x ∂μ, ∀ i ∈ S.indices, W i x ≤ (S.component i).M^2*(Q i x)^2 :=
    (Filter.eventually_all_finset S.indices).mpr hW
  filter_upwards [hAll,hUpper,round_support n] with x hx hM hR
  have hP : 0 ≤ 1-hsSq (complement A x) :=
    sub_nonneg.mpr (complement_hsSq_le_one hn hR (pair.2.2.2 x hR).2.1)
  have hW₀ := (S.weight_bounded hs.le).1 x
  have hM₀ : 0 ≤ M := hW₀.trans hM
  have hWQ : S.weight x ≤ ∑ i ∈ S.indices, S.c i*((S.component i).M^2*(Q i x)^2) :=
    Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hx i hi) (S.positive i hi).le)
  have hSq : S.weight x^2 ≤ M*(∑ i ∈ S.indices,S.c i*((S.component i).M^2*(Q i x)^2)) := by
    rw [pow_two]
    exact mul_le_mul hM hWQ hW₀ hM₀
  unfold chargeDefectDensity
  calc
    _ ≤ M*(∑ i ∈ S.indices,S.c i*((S.component i).M^2*(Q i x)^2))*(ρ x^2*(1-hsSq (complement A x))) := by
      rw [show ρ x^2*S.weight x^2*(1-hsSq (complement A x)) =
        S.weight x^2*(ρ x^2*(1-hsSq (complement A x))) by ring]
      exact mul_le_mul_of_nonneg_right hSq (mul_nonneg (sq_nonneg _) hP)
    _ = _ := by
      have he : (∑ i ∈ S.indices,S.c i*((S.component i).M^2*(Q i x)^2))*(ρ x^2*(1-hsSq (complement A x))) =
          ∑ i ∈ S.indices,S.c i*(S.component i).M^2*(ρ x^2*(Q i x)^2*(1-hsSq (complement A x))) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      exact (mul_assoc _ _ _).trans (congrArg (fun z : ℝ => M*z) he)


theorem chargeDefectDensity_integrable (pair : SmoothPair ρ A) {g : Amb n → ℝ}
    (hg : MemLp g 2 (round n)) : Integrable (chargeDefectDensity ρ g A) (round n) := by
  let R x := ρ x^2*(1-hsSq (complement A x))
  have hR : Continuous R := (pair.1.continuous.pow 2).mul
    (continuous_const.sub (continuous_hsSq.comp (continuous_complement pair.2.1.continuous)))
  obtain ⟨M,hM⟩ := norm_ae_bounded_round (round_support n) hR.continuousOn
  have h := hg.integrable_sq.bdd_mul hR.aestronglyMeasurable hM
  refine h.congr (ae_of_all _ fun x => ?_)
  change R x*g x^2 = _
  unfold R chargeDefectDensity
  ring

variable {c C T : ℝ} {S : CommonPhysicalSources hn p pair s ι}

set_option maxHeartbeats 1400000 in
theorem actual_common_charge_defect_time (B : Transport.Range S c C T)
    {M : ℝ} (hM : 0 ≤ M) (hUpper : ∀ᵐ x ∂round n, S.weight x ≤ M)
    (g : ℝ → Amb n → ℝ)
    (hG : ∀ᵐ t ∂logTime T, ∀ᵐ x ∂round n, |g t x| ≤ S.weight x ∧
      (x ∉ centralBand c C s S.scale t → g t x = 0)) :
    (∫⁻ t,∫⁻ x, ENNReal.ofReal (chargeDefectDensity ρ (g t) A x) ∂round n ∂logTime T) ≤
      ENNReal.ofReal (commonBandLength c C*M*(∑ i ∈ S.indices,S.c i*(S.component i).M^2*
        ∫ x,chargeDefectDensity ρ (weightedH2Value p (S.component i).q) A x ∂round n)) := by
  let μ := round n
  let ν := logTime T
  let F i := chargeDefectDensity ρ (weightedH2Value p (S.component i).q) A
  let J x := M*∑ i ∈ S.indices,S.c i*(S.component i).M^2*F i x
  have hFi (i : ι) : Integrable (F i) μ := by
    have hmem := Lp.memLp (weightedH2Value p (S.component i).q)
    apply chargeDefectDensity_integrable pair
    exact (hmem.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr p.lower_pos).ne')).mono_measure
      p.le_weighted
  have hi : Integrable J μ := (integrable_finsetSum _ fun i _ => (hFi i).const_mul _).const_mul _
  have hj : 0 ≤ᵐ[μ] J := by
    have he : ∀ᵐ x ∂μ, ∀ i ∈ S.indices, 0 ≤ F i x :=
      (Filter.eventually_all_finset S.indices).mpr fun i _ => chargeDefectDensity_nonneg hn pair _
    exact he.mono fun x hx => mul_nonneg hM (Finset.sum_nonneg fun i hi => mul_nonneg
      (mul_nonneg (S.positive i hi).le (sq_nonneg _)) (hx i hi))
  have hL := common_fixed_band_time_lintegral B (round_support n) hi.aemeasurable.ennreal_ofReal
  rw [← ofReal_integral_eq_lintegral_ofReal hi hj] at hL
  have hScale : (∫ x,J x ∂μ) = M*∑ i ∈ S.indices,S.c i*(S.component i).M^2*(∫ x,F i x ∂μ) := by
    dsimp only [J]
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hFi i).const_mul _)]
    simp_rw [integral_const_mul]
  rw [hScale,← ENNReal.ofReal_mul (commonBandLength_nonneg B.hc B.hcc)] at hL
  rw [← mul_assoc] at hL
  refine le_trans ?_ hL
  apply lintegral_mono_ae
  filter_upwards [hG] with t ht
  let U := centralBand c C s S.scale t
  have hU : MeasurableSet U := Transport.band_measurable S B.hs.le c C t
  rw [← lintegral_indicator hU]
  apply lintegral_mono_ae
  filter_upwards [ht,actual_common_defect_density_le S B.hs hUpper,round_support n] with x hx hxJ hR
  by_cases hxU : x ∈ U
  · rw [Set.indicator_of_mem hxU]
    have hA : 0 ≤ 1-hsSq (complement A x) :=
      sub_nonneg.mpr (complement_hsSq_le_one hn hR (pair.2.2.2 x hR).2.1)
    have hSq : g t x^2 ≤ S.weight x^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx.1 2
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (sq_nonneg (ρ x))) hA
    exact ENNReal.ofReal_le_ofReal (h.trans hxJ)
  · rw [Set.indicator_of_notMem hxU]
    change ENNReal.ofReal (ρ x^2*(g t x)^2*(1-hsSq (complement A x))) ≤ 0
    rw [hx.2 hxU]
    simp

end YauGap.Geometry
