module

public import Gap.Angular.SingleBandVolumeTime
public import Gap.Endpoint.WeakCorrectedTensor

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Endpoint YauGap.Recovery
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s ε b M : ℝ}

def singleCorrected (ρ : Amb n → ℝ) (A : Amb n → End n) (p : RoundDensityBounds ρ) (s : ℝ) (q : RoundDomain n) (y : RoundDomain n) (x : Amb n) : End n :=
  s • roundH2Hess y x+weightedH2Value p q x • (ρ x • complement A x)

def singleCurlEnergy (p : RoundDensityBounds ρ) (A : Amb n → End n) (b M : ℝ) (u q : RoundDomain n) (x : Amb n) : ℝ :=
  obstacleRelativeEnergy b p A u x+b⁻¹^2*M^4*
    ⟪A x (roundH2Gradient q x),roundH2Gradient q x⟫_ℝ

theorem singleCorrected_ae (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A) (q : RoundDomain n) (y : RoundDomain n)
    (hEq : weightedH2Value p q = weightedH2X p pair.1.continuous s y) :
    roundGraphCorrectedTensor A pair.2.1.continuous s y =ᵐ[round n]
      fun x => tensorCoordinates (singleCorrected ρ A p s q y x) := by
  have hX := weightedH2X_ae_round p pair.1.continuous s y
  rw [← hEq] at hX
  filter_upwards [hX,roundGraphCorrectedTensor_ae pair.2.1.continuous s y,round_support n] with x hx hz hr
  have hp : 0 < ρ x := (pair.2.2.2 x hr).1
  rw [hz,singleCorrected,hx,smul_smul,div_mul_eq_mul_div,div_mul_cancel₀ _ hp.ne']

set_option maxHeartbeats 1100000 in
theorem actual_single_curl_cost_time (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q y : RoundDomain n) (hq : ∀ᵐ z ∂weighted ρ, |weightedH2Value p q z| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ z ∂weighted ρ, max
      (obstacleY p pair ε u z - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) z)
      (obstacleZ p pair s ε u z - obstacleZ p pair s ε q z) = 0)
    (hEq : weightedH2Value p q = weightedH2X p pair.1.continuous s y)
    {T c C : ℝ} (hT : 0 < T) (hTU : 2*T ≤ ε^2/32) (hc : 0 < c) (hcC : c ≤ C) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let ν := volume.restrict {r | Real.exp r ≤ T}
    let S r := centralBand c C s v (Real.exp r)
    let J r := (∫ x in S r, hsSq (singleCorrected ρ A p s q y x) ∂round n)+
      s^2*Real.exp r*(∫ x in S r, ‖roundH2Gradient y x‖^2 ∂round n)+
        s*(∫ x in S r,singleCurlEnergy p A b M u q x ∂weighted ρ)
    Integrable J ν ∧ (∫ r,J r ∂ν) ≤ commonBandLength c C *
      (‖roundGraphCorrectedTensor A pair.2.1.continuous s y‖^2+
        s^2*T*‖roundH2Gradient y‖^2+s*(∫ x,singleCurlEnergy p A b M u q x ∂weighted ρ)) := by
  dsimp only
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let μ := round n
  let τ := weighted ρ
  let ν := volume.restrict {r | Real.exp r ≤ T}
  let Z := roundGraphCorrectedTensor A pair.2.1.continuous s y
  let C₁ t := ∫ x in centralBand c C s v (Real.exp t), hsSq (singleCorrected ρ A p s q y x) ∂μ
  let C₂ t := ∫ x in centralBand c C s v (Real.exp t), ‖roundH2Gradient y x‖^2 ∂μ
  let C₃ t := ∫ x in centralBand c C s v (Real.exp t),singleCurlEnergy p A b M u q x ∂τ
  have : IsProbabilityMeasure τ := pair.2.2.1.1
  have hZ := singleCorrected_ae p pair q y hEq
  have hZI : Integrable (fun x => hsSq (singleCorrected ρ A p s q y x)) μ :=
    ((Lp.memLp Z).integrable_norm_pow (by norm_num)).congr
    (hZ.mono fun x hx => congrArg (fun z : TensorCoordinates n => ‖z‖^2) hx)
  have hG := (Lp.memLp (roundH2Gradient y)).integrable_norm_pow (by norm_num)
  have hU : ∀ᵐ x ∂τ, weightedH2Value p u x ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with x hx hy
    exact hx.trans ((le_abs_self _).trans hy)
  have hEi : Integrable (singleCurlEnergy p A b M u q) τ :=
    (obstacleRelativeEnergy_integrable p pair u b M hU).add
      ((roundGraph_stressEnergy_integrable p pair q).const_mul _)
  have hE₀ : 0 ≤ᵐ[τ] singleCurlEnergy p A b M u q := by
    filter_upwards [obstacleRelativeEnergy_nonneg p pair u b,pair.2.2.1.2.1] with x hx hr
    exact add_nonneg hx (mul_nonneg (by positivity) ((pair.2.2.2 x hr).2.1.2.2.1 _))
  obtain ⟨hC₁,hC₁'⟩ := actual_single_band_log_volume_integral hn p pair hs hε hb hM u q hq hq₀ hu hTU hc hcC (round_support n) hZI (ae_of_all _ fun _ => sq_nonneg _)
  obtain ⟨hC₂,hC₂'⟩ := actual_single_band_log_volume_integral hn p pair hs hε hb hM u q hq hq₀ hu hTU hc hcC (round_support n) hG (ae_of_all _ fun _ => sq_nonneg _)
  obtain ⟨hC₃,hC₃'⟩ := actual_single_band_log_volume_integral hn p pair hs hε hb hM u q hq hq₀ hu hTU hc hcC pair.2.2.1.2.1 hEi hE₀
  have hZeq : (∫ x, hsSq (singleCorrected ρ A p s q y x) ∂μ) = ‖Z‖^2 := by
    rw [hilbert_Lp_normSq]
    exact integral_congr_ae (hZ.symm.mono fun x hx => congrArg (fun q : TensorCoordinates n => ‖q‖^2) hx)
  have hGeq : (∫ x, ‖roundH2Gradient y x‖^2 ∂μ) = ‖roundH2Gradient y‖^2 :=
    (hilbert_Lp_normSq _).symm
  have hWt : Integrable (fun t => s^2*Real.exp t*C₂ t) ν := by
    have hm : AEStronglyMeasurable (fun t : ℝ => s^2*Real.exp t) ν := (continuous_const.mul Real.continuous_exp).aestronglyMeasurable
    have hM : ∀ᵐ t : ℝ ∂ν, ‖s^2*Real.exp t‖ ≤ s^2*T := (ae_restrict_mem (measurableSet_le Real.measurable_exp measurable_const) : ∀ᵐ t ∂ν, Real.exp t ≤ T).mono fun t ht => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg t))]
      exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)
    exact hC₂.bdd_mul hm hM
  have hC₁I : Integrable C₁ ν := hC₁
  have hC₃I : Integrable C₃ ν := hC₃
  refine ⟨(hC₁I.add hWt).add (hC₃I.const_mul _),?_⟩
  have hLe : (∫ t,s^2*Real.exp t*C₂ t ∂ν) ≤ s^2*T*∫ t,C₂ t ∂ν := by
    rw [← integral_const_mul]
    apply integral_mono_ae hWt (hC₂.const_mul _)
    have hAE : ∀ᵐ t ∂ν, Real.exp t ≤ T := ae_restrict_mem (measurableSet_le Real.measurable_exp measurable_const)
    filter_upwards [hAE] with t ht
    have hN : 0 ≤ C₂ t := integral_nonneg fun _ => sq_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (sq_nonneg _)) hN
  change (∫ t,C₁ t+s^2*Real.exp t*C₂ t+s*C₃ t ∂ν) ≤ _
  have hAdd₁ := integral_add hC₁I hWt
  have hAdd₂ := integral_add (hC₁I.add hWt) (hC₃I.const_mul s)
  change (∫ t,C₁ t+s^2*Real.exp t*C₂ t+s*C₃ t ∂ν) = _ at hAdd₂
  rw [hAdd₂]
  change (∫ t,C₁ t+s^2*Real.exp t*C₂ t ∂ν) + (∫ t,s*C₃ t ∂ν) ≤ _
  rw [hAdd₁,integral_const_mul]
  have hB₁ := hC₁'
  have hB₂ := hC₂'
  change (∫ t,C₁ t ∂ν) ≤ commonBandLength c C*∫ x,hsSq (singleCorrected ρ A p s q y x) ∂μ at hB₁
  change (∫ t,C₂ t ∂ν) ≤ commonBandLength c C*∫ x,‖roundH2Gradient y x‖^2 ∂μ at hB₂
  rw [hZeq] at hB₁
  rw [hGeq] at hB₂
  have h₂ := hLe.trans (mul_le_mul_of_nonneg_left hB₂ (mul_nonneg (sq_nonneg _) hT.le))
  have h₃ := mul_le_mul_of_nonneg_left hC₃' hs.le
  exact (add_le_add (add_le_add hB₁ h₂) h₃).trans_eq (by ring)

end YauGap.Geometry
