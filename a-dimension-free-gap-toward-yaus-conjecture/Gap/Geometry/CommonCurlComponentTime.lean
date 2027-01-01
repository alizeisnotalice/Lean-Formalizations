module

public import Gap.Geometry.CommonLocalTensorTimeBudget
public import Gap.Recovery.ObservedVectorLp
public import Gap.Endpoint.WeakCorrectedTensor
public import Gap.Moving.ObstacleVolumeGreen
public import Gap.Moving.ActualMovingScore

/-! # The three physical weak curl costs summed across the common band -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Endpoint YauGap.Recovery
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

def componentCorrected (O : CommonObstacle hn p pair s) (y : RoundDomain n) (x : Amb n) : End n :=
  s • roundH2Hess y x+weightedH2Value p O.q x • (ρ x • complement A x)

def componentCurlEnergy (O : CommonObstacle hn p pair s) (x : Amb n) : ℝ :=
  obstacleRelativeEnergy O.b p A O.u x+O.b⁻¹^2*O.M^4*
    ⟪A x (roundH2Gradient O.q x),roundH2Gradient O.q x⟫_ℝ

theorem componentCorrected_ae (O : CommonObstacle hn p pair s) (y : RoundDomain n)
    (hEq : weightedH2Value p O.q = weightedH2X p pair.1.continuous s y) :
    roundGraphCorrectedTensor A pair.2.1.continuous s y =ᵐ[round n]
      fun x => tensorCoordinates (componentCorrected O y x) := by
  have hX := weightedH2X_ae_round p pair.1.continuous s y
  rw [← hEq] at hX
  filter_upwards [hX,roundGraphCorrectedTensor_ae pair.2.1.continuous s y,round_support n] with x hx hz hr
  have hp : 0 < ρ x := (pair.2.2.2 x hr).1
  rw [hz,componentCorrected,hx,smul_smul,div_mul_eq_mul_div,div_mul_cancel₀ _ hp.ne']

set_option maxHeartbeats 1100000 in
theorem actual_common_curl_component_time (B : Transport.Range S c C T)
    (O : CommonObstacle hn p pair s) (y : RoundDomain n)
    (hEq : weightedH2Value p O.q = weightedH2X p pair.1.continuous s y) :
    let J t := (∫ x in centralBand c C s S.scale t, hsSq (componentCorrected O y x) ∂round n)+
      s^2*t*(∫ x in centralBand c C s S.scale t, ‖roundH2Gradient y x‖^2 ∂round n)+
      s*(∫ x in centralBand c C s S.scale t, componentCurlEnergy O x ∂weighted ρ)
    Integrable J (logTime T) ∧ (∫ t,J t ∂logTime T) ≤ commonBandLength c C *
      (‖roundGraphCorrectedTensor A pair.2.1.continuous s y‖^2+
        s^2*T*‖roundH2Gradient y‖^2+s*(∫ x,componentCurlEnergy O x ∂weighted ρ)) := by
  intro J
  let μ := round n
  let τ := weighted ρ
  let ν := logTime T
  let Z := roundGraphCorrectedTensor A pair.2.1.continuous s y
  let C₁ t := ∫ x in centralBand c C s S.scale t, hsSq (componentCorrected O y x) ∂μ
  let C₂ t := ∫ x in centralBand c C s S.scale t, ‖roundH2Gradient y x‖^2 ∂μ
  let C₃ t := ∫ x in centralBand c C s S.scale t,componentCurlEnergy O x ∂τ
  have : IsProbabilityMeasure τ := pair.2.2.1.1
  have hZ := componentCorrected_ae O y hEq
  have hZI : Integrable (fun x => hsSq (componentCorrected O y x)) μ :=
    ((Lp.memLp Z).integrable_norm_pow (by norm_num)).congr
    (hZ.mono fun x hx => congrArg (fun z : TensorCoordinates n => ‖z‖^2) hx)
  have hG := (Lp.memLp (roundH2Gradient y)).integrable_norm_pow (by norm_num)
  have hU : ∀ᵐ x ∂τ, weightedH2Value p O.u x ≤ O.M := by
    filter_upwards [obstacle_solution_below hn p pair B.hs.le O.ε_pos.le O.obstacle_eq,O.source_bound] with x hx hy
    exact hx.trans ((le_abs_self _).trans hy)
  have hEi : Integrable (componentCurlEnergy O) τ :=
    (obstacleRelativeEnergy_integrable p pair O.u O.b O.M hU).add
      ((roundGraph_stressEnergy_integrable p pair O.q).const_mul _)
  have hE₀ : 0 ≤ᵐ[τ] componentCurlEnergy O := by
    filter_upwards [obstacleRelativeEnergy_nonneg p pair O.u O.b,pair.2.2.1.2.1] with x hx hr
    exact add_nonneg hx (mul_nonneg (by positivity) ((pair.2.2.2 x hr).2.1.2.2.1 _))
  obtain ⟨hC₁,hC₁'⟩ := common_fixed_band_integral_ae B (round_support n) hZI (ae_of_all _ fun _ => sq_nonneg _)
  obtain ⟨hC₂,hC₂'⟩ := common_fixed_band_integral_ae B (round_support n) hG (ae_of_all _ fun _ => sq_nonneg _)
  obtain ⟨hC₃,hC₃'⟩ := common_fixed_band_integral_ae B pair.2.2.1.2.1 hEi hE₀
  have hZeq : (∫ x, hsSq (componentCorrected O y x) ∂μ) = ‖Z‖^2 := by
    rw [hilbert_Lp_normSq]
    exact integral_congr_ae (hZ.symm.mono fun x hx => congrArg (fun q : TensorCoordinates n => ‖q‖^2) hx)
  have hGeq : (∫ x, ‖roundH2Gradient y x‖^2 ∂μ) = ‖roundH2Gradient y‖^2 :=
    (hilbert_Lp_normSq _).symm
  have hWt : Integrable (fun t => s^2*t*C₂ t) ν := by
    have hm : AEStronglyMeasurable (fun t : ℝ => s^2*t) ν := (continuous_const.mul continuous_id).aestronglyMeasurable
    have hM : ∀ᵐ t : ℝ ∂ν, ‖s^2*t‖ ≤ s^2*T := (Comparison.ae_time T).mono fun t ht => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) ht.1.le)]
      exact mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)
    exact hC₂.bdd_mul hm hM
  have hC₁I : Integrable C₁ ν := hC₁
  have hC₃I : Integrable C₃ ν := hC₃
  refine ⟨(hC₁I.add hWt).add (hC₃I.const_mul _),?_⟩
  have hLe : (∫ t,s^2*t*C₂ t ∂ν) ≤ s^2*T*∫ t,C₂ t ∂ν := by
    rw [← integral_const_mul]
    apply integral_mono_ae hWt (hC₂.const_mul _)
    filter_upwards [Comparison.ae_time T] with t ht
    have hN : 0 ≤ C₂ t := integral_nonneg fun _ => sq_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)) hN
  change (∫ t,C₁ t+s^2*t*C₂ t+s*C₃ t ∂ν) ≤ _
  have hAdd₁ := integral_add hC₁I hWt
  have hAdd₂ := integral_add (hC₁I.add hWt) (hC₃I.const_mul s)
  change (∫ t,C₁ t+s^2*t*C₂ t+s*C₃ t ∂ν) = _ at hAdd₂
  rw [hAdd₂]
  change (∫ t,C₁ t+s^2*t*C₂ t ∂ν) + (∫ t,s*C₃ t ∂ν) ≤ _
  rw [hAdd₁,integral_const_mul]
  have hB₁ := hC₁'
  have hB₂ := hC₂'
  change (∫ t,C₁ t ∂ν) ≤ commonBandLength c C*∫ x,hsSq (componentCorrected O y x) ∂μ at hB₁
  change (∫ t,C₂ t ∂ν) ≤ commonBandLength c C*∫ x,‖roundH2Gradient y x‖^2 ∂μ at hB₂
  rw [hZeq] at hB₁
  rw [hGeq] at hB₂
  have h₂ := hLe.trans (mul_le_mul_of_nonneg_left hB₂ (mul_nonneg (sq_nonneg _) B.hT.le))
  have h₃ := mul_le_mul_of_nonneg_left hC₃' B.hs.le
  exact (add_le_add (add_le_add hB₁ h₂) h₃).trans_eq (by ring)

end YauGap.Geometry
