module

public import Gap.Moving.ActualNormalScoreBudget

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace YauGap.Moving

open YauGap.Geometry YauGap.Heat

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The early portion of the actual moving heat score fits into the
logarithmic derivative budget, including the genuine nonnegative tail. -/
theorem actual_central_early_score_budget (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {t L C₀ : ℝ} (ht : 0 < t) (hC : 0 < C₀) (htL : t ≤ L) (hL : L ≤ 2*cutoffTime t)
    (htU : 2*t ≤ ε^2/32) (hCut : 4*cutoffTime t ≤ ε^2/32)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let U := ε^2/32
    let d := actualScaleInput hn p pair hε b u q
    let v := fun l => movingScale s U heatCutoff d l x
    let C := auxiliaryCorrectionCoeff ε
    let G := fun l => intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q| l
    let W := obstacleWeight b (weightedH2Value p u)
    let N := fun l => ∫ y, normalHeatScore A l x y * (W+auxiliaryQuartic C l p (G l)) y ∂weighted ρ
    v t ≤ C₀*s →
      (∫⁻ l in Ioc t L, ENNReal.ofReal (96*t^96*(l^2*N l/l^97))) ≤
        ENNReal.ofReal (t*deriv v t-(1/4)*v t) := by
  let U := ε^2/32
  let H := fun l => actualMovingDensity hn p pair hε b u q l x
  let d := actualScaleInput hn p pair hε b u q
  let v := fun l => movingScale s U heatCutoff d l x
  let m := fun l => saturatedScale s U heatCutoff d l x
  let w := fun l => l*H l
  let C := auxiliaryCorrectionCoeff ε
  let G := fun l => intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q| l
  let W := obstacleWeight b (weightedH2Value p u)
  let N := fun l => ∫ y, normalHeatScore A l x y * (W+auxiliaryQuartic C l p (G l)) y ∂weighted ρ
  let E := fun l => (l*deriv w l-(1/4)*w l)/l^97
  change v t ≤ C₀*s → _ ≤ ENNReal.ofReal (t*deriv v t-(1/4)*v t)
  intro hv
  have hLU : 2*L ≤ U := by dsimp only [U]; linarith only [hCut,hL]
  have hL₀ := ht.trans_le htL
  have hLL : L < U := by linarith only [hL₀,hLU]
  have hLpos : 0 < v L := (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu hL₀ hLU hx).1
  have hlin := actual_central_early_linear hn p pair hs hε hb hM u q hq hq₀ hu ht hC htU hCut htSmall hSmall hx hv
  have hLin (l : ℝ) (hl : l ∈ Icc t L) : m l = w l :=
    (hlin l ⟨ht.trans_le hl.1,hl.2.trans hL⟩).2
  have hSmallL := (hlin L ⟨hL₀,hL⟩).1
  have hGrow := ((actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu hL₀ hLU hx).2.2 hSmallL).1
  have hVd (l : ℝ) (hl : l ∈ Icc t L) : HasDerivAt v (96*(v l-m l)/l) l :=
    actual_moving_scale_hasDerivAt hn p pair hs hε hb hM u q hq hu
      (ht.trans_le hl.1) (hl.2.trans_lt hLL) hx
  have hTail : 0 ≤ (96-(1/4 : ℝ))*v L-96*m L := by
    change (1/4 : ℝ) ≤ L*deriv (fun l => Real.log (v l)) L at hGrow
    rw [((hVd L (right_mem_Icc.mpr htL)).log hLpos.ne').deriv] at hGrow
    have ht := (le_div_iff₀ hLpos).mp (show (1/4 : ℝ) ≤ (L*(96*(v L-m L)/L))/v L by
      convert hGrow using 1
      ring)
    have he : L*(96*(v L-m L)/L) = 96*(v L-m L) := by field_simp [hL₀.ne']
    rw [he] at ht
    linarith only [ht]
  have hdH (l : ℝ) (hl : l ∈ Ioc 0 U) : d l x = H l := actualScaleInput_eq hn p pair hε b u q hl
  have hdP (l : ℝ) (hl : 0 < l) : 0 ≤ d l x := by
    by_cases he : l ∈ Ioc 0 U
    · rw [hdH l he]
      exact (actualMovingDensity_positive hn p pair (b := b) hs.le hε hM u q hq hq₀ hu hl hx).le
    · exact le_of_eq (ite_eq_right he).symm
  have hdM : Measurable (fun l => d l x) := by
    have hc : ContinuousOn H (Ioc 0 U) := fun l hl =>
      (actual_moving_normal_score hn p pair hs.le hε hb hM u q hq hu hl.1 hl.2 hx).1.1.continuousAt.continuousWithinAt
    exact hc.measurable_piecewise continuous_const.continuousOn measurableSet_Ioc
  have hMi : IntegrableOn (fun l => m l/l^97) (Ioi t) := saturatedScale_integrable hs hdP hdM ht
  have hN (l : ℝ) (hl : l ∈ Icc t L) :
      DifferentiableAt ℝ w l ∧ 0 ≤ N l ∧ l^2*N l ≤ l*deriv w l-(1/4)*w l :=
    actual_weight_normal_score hn p pair hs hε hb hM u q hq hq₀ hu (ht.trans_le hl.1) (hl.2.trans hLL.le) hx
  have hE (l : ℝ) (hl : l ∈ Icc t L) : 0 ≤ l*deriv w l-(1/4)*w l :=
    (mul_nonneg (sq_nonneg l) (hN l hl).2.1).trans (hN l hl).2.2
  have hsplit := active_scale_score_split (κ := (1/4:ℝ)) ht htL hMi hLin
    (fun l hl => (hN l hl).1.hasDerivAt) hE
  change IntervalIntegrable E volume t L ∧
    (96-(1/4:ℝ))*v t-96*m t =
      96*t^96*(∫ l in t..L, E l)+(t/L)^96*((96-(1/4:ℝ))*v L-96*m L) at hsplit
  have hPosA : ∀ᵐ l ∂volume.restrict (Ioc t L), 0 ≤ (96*t^96)*E l := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc t L) measurableSet_Ioc] with l hl
    exact mul_nonneg (by positivity) (div_nonneg (hE l ⟨hl.1.le,hl.2⟩) (pow_nonneg (ht.trans hl.1).le _))
  have hBudget : (96*t^96)*(∫ l in t..L, E l) ≤ t*deriv v t-(1/4)*v t := by
    rw [(hVd t (left_mem_Icc.mpr htL)).deriv]
    have hG : 0 ≤ (t/L)^96*((96-(1/4:ℝ))*v L-96*m L) := by positivity
    have he : t*(96*(v t-m t)/t) = 96*(v t-m t) := by field_simp [ht.ne']
    rw [he]
    linarith only [hsplit.2,hG]
  change (∫⁻ l in Ioc t L, ENNReal.ofReal (96*t^96*(l^2*N l/l^97))) ≤ _
  calc
    _ ≤ ∫⁻ l in Ioc t L, ENNReal.ofReal ((96*t^96)*E l) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc t L) measurableSet_Ioc] with l hl
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hN l ⟨hl.1.le,hl.2⟩).2.2
        (pow_nonneg (ht.trans hl.1).le _)) (by positivity)
    _ = ENNReal.ofReal ((96*t^96)*(∫ l in t..L, E l)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hsplit.1.1.const_mul _) hPosA,integral_const_mul,
        intervalIntegral.integral_of_le htL]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hBudget

end YauGap.Moving
