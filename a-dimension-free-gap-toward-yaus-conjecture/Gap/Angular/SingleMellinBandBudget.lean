module

public import Gap.Angular.ActualSingleCurlTimeBudget
public import Gap.Core.Components.LogTime

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

def singleMellinEnergy (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (s T b M : ℝ) (u q y : RoundDomain n) : ℝ :=
  ‖roundGraphCorrectedTensor A h.2.1.continuous s y‖^2+
    s^2*T*‖roundH2Gradient y‖^2+s*(∫ x,singleCurlEnergy p A b M u q x ∂weighted ρ)

def singleMellinLocalEnergy (p : RoundDensityBounds ρ)
    (s b M : ℝ) (u q y : RoundDomain n) (v : ℝ → Amb n → ℝ) (c C r : ℝ) : ℝ :=
  let S := centralBand c C s v (Real.exp r)
  (∫ x in S,hsSq (singleCorrected ρ A p s q y x) ∂round n)+
    s^2*Real.exp r*(∫ x in S,‖roundH2Gradient y x‖^2 ∂round n)+
    s*(∫ x in S,singleCurlEnergy p A b M u q x ∂weighted ρ)

theorem singleMellinEnergy_nonneg (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s T : ℝ} (hs : 0 ≤ s) (hT : 0 ≤ T) (b M : ℝ) (u q y : RoundDomain n) :
    0 ≤ singleMellinEnergy p h s T b M u q y := by
  have hE : 0 ≤ ∫ x,singleCurlEnergy p A b M u q x ∂weighted ρ := by
    apply integral_nonneg_of_ae
    filter_upwards [obstacleRelativeEnergy_nonneg p h u b,h.2.2.1.2.1] with x hx hxR
    exact add_nonneg hx (mul_nonneg (by positivity) ((h.2.2.2 x hxR).2.1.2.2.1 _))
  unfold singleMellinEnergy
  positivity

theorem singleMellinLocalEnergy_nonneg (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s : ℝ} (hs : 0 ≤ s) (b M : ℝ) (u q y : RoundDomain n) (v : ℝ → Amb n → ℝ) (c C r : ℝ) :
    0 ≤ singleMellinLocalEnergy (A := A) p s b M u q y v c C r := by
  have hE : 0 ≤ ∫ x in centralBand c C s v (Real.exp r),singleCurlEnergy p A b M u q x ∂weighted ρ := by
    apply integral_nonneg_of_ae
    apply ae_restrict_of_ae
    filter_upwards [obstacleRelativeEnergy_nonneg p h u b,h.2.2.1.2.1] with x hx hxR
    exact add_nonneg hx (mul_nonneg (by positivity) ((h.2.2.2 x hxR).2.1.2.2.1 _))
  unfold singleMellinLocalEnergy
  exact add_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))) (mul_nonneg hs hE)

/-- Width-six dyadic bands have a single time-energy budget independently
of the dyadic index, with the true corrected physical Hessian term. -/
theorem actual_single_dyadic_mellin_budget (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q y : RoundDomain n) (hq : ∀ᵐ z ∂weighted ρ, |weightedH2Value p q z| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ z ∂weighted ρ, max
      (obstacleY p h ε u z - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) z)
      (obstacleZ p h s ε u z - obstacleZ p h s ε q z) = 0)
    (hEq : weightedH2Value p q = weightedH2X p h.1.continuous s y)
    {T : ℝ} (hT : 0 < T) (hTU : 2*T ≤ ε^2/32) (j : ℤ) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    let ν := volume.restrict {r | Real.exp r ≤ T}
    let J := singleMellinLocalEnergy (A := A) p s b M u q y v ((2:ℝ)^(j-3)) ((2:ℝ)^(j+3))
    Integrable J ν ∧ (∫ r,J r ∂ν) ≤ commonBandLength 1 64*singleMellinEnergy p h s T b M u q y := by
  let c := (2:ℝ)^(j-3)
  let C := (2:ℝ)^(j+3)
  have hLen : commonBandLength c C = commonBandLength 1 64 := by
    have hRatio : C/c = 64 := by
      unfold C c
      rw [← zpow_sub₀ (by norm_num),show (j+3)-(j-3) = (6:ℤ) by omega]
      norm_num
    unfold commonBandLength
    rw [mul_div_assoc,hRatio]
    ring_nf
  have hB := actual_single_curl_cost_time hn p h hs hε hb hM u q y hq hq₀ hu hEq hT hTU (c := c) (C := C)
    (zpow_pos (by norm_num) (j-3)) (zpow_right_mono₀ (by norm_num) (by omega : j-3 ≤ j+3))
  exact ⟨hB.1,hB.2.trans_eq (by rw [hLen]; rfl)⟩

theorem single_centralBand_log_radius {v : ℝ → Amb n → ℝ} {s c C t : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hcC : c ≤ C) {x : Amb n} (hx : x ∈ centralBand c C s v t) :
    |Real.log (v t x)-Real.log s| ≤ Components.radius c C := by
  have hp := (mul_pos hc hs).trans_le hx.1
  have hl := Real.log_le_log (mul_pos hc hs) hx.1
  have hu := Real.log_le_log hp hx.2
  rw [Real.log_mul hc.ne' hs.ne'] at hl
  rw [Real.log_mul (hc.trans_le hcC).ne' hs.ne'] at hu
  change |Real.log (v t x)-Real.log s| ≤ max |Real.log c| |Real.log C|
  exact abs_le.mpr ⟨(neg_le.mpr ((neg_le_abs _).trans (le_max_left _ _))).trans
    (by linarith only [hl]), (sub_le_iff_le_add.mpr hu).trans ((le_abs_self _).trans (le_max_right _ _))⟩

end YauGap.Geometry
