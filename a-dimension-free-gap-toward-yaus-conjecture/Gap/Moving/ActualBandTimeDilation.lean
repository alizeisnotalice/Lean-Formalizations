module

public import Gap.Moving.ActualBandHeatMeasurable
public import Gap.Moving.HeatTimeEnvelope

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace YauGap.Moving

/-- For a single moving time and dilation, bound the heat primitive and its
endpoint simultaneously by the same Gaussian and cutoff envelope. -/
theorem actual_band_time_dilation {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {c₀ C₀ t z : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t)
    (htU : 2*t ≤ ε^2/32) (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    (hz : 1 ≤ z) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := (obstacleMeasure (weighted ρ) b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    let D := logBandDistance (Real.log (c₀*s)) (Real.log (C₀*s)) (Real.log (v t x))
    let G := Real.exp (-(bandHeatExponent*max 0 (D-144*Real.log z)^2))
    let E := if ε^2/32 < 2*(z*t) then (1 : ℝ) else 0
    let L := ENNReal.ofReal (5*(bandHeatConstant C₀)*s*z*(G+E))
    ((∫⁻ l in Ioo 0 (z*t), ENNReal.ofReal (measureHeat σ l x)) ≤ L) ∧
      ENNReal.ofReal ((z*t)*measureHeat σ (z*t) x) ≤ L := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ := (obstacleMeasure (weighted ρ) b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
  let D := logBandDistance (Real.log (c₀*s)) (Real.log (C₀*s)) (Real.log (v t x))
  let G := Real.exp (-(bandHeatExponent*max 0 (D-144*Real.log z)^2))
  let E := if ε^2/32 < 2*(z*t) then (1 : ℝ) else 0
  let H := bandHeatConstant C₀
  let K := H*(s/t)*(G+E)
  let L := ENNReal.ofReal (5*H*s*z*(G+E))
  let J := Ioo (0:ℝ) (z*t)
  let R := fun l : ℝ => 1+(t/l)^(3/4 : ℝ)
  have hC := hc.trans_le hcc
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  have hzt := mul_pos hz₀ ht
  have hE : 0 ≤ E := by dsimp only [E]; split <;> norm_num
  have hG : 0 ≤ G := Real.exp_nonneg _
  have hH : 0 ≤ H := by dsimp [H,bandHeatConstant]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hR : Measurable (fun l => ENNReal.ofReal (R l)) := by
    dsimp only [R]
    fun_prop
  have hAll (l : ℝ) (hl : 0 < l) (hle : l ≤ z*t) :
      measureHeat σ l x ≤ K*R l := by
    have h := actual_band_heat_envelope hn p pair hs hε hb hM u q hq hq₀ hu hc hcc ht hl htU hsmall hz hle hx
    change measureHeat σ l x ≤ H*(s/t)*R l*(G+E) at h
    exact h.trans_eq (by dsimp only [K]; ring)
  have hEq : K*(5*z*t)=5*H*s*z*(G+E) := by
    dsimp only [K]
    field_simp [ht.ne']
    <;> ring
  change ((∫⁻ l in J, ENNReal.ofReal (measureHeat σ l x)) ≤ L) ∧
    ENNReal.ofReal ((z*t)*measureHeat σ (z*t) x) ≤ L
  constructor
  · calc
      _ ≤ ∫⁻ l in J, ENNReal.ofReal K * ENNReal.ofReal (R l) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo] with l hl
        rw [← ENNReal.ofReal_mul hK]
        exact ENNReal.ofReal_le_ofReal (hAll l hl.1 hl.2.le)
      _ = ENNReal.ofReal K * (∫⁻ l in J, ENNReal.ofReal (R l)) := lintegral_const_mul _ hR
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal (5*z*t) :=
        mul_le_mul_right (short_heat_envelope_lintegral ht hz) _
      _ = L := by rw [← ENNReal.ofReal_mul hK,hEq]
  · have hR₂ : R (z*t) ≤ 5 := by
      have he : t/(z*t) ≤ 1 := (div_le_one hzt).mpr (le_mul_of_one_le_left ht.le hz)
      have hp := Real.rpow_le_rpow (div_nonneg ht.le hzt.le) he (by norm_num : 0 ≤ (3/4:ℝ))
      rw [Real.one_rpow] at hp
      dsimp only [R]
      linarith only [hp]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (z*t)*(K*R (z*t)) := mul_le_mul_of_nonneg_left (hAll _ hzt le_rfl) hzt.le
      _ ≤ (z*t)*(K*5) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR₂ hK) hzt.le
      _ = K*(5*z*t) := by ring
      _ = _ := hEq

end YauGap.Moving
