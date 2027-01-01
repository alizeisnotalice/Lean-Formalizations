module

public import Gap.Moving.ActualBandTimeDilation
public import Gap.Moving.ActualGaussianOccupation

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace YauGap.Moving

/-- Logarithmic occupation cost for the Gaussian part of the heat densities. -/
def bandOccupationConstant (c₀ C₀ : ℝ) : ℝ :=
  let r := bandHeatExponent
  Real.exp (2*r)*(20*(1+Real.log (C₀/c₀)+(52:ℝ)*Real.log 2))*(1+2/r)/(1-Real.exp (-r/2))

def bandLogTimeConstant (c₀ C₀ : ℝ) : ℝ :=
  5*(bandHeatConstant C₀)*(145*bandOccupationConstant c₀ C₀+1)

/-- The logarithmic time integrals of the heat primitive and the endpoint
each have an absolute quadratic envelope in the dilation parameter. -/
theorem actual_band_log_time {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {c₀ C₀ T z : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (hT : 0 < T)
    (hTU : 2*T ≤ ε^2/32) (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*T^48 ≤ 1)
    (hz : 1 ≤ z) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := fun t => (obstacleMeasure (weighted ρ) b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    let I := Iic (Real.log T)
    let B := ENNReal.ofReal ((bandLogTimeConstant c₀ C₀)*s*z^2)
    ((∫⁻ w in I, ∫⁻ l in Ioo 0 (z*Real.exp w), ENNReal.ofReal (measureHeat (σ (Real.exp w)) l x)) ≤ B) ∧
      (∫⁻ w in I, ENNReal.ofReal ((z*Real.exp w)*measureHeat (σ (Real.exp w)) (z*Real.exp w) x)) ≤ B := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ := fun t => (obstacleMeasure (weighted ρ) b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
  let I := Iic (Real.log T)
  let r := bandHeatExponent
  let Q := bandOccupationConstant c₀ C₀
  let K := 5*(bandHeatConstant C₀)*s*z
  let G := fun w : ℝ => Real.exp (-(r*max 0 (logBandDistance (Real.log (c₀*s)) (Real.log (C₀*s))
    (Real.log (v (Real.exp w) x))-144*Real.log z)^2))
  let E := fun w : ℝ => if ε^2/32 < 2*(z*Real.exp w) then (1 : ℝ) else 0
  have hC := hc.trans_le hcc
  have hz₀ := zero_lt_one.trans_le hz
  have hLog := Real.log_nonneg hz
  have hQ : 0 ≤ Q := by
    have hlog' : 0 ≤ Real.log (C₀/c₀) := Real.log_nonneg ((one_le_div hc).mpr hcc)
    have hlog₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hDen : 0 < 1-Real.exp (-r/2) := sub_pos.mpr
      (Real.exp_lt_one_iff.mpr (by dsimp [r,bandHeatExponent]; norm_num))
    dsimp only [Q,bandOccupationConstant]
    exact div_nonneg (by unfold bandHeatExponent; positivity) hDen.le
  have hK : 0 ≤ K := by dsimp [K,bandHeatConstant]; positivity
  have hG (w : ℝ) : 0 ≤ G w := Real.exp_nonneg _
  have hE (w : ℝ) : 0 ≤ E w := by dsimp only [E]; split <;> norm_num
  have hEM : Measurable (fun w => ENNReal.ofReal (E w)) := by
    apply ENNReal.measurable_ofReal.comp
    have he : MeasurableSet {w : ℝ | ε^2/32 < 2*(z*Real.exp w)} :=
      measurableSet_lt measurable_const (by fun_prop)
    exact measurable_const.piecewise he measurable_const
  have hO := actual_logBand_gaussian_occupation hn p pair hs hε hb hM u q hq hq₀ hu hc hcc hT hTU
    (r := r) (a := 144*Real.log z) (by dsimp [r,bandHeatExponent]; positivity)
    (mul_nonneg (by norm_num) hLog) hx
  have hOE : (∫⁻ w in I, ENNReal.ofReal (G w)) ≤ ENNReal.ofReal (Q*(1+144*Real.log z)) := by
    change (∫⁻ w in I, ENNReal.ofReal (G w)) ≤ _ at hO
    exact hO.trans_eq (by congr 1; dsimp only [Q,bandOccupationConstant,r]; ring)
  have hLogZ : Real.log z ≤ z := (Real.log_le_sub_one_of_pos hz₀).trans (sub_le_self _ zero_le_one)
  have hBudget :
      (∫⁻ w in I, ENNReal.ofReal (K*(G w+E w))) ≤ ENNReal.ofReal ((bandLogTimeConstant c₀ C₀)*s*z^2) := by
    simp_rw [ENNReal.ofReal_mul hK,ENNReal.ofReal_add (hG _) (hE _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right _ hEM]
    calc
      _ ≤ ENNReal.ofReal K*(ENNReal.ofReal (Q*(1+144*Real.log z))+ENNReal.ofReal (Real.log z)) :=
        mul_le_mul_right (add_le_add hOE (late_heat_lintegral hT hTU hz)) _
      _ = ENNReal.ofReal (K*(Q*(1+144*Real.log z)+Real.log z)) := by
        rw [← ENNReal.ofReal_add (by positivity) hLog,← ENNReal.ofReal_mul hK]
      _ ≤ ENNReal.ofReal ((bandLogTimeConstant c₀ C₀)*s*z^2) := by
        apply ENNReal.ofReal_le_ofReal
        have hLog' : 1+144*Real.log z ≤ 145*z := by linarith only [hLogZ,hz]
        have hh := add_le_add (mul_le_mul_of_nonneg_left hLog' hQ) hLogZ
        refine (mul_le_mul_of_nonneg_left hh hK).trans_eq ?_
        dsimp only [K,bandLogTimeConstant,Q]
        ring
  have hPoint (w : ℝ) (hw : w ∈ I) :
      ((∫⁻ l in Ioo 0 (z*Real.exp w), ENNReal.ofReal (measureHeat (σ (Real.exp w)) l x)) ≤
        ENNReal.ofReal (K*(G w+E w))) ∧
      ENNReal.ofReal ((z*Real.exp w)*measureHeat (σ (Real.exp w)) (z*Real.exp w) x) ≤
        ENNReal.ofReal (K*(G w+E w)) := by
    have ht := Real.exp_pos w
    have htT := (Real.le_log_iff_exp_le hT).mp hw
    have hsmall' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htT 48)
      (show 0 ≤ C₀*Real.exp 1920000*(2^52 : ℝ) by positivity)).trans hsmall
    exact actual_band_time_dilation hn p pair hs hε hb hM u q hq hq₀ hu hc hcc ht
      (by linarith only [htT,hTU]) hsmall' hz hx
  change ((∫⁻ w in I, ∫⁻ l in Ioo 0 (z*Real.exp w), ENNReal.ofReal (measureHeat (σ (Real.exp w)) l x)) ≤ _) ∧
    (∫⁻ w in I, ENNReal.ofReal ((z*Real.exp w)*measureHeat (σ (Real.exp w)) (z*Real.exp w) x)) ≤ _
  constructor
  · exact (lintegral_mono_ae ((ae_restrict_mem measurableSet_Iic).mono
      (fun w hw => (hPoint w hw).1))).trans hBudget
  · exact (lintegral_mono_ae ((ae_restrict_mem measurableSet_Iic).mono
      (fun w hw => (hPoint w hw).2))).trans hBudget

end YauGap.Moving
