module

public import Gap.Moving.ActualBandLogTime
public import Gap.Moving.MovingPareto

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace YauGap.Moving

/-- (W:9), including its endpoint variant. The primitive is a positive
integral in physical heat time and logarithmic time is (t=exp w).
The bound depends only on the prescribed central band. -/
theorem actual_moving_heat_budget {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {c₀ C₀ T : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (hT : 0 < T)
    (hTU : 2*T ≤ ε^2/32) (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*T^48 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := fun t => (obstacleMeasure (weighted ρ) b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    let I := Iic (Real.log T)
    let B := ENNReal.ofReal ((96/94 : ℝ)*(bandLogTimeConstant c₀ C₀)*s)
    ((∫⁻ w in I, movingPareto (fun z => ∫⁻ l in Ioo 0 (z*Real.exp w),
        ENNReal.ofReal (measureHeat (σ (Real.exp w)) l x))) ≤ B) ∧
      (∫⁻ w in I, movingPareto (fun z =>
        ENNReal.ofReal ((z*Real.exp w)*measureHeat (σ (Real.exp w)) (z*Real.exp w) x))) ≤ B := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ := fun t => (obstacleMeasure (weighted ρ) b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
  let I := Iic (Real.log T)
  let C := (bandLogTimeConstant c₀ C₀)*s
  have hC : 0 ≤ C := by
    have hC₀ := hc.trans_le hcc
    have hlog' : 0 ≤ Real.log (C₀/c₀) := Real.log_nonneg ((one_le_div hc).mpr hcc)
    have hlog₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hDen : 0 < 1-Real.exp (-bandHeatExponent/2) := sub_pos.mpr
      (Real.exp_lt_one_iff.mpr (by unfold bandHeatExponent; norm_num))
    have hQ : 0 ≤ bandOccupationConstant c₀ C₀ := by
      dsimp only [bandOccupationConstant]
      exact div_nonneg (by unfold bandHeatExponent; positivity) hDen.le
    dsimp only [C,bandLogTimeConstant,bandHeatConstant]
    positivity
  obtain ⟨f,hf,he⟩ := exists_measurable_actual_band_heat hn p pair hs hε hb hM u q hq hq₀ hu c₀ C₀ T hTU hx
  let P := fun p : ℝ × ℝ => ∫⁻ l in Ioo 0 (p.2*Real.exp p.1), f (Real.exp p.1,l)
  let Q := fun p : ℝ × ℝ => ENNReal.ofReal (p.2*Real.exp p.1)*f (Real.exp p.1,p.2*Real.exp p.1)
  let P₀ := fun p : ℝ × ℝ => ∫⁻ l in Ioo 0 (p.2*Real.exp p.1),
    ENNReal.ofReal (measureHeat (σ (Real.exp p.1)) l x)
  let Q₀ := fun p : ℝ × ℝ => ENNReal.ofReal
    ((p.2*Real.exp p.1)*measureHeat (σ (Real.exp p.1)) (p.2*Real.exp p.1) x)
  have hPQ : Measurable P ∧ Measurable Q := moving_pareto_pair_measurable hf
  have ht (w : ℝ) (hw : w ∈ I) : Real.exp w ∈ Ioc 0 T :=
    ⟨Real.exp_pos _, (Real.le_log_iff_exp_le hT).mp hw⟩
  have hP (w : ℝ) (hw : w ∈ I) (z : ℝ) : P (w,z) = P₀ (w,z) := by
    change (∫⁻ l in Ioo 0 (z*Real.exp w), f (Real.exp w,l)) = _
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 (z*Real.exp w)) measurableSet_Ioo] with l hl
    exact he _ (ht w hw) l hl.1
  have hQ (w : ℝ) (hw : w ∈ I) (z : ℝ) (hz : 1 < z) : Q (w,z) = Q₀ (w,z) := by
    have hzT : 0 < z*Real.exp w := mul_pos (zero_lt_one.trans hz) (Real.exp_pos _)
    change ENNReal.ofReal (z*Real.exp w)*f (Real.exp w,z*Real.exp w) =
      ENNReal.ofReal ((z*Real.exp w)*measureHeat (σ (Real.exp w)) (z*Real.exp w) x)
    rw [he _ (ht w hw) _ hzT,← ENNReal.ofReal_mul hzT.le]
  have hPt (z : ℝ) (hz : 1 < z) : (∫⁻ w in I, P (w,z)) ≤ ENNReal.ofReal (C*z^2) := by
    have heq := lintegral_congr_ae ((ae_restrict_mem (μ := volume) (s := I) measurableSet_Iic).mono
      (fun w hw => hP w hw z))
    exact heq.trans_le (actual_band_log_time hn p pair hs hε hb hM u q hq hq₀ hu hc hcc hT hTU hsmall hz.le hx).1
  have hQt (z : ℝ) (hz : 1 < z) : (∫⁻ w in I, Q (w,z)) ≤ ENNReal.ofReal (C*z^2) := by
    have heq := lintegral_congr_ae ((ae_restrict_mem (μ := volume) (s := I) measurableSet_Iic).mono
      (fun w hw => hQ w hw z hz))
    exact heq.trans_le (actual_band_log_time hn p pair hs hε hb hM u q hq hq₀ hu hc hcc hT hTU hsmall hz.le hx).2
  have hEqP :
      (∫⁻ w in I, movingPareto (fun z => P₀ (w,z))) = ∫⁻ w in I, movingPareto (fun z => P (w,z)) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := I) measurableSet_Iic] with w hw
    exact congrArg movingPareto (funext fun z => (hP w hw z).symm)
  have hEqQ :
      (∫⁻ w in I, movingPareto (fun z => Q₀ (w,z))) = ∫⁻ w in I, movingPareto (fun z => Q (w,z)) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := I) measurableSet_Iic] with w hw
    unfold movingPareto
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1:ℝ)) measurableSet_Ioi] with z hz
    rw [hQ w hw z hz]
  change ((∫⁻ w in I, movingPareto (fun z => P₀ (w,z))) ≤ _) ∧
    (∫⁻ w in I, movingPareto (fun z => Q₀ (w,z))) ≤ _
  have hR : ENNReal.ofReal ((96/94 : ℝ)*C) =
      ENNReal.ofReal ((96/94 : ℝ)*(bandLogTimeConstant c₀ C₀)*s) := by
    congr 1
    dsimp only [C]
    ring
  constructor
  · rw [hEqP,← hR]
    exact movingPareto_lintegral_bound hPQ.1 hC hPt
  · rw [hEqQ,← hR]
    exact movingPareto_lintegral_bound hPQ.2 hC hQt

end YauGap.Moving
