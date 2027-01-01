module

public import Gap.Moving.GaussianOccupation
public import Gap.Moving.LogBandLength

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace YauGap.Moving

/-- The logarithmic Gaussian occupation bound for the actual moving level. -/
theorem actual_logBand_gaussian_occupation {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {c₀ C₀ T r a : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (hT : 0 < T)
    (hTU : 2*T ≤ ε^2/32) (hr : 0 < r) (ha : 0 ≤ a) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let L := 20*(1+Real.log (C₀/c₀)+(52:ℝ)*Real.log 2)
    (∫⁻ w in Iic (Real.log T), ENNReal.ofReal (Real.exp
      (-(r*max 0 (logBandDistance (Real.log (c₀*s)) (Real.log (C₀*s))
        (Real.log (v (Real.exp w) x))-a)^2)))) ≤
      ENNReal.ofReal (Real.exp (2*r)*L*(1+a)*(1+2/r)/(1-Real.exp (-r/2))) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let I := Iic (Real.log T)
  let g := fun w => Real.log (v (Real.exp w) x)
  let g₀ := I.piecewise g (fun _ => 0)
  let d := fun w => logBandDistance (Real.log (c₀*s)) (Real.log (C₀*s)) (g w)
  let d₀ := fun w => logBandDistance (Real.log (c₀*s)) (Real.log (C₀*s)) (g₀ w)
  let L := 20*(1+Real.log (C₀/c₀)+(52:ℝ)*Real.log 2)
  have hI : MeasurableSet I := measurableSet_Iic
  have ht (w : ℝ) (hw : w ∈ I) : Real.exp w ≤ T := (Real.le_log_iff_exp_le hT).mp hw
  have hU (w : ℝ) (hw : w ∈ I) : 2*Real.exp w ≤ ε^2/32 := by linarith only [hTU,ht w hw]
  have hp (w : ℝ) (hw : w ∈ I) : 0 < v (Real.exp w) x :=
    (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu (Real.exp_pos _)
      (hU w hw) hx).1
  have hg : ContinuousOn g I := by
    intro w hw
    have hD : Real.exp w < ε^2/32 := by
      linarith only [hU w hw,Real.exp_pos w]
    have h := actual_moving_scale_hasDerivAt hn p pair hs hε hb hM u q hq hu (Real.exp_pos _)
      hD hx
    change HasDerivAt (fun t => v t x) _ (Real.exp w) at h
    exact ((h.log (hp w hw).ne').continuousAt.comp (f := Real.exp) Real.continuous_exp.continuousAt).continuousWithinAt
  have hg₀ : Measurable g₀ := hg.measurable_piecewise continuous_const.continuousOn hI
  have hd₀ : Measurable d₀ := by
    dsimp only [d₀,logBandDistance]
    exact measurable_const.max ((measurable_const.sub hg₀).max (hg₀.sub measurable_const))
  have hC := hc.trans_le hcc
  have hR : 0 ≤ Real.log (C₀/c₀) := Real.log_nonneg ((one_le_div hc).mpr hcc)
  have h₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hde (w : ℝ) (hw : w ∈ I) : d₀ w = d w := by
    dsimp only [d₀,d,g₀]
    rw [piecewise_eq_of_mem I g (fun _ => 0) hw]
  have hOcc (B : ℝ) (hB : 0 ≤ B) :
      (volume.restrict I) {w | d₀ w ≤ B} ≤ ENNReal.ofReal (L*(1+B)) := by
    let c := c₀*Real.exp (-B)
    let C := C₀*Real.exp B
    have hc' : 0 < c := mul_pos hc (Real.exp_pos _)
    have hC' : 0 < C := mul_pos hC (Real.exp_pos _)
    have hcc' : c ≤ C := mul_le_mul hcc (Real.exp_le_exp.mpr (by linarith only [hB]))
      (Real.exp_nonneg _) hC.le
    have hLo : Real.log (c*s) = Real.log (c₀*s)-B := by
      dsimp only [c]
      rw [show c₀*Real.exp (-B)*s=(c₀*s)*Real.exp (-B) by ring,
        Real.log_mul (mul_pos hc hs).ne' (Real.exp_pos _).ne',Real.log_exp]
      ring
    have hHi : Real.log (C*s) = Real.log (C₀*s)+B := by
      dsimp only [C]
      rw [show C₀*Real.exp B*s=(C₀*s)*Real.exp B by ring,
        Real.log_mul (mul_pos hC hs).ne' (Real.exp_pos _).ne',Real.log_exp]
    have hSub : {w | d₀ w ≤ B} ∩ I ⊆
        {w | Real.exp w ≤ T ∧ c*s ≤ v (Real.exp w) x ∧ v (Real.exp w) x ≤ C*s} := by
      intro w hw
      have hd : d w ≤ B := (hde w hw.2) ▸ hw.1
      have hlim := (logBandDistance_le_iff hB).mp hd
      change Real.log (c₀*s)-B ≤ g w ∧ g w ≤ Real.log (C₀*s)+B at hlim
      rw [← hLo,← hHi] at hlim
      exact ⟨ht w hw.2, (Real.log_le_log_iff (mul_pos hc' hs) (hp w hw.2)).mp hlim.1,
        (Real.log_le_log_iff (hp w hw.2) (mul_pos hC' hs)).mp hlim.2⟩
    rw [Measure.restrict_apply (measurableSet_le hd₀ measurable_const)]
    refine (measure_mono hSub).trans ((actual_log_band_length hn p pair hs hε hb hM u q hq hq₀ hu
      hc' hcc' hTU hx).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    have hlog : Real.log (C/c) = Real.log (C₀/c₀)+2*B := by
      rw [Real.log_div hC'.ne' hc'.ne',Real.log_div hC.ne' hc.ne']
      dsimp only [C,c]
      rw [Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_mul hc.ne' (Real.exp_pos _).ne',
        Real.log_exp,Real.log_exp]
      ring
    have hlog' : Real.log ((2^52 : ℝ)*C/c) = (52:ℝ)*Real.log 2+Real.log (C₀/c₀)+2*B := by
      rw [mul_div_assoc,Real.log_mul (by norm_num : (2^52 : ℝ) ≠ 0)
        (div_pos hC' hc').ne',hlog,Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      ring
    rw [hlog,hlog']
    dsimp only [L]
    have h₃ := mul_nonneg hR hB
    have h₄ := mul_nonneg h₂ hB
    nlinarith only [h₂,hR,hB,h₃,h₄]
  have h := gaussian_occupation_lintegral hd₀ hL hr hOcc ha
  change (∫⁻ w in I, ENNReal.ofReal (Real.exp (-(r*max 0 (d w-a)^2)))) ≤ _
  have he : (∫⁻ w in I, ENNReal.ofReal (Real.exp (-(r*max 0 (d w-a)^2)))) =
      (∫⁻ w in I, ENNReal.ofReal (Real.exp (-(r*max 0 (d₀ w-a)^2)))) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hI] with w hw
    rw [hde w hw]
  exact he.trans_le h

end YauGap.Moving
