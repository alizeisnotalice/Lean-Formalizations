module

public import Gap.Moving.ActualBandHeatGlobal

@[expose] public noncomputable section

open MeasureTheory Set

namespace YauGap.Moving

/-- A common absolute constant in the density estimates for both short and
long heat times. Its only parameter is the upper endpoint of the central band. -/
def bandHeatConstant (C₀ : ℝ) : ℝ :=
  72*C₀*Real.exp (1935000+(480000 : ℝ)^2/983040000)

def bandHeatExponent : ℝ := 1/983040000

/-- The unified (W:8) envelope at all smaller heat times, before averaging in
the dilation parameter. -/
theorem actual_band_heat_envelope {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {c₀ C₀ t l z : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t) (hl : 0 < l)
    (htU : 2*t ≤ ε^2/32) (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    (hz : 1 ≤ z) (hlz : l ≤ z*t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := (obstacleMeasure (weighted ρ) b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    let D := logBandDistance (Real.log (c₀*s)) (Real.log (C₀*s)) (Real.log (v t x))
    let G := Real.exp (-(bandHeatExponent*max 0 (D-144*Real.log z)^2))
    let E := if ε^2/32 < 2*(z*t) then (1 : ℝ) else 0
    measureHeat σ l x ≤ (bandHeatConstant C₀)*(s/t)*(1+(t/l)^(3/4 : ℝ))*(G+E) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ := (obstacleMeasure (weighted ρ) b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
  let D := logBandDistance (Real.log (c₀*s)) (Real.log (C₀*s)) (Real.log (v t x))
  let G := Real.exp (-(bandHeatExponent*max 0 (D-144*Real.log z)^2))
  let E := if ε^2/32 < 2*(z*t) then (1 : ℝ) else 0
  let K := 24*C₀*Real.exp 1935000
  let H := bandHeatConstant C₀
  let R := (t/l)^(3/4 : ℝ)
  have hR : 0 ≤ R := Real.rpow_nonneg (div_nonneg ht.le hl.le) _
  have hE : 0 ≤ E := by dsimp only [E]; split <;> norm_num
  have hG : 0 ≤ G := Real.exp_nonneg _
  have hC := hc.trans_le hcc
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hHK : K ≤ H := by
    dsimp only [H,bandHeatConstant,K]
    have hExp : Real.exp 1935000 ≤ Real.exp (1935000+(480000:ℝ)^2/983040000) :=
      Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
    exact mul_le_mul (by linarith only [hC]) hExp (Real.exp_nonneg _) (by positivity)
  have hH := hK.trans hHK
  have hst := div_nonneg hs.le ht.le
  have h₀ : 0 ≤ D := le_max_left _ _
  have h₁ : max 0 (D-144*Real.log z) ≤ D :=
    max_le h₀ (sub_le_self D (mul_nonneg (by norm_num) (Real.log_nonneg hz)))
  change measureHeat σ l x ≤ H*(s/t)*(1+R)*(G+E)
  by_cases hlt : l ≤ t
  · have hshort := actual_short_time_band_heat hn p pair hs hε hb hM u q hq hq₀ hu hc hcc ht htU
      hsmall ⟨hl,hlt⟩ hx
    change measureHeat σ l x ≤ K*(s/t)*R*Real.exp (-(D^2/245760000)) at hshort
    have hGauss : Real.exp (-(D^2/245760000)) ≤ G := by
      dsimp only [G,bandHeatExponent]
      apply Real.exp_le_exp.mpr
      have hsq := pow_le_pow_left₀ (le_max_left 0 (D-144*Real.log z)) h₁ 2
      nlinarith only [hsq,sq_nonneg D]
    calc
      _ ≤ _ := hshort
      _ ≤ H*(s/t)*(1+R)*(G+E) := by
        have h₁ := mul_le_mul_of_nonneg_right hHK hst
        have h₂ := mul_le_mul h₁ (le_add_of_nonneg_left zero_le_one)
          hR (mul_nonneg hH hst)
        exact mul_le_mul h₂ (hGauss.trans (le_add_of_nonneg_right hE)) (Real.exp_nonneg _)
          (by positivity)
  · by_cases hlU : 2*l ≤ ε^2/32
    · have hlong := actual_long_time_band_heat hn p pair hs hε hb hM u q hq hq₀ hu hc hcc ht
        (le_of_not_ge hlt) hlU hsmall hx
      let d := max 0 (D-144*Real.log (l/t))
      change measureHeat σ l x ≤ H*(s/t)*Real.exp (-(d^2/983040000)) at hlong
      have hLog : Real.log (l/t) ≤ Real.log z :=
        Real.log_le_log (div_pos hl ht) ((div_le_iff₀ ht).mpr hlz)
      have hd : max 0 (D-144*Real.log z) ≤ d := by dsimp only [d]; gcongr
      have hGauss : Real.exp (-(d^2/983040000)) ≤ G := by
        dsimp only [G,bandHeatExponent]
        apply Real.exp_le_exp.mpr
        have hsq := pow_le_pow_left₀ (le_max_left 0 (D-144*Real.log z)) hd 2
        linarith only [hsq]
      calc
        _ ≤ _ := hlong
        _ ≤ H*(s/t)*G := mul_le_mul_of_nonneg_left hGauss (mul_nonneg hH hst)
        _ ≤ H*(s/t)*(1+R)*(G+E) := by
          have h₁ := le_mul_of_one_le_right (mul_nonneg hH hst)
            (show 1 ≤ 1+R from le_add_of_nonneg_right hR)
          exact mul_le_mul h₁ (le_add_of_nonneg_right hE) hG (by positivity)
    · have hg := actual_global_time_band_heat hn p pair hs hε hb hM u q hq hq₀ hu hc hcc ht
        (le_of_not_ge hlt) htU hsmall hx
      change measureHeat σ l x ≤ K*(s/t) at hg
      have hE₁ : E = 1 := by
        dsimp only [E]
        exact if_pos ((lt_of_not_ge hlU).trans_le (mul_le_mul_of_nonneg_left hlz (by norm_num)))
      calc
        _ ≤ _ := hg
        _ ≤ H*(s/t) := mul_le_mul_of_nonneg_right hHK hst
        _ ≤ H*(s/t)*(1+R) := le_mul_of_one_le_right (mul_nonneg hH hst) (le_add_of_nonneg_right hR)
        _ ≤ H*(s/t)*(1+R)*(G+E) := le_mul_of_one_le_right (by positivity) (by rw [hE₁]; linarith only [hG])

end YauGap.Moving
