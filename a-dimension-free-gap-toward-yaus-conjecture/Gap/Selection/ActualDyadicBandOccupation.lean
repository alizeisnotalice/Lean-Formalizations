module

public import Gap.Selection.LocalizedActualScale
public import Gap.Moving.LogBandLength

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

/-- Literal occupation bound for each actual dyadic band. The index
only shifts the range of the positive spatial scale. -/
theorem actual_dyadic_band_occupation {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {T : ℝ} (hTU : 2*T ≤ ε^2/32) (j : ℤ) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    volume {a : ℝ | Real.exp a ≤ T ∧
      (j:ℝ)*Real.log 2 ≤ Real.log (v (Real.exp a) x)-Real.log s ∧
      Real.log (v (Real.exp a) x)-Real.log s < ((j:ℝ)+1)*Real.log 2} ≤
      ENNReal.ofReal (8*Real.log 2+Real.log (2^53)/48) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let c₀ := Real.exp ((j:ℝ)*Real.log 2)
  let C₀ := Real.exp (((j:ℝ)+1)*Real.log 2)
  have hc : 0 < c₀ := Real.exp_pos _
  have hC : 0 < C₀ := Real.exp_pos _
  have hCC : C₀ = 2*c₀ := by
    unfold C₀ c₀
    rw [add_mul,one_mul,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2),mul_comm]
  have hCC' : c₀ ≤ C₀ := by
    rw [hCC]
    linarith only [hc]
  have h := actual_log_band_length hn p pair hs hε hb hM u q hq hq₀ hu hc hCC' hTU hx
  let S := {a : ℝ | Real.exp a ≤ T ∧
      (j:ℝ)*Real.log 2 ≤ Real.log (v (Real.exp a) x)-Real.log s ∧
      Real.log (v (Real.exp a) x)-Real.log s < ((j:ℝ)+1)*Real.log 2}
  change volume S ≤ _
  have hSub : S ⊆ {a : ℝ | Real.exp a ≤ T ∧ c₀*s ≤ v (Real.exp a) x ∧ v (Real.exp a) x ≤ C₀*s} := by
    intro a ha
    have ht : 0 < Real.exp a := Real.exp_pos _
    have htU : 2*Real.exp a ≤ ε^2/32 := by linarith only [ha.1,hTU]
    have hv : 0 < v (Real.exp a) x :=
      (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx).1
    have hV := Real.exp_log hv
    have hS := Real.exp_log hs
    have h₁ := Real.exp_le_exp.mpr ha.2.1
    have h₂ := Real.exp_le_exp.mpr ha.2.2.le
    rw [Real.exp_sub,hV,hS] at h₁ h₂
    exact ⟨ha.1,(le_div_iff₀ hs).1 h₁,(div_le_iff₀ hs).1 h₂⟩
  change volume {a : ℝ | Real.exp a ≤ T ∧ c₀*s ≤ v (Real.exp a) x ∧ v (Real.exp a) x ≤ C₀*s}
    ≤ ENNReal.ofReal (8*Real.log (C₀/c₀)+Real.log ((2^52)*C₀/c₀)/48) at h
  rw [hCC,show 2*c₀/c₀ = 2 by field_simp [hc.ne'],
    show (2:ℝ)^52*(2*c₀)/c₀ = 2^53 by rw [pow_succ]; field_simp [hc.ne']] at h
  rw [hCC] at hSub
  exact (measure_mono hSub).trans h

end YauGap.Selection
