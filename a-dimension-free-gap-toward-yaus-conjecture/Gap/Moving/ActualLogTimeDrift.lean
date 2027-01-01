module

public import Gap.Moving.ActualScaleDerivative
public import Gap.Moving.ScalePrimitiveBounds

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace YauGap.Moving

/-- Both log-time speed bounds integrated on a positive time interval. -/
theorem actual_log_scale_time_drift {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {t l : ℝ} (ht : 0 < t) (htl : t ≤ l) (hlU : 2*l ≤ ε^2/32)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    (-48 : ℝ)*Real.log (l/t) ≤ Real.log (v l x)-Real.log (v t x) ∧
      Real.log (v l x)-Real.log (v t x) ≤ 96*Real.log (l/t) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let f := fun r => v r x
  have hpos (r : ℝ) (hr : r ∈ Icc t l) : 0 < r := ht.trans_le hr.1
  have htwo (r : ℝ) (hr : r ∈ Icc t l) : 2*r ≤ ε^2/32 :=
    (mul_le_mul_of_nonneg_left hr.2 (by norm_num)).trans hlU
  have htemp (r : ℝ) (hr : r ∈ Icc t l) :=
    actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu (hpos r hr) (htwo r hr) hx
  have hD (r : ℝ) (hr : r ∈ Icc t l) : DifferentiableAt ℝ (fun w => Real.log (f w)) r := by
    have hrU : r < ε^2/32 := by linarith only [htwo r hr,hpos r hr]
    have hh := actual_moving_scale_hasDerivAt hn p pair hs hε hb hM u q hq hu (hpos r hr) hrU hx
    change HasDerivAt f _ r at hh
    exact (hh.log (htemp r hr).1.ne').differentiableAt
  have hTp : 0 < f t := (htemp t ⟨le_rfl,htl⟩).1
  have hLp : 0 < f l := (htemp l ⟨htl,le_rfl⟩).1
  have htl₀ : 0 < t/l := div_pos ht (ht.trans_le htl)
  have hU := scale_power_upper (v := f) (a := -48) ht htl
    (fun r hr => ⟨(htemp r hr).1,hD r hr,(htemp r hr).2.1.1⟩)
  have hL := scale_power_lower (v := f) (a := 96) ht htl
    (fun r hr => ⟨(htemp r hr).1,hD r hr,(htemp r hr).2.1.2⟩)
  have hUlog := (Real.log_le_log_iff hTp (mul_pos hLp (Real.rpow_pos_of_pos htl₀ _))).mpr hU
  have hLlog := (Real.log_le_log_iff (mul_pos hLp (Real.rpow_pos_of_pos htl₀ _)) hTp).mpr hL
  rw [Real.log_mul hLp.ne' (Real.rpow_pos_of_pos htl₀ _).ne',Real.log_rpow htl₀] at hUlog hLlog
  have he : Real.log (t/l) = -Real.log (l/t) := by
    rw [Real.log_div ht.ne' (ht.trans_le htl).ne',Real.log_div (ht.trans_le htl).ne' ht.ne']
    ring
  rw [he] at hUlog hLlog
  change (-48 : ℝ)*Real.log (l/t) ≤ Real.log (f l)-Real.log (f t) ∧ _
  exact ⟨by linarith only [hUlog],by linarith only [hLlog]⟩

end YauGap.Moving
