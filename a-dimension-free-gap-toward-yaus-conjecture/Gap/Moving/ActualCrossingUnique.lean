module

public import Gap.Moving.ActualScalePrimitive
public import Gap.Moving.ActualLogScale

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace YauGap.Moving

/-- Each physical point crosses a specified central level at most once
before the fixed observation time. The cutoff is dimension-free. -/
theorem actual_central_crossing_unique {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {T α : ℝ} (hα : 0 < α) (hTU : 2*T ≤ ε^2/32)
    (hSmall : α*(2^52 : ℝ)*T^48 ≤ 1) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    Set.Subsingleton {t | t ∈ Ioc 0 T ∧ v t x = α*s} := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  change Set.Subsingleton {t | t ∈ Ioc 0 T ∧ v t x = α*s}
  intro a ha z hz
  have hStrict (l t : ℝ) (hl : l ∈ Ioc 0 T) (ht : t ∈ Ioc 0 T)
      (hLt : l < t) (hαt : v t x = α*s) : v l x < v t x := by
    have htU : 2*t ≤ ε^2/32 := (mul_le_mul_of_nonneg_left ht.2 (by norm_num)).trans hTU
    have hSmallt := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48)
      (show 0 ≤ α*(2^52:ℝ) by positivity)).trans hSmall
    have hCeil : v t x ≤ scaleCeiling s t/(2^52 : ℝ) := by
      rw [hαt,scaleCeiling]
      apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2^52)).mpr
      apply (le_div_iff₀ (pow_pos ht.1 48)).mpr
      have hh := mul_le_mul_of_nonneg_right hSmallt hs.le
      nlinarith only [hh]
    have hActive := (actual_scale_primitive_active hn p pair hs hε hb hM u q hq hq₀ hu ht.1 htU hx hCeil).1
    have hP := scale_power_upper (v := fun r => v r x) (a := (1/4 : ℝ)) hl.1 hLt.le (fun r hr => by
      have hr₀ : r ∈ Ioc 0 t := ⟨hl.1.trans_le hr.1,hr.2⟩
      have hrU : 2*r ≤ ε^2/32 := (mul_le_mul_of_nonneg_left hr.2 (by norm_num)).trans htU
      have hTemp := actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu hr₀.1 hrU hx
      have hD := actual_moving_scale_hasDerivAt hn p pair hs hε hb hM u q hq hu hr₀.1
        (by linarith only [hr₀.1,hrU]) hx
      change HasDerivAt (fun r => v r x) _ r at hD
      exact ⟨hTemp.1,(hD.log hTemp.1.ne').differentiableAt,(hTemp.2.2 (hActive r hr₀)).1⟩)
    change v l x ≤ v t x*(l/t)^(1/4 : ℝ) at hP
    have hp : (l/t)^(1/4 : ℝ) < 1 := Real.rpow_lt_one (div_nonneg hl.1.le ht.1.le)
      ((div_lt_one ht.1).mpr hLt) (by norm_num)
    exact hP.trans_lt (mul_lt_of_lt_one_right (by rw [hαt]; positivity) hp)
  rcases lt_trichotomy a z with h | h | h
  · have hh := hStrict a z ha.1 hz.1 h hz.2
    rw [ha.2,hz.2] at hh
    exact (lt_irrefl _ hh).elim
  · exact h
  · have hh := hStrict z a hz.1 ha.1 h ha.2
    rw [ha.2,hz.2] at hh
    exact (lt_irrefl _ hh).elim

end YauGap.Moving
