module
public import R532.ActualMixedFocusWitness

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 3000000

/-- The three sharp power tests in the original notation. The reciprocal
at infinity is interpreted as zero, not a limiting input exponent. -/
def actualMixedD (p q:ℝ≥0∞):ℝ:=(1/p).toReal-(1/q).toReal
def actualMixedP (α:ℝ)(p q:ℝ≥0∞):ℝ:=(1-α/2)*(1/p).toReal-(1-α)*(1/q).toReal
def actualMixedF (α:ℝ)(p q:ℝ≥0∞):ℝ:=α/2+(1-α)*(1/p).toReal-(1/q).toReal
def actualMixedCriticalOrder (α:ℝ)(p q:ℝ≥0∞):ℝ:=max (actualMixedD p q) (max (actualMixedP α p q) (actualMixedF α p q))

theorem actualMixed_three_tests {α s γ κ τ:ℝ}{p q:ℝ≥0∞}(hα:0<α)(hα1:α<1)(hp:1≤p)
    {U:Set ℝ}(hU:IsOpen U)(hUn:U.Nonempty)(H:actualMixedWeakBound α s γ κ τ p q U):
    ∀e∈({actualMixedD p q,actualMixedP α p q,actualMixedF α p q}:Finset ℝ),
      ∃C N₀:ℝ,∀N≥N₀,N^(e-s)≤C*actualLogWeight γ κ τ N:=by
  obtain ⟨d,b,hd,hb,hzero⟩:=actualMixed_zero_witness hα s γ κ τ p hU hUn
  obtain ⟨d',b',hd',hb',hmoving⟩:=actualMixed_moving_witness hα hα1 s γ κ τ p hU hUn
  obtain ⟨d'',b'',hd'',hb'',hfoc⟩:=actualMixed_focus_witness hα hα1 s γ κ τ hp hU hUn
  have HD:=actualMixedWitness_force hd zero_lt_one hb hzero H
  have HP:=actualMixedWitness_force hd' (div_pos hα (by norm_num : (0:ℝ)<4)) hb' hmoving H
  have HF:=actualMixedGeneralWitness_force hd'' zero_lt_one hb'' hfoc H
  intro e he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with he|he|he
  · subst e;simpa [actualMixedD] using HD
  · subst e;exact HP
  · subst e;simpa [actualMixedF] using HF

theorem actualMixed_necessary_power {α s γ κ τ:ℝ}{p q:ℝ≥0∞}(hα:0<α)(hα1:α<1)(hp:1≤p)
    {U:Set ℝ}(hU:IsOpen U)(hUn:U.Nonempty)(H:actualMixedWeakBound α s γ κ τ p q U):
    actualMixedCriticalOrder α p q≤s:=by
  have H':=actualMixed_three_tests hα hα1 hp hU hUn H
  unfold actualMixedCriticalOrder
  exact max_le (actualMixedWeak_force_power (H' _ (by simp)))
    (max_le (actualMixedWeak_force_power (H' _ (by simp))) (actualMixedWeak_force_power (H' _ (by simp))))

theorem actualMixed_necessary_critical_log {α γ:ℝ}{p q:ℝ≥0∞}(hα:0<α)(hα1:α<1)(hp:1≤p)
    {U:Set ℝ}(hU:IsOpen U)(hUn:U.Nonempty)
    (H:actualMixedWeakBound α (actualMixedCriticalOrder α p q) γ 0 0 p q U):0≤γ:=by
  have H':=actualMixed_three_tests hα hα1 hp hU hUn H
  have hMax:actualMixedCriticalOrder α p q∈({actualMixedD p q,actualMixedP α p q,actualMixedF α p q}:Finset ℝ):=by
    unfold actualMixedCriticalOrder
    rcases le_total (actualMixedD p q) (max (actualMixedP α p q) (actualMixedF α p q)) with h|h
    · rw [max_eq_right h]
      rcases le_total (actualMixedP α p q) (actualMixedF α p q) with h'|h'
      · rw [max_eq_right h'];simp
      · rw [max_eq_left h'];simp
    · rw [max_eq_left h];simp
  exact actualMixedWeak_force_log (H' _ hMax) rfl

end
end R532
