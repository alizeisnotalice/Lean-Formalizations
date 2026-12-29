module
public import R532.MixedNecessityLocalFamily

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

theorem mixedNecessity_local_power_budget {α s γ κ τ:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hp:1≤p){U:Set ℝ}(hU:IsOpen U)(hUn:U.Nonempty)
    (hWeak:actualMixedWeakBound α s γ κ τ p q U):
    ∃C N₀:ℝ,∀N≥N₀,N^(α/2-α*(1/q).toReal-s)≤C*actualLogWeight γ κ τ N:=by
  let v:=(1/q).toReal
  obtain ⟨d,b,e,hd,hb,he,H⟩:=mixedNecessity_local_family hα hα1 s γ κ τ hp hU hUn
  obtain ⟨C,hC,hTest⟩:=actualMixedWeak_real_test hWeak
  obtain ⟨N₀,hN₀⟩:=eventually_atTop.mp H
  let K:=C*b/(d*e^v)
  have heV:0<e^v:=Real.rpow_pos_of_pos he _
  refine ⟨K,max 1 N₀,?_⟩
  intro N hN
  have hN0:0<N:=zero_lt_one.trans_le ((le_max_left _ _).trans hN)
  obtain ⟨f,G,hG,hSub,hG0,hGfin,hμ,hNorm,hGood⟩:=hN₀ N ((le_max_right _ _).trans hN)
  have hW:=actualLogWeight_pos γ κ τ N
  let L:=d*N^(-s)/actualLogWeight γ κ τ N
  have hL:0<L:=by unfold L; positivity
  have H1:=hTest f G hG hSub hG0 hGfin L hL hGood
  have HB:=H1.trans (mul_le_mul_of_nonneg_left hNorm hC.le)
  have hM:(e*N^(-α))^v≤(volume.real G)^v:=
    Real.rpow_le_rpow (by positivity) hμ ENNReal.toReal_nonneg
  have HC:= (mul_le_mul_of_nonneg_left hM hL.le).trans HB
  rw [Real.mul_rpow he.le (Real.rpow_nonneg hN0.le _),←Real.rpow_mul hN0.le] at HC
  unfold L at HC
  have hF:0<N^(-α/2):=Real.rpow_pos_of_pos hN0 _
  have HP:N^(α/2-α*v-s)*N^(-α/2)=N^(-s)*N^(-α*v):=by
    rw [←Real.rpow_add hN0,←Real.rpow_add hN0]
    congr 1
    ring
  have HD:d*e^v*N^(α/2-α*v-s)≤C*b*actualLogWeight γ κ τ N:=by
    apply le_of_mul_le_mul_right _ hF
    have H:=mul_le_mul_of_nonneg_right HC hW.le
    calc
      _=d*e^v*(N^(α/2-α*v-s)*N^(-α/2)):=by ring
      _=d*e^v*(N^(-s)*N^(-α*v)):=by rw [HP]
      _=(d*N^(-s)/actualLogWeight γ κ τ N*(e^v*N^(-α*v)))*actualLogWeight γ κ τ N:=by field_simp [hW.ne'] <;> ring
      _≤_:=by simpa only [mul_assoc,mul_comm,mul_left_comm] using H
  apply le_of_mul_le_mul_left _ (mul_pos hd heV)
  calc
    _≤_:=HD
    _=d*e^v*(K*actualLogWeight γ κ τ N):=by unfold K;field_simp [hd.ne',heV.ne'] <;> ring

theorem mixedNecessity_local_power {α s γ κ τ:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hp:1≤p){U:Set ℝ}(hU:IsOpen U)(hUn:U.Nonempty)
    (hWeak:actualMixedWeakBound α s γ κ τ p q U):
    α*(1/2-(1/q).toReal)≤s:=by
  have H:=actualMixedWeak_force_power (mixedNecessity_local_power_budget hα hα1 hp hU hUn hWeak)
  linarith

theorem mixedNecessity_local_critical_log {α s γ:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hp:1≤p){U:Set ℝ}(hU:IsOpen U)(hUn:U.Nonempty)
    (hs:s=α*(1/2-(1/q).toReal))(hWeak:actualMixedWeakBound α s γ 0 0 p q U):
    0≤γ:=by
  refine actualMixedWeak_force_log (mixedNecessity_local_power_budget hα hα1 hp hU hUn hWeak) ?_
  rw [hs]
  ring

/-- In particular, the original q<p, q>3 local strict/critical
necessity, including p=∞. -/
theorem actualMixed_q_lt_p_local_necessary {α s γ:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hq:3<q)(hqp:q<p){U:Set ℝ}(hU:IsOpen U)(hUn:U.Nonempty)
    (hWeak:actualMixedWeakBound α s γ 0 0 p q U):
    α*(1/2-(1/q).toReal)≤s ∧
      (s=α*(1/2-(1/q).toReal)→0≤γ):=by
  have hp:1≤p:=(by norm_num : (1:ℝ≥0∞)≤3).trans (hq.le.trans hqp.le)
  exact ⟨mixedNecessity_local_power hα hα1 hp hU hUn hWeak,
    fun hs=>mixedNecessity_local_critical_log hα hα1 hp hU hUn hs hWeak⟩

end
end R532
