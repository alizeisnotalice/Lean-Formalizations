module
public import R532.MixedNecessityMovingFamily

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

theorem mixedNecessity_moving_power_budget {α s γ κ τ:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hp:1≤p){U:Set ℝ}(hU:IsOpen U)(hUn:U.Nonempty)
    (hWeak:actualMixedWeakBound α s γ κ τ p q U):
    ∃C N₀:ℝ,∀N≥N₀,N^(α/2*(1/p).toReal-s)≤C*actualLogWeight γ κ τ N:=by
  let u:=(1/p).toReal
  let v:=(1/q).toReal
  obtain ⟨d,b,e,hd,hb,he,H⟩:=mixedNecessity_moving_family hα hα1 s γ κ τ hp hU hUn
  obtain ⟨C,hC,hT⟩:=actualMixedWeak_real_test hWeak
  obtain ⟨N₀,hN₀⟩:=eventually_atTop.mp H
  let K:=C*b/(d*e^v)
  have heV:0<e^v:=Real.rpow_pos_of_pos he _
  refine ⟨K,max 1 N₀,?_⟩
  intro N hN
  have hN0:0<N:=zero_lt_one.trans_le ((le_max_left _ _).trans hN)
  obtain ⟨f,G,hG,hSub,hG0,hGfin,hμ,hNorm,hGood⟩:=hN₀ N ((le_max_right _ _).trans hN)
  have hW:=actualLogWeight_pos γ κ τ N
  let L:=d*N^(-s)/actualLogWeight γ κ τ N
  have hL:0<L:=by unfold L;positivity
  have H1:=hT f G hG hSub hG0 hGfin L hL hGood
  have HB:=H1.trans (mul_le_mul_of_nonneg_left hNorm hC.le)
  have hM:e^v≤(volume.real G)^v:=Real.rpow_le_rpow he.le hμ ENNReal.toReal_nonneg
  have HC:= (mul_le_mul_of_nonneg_left hM hL.le).trans HB
  unfold L at HC
  have hF:0<N^(-α/2*u):=Real.rpow_pos_of_pos hN0 _
  have HP:N^(α/2*u-s)*N^(-α/2*u)=N^(-s):=by
    rw [←Real.rpow_add hN0]
    congr 1
    ring
  have HD:d*e^v*N^(α/2*u-s)≤C*b*actualLogWeight γ κ τ N:=by
    apply le_of_mul_le_mul_right _ hF
    have H:=mul_le_mul_of_nonneg_right HC hW.le
    calc
      _=d*e^v*(N^(α/2*u-s)*N^(-α/2*u)):=by ring
      _=d*e^v*N^(-s):=by rw [HP]
      _=(d*N^(-s)/actualLogWeight γ κ τ N*e^v)*actualLogWeight γ κ τ N:=by field_simp [hW.ne'] <;> ring
      _≤_:=by simpa only [mul_assoc,mul_comm,mul_left_comm] using H
  apply le_of_mul_le_mul_left _ (mul_pos hd heV)
  calc
    _≤_:=HD
    _=d*e^v*(K*actualLogWeight γ κ τ N):=by unfold K;field_simp [hd.ne',heV.ne'] <;> ring

theorem actualMixed_local_moving_necessary {α s γ κ τ:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hp:1≤p){U:Set ℝ}(hU:IsOpen U)(hUn:U.Nonempty)
    (hWeak:actualMixedWeakBound α s γ κ τ p q U):
    α/2*(1/p).toReal≤s:=
  actualMixedWeak_force_power (mixedNecessity_moving_power_budget hα hα1 hp hU hUn hWeak)

theorem actualMixed_local_moving_critical_log {α s γ:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hp:1≤p){U:Set ℝ}(hU:IsOpen U)(hUn:U.Nonempty)
    (hs:s=α/2*(1/p).toReal)(hWeak:actualMixedWeakBound α s γ 0 0 p q U):
    0≤γ:=
  actualMixedWeak_force_log (mixedNecessity_moving_power_budget hα hα1 hp hU hUn hWeak) hs

end
end R532
