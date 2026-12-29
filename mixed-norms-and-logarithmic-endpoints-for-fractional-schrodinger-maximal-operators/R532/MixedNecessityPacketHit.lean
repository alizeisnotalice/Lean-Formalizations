module
public import R532.MixedNecessityCells

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal BigOperators Topology
noncomputable section

theorem mixedNecessity_packet_hit {α:ℝ}(hα:0<α)(s γ κ τ:ℝ):
    ∃d>0,∀(N:ℝ)(hN:2≤N),∀{h:ℝ}(hh:0<h)(hw:2≤h*N),h=4/N→
      ∀x:ℝ, |x|≤1/(2*N)→d*N^(-s)/actualLogWeight γ κ τ N≤
        ‖actualEndpointMultiplier α s γ κ τ 0 x (actualMixedPacket N hh)‖:=by
  obtain ⟨a,ha,hWa⟩:=actualMixedWeight_annular_lower s γ κ τ
  let d:=a/(4*Real.pi)
  refine ⟨d,by unfold d;positivity,?_⟩
  intro N hN h hh hw hH x hx
  have hN0:0<N:=by linarith
  let k:=a*N^(-s)/actualLogWeight γ κ τ N
  have hk:0<k:=div_pos (mul_pos ha (Real.rpow_pos_of_pos hN0 _)) (actualLogWeight_pos _ _ _ _)
  have hPhase:∀z∈Icc (-1:ℝ) 1,|x*(N+z/h)+(0:ℝ)*|N+z/h|^α-x*N|≤1:=by
    intro z hz
    rw [show x*(N+z/h)+0*|N+z/h|^α-x*N=x*(z/h) by ring,abs_mul,abs_div,abs_of_pos hh]
    have H:=mul_le_mul hx (div_le_div_of_nonneg_right (abs_le.mpr hz) hh.le) (div_nonneg (abs_nonneg _) hh.le) (by positivity)
    refine H.trans ?_
    rw [hH]
    field_simp [hN0.ne']
    norm_num
  have H:=actualMixedPacket_phase_lower hα hh hk.le
    (fun z hz=>hWa N hN _ (actualMixedPacket_annular hN hh hw z hz)) hPhase
  have hd':d*N^(-s)/actualLogWeight γ κ τ N=k/(4*Real.pi):=by unfold d k;ring
  rw [hd']
  exact H

theorem mixedNecessity_focus_hit {α:ℝ}(hα:0<α)(s γ κ τ:ℝ):
    ∃d>0,∀(N:ℝ)(hN:2≤N),∀{h:ℝ}(hh:0<h)(hw:2≤h*N),h=4/N→
      ∀x:ℝ, |x|≤1/(2*N)→d*N^(-s)/actualLogWeight γ κ τ N≤
        ‖actualEndpointMultiplier α s γ κ τ 1 x (actualMixedFocusPacket α hh hN hw)‖:=by
  obtain ⟨d,hd,H⟩:=mixedNecessity_packet_hit hα s γ κ τ
  refine ⟨d,hd,?_⟩
  intro N hN h hh hw hH x hx
  rw [actualMixedFocusPacket_focus α s γ κ τ x hh hN hw]
  exact H N hN hh hw hH x hx

end
end R532
