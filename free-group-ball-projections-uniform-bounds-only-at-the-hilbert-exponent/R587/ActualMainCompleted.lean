module
public import R587.ActualAmplifiedCompletionBall
@[expose] public section
noncomputable section
namespace R587
open Filter Set
open scoped Topology
set_option maxHeartbeats 1000000

theorem actual_completed_ball_two (r N:ℕ)[Fact (1<(2:ℝ))]:
    ‖ordinaryLpProjection r N 2‖=1∧completedAmplifiedNorm r N 2=1:=by
  rw [ordinaryLpProjection_norm,completedAmplifiedNorm_eq,actualBallOrdinaryNorm_two,actualBallAmplifiedNorm_two]
  exact ⟨rfl,rfl⟩

theorem actual_completed_ball_uniform_iff (r:ℕ)(hr:2≤r)(p:ℝ)(hp:1<p)[Fact (1<p)]:
    (∃C:ℝ,∀N:ℕ,‖ordinaryLpProjection r N p‖≤C)↔p=2:=by
  constructor
  · rintro ⟨D,hD⟩
    by_contra h
    have hExp:0 < |1/p-1/2|/8:=by
      apply div_pos _ (by norm_num)
      apply abs_pos.mpr
      intro hz
      have h' := sub_eq_zero.mp hz
      have h'' := (div_eq_div_iff (by linarith:p≠0) (by norm_num:(2:ℝ)≠0)).mp h'
      apply h
      linarith
    obtain ⟨c,C,hc,hC,H⟩:=actual_main_completed_ball_lower p hp
    have ht:Tendsto (fun N:ℕ=>c*(N:ℝ)^(|1/p-1/2|/8)) atTop atTop:=
      (Tendsto.const_mul_atTop hc ((tendsto_rpow_atTop hExp).comp tendsto_natCast_atTop_atTop))
    have h1:∀ᶠN:ℕ in atTop,D<c*(N:ℝ)^(|1/p-1/2|/8):=ht.eventually_gt_atTop D
    have h2:∀ᶠN:ℕ in atTop,C≤(N:ℝ):=tendsto_natCast_atTop_atTop.eventually_ge_atTop C
    obtain ⟨N,hN,hN'⟩:=(h1.and h2).exists
    exact (not_lt_of_ge ((H r hr N hN').1.trans (hD N))) hN
  · rintro rfl
    exact ⟨1,fun N=>(actual_completed_ball_two r N).1.le⟩

theorem actual_completed_ball_cb_uniform_iff (r:ℕ)(hr:2≤r)(p:ℝ)(hp:1<p)[Fact (1<p)]:
    (∃C:ℝ,∀N:ℕ,completedAmplifiedNorm r N p≤C)↔p=2:=by
  constructor
  · rintro ⟨D,hD⟩
    by_contra h
    have hExp:0 < |1/p-1/2|/3:=by
      apply div_pos _ (by norm_num)
      apply abs_pos.mpr
      intro hz
      have h' := sub_eq_zero.mp hz
      have h'' := (div_eq_div_iff (by linarith:p≠0) (by norm_num:(2:ℝ)≠0)).mp h'
      apply h
      linarith
    obtain ⟨c,C,hc,hC,H⟩:=actual_main_completed_ball_lower p hp
    have ht:Tendsto (fun N:ℕ=>c*(N:ℝ)^(|1/p-1/2|/3)) atTop atTop:=
      (Tendsto.const_mul_atTop hc ((tendsto_rpow_atTop hExp).comp tendsto_natCast_atTop_atTop))
    have h1:∀ᶠN:ℕ in atTop,D<c*(N:ℝ)^(|1/p-1/2|/3):=ht.eventually_gt_atTop D
    have h2:∀ᶠN:ℕ in atTop,C≤(N:ℝ):=tendsto_natCast_atTop_atTop.eventually_ge_atTop C
    obtain ⟨N,hN,hN'⟩:=(h1.and h2).exists
    exact (not_lt_of_ge ((H r hr N hN').2.trans (hD N))) hN
  · rintro rfl
    exact ⟨1,fun N=>(actual_completed_ball_two r N).2.le⟩
end R587
