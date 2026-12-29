module
public import R532.MixedNecessityMaximalSigns
public import R532.MixedNecessityGlobalFamily

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

theorem mixedNecessity_moving_hit {α:ℝ}(hα:0<α)(hα1:α<1)(s γ κ τ:ℝ):
    ∃d>0,∀(N:ℝ)(hN:2≤N),∀{h:ℝ}(hh:0<h)(hw:2≤h*N),h=actualMixedMovingWidth α N→
      ∀x∈Icc (-(actualMixedMovingSpeed α N)/2) (-(actualMixedMovingSpeed α N)/4),
        ENNReal.ofReal (d*N^(-s)/actualLogWeight γ κ τ N)≤actualEndpointMaximal α s γ κ τ (actualMixedPacket N hh) x:=by
  obtain ⟨a,ha,hWa⟩:=actualMixedWeight_annular_lower s γ κ τ
  let d:=a/(4*Real.pi)
  refine ⟨d,by unfold d;positivity,?_⟩
  intro N hN h hh hw hH x hx
  have hN0:0<N:=by linarith
  let v:=actualMixedMovingSpeed α N
  have hv:0<v:=by unfold v actualMixedMovingSpeed;positivity
  let t:=-x/v
  have ht:t∈Icc (0:ℝ) 1:=⟨div_nonneg (by linarith [hx.2]) hv.le,(div_le_one hv).2 (by linarith [hx.1])⟩
  have he:x= -t*v:=by unfold t;field_simp [hv.ne'] <;> ring
  let k:=a*N^(-s)/actualLogWeight γ κ τ N
  have hk:0<k:=div_pos (mul_pos ha (Real.rpow_pos_of_pos hN0 _)) (actualLogWeight_pos _ _ _ _)
  have hPhase:∀z∈Icc (-1:ℝ) 1,|x*(N+z/h)+t*|N+z/h|^α-(x*N+t*N^α)|≤1:=by
    intro z hz
    rw [he,hH]
    exact actualMixed_moving_phase hα hα1 hN ht (abs_le.mpr hz)
  have H:=actualMixedPacket_phase_lower hα hh hk.le
    (fun z hz=>hWa N hN _ (actualMixedPacket_annular hN hh hw z hz)) hPhase
  have hd':d*N^(-s)/actualLogWeight γ κ τ N=k/(4*Real.pi):=by unfold d k;ring
  rw [hd']
  exact (ENNReal.ofReal_le_ofReal H).trans
    (actualMixedPacket_maximal_lower hα (t:=t) (by rw [abs_of_nonneg ht.1];exact ht.2) s γ κ τ x N hh)

theorem mixedNecessity_moving_envelope:
    ∃M>0,∀N:ℝ,∀{h:ℝ}(hh:0<h),∀x,‖actualMixedPacket N hh x‖≤
      M*mixedNecessityCauchy (2*Real.pi*h) 0 x:=by
  obtain ⟨M,hM,H⟩:=mixedNecessity_schwartz_cauchy actualMixedPhysicalProfile
  refine ⟨M,hM,?_⟩
  intro N h hh x
  rw [actualMixedPacket_modulation N hh x,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  simpa [mixedNecessityCauchy] using H (x/(2*Real.pi*h))

end
end R532
