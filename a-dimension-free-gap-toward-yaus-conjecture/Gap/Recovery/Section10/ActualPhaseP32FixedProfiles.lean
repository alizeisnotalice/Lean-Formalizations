module
public import Gap.Recovery.Section10.ActualPhaseP32TailReceiver
public import Gap.Recovery.Section10.ActualPhaseP32HeatRow
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

def phaseAmplitudeProfile:ℝ→ℝ:=phasePlateauRoot (1/4) (1/2) 3 4
def phaseTailProfile (v:ℝ):ℝ:=1-risingCutoff (1/4) (1/2) v
theorem phaseAmplitudeProfile_smooth:ContDiff ℝ ∞ phaseAmplitudeProfile:=phasePlateauRoot_smooth ..
theorem phaseAmplitudeProfile_between (v:ℝ):phaseAmplitudeProfile v∈Icc (0:ℝ) 1:=phasePlateauRoot_between ..
theorem phaseAmplitudeProfile_bound (v:ℝ):|phaseAmplitudeProfile v|≤1:=by
  rw [abs_of_nonneg (phaseAmplitudeProfile_between v).1];exact (phaseAmplitudeProfile_between v).2
theorem phaseAmplitudeProfile_one (v:ℝ)(hv:v∈Icc (1/2:ℝ) 3):phaseAmplitudeProfile v=1:=by
  unfold phaseAmplitudeProfile phasePlateauRoot
  rw [risingCutoff_one (by norm_num) hv.1,risingCutoff_zero (by norm_num) hv.2,sub_zero,one_mul]
theorem phaseAmplitudeProfile_compact:HasCompactSupport phaseAmplitudeProfile:=phasePlateauRoot_compact (by norm_num) (by norm_num)
theorem phaseAmplitudeProfile_zero {v:ℝ}(hv:v<1/4∨4<v):phaseAmplitudeProfile v=0:=by
  rcases hv with hv|hv
  · unfold phaseAmplitudeProfile phasePlateauRoot
    rw [risingCutoff_zero (by norm_num) hv.le,zero_mul]
  · unfold phaseAmplitudeProfile phasePlateauRoot
    rw [risingCutoff_one (by norm_num) hv.le,sub_self,mul_zero]
theorem phaseTailProfile_smooth:ContDiff ℝ 2 phaseTailProfile:=
  (contDiff_const.sub ((risingCutoff_smooth (1/4) (1/2)).of_le (by simp)))
theorem phaseTailProfile_bound (v:ℝ):|phaseTailProfile v|≤1:=by
  unfold phaseTailProfile
  rw [abs_of_nonneg (sub_nonneg.mpr (risingCutoff_le_one _ _ _))]
  exact sub_le_self _ (risingCutoff_nonneg _ _ _)
theorem phaseTailProfile_one (v:ℝ)(hv:v≤1/4):phaseTailProfile v=1:=by
  unfold phaseTailProfile
  rw [risingCutoff_zero (by norm_num) hv,sub_zero]
theorem phaseTailProfile_zero (v:ℝ)(hv:1/2≤v):phaseTailProfile v=0:=by
  unfold phaseTailProfile
  rw [risingCutoff_one (by norm_num) hv,sub_self]

theorem phaseOsc_profile_bounds {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀v,|φ v|≤1):
  let ψ:=phaseAmplitudeProfile*φ
  ContDiff ℝ ∞ ψ ∧ (∀v,|ψ v|≤1) ∧ HasCompactSupport ψ ∧
  (∀v,deriv ψ v≠0→(1/4:ℝ)≤v∧v≤4)∧
  (∃ D≥0,∀v,|deriv ψ v|≤D) ∧
  (∃ D≥1,∃ L:NNReal,LipschitzWith L (deriv ψ) ∧
    ∀v,|ActualPhaseP32BaseData.χ32 v|≤D∧|deriv ActualPhaseP32BaseData.χ32 v|≤D∧
      |deriv ψ v|≤D∧|deriv (deriv ψ) v|≤D∧|localTailCutoff phaseTailProfile v|≤D∧
      |deriv (localTailCutoff phaseTailProfile) v|≤D):=by
  intro ψ
  have hs:ContDiff ℝ ∞ ψ:=phaseAmplitudeProfile_smooth.mul hφ
  have hb:∀v,|ψ v|≤1:=fun v=>by
    unfold ψ
    rw [Pi.mul_apply,abs_mul]
    exact (mul_le_mul (phaseAmplitudeProfile_bound v) (hφB v) (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  have hc:HasCompactSupport ψ:=phaseAmplitudeProfile_compact.mul_right
  have hSupp:∀v,deriv ψ v≠0→(1/4:ℝ)≤v∧v≤4:=by
    intro v hv
    by_contra hn
    have hN: v<1/4∨4<v:=by by_cases hv':(1/4:ℝ)≤v; exact Or.inr (lt_of_not_ge (fun h=>hn ⟨hv',h⟩)); exact Or.inl (lt_of_not_ge hv')
    have hLocal:ψ=ᶠ[𝓝 v] (fun _=>0):=by
      rcases hN with hl|hr
      · filter_upwards [Iio_mem_nhds hl] with z hz
        unfold ψ
        simp only [Pi.mul_apply,phaseAmplitudeProfile_zero (Or.inl hz),zero_mul]
      · filter_upwards [Ioi_mem_nhds hr] with z hz
        unfold ψ
        simp only [Pi.mul_apply,phaseAmplitudeProfile_zero (Or.inr hz),zero_mul]
    exact hv (hLocal.deriv_eq.trans (deriv_const _ _))
  have hs':ContDiff ℝ ∞ (deriv ψ):=(contDiff_infty_iff_deriv.mp hs).2
  obtain ⟨D₁,hD₁,hB₁⟩:=exists_abs_bound_of_compact_support hs'.continuous hc.deriv
  obtain ⟨D₂,hD₂,hB₂⟩:=exists_abs_bound_of_compact_support
    (contDiff_infty_iff_deriv.mp hs').2.continuous hc.deriv.deriv
  obtain ⟨Dχ,hDχ,hBχ⟩:=risingCutoff_deriv_bound (by norm_num:(1:ℝ)/3<2/3)
  have hζ:=localTailCutoff_smooth phaseTailProfile_smooth
  have hζc:=localTailCutoff_compact phaseTailProfile_zero
  obtain ⟨Z₁,hZ₁,hBZ₁⟩:=exists_abs_bound_of_compact_support hζ.continuous hζc
  obtain ⟨Z₂,hZ₂,hBZ₂⟩:=exists_abs_bound_of_compact_support (show ContDiff ℝ (1+1) (localTailCutoff phaseTailProfile) from hζ).deriv'.continuous hζc.deriv
  let D:=1+D₁+D₂+Dχ+Z₁+Z₂
  refine ⟨hs,hb,hc,hSupp,⟨D₁,hD₁,hB₁⟩,D,by unfold D;linarith,⟨D₂,hD₂⟩,?_,?_⟩
  · apply lipschitzWith_of_nnNorm_deriv_le (hs'.differentiable (by simp))
    intro v
    exact_mod_cast (show ‖deriv (deriv ψ) v‖≤D₂ from hB₂ v)
  · intro v
    have hχ:|ActualPhaseP32BaseData.χ32 v|≤1:=by
      rw [abs_of_nonneg (risingCutoff_nonneg _ _ _)]
      exact risingCutoff_le_one _ _ _
    exact ⟨hχ.trans (by unfold D;linarith), (hBχ v).trans (by unfold D;linarith),
      (hB₁ v).trans (by unfold D;linarith),(hB₂ v).trans (by unfold D;linarith),
      (hBZ₁ v).trans (by unfold D;linarith),(hBZ₂ v).trans (by unfold D;linarith)⟩
end YauGap.Recovery
