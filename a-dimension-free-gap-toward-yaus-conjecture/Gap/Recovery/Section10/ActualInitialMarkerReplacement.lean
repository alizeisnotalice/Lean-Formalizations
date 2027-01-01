module

public import Gap.Recovery.Section10.ActualRetainedMarkerHeat
public import Gap.Endpoint.PhaseMarker

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology

/-- The original cut-off χ0 is Lipschitz on the unit interval. The constant
is fixed once and is independent of the physical source and frequency. -/
theorem sec10_activation_cutoff_lip :
    ∃ C≥0,∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,
      |risingCutoff (1/3) (2/3) x-risingCutoff (1/3) (2/3) y| ≤ C*|x-y|:=by
  let χ:=risingCutoff (1/3) (2/3)
  have hχ:ContDiff ℝ ∞ χ:=risingCutoff_smooth _ _
  have hD : Continuous (deriv χ) := ((show ContDiff ℝ (1+1) χ from hχ.of_le (by norm_num)).deriv').continuous
  obtain ⟨z,hz,hmax⟩ := (show IsCompact (Icc (0:ℝ) 1) from isCompact_Icc).exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num)) hD.norm.continuousOn
  refine ⟨‖deriv χ z‖,norm_nonneg _,?_⟩
  intro x hx y hy
  have hB : ∀ w∈Icc (0:ℝ) 1,‖deriv χ w‖≤‖deriv χ z‖:=fun w hw=>hmax hw
  simpa only [χ,Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_deriv_le (𝕜:=ℝ)
      (fun w _=>hχ.differentiable (by norm_num) w) hB (convex_Icc 0 1) hy hx)

namespace RecoveryRetainedSelection

variable {I : ℕ→Input}{B : ℝ}{r : CommonTestResponses I B}
  {p : ∀k,RoundDensityBounds (I k).ρ}
  {L : NNReal}{Nmin : ℕ→ℕ}{j J k : ℕ}{K T α : ℝ}
  {c : ℕ→ℝ}{hc : ∀ j,0<c j}
  (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)

/-- Exact initial-marker error on the support of the actual activation.
The amplitude equals the retained context's first coordinate; the
extra amplitude cutoff φ is exactly one there. -/
theorem sec10_marker_replacement
    {φ:ℝ→ℝ}(hφ:∀v∈Icc (1/2:ℝ) 3,φ v=1)(hK:0<K):
    ∃ C≥0,∀i t y,{F:ℝ}→F∈Icc (0:ℝ) 1→
      let u:=activatedFactor K (P.ctx i t y)
      let w:=P.sec10w i t y
      u*|risingCutoff (1/3) (2/3) F*φ (P.list.f i y)-u|≤C*u*|F-w|:=by
  obtain ⟨C,hC,hLip⟩:=sec10_activation_cutoff_lip
  refine ⟨C,hC,?_⟩
  intro i t y F hF u w
  by_cases hu:u=0
  · simp [hu]
  have hw:w≠0:=by
    intro h
    apply hu
    change risingCutoff (1/3) (2/3) w=0
    rw [h]
    exact risingCutoff_zero (by norm_num) (by norm_num)
  have hS:=activationWeight_support hK hw
  have hEq:P.list.f i y=(P.ctx i t y) 0:=by
    change (amplitudeLevel i)⁻¹*r.a k y = r.a k y/amplitudeLevel i
    rw [div_eq_mul_inv,mul_comm]
  have hφ1:φ (P.list.f i y)=1:=hφ _ ⟨by rw [hEq];linarith only [hS.1.1],by rw [hEq];linarith only [hS.1.2]⟩
  have hw01:w∈Icc (0:ℝ) 1:=activationWeight_le_one K _
  rw [hφ1,mul_one]
  have hU:0≤u:=risingCutoff_nonneg _ _ _
  calc
    u*|risingCutoff (1/3) (2/3) F-u| ≤ u*(C*|F-w|):=
      mul_le_mul_of_nonneg_left (hLip F hF w hw01) hU
    _ = C*u*|F-w|:=by ring

end RecoveryRetainedSelection

end YauGap.Recovery
