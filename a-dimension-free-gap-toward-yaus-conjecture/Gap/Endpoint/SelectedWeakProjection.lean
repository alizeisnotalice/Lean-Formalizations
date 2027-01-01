module

public import Gap.Endpoint.ActualWeakProjectionSum

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

set_option maxHeartbeats 900000 in
/-- The unprojected part of (P:25) on the genuine selected varying
sequence. The space, probability, stress and time may all vary. The
constant of the weak multiplier is fixed before the input index. -/
theorem selected_weak_first_projection_tendsto
    (I : ℕ → Input) {L : ℝ} (r : CommonTestResponses I L)
    (hn : ∀ j, 0 < (I j).dim) (p : ∀ j, RoundDensityBounds (I j).ρ) {ι : Type*}
    (S : ∀ j, ℕ → CommonPhysicalSources (hn j) (p j) (I j).pair (r.s j) ι)
    (J : ℕ → Finset ℕ) (T : ℕ → ℝ) (hT₀ : ∀ j, 0 ≤ T j) (hT : Tendsto T atTop (𝓝 0))
    {c C N K : ℝ} (hc : 0 < c) (hcc : c ≤ C) (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hTU : ∀ j i, i ∈ J j → 2*T j ≤ (S j i).U)
    (m : ∀ j, ℕ → ℝ → Amb (I j).dim → ℝ)
    (dm : ∀ j, ℕ → ℝ → Amb (I j).dim → Amb (I j).dim)
    (hm : ∀ j i, i ∈ J j → ∀ t ∈ Ioc 0 (T j), VolumeHOne (m j i t) (dm j i t))
    (hmB : ∀ j i, i ∈ J j → ∀ t ∈ Ioc 0 (T j),
      ∀ᵐ x ∂round (I j).dim, |m j i t x| ≤ N)
    (hSupp : ∀ j i, i ∈ J j → ∀ t ∈ Ioc 0 (T j), ∀ᵐ x ∂round (I j).dim,
      ¬(r.a j x/amplitudeLevel i ∈ Icc (1/2:ℝ) 3 ∧
        x ∈ centralBand c C (r.s j) (S j i).scale t) → m j i t x=0 ∧ dm j i t x=0)
    (hMul : ∀ j i, i ∈ J j → ∀ t ∈ Ioc 0 (T j), ∀ Y : Amb (I j).dim → Amb (I j).dim,
      ContDiff ℝ ∞ Y → (∀ x, ‖x‖ = Real.sqrt (I j).dim → ⟪Y x,x⟫_ℝ = 0) →
      (∫ x,‖dm j i t x‖^2*‖Y x‖^2 ∂round (I j).dim) ≤ K*roundFieldCost (I j).dim t Y) :
    let X j i t x := ((amplitudeLevel i)⁻¹*((I j).ρ x*m j i t x)) • (I j).A x (gradS (r.a j) x)
    Tendsto (fun j =>
      (∑ i ∈ J j, ENNReal.ofReal (amplitudeLevel i)^2*∫⁻ t,
        ENNReal.ofReal (roundTangentDualNorm (I j).dim t (X j i t)^2) ∂logTime (T j)) /
          ENNReal.ofReal (r.s j)) atTop (𝓝 0) := by
  let X j i t x := ((amplitudeLevel i)⁻¹*((I j).ρ x*m j i t x)) • (I j).A x (gradS (r.a j) x)
  let cost j := ∑ i ∈ J j, ENNReal.ofReal (amplitudeLevel i)^2*∫⁻ t,
    ENNReal.ofReal ((roundTangentDualNorm (I j).dim t (X j i t))^2) ∂logTime (T j)
  let W := 3*(8*Real.log (C/c)+Real.log ((2^52 : ℝ)*C/c)/48)
  have hCC : c ≤ (2^52 : ℝ)*C := hcc.trans (le_mul_of_one_le_left (hc.le.trans hcc) (by norm_num))
  have hW : 0 ≤ W := by
    unfold W
    have hL := Real.log_nonneg ((one_le_div hc).mpr hcc)
    have hL' := Real.log_nonneg ((one_le_div hc).mpr hCC)
    positivity
  have hα : 0 ≤ W*(4*(K+N^2)) := by positivity
  have hβ : 0 ≤ W*(2*N^2) := by positivity
  change Tendsto (fun j => cost j / ENNReal.ofReal (r.s j)) atTop (𝓝 0)
  apply selected_first_projection_dual_tendsto I r cost T hT₀ hT hα hβ
  apply Eventually.of_forall
  intro j
  have hy := (r.smooth j).1
  have ha := (r.smooth j).2.1
  have hCharge (x : Amb (I j).dim) (hx : ‖x‖ = Real.sqrt (I j).dim) :
      -(r.s j)*lapS (r.y j) x=(I j).ρ x*r.a j x := by
    have hc := (r.chain j x hx).1
    have hp := ((I j).pair.2.2.2 x hx).1
    unfold Xop at hc
    have h := (div_eq_iff hp.ne').mp hc
    rw [neg_mul]
    exact h.trans (mul_comm _ _)
  exact actual_weak_first_projection_sum (S j) (J j) (r.scale_pos j) hc hcc (hT₀ j)
    (hTU j) hN hK hy ha hCharge (m j) (dm j) (hm j) (hmB j) (hSupp j) (hMul j)

end YauGap.Endpoint
