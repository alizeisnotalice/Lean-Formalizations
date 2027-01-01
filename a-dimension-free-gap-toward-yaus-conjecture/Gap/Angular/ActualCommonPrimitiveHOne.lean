module

public import Gap.Angular.CommonPrimitiveJetApprox
public import Gap.Angular.UniformVolumeHOne

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Limit YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Uniform smooth jets for the dimensionless primitive of the actual common
positive scale. -/
theorem actual_common_normalized_primitive_uniform_jet_approx {hn : 0 < n} {p : RoundDensityBounds ρ}
    {h : SmoothPair ρ A} {s : ℝ} {ι : Type*} (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ Q.U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x, ‖x‖ = Real.sqrt n →
        |scalePrimitive Q.scale t x/s-f x| ≤ δ ∧
        ‖s⁻¹ • scalePrimitiveGradient Q.scale t x-gradS f x‖ ≤ δ := by
  obtain ⟨f,hf,hx⟩ := actual_common_primitive_uniform_jet_approx Q hs ht htU
    (mul_pos hs hδ)
  change ∃ g : Amb n → ℝ, ContDiff ℝ ∞ g ∧ _
  have hg : ContDiff ℝ ∞ (s⁻¹ • f) := by
    change ContDiff ℝ ∞ (fun x ↦ s⁻¹ • f x)
    exact hf.const_smul s⁻¹
  refine ⟨s⁻¹ • f,hg,fun x hxR ↦ ⟨?_,?_⟩⟩
  · change |scalePrimitive Q.scale t x/s-s⁻¹*f x| ≤ δ
    rw [show scalePrimitive Q.scale t x/s-s⁻¹*f x = s⁻¹*(scalePrimitive Q.scale t x-f x) by ring,
      abs_mul,abs_of_nonneg (inv_nonneg.mpr hs.le)]
    exact (mul_le_mul_of_nonneg_left (hx x hxR).1 (inv_nonneg.mpr hs.le)).trans_eq
      (inv_mul_cancel_left₀ hs.ne' δ)
  · rw [gradS_smul _ hf,Pi.smul_apply,← smul_sub,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    exact (mul_le_mul_of_nonneg_left (hx x hxR).2 (inv_nonneg.mpr hs.le)).trans_eq
      (inv_mul_cancel_left₀ hs.ne' δ)

/-- The actual common primitive belongs to the strong first-order round
volume graph with its time-integrated tangential gradient. -/
theorem actual_common_normalized_primitive_HOne {hn : 0 < n} {p : RoundDensityBounds ρ}
    {h : SmoothPair ρ A} {s : ℝ} {ι : Type*} (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ Q.U) :
    VolumeHOne (fun x ↦ scalePrimitive Q.scale t x/s)
      (fun x ↦ s⁻¹ • scalePrimitiveGradient Q.scale t x) := by
  apply volumeHOne_of_uniform_jet_approx
  exact fun _ hδ ↦ actual_common_normalized_primitive_uniform_jet_approx Q hs ht htU hδ

end YauGap.Geometry
