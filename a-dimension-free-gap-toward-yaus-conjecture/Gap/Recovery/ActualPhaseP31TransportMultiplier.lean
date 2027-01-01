module
public import Gap.Recovery.ActualPhaseP31TransportEnergy
public import Gap.Recovery.ActualPhaseP31VectorMultiplier
public import Gap.Core.Transport.Density
public import Gap.Geometry.CommonWeakTangential

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport TensorProduct
open scoped ENNReal ContDiff Topology InnerProductSpace TensorProduct Interval
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n} {s δ M D : ℝ}
  {hn:0<n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {X : CommonPhysicalSources hn p pair s ι}

set_option maxHeartbeats 2200000 in
/-- The actual transported part of the exterior inequality. Only the
genuine source norm against the stationary weight, and the physical
negative first-order energy, occur on the right. This is valid at a
single positive time, for any literal weak graph resolvent marker. -/
theorem actual_P31_transported_multiplier_row
    (hs:0<s)(hδ:0<δ)(hM:0≤M)(hD:0≤D) [IsFiniteMeasure (weighted ρ)]
    (G : Lp ℝ 2 (weighted ρ))
    (hG:∀ᵐx∂weighted ρ,|G x|≤M)
    (hGW:∀ᵐx∂weighted ρ,(G x)^2≤M*X.weight x)
    {U:Amb n→Amb n ⊗[ℝ] Amb n}(hU:ContDiff ℝ ∞ U)
    (hE:(∫x,fixedSpaceGradientEnergy U x∂round n)≤20*D) :
    let F := (weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm G
    s*(∫x,‖roundH2Gradient F x‖^2*‖s⁻¹ • U x‖^2∂round n)≤
      (M/δ)*(∫x,‖s⁻¹ • U x‖^2∂X.law)+80*M^2*(D/s) := by
  intro F
  let μ:=round n
  let τ:=weighted ρ
  have hU₀:Continuous (fun x=>‖U x‖^2):=hU.continuous.norm.pow 2
  obtain ⟨B,hB⟩:=norm_ae_bounded_round (round_support n) hU₀.continuousOn
  have hUτ:= (Measure.absolutelyContinuous_of_le_smul p.weighted_le).ae_le hB
  have hW:=commonWeight_integrable X hs.le
  have hG₂:Integrable (fun x=>G x^2) τ:=(memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable G)).mp (Lp.memLp G)
  have hLeft:=physical_graph_resolvent_vector_multiplier hn p pair hs hδ hM G hG hU
  have hMUL : (∫x,G x^2*‖U x‖^2∂τ)≤M*(∫x,‖U x‖^2∂X.law):=by
    rw [law_integral X hs,←integral_const_mul]
    have hL := hG₂.mul_bdd hU₀.aestronglyMeasurable hUτ
    have hR := (hW.mul_bdd hU₀.aestronglyMeasurable hUτ).const_mul M
    apply integral_mono_ae hL hR
    filter_upwards [hGW] with x hx
    change G x^2*‖U x‖^2≤M*(X.weight x*‖U x‖^2)
    exact (mul_le_mul_of_nonneg_right hx (sq_nonneg _)).trans_eq (by ring)
  let d:=∫x,‖roundH2Gradient F x‖^2*‖U x‖^2∂μ
  let w:=∫x,‖U x‖^2∂X.law
  have hF₀:0≤∫x,(roundH2Value F x)^2*‖U x‖^2∂τ:=integral_nonneg fun _=>mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hD' : δ*s*d≤M*w+80*δ*s*M^2*D:=by
    have hh:=hLeft.trans (add_le_add hMUL (mul_le_mul_of_nonneg_left hE (by positivity :0≤4*δ*s*M^2)))
    change (∫x,(roundH2Value F x)^2*‖U x‖^2∂τ)+δ*s*d≤M*w+4*δ*s*M^2*(20*D) at hh
    linarith only [hh,hF₀]
  have hScaleD:(∫x,‖roundH2Gradient F x‖^2*‖s⁻¹ • U x‖^2∂μ)=s⁻¹^2*d:=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change ‖roundH2Gradient F x‖^2*‖s⁻¹ • U x‖^2=s⁻¹^2*(‖roundH2Gradient F x‖^2*‖U x‖^2)
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),mul_pow]
    ring
  have hScaleW:(∫x,‖s⁻¹ • U x‖^2∂X.law)=s⁻¹^2*w:=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change ‖s⁻¹ • U x‖^2=s⁻¹^2*‖U x‖^2
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),mul_pow]
  rw [hScaleD,hScaleW]
  have hδs:0<δ*s^2:=mul_pos hδ (sq_pos_of_pos hs)
  apply (le_of_mul_le_mul_right · hδs)
  convert hD' using 1 <;> field_simp [hs.ne',hδ.ne'] <;> ring

end YauGap.Recovery
