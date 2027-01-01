module
public import Gap.Core.RankOne.Dual
public import Gap.Selection.RankThreeLocalizedJetBound

/-! # Volume control of the vector heat primitive -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.RankOne
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open YauGap.Recovery
open scoped Interval

theorem primitive_tangent (hn : 0 < n) (L : ℝ)
    {R : Amb n → Amb n} (hR : Continuous R) (hr : Tangent R) :
    Tangent (primitive hn L R) := by
  intro x hx
  let f := fun l : ℝ => vectorRotationHeat hn l.toNNReal R x
  have hf : Continuous f := (vectorRotationHeat_joint_continuous hn hR).comp
    (continuous_id.prodMk continuous_const)
  let M := innerSL ℝ x
  rw [real_inner_comm]
  change M (∫ l in 0..L, f l) = 0
  rw [← M.intervalIntegral_comp_comm (hf.intervalIntegrable 0 L)]
  have he : (fun l => M (f l)) = fun _ => (0:ℝ) := by
    funext l
    change ⟪x,vectorRotationHeat hn (Real.toNNReal l) R x⟫_ℝ = 0
    rw [real_inner_comm,vectorRotationHeat_tangent hn _ hR hr hx]
  rw [he]
  simp

theorem hOne_embed (hn : 0 < n) {L : ℝ} (hL : 0 < L)
    {U : Amb n → Amb n} (hU : ContDiff ℝ ∞ U) (hu : Tangent U) :
    hOne L U ≤ Real.sqrt 2 * rankThreeRoundH1 L (embed n ∘ U) := by
  have hi : (∫ x, hsSq (covD U x) ∂round n) ≤ 2*(∫ x, ‖jet U x‖^2 ∂round n) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (round_integrable_of_continuous (cont_hsSq hU))
      ((round_integrable_of_continuous ((jet_continuous hU).norm.pow 2)).const_mul _)
    filter_upwards [round_support n] with x hx
    exact covD_le_jet hn hx (hu x hx)
  unfold hOne rankThreeRoundH1
  simp_rw [jet_embed_sq hU,Function.comp_apply,LinearIsometry.norm_map]
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.sqrt_le_sqrt
  have hp := mul_nonneg (inv_nonneg.mpr hL.le)
    (show 0 ≤ ∫ x, ‖U x‖^2 ∂round n from integral_nonneg fun _ => sq_nonneg _)
  linarith only [hi,hp]

theorem primitive_H1 (hn : 0 < n) {L t N : ℝ} (hL : 0 ≤ L) (ht : 0 < t) (hN : 0 ≤ N)
    {R : Amb n → Amb n} (hR : ContDiff ℝ ∞ R) (hr : Tangent R) (hD : DualBound t R N) :
    hOne t (primitive hn L R) ≤ 2*(2+L/t)*N := by
  have he : ContDiff ℝ ∞ (embed n ∘ R) := (embed n).toContinuousLinearMap.contDiff.comp hR
  have hP := rankThreePrimitive_dual_to_H1 hn he
    hL ht (mul_nonneg hN (Real.sqrt_nonneg 2)) (hD.lift hn ht hN hr)
  rw [primitive_embed] at hP
  apply (hOne_embed hn ht (primitive_smooth hn hL hR) (primitive_tangent hn L hR.continuous hr)).trans
  refine (mul_le_mul_of_nonneg_left hP (Real.sqrt_nonneg 2)).trans_eq ?_
  nlinarith only [congrArg (fun q => q*((2+L/t)*N)) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]

theorem derivative_le_jet (hn : 0 < n) {L t : ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t)
    {R : Amb n → Amb n} (hR : ContDiff ℝ ∞ R) (hr : Tangent R)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    hsSq (covD (primitive hn L R) x) ≤ 2*‖rankThreeScaledCutJet t (fun _ => 1)
      (rankThreeHeatPrimitiveSingle hn L (embed n ∘ R)) x‖^2 := by
  rw [primitive_embed,rankThreeScaledCutJet_normSq ht,jet_embed_sq (primitive_smooth hn hL hR),
    one_pow,one_mul]
  exact (covD_le_jet hn hx (primitive_tangent hn L hR.continuous hr x hx)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (inv_nonneg.mpr ht) (sq_nonneg _))) (by norm_num))

end YauGap.RankOne
