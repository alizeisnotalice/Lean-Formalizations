module
public import Gap.Core.RankOne.JetNorm
public import Gap.Core.RankOne.Heat
public import Gap.Recovery.VectorHeatContinuity
public import Gap.Selection.RankThreePrimitiveDual

/-! # Lifting the tangent negative norm to the rank-three volume dual -/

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

def Tangent (Y : Amb n → Amb n) := ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0

def hOne (t : ℝ) (Y : Amb n → Amb n) :=
  Real.sqrt ((∫ x, hsSq (covD Y x) ∂round n) + t⁻¹*(∫ x, ‖Y x‖^2 ∂round n))

def DualBound (t : ℝ) (R : Amb n → Amb n) (N : ℝ) : Prop :=
  ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y → Tangent Y →
    |roundVectorPair n R Y| ≤ N*hOne t Y

theorem cont_hsSq {V : Amb n → Amb n} (hV : ContDiff ℝ ∞ V) :
    Continuous (fun x => hsSq (covD V x)) :=
  ((Geometry.tensorCoordinates.continuous_of_finiteDimensional.comp
    (contDiff_covD hV).continuous).norm.pow 2)

theorem tangent_reduce_pair {R : Amb n → Amb n} (hR : Tangent R) (W : Amb n → RankThree n) :
    roundRankThreePair n (embed n ∘ R) W =
      roundVectorPair n R (tangent (reduce n ∘ W)) := by
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  change ⟪embed n (R x),W x⟫_ℝ = ⟪R x,proj x (reduce n (W x))⟫_ℝ
  have he : proj x (R x) = R x := tangent_eq (hR x hx)
  rw [← proj_inner_swap,he,reduce_pair]

theorem tangent_reduce_bound (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {W : Amb n → RankThree n} (hW : ContDiff ℝ ∞ W) :
    hOne t (tangent (reduce n ∘ W)) ≤ Real.sqrt 2 * rankThreeRoundH1 t W := by
  let Y := tangent (reduce n ∘ W)
  have hC := (reduce n).contDiff.comp hW
  have hY := tangent_contDiff hC
  have hg : (∫ x, hsSq (covD Y x) ∂round n) ≤ 2*(∫ x, ‖rankThreeJet W x‖^2 ∂round n) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (round_integrable_of_continuous (cont_hsSq hY))
      ((round_integrable_of_continuous ((rankThreeJet_continuous hW).norm.pow 2)).const_mul _)
    filter_upwards [round_support n] with x hx
    have ht' : ⟪Y x,x⟫_ℝ = 0 := proj_tangent hn hx _
    exact (covD_le_jet hn hx ht').trans (mul_le_mul_of_nonneg_left
      ((tangent_jet_le hn hx hC).trans (jet_reduce_sq hW x)) (by norm_num))
  have hm : (∫ x, ‖Y x‖^2 ∂round n) ≤ ∫ x, ‖W x‖^2 ∂round n := by
    apply integral_mono_ae (round_integrable_of_continuous (hY.continuous.norm.pow 2))
      (round_integrable_of_continuous (hW.continuous.norm.pow 2))
    filter_upwards [round_support n] with x hx
    exact pow_le_pow_left₀ (norm_nonneg _) ((project_le hn hx _).trans (reduce_norm _)) _
  unfold hOne rankThreeRoundH1
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.sqrt_le_sqrt
  have h0 : 0 ≤ ∫ x, ‖W x‖^2 ∂round n := integral_nonneg fun _ => sq_nonneg _
  have hi := inv_nonneg.mpr ht.le
  change (∫ x, hsSq (covD Y x) ∂round n) + t⁻¹*(∫ x, ‖Y x‖^2 ∂round n) ≤ _
  linarith only [hg,mul_le_mul_of_nonneg_left hm hi,mul_nonneg hi h0]

theorem DualBound.lift (hn : 0 < n) {t N : ℝ} (ht : 0 < t) (hN : 0 ≤ N)
    {R : Amb n → Amb n} (hR : Tangent R) (hD : DualBound t R N) :
    RankThreeDualBound t (embed n ∘ R) (N*Real.sqrt 2) := by
  intro W hW
  rw [tangent_reduce_pair hR,mul_assoc]
  exact (hD _ (tangent_contDiff ((reduce n).contDiff.comp hW)) (fun _ hx => proj_tangent hn hx _)).trans
    (mul_le_mul_of_nonneg_left (tangent_reduce_bound hn ht hW) hN)

end YauGap.RankOne
