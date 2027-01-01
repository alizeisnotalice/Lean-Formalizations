module
public import Gap.Core.RankOne.Primitive
public import Gap.Core.RankOne.Levels

/-! # Dimension-independent Gaussian decay for localized vector primitives -/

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

def volumeCost (U : Amb n → Amb n) (x : Amb n) :=
  ‖U x‖^2 + hsSq (covD U x)

theorem volumeCost_cont {U : Amb n → Amb n} (hu : ContDiff ℝ ∞ U) :
    Continuous (volumeCost U) :=
  (hu.continuous.norm.pow 2).add (cont_hsSq hu)

theorem volumeCost_le (hn : 0 < n) {L : ℝ} (hL : 0 < L) (hL₁ : L ≤ 1)
    {R : Amb n → Amb n} (hR : ContDiff ℝ ∞ R) (hr : Tangent R)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    volumeCost (primitive hn L R) x ≤ 2*‖rankThreeScaledCutJet L (fun _ => 1)
      (rankThreeHeatPrimitiveSingle hn L (embed n ∘ R)) x‖^2 := by
  let U := primitive hn L R
  rw [primitive_embed,rankThreeScaledCutJet_normSq hL.le,jet_embed_sq (primitive_smooth hn hL.le hR),
    one_pow,one_mul,Function.comp_apply,LinearIsometry.norm_map]
  have hh : hsSq (covD U x) ≤ 2*‖jet U x‖^2 :=
    covD_le_jet hn hx (primitive_tangent hn L hR.continuous hr x hx)
  have hi : 1 ≤ L⁻¹ := by simpa only [one_div] using (one_le_div hL).mpr hL₁
  change ‖U x‖^2 + hsSq (covD U x) ≤ 2*(‖jet U x‖^2+L⁻¹*‖U x‖^2)
  linarith only [hh,sq_nonneg ‖U x‖,le_mul_of_one_le_left (sq_nonneg ‖U x‖) hi]

theorem local_volume_bound {B : ℝ} (hB : 0 ≤ B) :
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
    ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ t > 0, ∀ L > 0, L ≤ t → t ≤ 1 → 2*(t+L) ≤ V.limit → ∀ (j : ℝ) (F : Amb n → Amb n),
      ContDiff ℝ ∞ F → Tangent F →
      (∀ x, ‖x‖ = Real.sqrt n → B < |V.level t x| → F x = 0) →
      ∀ N ≥ (0:ℝ), DualBound L F N →
      (∫ x in {x | |V.level t x-j| ≤ B},
        volumeCost (primitive hn L F) x ∂round n) ≤
        (D*Real.exp (-c*j^2))^2*N^2 := by
  obtain ⟨D,c,hD,hc,hJet⟩ := rankThreePrimitive_level_band_jet hB
  refine ⟨2*D,c,by positivity,hc,?_⟩
  intro n hn V t ht L hL hLt ht1 hTL j F hF htan hSupp N hN hDual
  let G := embed n ∘ F
  have hG : ContDiff ℝ ∞ G := (embed n).toContinuousLinearMap.contDiff.comp hF
  have hSupG : ∀ x, ‖x‖ = Real.sqrt n → B < |V.level t x| → G x = 0 := by
    intro x hx hfar
    rw [show G x = embed n (F x) from rfl,hSupp x hx hfar,map_zero]
  have hQ := (hJet n hn V t ht L hL hLt hTL j G hG hSupG (N*Real.sqrt 2)
    (mul_nonneg hN (Real.sqrt_nonneg 2)) (hDual.lift hn hL hN htan)).2
  let I := {x | |V.level t x-j| ≤ B}
  let U := rankThreeHeatPrimitiveSingle hn L G
  let Z := rankThreeScaledCutJet L (fun _ => 1) U
  have hU := rankThreeHeatPrimitiveSingle_contDiff hn hL.le hG
  have hI : Integrable (fun x => ‖Z x‖^2) (round n) :=
    round_integrable_of_continuous ((rankThreeScaledCutJet_continuous _ continuous_const hU).norm.pow 2)
  have hP := round_integrable_of_continuous (volumeCost_cont (primitive_smooth hn hL.le hF))
  have he : (∫ x in I, volumeCost (primitive hn L F) x ∂round n) ≤
      2*(∫ x in I, ‖Z x‖^2 ∂round n) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hP.integrableOn ((hI.const_mul 2).integrableOn)
    filter_upwards [ae_restrict_of_ae (round_support n)] with x hx
    exact volumeCost_le hn hL (hLt.trans ht1) hF htan hx
  have hq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hQ 2
  change (Real.sqrt (∫ x in I, ‖Z x‖^2 ∂round n))^2 ≤ _ at hq
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),mul_pow,
    mul_pow N,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hq
  exact he.trans ((mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

end YauGap.RankOne
