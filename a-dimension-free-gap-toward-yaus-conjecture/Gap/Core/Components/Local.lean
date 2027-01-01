module
public import Gap.Core.Components.Heat

/-! # Localized scalar energy with a Gaussian bound -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Components
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

local notation "tc" => Geometry.tensorCoordinates
open YauGap.Recovery
open scoped Interval

def volumeCost (U : Amb n → ℝ) (x : Amb n) := U x ^ 2 + ‖gradS U x‖^2

theorem volumeCost_cont (hf : ContDiff ℝ ∞ f) : Continuous (volumeCost f) :=
  (hf.continuous.pow 2).add ((contDiff_gradS hf).continuous.norm.pow 2)

theorem local_volume_bound {B : ℝ} (hB : 0 ≤ B) :
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
    ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ t > 0, ∀ L > 0, L ≤ t → t ≤ 1 → 2*(t+L) ≤ V.limit → ∀ (j : ℝ) (F : Amb n → ℝ),
      ContDiff ℝ ∞ F →
      (∀ x, ‖x‖ = Real.sqrt n → B < |V.level t x| → F x = 0) →
      ∀ N ≥ (0:ℝ), DualBound L F N →
      (∫ x in {x | |V.level t x-j| ≤ B},
        volumeCost (primitive hn L F) x ∂round n) ≤
        (D*Real.exp (-c*j^2))^2*N^2 := by
  obtain ⟨D,c,hD,hc,hJet⟩ := tensorPrimitive_level_band_jet hB
  refine ⟨D,c,hD,hc,?_⟩
  intro n hn V t ht L hL hLt ht1 hTL j F hF hSupp N hN hDual
  have hSupG : ∀ x, ‖x‖ = Real.sqrt n → B < |V.level t x| → lift F x = 0 := by
    intro x hx hfar
    rw [lift,hSupp x hx hfar]
    ext1 v
    exact zero_smul ℝ _
  have hQ := (hJet n hn V t ht L hL hLt hTL j (lift F) (lift_smooth hF)
    hSupG N hN (hDual.to_tensor hn hL.le hN)).2
  let U := primitive hn L F
  have hU : ContDiff ℝ ∞ U := primitive_smooth hn hL.le hF
  let I := {x | |V.level t x-j| ≤ B}
  let Z := tensorScaledCutJet L (fun _ => 1) (lift U)
  have hi : Integrable (fun x => ‖Z x‖^2) (round n) :=
    round_integrable_of_continuous ((tensorScaledCutJet_continuous _ continuous_const (lift_smooth hU)).norm.pow 2)
  rw [primitive_lift] at hQ
  have hq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hQ 2
  change (Real.sqrt (∫ x in I, ‖Z x‖^2 ∂round n))^2 ≤ _ at hq
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),mul_pow] at hq
  apply le_trans _ hq
  apply integral_mono_ae (round_integrable_of_continuous (volumeCost_cont hU)).integrableOn hi.integrableOn
  filter_upwards [ae_restrict_of_ae (round_support n)] with x hx
  have hl : 1 ≤ L⁻¹ := by simpa only [one_div] using (one_le_div hL).mpr (hLt.trans ht1)
  change volumeCost U x ≤ ‖tensorScaledCutJet L (fun _ => 1) (lift U) x‖^2
  rw [tensorScaledCutJet_normSq hL.le,lift_jet hn hU hx,one_pow,one_mul,
    show ‖tc (lift U x)‖^2 = U x^2 from id_sq (U x),add_comm]
  exact add_le_add_left (le_mul_of_one_le_left (sq_nonneg _) hl) _

end YauGap.Components
