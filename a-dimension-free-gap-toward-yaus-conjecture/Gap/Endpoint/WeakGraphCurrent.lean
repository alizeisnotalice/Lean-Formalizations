module

public import Gap.Endpoint.WeakStressProduct
public import Gap.Endpoint.WeakMarkerLaplacian

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection
open scoped ContDiff ENNReal InnerProductSpace

/-- The weak current of an actual graph charge is the corrected
tensor divergence plus the first-order term of the same graph
function. It applies even when the charge itself is only (H^1). -/
theorem weak_round_graph_current {n : ℕ} (hn : 0 < n)
    {ρ e : Amb n → ℝ} {A : Amb n → End n} {de : Amb n → Amb n}
    (h : SmoothPair ρ A) (s : ℝ) (y : RoundDomain n)
    (he : VolumeHOne e de)
    (heq : ∀ᵐ x ∂round n, s*roundH2D n y x = ρ x*e x)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) :
    (∫ x, ⟪ρ x • A x (de x), Y x⟫_ℝ ∂round n) =
      (∫ x, ⟪roundGraphCorrectedTensor A h.2.1.continuous s y x,
        Geometry.tensorCoordinates (covD Y x)⟫_ℝ ∂round n)+
      s*(∫ x,⟪roundH2Gradient y x,Y x⟫_ℝ ∂round n) := by
  have hs := weak_round_stress_test hn h he hY hTan
  have hG := round_graph_corrected_divergence_load hn h s y hY hTan
  let D := stressDivTest A Y
  have hA := h.2.2.1.2.2.2.1
  have hw := withDensity_absolutelyContinuous (round n) (fun x => ENNReal.ofReal (ρ x))
  have hAd : ∀ᵐ x ∂round n, Admissible x (A x) :=
    (round_support n).mono fun x hx => (h.2.2.2 x hx).2.1
  have hL : (∫ x,e x*(ρ x*D x) ∂round n) =
      s*(∫ x,roundH2D n y x*D x ∂round n) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [heq] with x hx
    change e x*(ρ x*D x) = s*(roundH2D n y x*D x)
    calc
      _ = (ρ x*e x)*D x := by ring
      _ = _ := by rw [← hx]; ring
  have hR : (∫ x,⟪de x,ρ x • A x (Y x)⟫_ℝ ∂round n) =
      ∫ x,⟪ρ x • A x (de x),Y x⟫_ℝ ∂round n := by
    apply integral_congr_ae
    filter_upwards [hAd] with x hx
    change ⟪de x,ρ x • A x (Y x)⟫_ℝ = ⟪ρ x • A x (de x),Y x⟫_ℝ
    rw [real_inner_smul_left,real_inner_smul_right,hx.2.1 (de x) (Y x)]
  change (∫ x,e x*(ρ x*D x) ∂round n) +
      ∫ x,⟪de x,ρ x • A x (Y x)⟫_ℝ ∂round n = 0 at hs
  rw [hL,hR] at hs
  dsimp only at hG
  change (∫ x,⟪roundGraphCorrectedTensor A h.2.1.continuous s y x,
      Geometry.tensorCoordinates (covD Y x)⟫_ℝ ∂round n) =
      -(s*(∫ x,⟪roundH2Gradient y x,Y x⟫_ℝ ∂round n))-
      s*(∫ x,roundH2D n y x*D x ∂round n) at hG
  linarith only [hs,hG]

end YauGap.Endpoint
