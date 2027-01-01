module

public import Gap.Endpoint.ActualResidualJet
public import Gap.Endpoint.ResidualNormalDefect

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

/-- The squared corrected tensor and complementary normal defect in
the actual second-marker residual both have the scale (δs). Its
curvature contribution has the same scale on every t≤1. -/
theorem actual_residual_graph_budget {n : ℕ} (hn : 0 < n)
    {ρ w : Amb n → ℝ} {A : Amb n → End n} {dw : Amb n → Amb n}
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) {s δ t : ℝ}
    (hs : 0 < s) (hδ : δ ∈ Ioc 0 1) (ht : t ∈ Ioc 0 1)
    (W : Lp ℝ 2 (weighted ρ)) (hW : W =ᵐ[weighted ρ] w)
    (hw : VolumeHOne w dw) (hwB : ∀ᵐ x ∂round n, w x ∈ Icc 0 1) :
    let F := (weightedGraphShift hn p h.1.continuous (mul_pos hδ.1 hs)).symm W
    let y := (-δ) • F
    let e := roundH2Value F-w
    let G := ∫ x,‖dw x‖^2 ∂round n
    let E := ∫ x,⟪A x (dw x),dw x⟫_ℝ ∂weighted ρ
    let Z := roundGraphCorrectedTensor A h.2.1.continuous s y
    let J := s*G+E
    ‖Z‖^2+normalDefect ρ A e ≤ δ*s*J ∧
      (s*Real.sqrt t*‖roundH2Gradient y‖)^2 ≤ δ*s*J ∧
      0 ≤ normalDefect ρ A e := by
  let F := (weightedGraphShift hn p h.1.continuous (mul_pos hδ.1 hs)).symm W
  let y := (-δ) • F
  let e := roundH2Value F-w
  let G := ∫ x,‖dw x‖^2 ∂round n
  let E := ∫ x,⟪A x (dw x),dw x⟫_ℝ ∂weighted ρ
  let Z := roundGraphCorrectedTensor A h.2.1.continuous s y
  let J := s*G+E
  have hG₀ : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
  have hE₀ : 0 ≤ E := integral_nonneg_of_ae
    (h.2.2.1.2.2.2.1.mono fun x hx => hx.2.2.1 _)
  obtain ⟨-,-,heq⟩ := actual_second_marker_residual_jet hn p h hs hδ.1 W hW hw hwB
  have hDN := weak_graph_normalDefect_eq hn h s y heq
  have hD₀ : 0 ≤ normalDefect ρ A e := hDN ▸ sq_nonneg _
  obtain ⟨-,-,hG,-,-,hDef⟩ := weak_activation_resolvent_energy hn p h hs hδ.1 W hW hw
  change ‖roundH2Gradient F‖^2 ≤ G at hG
  change ‖weightedH2Value p F-W‖^2+
    s⁻¹*(‖Z‖^2+‖roundGraphNormalDefect A h.2.1.continuous s y‖^2) ≤ δ*(s/4*G+E) at hDef
  rw [hDN] at hDef
  have hZ : ‖Z‖^2+normalDefect ρ A e ≤ δ*s*J := by
    have h₁ : s⁻¹*(‖Z‖^2+normalDefect ρ A e) ≤ δ*(s/4*G+E) :=
      (le_add_of_nonneg_left (sq_nonneg _)).trans hDef
    have h₂ := mul_le_mul_of_nonneg_left h₁ hs.le
    rw [← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul] at h₂
    refine h₂.trans ?_
    unfold J
    nlinarith only [mul_nonneg (mul_nonneg hs.le hs.le) (mul_nonneg hδ.1.le hG₀)]
  refine ⟨hZ,?_,hD₀⟩
  have hGp : ‖roundH2Gradient y‖^2 = δ^2*‖roundH2Gradient F‖^2 := by
    rw [show roundH2Gradient y = (-δ) • roundH2Gradient F from map_smul _ _ _,
      norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,neg_sq]
  rw [mul_pow,mul_pow,Real.sq_sqrt ht.1.le,hGp]
  have htδ : t*δ ≤ 1 := (mul_le_of_le_one_right ht.1.le hδ.2).trans ht.2
  have h₁ := mul_le_mul_of_nonneg_left hG (mul_nonneg (mul_nonneg (sq_nonneg s) ht.1.le) (sq_nonneg δ))
  have h₂ := mul_le_mul_of_nonneg_left htδ (mul_nonneg (mul_nonneg (sq_nonneg s) hδ.1.le) hG₀)
  change s^2*t*(δ^2*‖roundH2Gradient F‖^2) ≤ δ*s*(s*G+E)
  nlinarith only [h₁,h₂,mul_nonneg (mul_nonneg hδ.1.le hs.le) hE₀]

end YauGap.Endpoint
