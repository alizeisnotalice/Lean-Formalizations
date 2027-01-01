module

public import Gap.Angular.ActualMaskResponse

open MeasureTheory Filter InnerProductSpace
open scoped ENNReal ContDiff InnerProductSpace

@[expose] public section

namespace YauGap.Selection

open YauGap.Moving YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem maskResponse_scaled_factor (hn : 0 < n) (p : RoundDensityBounds ρ)
    (hρ : Continuous ρ) {s : ℝ} (hs : 0 < s) (z : RoundDomain n) (l : ℤ) :
    let P := graphPhysicalP hn p hρ hs
    let w := (2 : ℝ) • P z - z
    amplitudeScale l • actualAmplitudeResponse hn p hρ hs z l - z =
      w + (2 : ℝ) • P w - (4 : ℝ) • P (P w) := by
  let P := graphPhysicalP hn p hρ hs
  let w := (2 : ℝ) • P z - z
  have h8 : amplitudeScale l * (8 / amplitudeScale l) = 8 := by
    field_simp [(amplitudeScale_pos l).ne']
  change amplitudeScale l • actualAmplitudeResponse hn p hρ hs z l - z = _
  unfold actualAmplitudeResponse maskResponse
  rw [smul_smul,h8]
  change (8 : ℝ) • (P (P z) - P (P (P z))) - z = w+2 • P w-4 • P (P w)
  simp only [w, map_sub,map_smul]
  module

/-- The exact resolvent-mismatch Dirichlet form in (5.3) on the true graph.
It computes the paper's scalar multiplier without an auxiliary spectral
realization. -/
theorem weighted_maskResponse_resolventGap (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) (z : RoundDomain n) :
    let P := graphPhysicalP hn p h.1.continuous hs
    let V := weightedH2Value p
    let X := weightedH2X p h.1.continuous s
    let G : RoundDomain n →L[ℝ] Lp (Amb n) 2 (round n) := roundH2Gradient
    let w := (2 : ℝ) • P z - z
    ‖V w‖^2 + s*‖G w‖^2 = ⟪V z,X z⟫_ℝ - ‖V z‖^2 + 2*⟪V z,V w⟫_ℝ := by
  dsimp only
  let P := graphPhysicalP hn p h.1.continuous hs
  let V := weightedH2Value p
  let X := weightedH2X p h.1.continuous s
  let G : RoundDomain n →L[ℝ] Lp (Amb n) 2 (round n) := roundH2Gradient
  let R := weightedGraphShift hn p h.1.continuous hs
  let w := (2 : ℝ) • P z - z
  have hX : X (P z) = V z - V (P z) := weightedGraphPhysicalP_X hn p h.1.continuous hs z
  have hR : R w = V z - X z := by
    change R (2 • P z-z) = _
    rw [map_sub,map_smul]
    have hR' : R (P z) = V z := R.apply_symm_apply _
    rw [hR',weightedGraphShift_apply hn p h.1.continuous hs z]
    module
  have hSwitch : ⟪V (P z),X z⟫_ℝ = ⟪V z, X (P z)⟫_ℝ := by
    rw [weighted_graph_green hn h p s (P z) z, weighted_graph_green hn h p s z (P z),
      real_inner_comm (G (P z)) (G z)]
  have hE : ‖V w‖^2 + s*‖G w‖^2 = ⟪V w,R w⟫_ℝ := by
    rw [weightedGraphShift_apply hn p h.1.continuous hs w,inner_add_right,
      weighted_graph_green hn h p s w w,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  change ‖V w‖^2 + s*‖G w‖^2 = _
  rw [hE,hR]
  unfold w
  simp only [map_sub,map_smul,inner_sub_right,inner_sub_left,real_inner_smul_left,real_inner_smul_right]
  rw [hSwitch,hX,inner_sub_right,real_inner_self_eq_norm_sq,
    real_inner_comm (V (P z)) (V z)]
  ring

end YauGap.Selection
