module

public import Gap.Angular.MaskResponseDefect
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public section

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem actual_maskResponse_graph_error_sq (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) [IsProbabilityMeasure (weighted ρ)]
    {s : ℝ} (hs : 0 < s) (z : RoundDomain n) (l : ℤ) :
    let P := graphPhysicalP hn p h.1.continuous hs
    let V := weightedH2Value p
    let G : RoundDomain n →L[ℝ] Lp (Amb n) 2 (round n) := roundH2Gradient
    let w := (2 : ℝ) • P z-z
    let q := actualAmplitudeResponse hn p h.1.continuous hs z l
    (graphClipNorm p h s (amplitudeScale l • q-z))^2 ≤
      74*(‖V w‖^2+s*‖G w‖^2) + 441*physicalGraphDefect p h z z := by
  let P := graphPhysicalP hn p h.1.continuous hs
  let D := physicalDefectSeminorm hn p h
  let V := weightedH2Value p
  let G : RoundDomain n →L[ℝ] Lp (Amb n) 2 (round n) := roundH2Gradient
  let w := (2 : ℝ) • P z-z
  let q := actualAmplitudeResponse hn p h.1.continuous hs z l
  let e := amplitudeScale l • q-z
  let NV := (normSeminorm ℝ (Lp ℝ 2 (weighted ρ))).comp V.toLinearMap
  let NG := (normSeminorm ℝ (Lp (Amb n) 2 (round n))).comp G.toLinearMap
  have hFactor : e = w + (2 : ℝ) • P w - (4 : ℝ) • P (P w) :=
    maskResponse_scaled_factor hn p h.1.continuous hs z l
  have hNV (u : RoundDomain n) : NV (P u) ≤ NV u := by
    change ‖weightedH2Value p (P u)‖ ≤ ‖weightedH2Value p u‖
    rw [weightedGraphPhysicalP_value]
    exact weightedPhysicalResolvent_mass_contract hn p h hs _
  have hNG (u : RoundDomain n) : NG (P u) ≤ NG u := graphPhysicalP_gradient_contract hn p h hs u
  have hND (u : RoundDomain n) : D (P u) ≤ D u := (physicalDefectSeminorm_contractions hn p h hs u).1
  have hSem (N : Seminorm ℝ (RoundDomain n)) (hN : ∀ u, N (P u) ≤ N u) : N e ≤ 7*N w := by
    rw [hFactor]
    exact seminorm_resolvent_polynomial_bound N P.toLinearMap hN w
  have hM : ‖V e‖ ≤ 7 * ‖V w‖ := hSem NV hNV
  have hG : ‖G e‖ ≤ 7 * ‖G w‖ := hSem NG hNG
  have hDz : D w ≤ 3*D z := by
    have h := map_sub_le_add D ((2 : ℝ) • P z) z
    rw [map_smul_eq_mul,Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at h
    change D w ≤ 3*D z
    linarith only [h,hND z]
  have hD : D e ≤ 21 * D z := by linarith only [hSem D hND,hDz]
  have hMSq := pow_le_pow_left₀ (norm_nonneg _) hM 2
  have hGSq := pow_le_pow_left₀ (norm_nonneg _) hG 2
  have hDSq := pow_le_pow_left₀ (apply_nonneg D _) hD 2
  rw [mul_pow] at hMSq hGSq hDSq
  norm_num at hMSq hGSq hDSq
  change (physicalDefectSeminorm hn p h e)^2 ≤ 441*(physicalDefectSeminorm hn p h z)^2 at hDSq
  rw [physicalDefectSeminorm_square,physicalDefectSeminorm_square] at hDSq
  have hE : graphClipForm p h s e e = ‖V e‖^2 + physicalGraphEnergy p h e + s*‖G e‖^2 := by
    rw [graphClipForm_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    rfl
  change Real.sqrt (graphClipForm p h s e e)^2 ≤ _
  rw [Real.sq_sqrt (graphClipForm_nonneg hn p h hs.le e),hE,physicalGraph_energy_eq]
  have hCenter : ‖centeredGraphValue p e‖^2 ≤ ‖V e‖^2 := weightedCenteredValue_normSq_le p e
  have hScale := mul_le_mul_of_nonneg_left hGSq hs.le
  have hW : 0 ≤ s*‖G w‖^2 := by positivity
  linarith only [hMSq,hScale,hCenter,hDSq,hW,sq_nonneg ‖V w‖]

end YauGap.Selection
