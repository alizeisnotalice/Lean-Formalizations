module

public import Gap.Angular.MaskSmooth

open MeasureTheory Filter
open scoped ENNReal ContDiff

@[expose] public section

namespace YauGap.Selection

open YauGap.Geometry YauGap.Endpoint YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

noncomputable def graphPhysicalP (hn : 0 < n) (p : RoundDensityBounds ρ)
    (hρ : Continuous ρ) {s : ℝ} (hs : 0 < s) : RoundDomain n →L[ℝ] RoundDomain n :=
  (weightedGraphShift hn p hρ hs).symm.toContinuousLinearMap.comp (weightedH2Value p)

theorem weightedGraphPhysicalP_value (hn : 0 < n) (p : RoundDensityBounds ρ)
    (hρ : Continuous ρ) {s : ℝ} (hs : 0 < s) (u : RoundDomain n) :
    weightedH2Value p (graphPhysicalP hn p hρ hs u) =
      weightedPhysicalResolvent hn p hρ hs (weightedH2Value p u) := rfl

theorem weightedGraphPhysicalP_X (hn : 0 < n) (p : RoundDensityBounds ρ)
    (hρ : Continuous ρ) {s : ℝ} (hs : 0 < s) (u : RoundDomain n) :
    weightedH2X p hρ s (graphPhysicalP hn p hρ hs u) =
      weightedH2Value p u - weightedH2Value p (graphPhysicalP hn p hρ hs u) := by
  let R := weightedGraphShift hn p hρ hs
  let v := graphPhysicalP hn p hρ hs u
  have hR : R v = weightedH2Value p u := R.apply_symm_apply _
  rw [weightedGraphShift_apply hn p hρ hs] at hR
  exact (eq_sub_iff_add_eq (a := weightedH2X p hρ s v) (b := weightedH2Value p u)
    (c := weightedH2Value p v)).mpr ((add_comm _ _).trans hR)

noncomputable def amplitudeMaskGraph {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsupp : ∀ x, 2 < |x| → χ x = 0) {j : ℕ} (hj : 0 < j) (l : ℤ)
    {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) : RoundDomain n :=
  smoothRoundH2 (round n) (round_support n) (fun x ↦ amplitudeMask χ j l (a x))
    ((amplitudeMask_smooth hχ hsupp hj l).comp ha)

noncomputable def actualAmplitudeResponse (hn : 0 < n) (p : RoundDensityBounds ρ)
    (hρ : Continuous ρ) {s : ℝ} (hs : 0 < s) (Z : RoundDomain n) (l : ℤ) : RoundDomain n :=
  maskResponse (graphPhysicalP hn p hρ hs).toLinearMap Z l

noncomputable def actualAmplitudePredecessor (hn : 0 < n) (p : RoundDensityBounds ρ)
    (hρ : Continuous ρ) {s : ℝ} (hs : 0 < s) (Z : RoundDomain n) (l : ℤ) : RoundDomain n :=
  maskPredecessor (graphPhysicalP hn p hρ hs).toLinearMap Z l

theorem actualAmplitudeResponse_value (hn : 0 < n) (p : RoundDensityBounds ρ)
    (hρ : Continuous ρ) {s : ℝ} (hs : 0 < s) (Z : RoundDomain n) (l : ℤ) :
    let P := weightedPhysicalResolvent hn p hρ hs
    let z := (amplitudeScale l)⁻¹ • weightedH2Value p Z
    weightedH2Value p (actualAmplitudeResponse hn p hρ hs Z l) =
      (8 : ℝ) • (P (P z) - P (P (P z))) := by
  dsimp only
  unfold actualAmplitudeResponse maskResponse
  simp only [ContinuousLinearMap.coe_coe,map_smul,map_sub,weightedGraphPhysicalP_value]
  rw [← smul_sub,smul_smul,div_eq_mul_inv]

theorem actualAmplitudeResponse_X (hn : 0 < n) (p : RoundDensityBounds ρ)
    (hρ : Continuous ρ) {s : ℝ} (hs : 0 < s) (Z : RoundDomain n) (l : ℤ) :
    let P := weightedPhysicalResolvent hn p hρ hs
    let z := (amplitudeScale l)⁻¹ • weightedH2Value p Z
    weightedH2X p hρ s (actualAmplitudeResponse hn p hρ hs Z l) =
      (8 : ℝ) • (P z - (2 : ℝ) • P (P z) + P (P (P z))) := by
  dsimp only
  unfold actualAmplitudeResponse maskResponse
  simp only [ContinuousLinearMap.coe_coe,map_smul,map_sub,weightedGraphPhysicalP_X,
    weightedGraphPhysicalP_value]
  rw [div_eq_mul_inv]
  module

theorem actualAmplitudeResponse_eq_X_predecessor (hn : 0 < n) (p : RoundDensityBounds ρ)
    (hρ : Continuous ρ) {s : ℝ} (hs : 0 < s) (Z : RoundDomain n) (l : ℤ) :
    weightedH2X p hρ s (actualAmplitudePredecessor hn p hρ hs Z l) =
      weightedH2Value p (actualAmplitudeResponse hn p hρ hs Z l) := by
  simp only [actualAmplitudeResponse,actualAmplitudePredecessor,maskPredecessor,maskResponse,
    ContinuousLinearMap.coe_coe,map_smul,map_sub,weightedGraphPhysicalP_X]

end YauGap.Selection
