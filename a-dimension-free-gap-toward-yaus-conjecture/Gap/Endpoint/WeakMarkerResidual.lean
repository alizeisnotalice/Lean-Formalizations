module

public import Gap.Endpoint.ActualObstacleComparison
public import Gap.Selection.WeightedResolvent
public import Gap.Moving.WeightedGraphIdentities
public import Gap.Geometry.HalfBound

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Geometry Moving Selection InnerProductSpace
open scoped InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The actual weak round marker and its precursor, defined on the entire
physical Sobolev graph. The weak shift has right-hand side (w), not a
smoothed or truncated replacement. -/
def secondMarkerGraph (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (w : RoundDomain n) : RoundDomain n :=
  (weightedGraphShift hn p h.1.continuous (mul_pos hδ hs)).symm (weightedH2Value p w)

theorem secondMarkerGraph_value (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (w : RoundDomain n) :
    weightedH2Value p (secondMarkerGraph hn p h hs hδ w) =
      obstacleValueResolvent hn p h hs hδ (weightedH2Value p w) := by
  let F := secondMarkerGraph hn p h hs hδ w
  have hF :
      weightedH2Value p F + weightedH2X p h.1.continuous (δ*s) F = weightedH2Value p w :=
    (weightedGraphShift_apply hn p h.1.continuous (mul_pos hδ hs) F).symm.trans
      ((weightedGraphShift hn p h.1.continuous (mul_pos hδ hs)).apply_symm_apply _)
  rw [← weightedH2X_smul] at hF
  change obstacleZ p h s δ F = weightedH2Value p w at hF
  rw [← hF, obstacleValueResolvent_equation]

/-- The weak response error is literally the (X) charge of (−δF). The
joint second-order cost below is expressed by the graph half-defect
pairing, so this estimate also applies to the quartic marker. -/
theorem secondMarkerGraph_bounds (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (w : RoundDomain n) :
    let F := secondMarkerGraph hn p h hs hδ w
    let e := F - w
    let W := (-δ) • F
    let V := weightedH2Value p
    let X := weightedH2X p h.1.continuous s
    let L := weightedH2L p A h.2.1.continuous
    let G := roundH2Gradient
    X W = V e ∧
      ‖V F‖ ^ 2 ≤ ‖V w‖ ^ 2 ∧
      ‖G F‖ ^ 2 ≤ ‖G w‖ ^ 2 ∧
      ⟪L F, V F⟫_ℝ ≤ ⟪L w, V w⟫_ℝ ∧
      ‖V e‖ ^ 2 ≤ δ*s/4 * ‖G w‖ ^ 2 ∧
      2*s*(⟪L W, X W⟫_ℝ - ⟪V W, X W⟫_ℝ/2) ≤ δ*s*⟪L w, V w⟫_ℝ := by
  let F := secondMarkerGraph hn p h hs hδ w
  let e := F - w
  let r := w - F
  let W := (-δ) • F
  let V := weightedH2Value p
  let X := weightedH2X p h.1.continuous s
  let L := weightedH2L p A h.2.1.continuous
  let G : RoundDomain n →L[ℝ] Lp (Amb n) 2 (round n) := roundH2Gradient
  have hF : V F + weightedH2X p h.1.continuous (δ*s) F = V w :=
    (weightedGraphShift_apply hn p h.1.continuous (mul_pos hδ hs) F).symm.trans
      ((weightedGraphShift hn p h.1.continuous (mul_pos hδ hs)).apply_symm_apply _)
  rw [← weightedH2X_smul] at hF
  change V F + δ • X F = V w at hF
  have hVE : V e = -(δ • X F) := by
    unfold e
    rw [map_sub, ← hF]
    abel
  have hVR : V r = δ • X F := by
    unfold r
    rw [map_sub, ← hF]
    abel
  have hXW : X W = V e := by
    rw [hVE, map_smul, neg_smul]
  have hmassCross : 0 ≤ ⟪V F, X F⟫_ℝ := (weighted_value_pair_nonneg hn p h hs.le F).2
  have hENERGYCross : 0 ≤ ⟪L F, X F⟫_ℝ :=
    (div_nonneg hmassCross (by norm_num)).trans (weighted_cross_ge_half hn p h hs F)
  have hE (u : RoundDomain n) : 0 ≤ ⟪L u, V u⟫_ℝ := by
    rw [real_inner_comm]
    exact (weighted_value_pair_nonneg hn p h hs.le u).1
  have hsplit : F + r = w := by dsimp [r]; abel
  have hMexp : ‖V w‖ ^ 2 = ‖V F‖ ^ 2 + 2 * δ * ⟪V F, X F⟫_ℝ + ‖V r‖^2 := by
    rw [← hsplit, map_add, norm_add_sq_real, hVR, real_inner_smul_right]
    ring
  have hEexp : ⟪L w,V w⟫_ℝ =
      ⟪L F,V F⟫_ℝ + 2 * δ * ⟪L F, X F⟫_ℝ + ⟪L r,V r⟫_ℝ := by
    have hsym : ⟪L r, V F⟫_ℝ = ⟪L F, V r⟫_ℝ := weighted_graph_L_symm hn h p r F
    rw [← hsplit, map_add, map_add, inner_add_left, inner_add_right, inner_add_right,
      hsym, hVR, real_inner_smul_right]
    ring
  have hme : ‖V e‖ ^ 2 = -(δ*s*⟪G e, G F⟫_ℝ) := by
    rw [← real_inner_self_eq_norm_sq, congrArg (fun f => ⟪V e, f⟫_ℝ) hVE,
      inner_neg_right, real_inner_smul_right, weighted_graph_green hn h p s e F]
    ring
  have hgradCross : 0 ≤ ⟪G F, G r⟫_ℝ := by
    have he : e = -r := by dsimp [e,r]; abel
    simp only [he, map_neg, inner_neg_left, norm_neg, mul_neg, neg_neg] at hme
    rw [← real_inner_comm (G r) (G F)] at hme
    exact nonneg_of_mul_nonneg_right (by linarith only [hme, sq_nonneg (‖V r‖)]) (mul_pos hδ hs)
  have hGexp : ‖G w‖ ^ 2 = ‖G F‖ ^ 2 + 2 * ⟪G F, G r⟫_ℝ + ‖G r‖^2 := by
    rw [← hsplit, map_add, norm_add_sq_real]
  have hquarter : -⟪G e, G F⟫_ℝ ≤ ‖G w‖ ^ 2 / 4 := by
    have h := sq_nonneg ‖G F - (1/2 : ℝ) • G w‖
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2), mul_pow] at h
    unfold e
    rw [map_sub, inner_sub_left, ← real_inner_comm (G w) (G F), real_inner_self_eq_norm_sq]
    linarith only [h]
  have hError : ‖V e‖ ^ 2 ≤ δ*s/4*‖G w‖^2 := by
    rw [hme, show -(δ*s*⟪G e,G F⟫_ℝ) = δ*s*(-⟪G e,G F⟫_ℝ) by ring]
    exact (mul_le_mul_of_nonneg_left hquarter (mul_nonneg hδ.le hs.le)).trans_eq (by ring)
  have hLW : ⟪L W, X W⟫_ℝ = δ * (δ*⟪L F, X F⟫_ℝ) := by
    simp only [W,map_smul,real_inner_smul_left,real_inner_smul_right]
    ring
  have hVW : 0 ≤ ⟪V W, X W⟫_ℝ := (weighted_value_pair_nonneg hn p h hs.le W).2
  have hCrossBound : 2*δ*⟪L F, X F⟫_ℝ ≤ ⟪L w,V w⟫_ℝ := by
    linarith only [hEexp, hE F, hE r]
  have hCost : 2*s*(⟪L W, X W⟫_ℝ - ⟪V W, X W⟫_ℝ/2) ≤ δ*s*⟪L w,V w⟫_ℝ := by
    rw [hLW]
    have hh := mul_le_mul_of_nonneg_left hCrossBound (show 0 ≤ δ*s from mul_nonneg hδ.le hs.le)
    linear_combination hh + s * hVW
  have hMpos := mul_nonneg (show 0 ≤ 2*δ by positivity) hmassCross
  have hEpos := mul_nonneg (show 0 ≤ 2*δ by positivity) hENERGYCross
  have hMcontract : ‖V F‖^2 ≤ ‖V w‖^2 := by
    linarith only [hMexp, hMpos, sq_nonneg (‖V r‖)]
  have hGcontract : ‖G F‖^2 ≤ ‖G w‖^2 := by
    linarith only [hGexp, hgradCross, sq_nonneg (‖G r‖)]
  have hEcontract : ⟪L F,V F⟫_ℝ ≤ ⟪L w,V w⟫_ℝ := by
    linarith only [hEexp, hEpos, hE r]
  exact ⟨hXW,hMcontract,hGcontract,hEcontract,hError,hCost⟩

end YauGap.Endpoint
