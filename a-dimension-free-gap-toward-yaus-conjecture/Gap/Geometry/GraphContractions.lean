module

public import Gap.Geometry.HalfGraph

/-! # The three true resolvent contractions -/

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- For the genuine graph response and its complement, the weighted
squared mass, stress energy, and half-defect are contractions. -/
theorem weighted_graph_three_contractions (hn : 0 < n) (h : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) [IsFiniteMeasure (weighted ρ)]
    {s : ℝ} (hs : 0 < s) (u : RoundDomain n) :
    let V := weightedH2Value p
    let L := weightedH2L p A h.2.1.continuous
    let C := weightedCenteredValue p
    let v := (weightedGraphShift hn p h.1.continuous hs).symm (V u)
    let w := u - v
    let E := fun z => ⟪L z, V z⟫_ℝ
    let B := fun z => E z - ‖C z‖ ^ 2 / 2
    (‖V v‖ ^ 2 ≤ ‖V u‖ ^ 2 ∧ ‖V w‖ ^ 2 ≤ ‖V u‖ ^ 2) ∧
      (E v ≤ E u ∧ E w ≤ E u) ∧ (B v ≤ B u ∧ B w ≤ B u) := by
  dsimp only
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let X := weightedH2X p h.1.continuous s
  let C := weightedCenteredValue p
  let v := (weightedGraphShift hn p h.1.continuous hs).symm (V u)
  let w := u - v
  let E := fun z => ⟪L z, V z⟫_ℝ
  let B := fun z => E z - ‖C z‖ ^ 2 / 2
  change (_ ∧ _) ∧ (E v ≤ E u ∧ E w ≤ E u) ∧ (B v ≤ B u ∧ B w ≤ B u)
  have hsum : v + w = u := by dsimp [w]; abel
  have hQ : V w = X v := by
    have hShift : V v + X v = V u := by
      rw [← weightedGraphShift_apply hn p h.1.continuous hs]
      exact (weightedGraphShift hn p h.1.continuous hs).apply_symm_apply (V u)
    change V (u - v) = X v
    rw [map_sub, ← hShift, add_sub_cancel_left]
  have hXpos : 0 ≤ ⟪V v, X v⟫_ℝ := (weighted_value_pair_nonneg hn p h hs.le v).2
  have hLX := weighted_cross_ge_half hn p h hs v
  have hB (z : RoundDomain n) : 0 ≤ B z := sub_nonneg.mpr (weighted_graph_half hn h p z)
  have hE (z : RoundDomain n) : 0 ≤ E z := by
    change 0 ≤ ⟪L z,V z⟫_ℝ
    rw [real_inner_comm (V z) (L z)]
    exact (weighted_value_pair_nonneg hn p h hs.le z).1
  have hcenter : lpMean (weighted ρ) (V w) = 0 := by
    rw [hQ]
    exact weighted_graph_X_mean_zero hn h p s v
  have hCenterW : C w = V w := by
    change weightedCenteredValue p w = _
    rw [weightedCenteredValue_apply, hcenter, zero_smul, sub_zero]
  have hCenterBoth : ⟪C v,C w⟫_ℝ = ⟪V v,V w⟫_ℝ := by
    rw [hCenterW]
    change ⟪weightedCenteredValue p v,V w⟫_ℝ = _
    rw [weightedCenteredValue_apply, inner_sub_left, real_inner_smul_left]
    change _ - (lpMean (weighted ρ) (V v)) * (lpMean (weighted ρ) (V w)) = _
    rw [hcenter, mul_zero, sub_zero]
  have hMass : ‖V u‖ ^ 2 = ‖V v‖ ^ 2 + 2 * ⟪V v, V w⟫_ℝ + ‖V w‖ ^ 2 := by
    rw [← hsum, map_add, norm_add_sq_real]
  have hEnergy : E u = E v + 2 * ⟪L v, V w⟫_ℝ + E w := by
    have hSym : ⟪L w,V v⟫_ℝ = ⟪L v,V w⟫_ℝ := weighted_graph_L_symm hn h p w v
    rw [← hsum]
    simp only [E, map_add, inner_add_left, inner_add_right, hSym]
    ring
  have hCenteredMass : ‖C u‖ ^ 2 = ‖C v‖ ^ 2 + 2 * ⟪V v, V w⟫_ℝ + ‖C w‖ ^ 2 := by
    rw [← hsum, map_add, norm_add_sq_real, hCenterBoth]
  have hBSplit : B u = B v + 2 * (⟪L v, V w⟫_ℝ - ⟪V v, V w⟫_ℝ / 2) + B w := by
    dsimp only [B]
    rw [hEnergy,hCenteredMass]
    ring
  have hMV : 0 ≤ ⟪V v,V w⟫_ℝ := by rwa [hQ]
  have hEV : 0 ≤ ⟪L v,V w⟫_ℝ := by rw [hQ]; linarith
  have hBV : 0 ≤ ⟪L v,V w⟫_ℝ - ⟪V v,V w⟫_ℝ / 2 := by rw [hQ]; linarith
  exact ⟨contraction_of_cross_nonneg _ _ _ _ (sq_nonneg _) (sq_nonneg _) hMV hMass,
    contraction_of_cross_nonneg _ _ _ _ (hE v) (hE w) hEV hEnergy,
    contraction_of_cross_nonneg _ _ _ _ (hB v) (hB w) hBV hBSplit⟩

end YauGap.Geometry
