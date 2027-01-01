module

public import Gap.Geometry.HalfGraphTools
public import Gap.Geometry.HalfIteration
public import Gap.Selection.WeightedResolvent

/-! # The graph half-endpoint inequality from actual resolvent iteration -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

set_option maxHeartbeats 800000 in
/-- The half-gap for every centered vector in the actual weighted graph. -/
theorem weighted_graph_half_centered (hn : 0 < n) (h : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) [IsFiniteMeasure (weighted ρ)] (u : RoundDomain n)
    (hm : lpMean (weighted ρ) (weightedH2Value p u) = 0) :
    ‖weightedH2Value p u‖ ^ 2 / 2 ≤
      ⟪weightedH2L p A h.2.1.continuous u, weightedH2Value p u⟫_ℝ := by
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let G := roundH2Gradient (n := n)
  let E := fun v : RoundDomain n => ⟪L v, V v⟫_ℝ
  let B := fun v => E v - ‖V v‖ ^ 2 / 2
  obtain ⟨C,hC,hP⟩ := weighted_graph_poincare hn h p
  have hE (v : RoundDomain n) : 0 ≤ E v := by
    change 0 ≤ ⟪L v, V v⟫_ℝ
    rw [real_inner_comm (V v) (L v)]
    exact (weighted_value_pair_nonneg hn p h (s := 0) le_rfl v).1
  have hlower : ∀ t > 0, -(t * ‖G u‖ ^ 2 / 4) ≤ B u := by
    intro t ht
    let X := weightedH2X p h.1.continuous t
    let S := weightedGraphShift hn p h.1.continuous ht
    let w : ℕ → RoundDomain n := Nat.rec u (fun _ z => S.symm (V z))
    have hw₀ : w 0 = u := rfl
    have hs (j : ℕ) : V (w j) = V (w (j + 1)) + X (w (j + 1)) := by
      rw [← weightedGraphShift_apply hn p h.1.continuous ht]
      exact (S.apply_symm_apply (V (w j))).symm
    have hc (j : ℕ) : lpMean (weighted ρ) (V (w j)) = 0 := by
      induction j with
      | zero => exact hm
      | succ j hj =>
        have he := congrArg (lpMean (weighted ρ)) (hs j)
        rw [map_add, weighted_graph_X_mean_zero hn h p t, add_zero, hj] at he
        exact he.symm
    let m := fun j => ‖V (w j)‖ ^ 2
    let d := fun j => ‖G (w j)‖ ^ 2
    have hStep (j : ℕ) : B (w (j + 1)) - t * (d j - d (j + 1)) / 4 ≤ B (w j) := by
      let a := w (j + 1)
      let z := w j - a
      have hsum : a + z = w j := by
        change a + (w j - a) = w j
        abel
      have hQ : V z = X a := by
        change V (w j - a) = X a
        rw [map_sub, hs j, add_sub_cancel_left]
      have hsym : ⟪L z, V a⟫_ℝ = ⟪L a, V z⟫_ℝ := weighted_graph_L_symm hn h p z a
      have hBexpr : B (w j) = B a + B z +
          2 * (⟪L a, V z⟫_ℝ - ⟪V a, V z⟫_ℝ / 2) := by
        rw [← hsum]
        simp only [B, E, map_add, inner_add_left, inner_add_right, norm_add_sq_real, hsym]
        ring
      have hCross : 0 ≤ ⟪L a, V z⟫_ℝ - ⟪V a, V z⟫_ℝ / 2 := by
        rw [hQ]
        exact sub_nonneg.mpr (weighted_cross_ge_half hn p h ht a)
      have hGstep : ‖V z‖ ^ 2 = t * ⟪G z, G a⟫_ℝ := by
        have he := weighted_graph_green hn h p t z a
        change ⟪V z, X a⟫_ℝ = t * ⟪G z, G a⟫_ℝ at he
        rw [← hQ, real_inner_self_eq_norm_sq] at he
        exact he
      have hdexpr : d j - d (j + 1) = 2 * ⟪G z, G a⟫_ℝ + ‖G z‖ ^ 2 := by
        change ‖G (w j)‖ ^ 2 - ‖G a‖ ^ 2 = _
        rw [← hsum, map_add, norm_add_sq_real, real_inner_comm (G z) (G a)]
        ring
      have hz : 2 * ‖V z‖ ^ 2 ≤ t * (d j - d (j + 1)) := by
        rw [hGstep, hdexpr]
        nlinarith only [mul_nonneg ht.le (sq_nonneg ‖G z‖)]
      have hBz : -(‖V z‖ ^ 2 / 2) ≤ B z := by dsimp [B]; linarith [hE z]
      change B a - t * (d j - d (j + 1)) / 4 ≤ _
      linarith only [hBexpr, hCross, hBz, hz]
    have hmDec (j : ℕ) : m (j + 1) ≤ (C / (2 * t)) * (m j - m (j + 1)) := by
      have he : m j - m (j + 1) =
          ‖X (w (j + 1))‖ ^ 2 + 2 * (t * d (j + 1)) := by
        change ‖V (w j)‖^2 - ‖V (w (j + 1))‖ ^ 2 = _
        rw [hs j, norm_add_sq_real, weighted_graph_green hn h p t]
        change _ = ‖X (w (j + 1))‖ ^ 2 + 2 * (t * ‖G (w (j + 1))‖ ^ 2)
        rw [real_inner_self_eq_norm_sq]
        ring
      have hb := hP (w (j + 1)) (hc (j + 1))
      change m (j + 1) ≤ C * d (j + 1) at hb
      have ht' : 0 < 2 * t := by positivity
      rw [he]
      apply hb.trans
      have hq : 0 ≤ C / (2 * t) * ‖X (w (j + 1))‖ ^ 2 := by positivity
      have hzero : C / (2 * t) * (2 * (t * d (j + 1))) = C * d (j + 1) := by
        field_simp
      rw [mul_add, hzero]
      linarith
    have hEnd := half_iteration_lower (fun j => B (w j)) d m m ht.le
      (show 0 < C / (2 * t) by positivity) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
      (fun j => by dsimp [m,B]; linarith only [hE (w j)]) hStep hmDec
    simpa only [d, hw₀] using hEnd
  suffices hB : 0 ≤ B u from sub_nonneg.mp hB
  by_contra! hu
  let a := ‖G u‖ ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  let t := (-B u) / (a + 1)
  have ht : 0 < t := div_pos (by linarith) (by linarith)
  have hh := hlower t ht
  change -(t * a / 4) ≤ B u at hh
  have htE : t * (a + 1) = -B u := div_mul_cancel₀ _ (by linarith)
  linarith only [hh, htE, mul_nonneg ht.le ha, ht]

/-- The centered value of a weighted graph vector, computed with its one
global mean. -/
def weightedCenteredValue (p : RoundDensityBounds ρ) [IsFiniteMeasure (weighted ρ)] :
    RoundDomain n →L[ℝ] Lp ℝ 2 (weighted ρ) :=
  weightedH2Value p -
    (((lpMean (weighted ρ)).comp (weightedH2Value p)).smulRight (lpOne (weighted ρ)))

theorem weightedCenteredValue_apply (p : RoundDensityBounds ρ)
    [IsFiniteMeasure (weighted ρ)] (u : RoundDomain n) :
    weightedCenteredValue p u =
      weightedH2Value p u - lpMean (weighted ρ) (weightedH2Value p u) • lpOne (weighted ρ) :=
  rfl

/-- The half bound on the full physical graph, with the variance of the single
common weighted law. -/
theorem weighted_graph_half (hn : 0 < n) (h : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) [IsFiniteMeasure (weighted ρ)] (u : RoundDomain n) :
    ‖weightedCenteredValue p u‖ ^ 2 / 2 ≤
      ⟪weightedH2L p A h.2.1.continuous u, weightedH2Value p u⟫_ℝ := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let c := lpMean (weighted ρ) (V u)
  let o := smoothRoundH2 (round n) (round_support n) (fun _ => (1 : ℝ)) contDiff_const
  have hV : V o = lpOne (weighted ρ) := by
    apply Lp.ext
    exact (weightedH2Value_smooth_ae p (f := fun _ => (1 : ℝ)) contDiff_const).trans
      (lpOne_ae (weighted ρ)).symm
  have hL : L o = 0 := by
    apply Lp.ext
    filter_upwards [weightedH2L_smooth_ae p h.2.1.continuous (f := fun _ => (1 : ℝ)) contDiff_const,
      Lp.coeFn_zero (E := ℝ) (p := 2) (μ := weighted ρ)] with x hx hz
    change L o x = _
    rw [show L o x = Lop A (fun _ => 1) x from hx, hz]
    have hg : gradS (fun _ : Amb n => (1 : ℝ)) = fun _ => 0 := by
      funext y
      simp [gradS, gradient]
    simp [Lop, hessS, covD, hg]
  let v := u - c • o
  have hv : V v = weightedCenteredValue p u := by
    change V (u - c • o) = _
    rw [map_sub, map_smul, hV, weightedCenteredValue_apply]
  have hlv : L v = L u := by
    change L (u - c • o) = _
    rw [map_sub, map_smul, hL, smul_zero, sub_zero]
  have hmean : lpMean (weighted ρ) (V v) = 0 := by
    rw [hv, weightedCenteredValue_apply, map_sub, map_smul, lpMean_one, smul_eq_mul, mul_one,
      sub_self]
  have he := weighted_graph_half_centered hn h p v hmean
  have hZ : ⟪L u, lpOne (weighted ρ)⟫_ℝ = 0 := by
    rw [← hV, weighted_graph_L_symm hn h p u o]
    change ⟪L o, V u⟫_ℝ = _
    simp [hL]
  change ‖V v‖ ^ 2 / 2 ≤ ⟪L v, V v⟫_ℝ at he
  rw [hlv, hv, weightedCenteredValue_apply] at he
  change ‖V u - c • lpOne (weighted ρ)‖ ^ 2 / 2 ≤
    ⟪L u, V u - c • lpOne (weighted ρ)⟫_ℝ at he
  rw [inner_sub_right, real_inner_smul_right, hZ, mul_zero, sub_zero] at he
  exact he

end YauGap.Geometry
