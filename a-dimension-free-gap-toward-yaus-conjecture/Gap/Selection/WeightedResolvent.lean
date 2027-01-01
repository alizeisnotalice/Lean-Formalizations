module

public import Gap.Selection.WeightedGraphEnergy
public import Gap.Selection.RoundRellich
public import Gap.Selection.CompactBasis
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public noncomputable section

open MeasureTheory InnerProductSpace Set Filter
open scoped InnerProductSpace Topology

namespace YauGap.Selection

open YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ}

/-- The actual shifted operator `I+sρ⁻¹D` as an isomorphism between the
round graph and the density-weighted Hilbert space. -/
def weightedGraphShift (hn : 0 < n) (p : RoundDensityBounds ρ) (hρ : Continuous ρ)
    {s : ℝ} (hs : 0 < s) : RoundDomain n ≃L[ℝ] Lp ℝ 2 (weighted ρ) := by
  let F := weightedH2Value p + weightedH2X p hρ s
  have hBij : Function.Bijective F := by
    simpa only [one_smul] using bijective_weighted_shift hn p hρ (a := 1) zero_lt_one hs
  exact ContinuousLinearEquiv.ofBijective F (LinearMap.ker_eq_bot.mpr hBij.1)
    (LinearMap.range_eq_top.mpr hBij.2)

theorem weightedGraphShift_apply (hn : 0 < n) (p : RoundDensityBounds ρ) (hρ : Continuous ρ)
    {s : ℝ} (hs : 0 < s) (u : RoundDomain n) :
    weightedGraphShift hn p hρ hs u = weightedH2Value p u + weightedH2X p hρ s u := rfl

/-- The genuine weighted response resolvent on the weighted Hilbert space. -/
def weightedPhysicalResolvent (hn : 0 < n) (p : RoundDensityBounds ρ) (hρ : Continuous ρ)
    {s : ℝ} (hs : 0 < s) : Lp ℝ 2 (weighted ρ) →L[ℝ] Lp ℝ 2 (weighted ρ) :=
  (weightedH2Value p).comp (weightedGraphShift hn p hρ hs).symm.toContinuousLinearMap

/-- Projection to actual values is compact even in the density-weighted
space, by boundedness of the density change of norm at the fixed input. -/
theorem compact_weightedH2Value (hn : 0 < n) (p : RoundDensityBounds ρ) :
    IsCompactOperator (weightedH2Value p) :=
  (compact_roundH2Value hn).clm_comp p.volumeToWeighted.toContinuousLinearMap

theorem compact_weightedPhysicalResolvent (hn : 0 < n) (p : RoundDensityBounds ρ) (hρ : Continuous ρ)
    {s : ℝ} (hs : 0 < s) : IsCompactOperator (weightedPhysicalResolvent hn p hρ hs) :=
  (compact_weightedH2Value hn p).comp_clm (weightedGraphShift hn p hρ hs).symm.toContinuousLinearMap

private theorem denseRange_weightedH2Value (hn : 0 < n) (p : RoundDensityBounds ρ) :
    DenseRange (weightedH2Value p) := by
  have hv : DenseRange (roundH2Value : RoundDomain n →L[ℝ] Lp ℝ 2 (round n)) := by
    convert denseRange_shiftedRoundLoad hn (a := 1) (b := 0) zero_lt_one le_rfl using 1
    funext u
    simp [shiftedRoundLoad]
  exact p.volumeToWeighted.surjective.denseRange.comp hv p.volumeToWeighted.continuous

theorem weighted_resolvent_quadratic (hn : 0 < n) {A : Amb n → End n} (hPair : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) {s : ℝ} (hs : 0 < s) (f g : Lp ℝ 2 (weighted ρ)) :
    let U := weightedGraphShift hn p hPair.1.continuous hs
    ⟪weightedPhysicalResolvent hn p hPair.1.continuous hs f, g⟫_ℝ =
      ⟪weightedH2Value p (U.symm f), weightedH2Value p (U.symm g)⟫_ℝ +
        s*⟪roundH2Gradient (U.symm f), roundH2Gradient (U.symm g)⟫_ℝ := by
  let T := weightedGraphShift hn p hPair.1.continuous hs
  let u := T.symm f
  let v := T.symm g
  have hg : weightedH2Value p v + weightedH2X p hPair.1.continuous s v = g :=
    (weightedGraphShift_apply hn p hPair.1.continuous hs v).symm.trans (T.apply_symm_apply g)
  change ⟪weightedH2Value p u,g⟫_ℝ =
    ⟪weightedH2Value p u,weightedH2Value p v⟫_ℝ + s*⟪roundH2Gradient u,roundH2Gradient v⟫_ℝ
  conv_lhs => rw [← hg, inner_add_right, weighted_graph_green hn hPair p s u v]

theorem weighted_resolvent_symmetric (hn : 0 < n) {A : Amb n → End n} (hPair : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) {s : ℝ} (hs : 0 < s) :
    (weightedPhysicalResolvent hn p hPair.1.continuous hs).IsSymmetric := by
  intro f g
  let T := weightedGraphShift hn p hPair.1.continuous hs
  let u := T.symm f
  let v := T.symm g
  change ⟪weightedPhysicalResolvent hn p hPair.1.continuous hs f,g⟫_ℝ =
    ⟪f,weightedPhysicalResolvent hn p hPair.1.continuous hs g⟫_ℝ
  calc
    _ = ⟪weightedH2Value p u,weightedH2Value p v⟫_ℝ + s*⟪roundH2Gradient u,roundH2Gradient v⟫_ℝ :=
      weighted_resolvent_quadratic hn hPair p hs f g
    _ = ⟪weightedH2Value p v,weightedH2Value p u⟫_ℝ + s*⟪roundH2Gradient v,roundH2Gradient u⟫_ℝ :=
      congrArg₂ (·+·) (real_inner_comm _ _) (congrArg (s*·) (real_inner_comm _ _))
    _ = ⟪weightedPhysicalResolvent hn p hPair.1.continuous hs g,f⟫_ℝ :=
      (weighted_resolvent_quadratic hn hPair p hs g f).symm
    _ = _ := real_inner_comm _ _

/-- Positivity is strict on all nonzero right-hand sides. A zero value and
zero gradient force orthogonality to the dense set of graph values. -/
theorem weighted_resolvent_positive (hn : 0 < n) {A : Amb n → End n} (hPair : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) {s : ℝ} (hs : 0 < s) (f : Lp ℝ 2 (weighted ρ)) (hf : f ≠ 0) :
    0 < ⟪f, weightedPhysicalResolvent hn p hPair.1.continuous hs f⟫_ℝ := by
  let T := weightedGraphShift hn p hPair.1.continuous hs
  let u := T.symm f
  rw [show ⟪f, weightedPhysicalResolvent hn p hPair.1.continuous hs f⟫_ℝ =
    ⟪weightedPhysicalResolvent hn p hPair.1.continuous hs f,f⟫_ℝ from real_inner_comm _ _,
    weighted_resolvent_quadratic hn hPair p hs f f]
  change 0 < ⟪weightedH2Value p u,weightedH2Value p u⟫_ℝ +
    s*⟪roundH2Gradient u,roundH2Gradient u⟫_ℝ
  simp only [real_inner_self_eq_norm_sq]
  by_contra! h
  have hG : roundH2Gradient u = 0 := norm_eq_zero.mp (by
    have hG' : 0 ≤ s*‖roundH2Gradient u‖^2 := mul_nonneg hs.le (sq_nonneg _)
    have hz : s*‖roundH2Gradient u‖^2 = 0 := by linarith only [h,hG',sq_nonneg ‖weightedH2Value p u‖]
    nlinarith only [(mul_eq_zero.mp hz).resolve_left hs.ne'])
  have hV : weightedH2Value p u = 0 := norm_eq_zero.mp (by
    rw [hG, norm_zero, zero_pow (by decide), mul_zero, add_zero] at h
    nlinarith only [h])
  have hShift : weightedH2Value p u + weightedH2X p hPair.1.continuous s u = f :=
    (weightedGraphShift_apply hn p hPair.1.continuous hs u).symm.trans (T.apply_symm_apply f)
  rw [hV,zero_add] at hShift
  let S : Set (Lp ℝ 2 (weighted ρ)) := {g | ⟪g,f⟫_ℝ = 0}
  have hClosed : IsClosed S := isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hOrth : f ∈ S := by
    apply (closure_minimal ?_ hClosed) (denseRange_weightedH2Value hn p f)
    rintro _ ⟨v,rfl⟩
    change ⟪weightedH2Value p v,f⟫_ℝ = 0
    rw [← hShift, weighted_graph_green hn hPair p s v u,hG,inner_zero_right,mul_zero]
  exact hf (inner_self_eq_zero.mp hOrth)

end YauGap.Selection
