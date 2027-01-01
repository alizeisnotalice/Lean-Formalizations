module

public import Gap.Endpoint.WeakExteriorWedge
public import Gap.Angular.SobolevMultiplierLimit

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Mixed InnerProductSpace
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace

variable {n : ℕ}

private theorem wedgeComponents_sub_left (x y z : Amb n) :
    wedgeComponents (x-y) z = wedgeComponents x z-wedgeComponents y z := by
  have h := wedgeComponents_add_left (x-y) y z
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private theorem wedgeComponents_sub_right (x y z : Amb n) :
    wedgeComponents x (y-z) = wedgeComponents x y-wedgeComponents x z := by
  have h := wedgeComponents_add_right x (y-z) z
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

set_option maxHeartbeats 1400000 in
/-- Products of a bounded physical graph value with the gradient of
another bounded graph value lie in the closed exterior graph. Their
weak exterior derivative is exactly the wedge of the two actual
physical gradients. -/
theorem bounded_round_graph_exterior_product (hn : 0 < n)
    (u v : RoundDomain n) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : ∀ᵐ x ∂round n, |roundH2Value u x| ≤ B)
    (hv : ∀ᵐ x ∂round n, |roundH2Value v x| ≤ C) :
    ∃ p : Form n, ∃ d : Two n,
      (p =ᵐ[round n] fun x => roundH2Value u x • roundH2Gradient v x) ∧
      (d =ᵐ[round n] fun x => wedgeComponents (roundH2Gradient u x) (roundH2Gradient v x)) ∧
      Exterior p d := by
  let μ := round n
  let U := roundH2Value u
  let DU := roundH2Gradient u
  let DV := roundH2Gradient v
  let _ : Fact ((1:ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨f,hf,hfB,hfL⟩ := bounded_round_heat_graph_approximation hn u hu
  obtain ⟨g,hg,hgC,hgL⟩ := bounded_round_heat_graph_approximation hn v hv
  obtain ⟨hDU,hDUlim⟩ := bounded_round_graph_gradient_L4 hn u hB f hf hfB hfL
  obtain ⟨hDV,hDVlim⟩ := bounded_round_graph_gradient_L4 hn v hC g hg hgC hgL
  have kf (j : ℕ) : MemLp (f j) 4 μ := MemLp.of_bound (hf j).continuous.aestronglyMeasurable B
    ((round_support n).mono fun x hx => by rw [Real.norm_eq_abs]; exact hfB j x hx)
  have kU : MemLp U 4 μ := MemLp.of_bound (Lp.aestronglyMeasurable _) B
    (hu.mono fun x hx => by rw [Real.norm_eq_abs]; exact hx)
  let F (j : ℕ) := (kf j).toLp (f j)
  let U₄ := kU.toLp U
  have kg (f₀ : Amb n → ℝ) (hf₀ : ContDiff ℝ ∞ f₀) : MemLp (gradS f₀) 4 μ := by
    have hs := (contDiff_gradS hf₀).continuous
    obtain ⟨K,hK⟩ := norm_ae_bounded_round (round_support n) hs.continuousOn
    exact MemLp.of_bound hs.aestronglyMeasurable K hK
  let FD j := (kg (f j) (hf j)).toLp (gradS (f j))
  let GD j := (kg (g j) (hg j)).toLp (gradS (g j))
  let DU₄ := hDU.toLp DU
  let DV₄ := hDV.toLp DV
  have hFD : Tendsto FD atTop (𝓝 DU₄) :=
    tendsto_toLp_of_norm_fourth_difference (fun j => kg (f j) (hf j)) hDU hDUlim
  have hGD : Tendsto GD atTop (𝓝 DV₄) :=
    tendsto_toLp_of_norm_fourth_difference (fun j => kg (g j) (hg j)) hDV hDVlim
  have hfS : Tendsto (fun j => ∫ x,‖f j x-U x‖^2 ∂μ) atTop (𝓝 0) :=
    roundLp_sq_error_of_limit
      ((roundH2Value.continuous.tendsto u).comp hfL)
      (fun j => (memLp_roundSupport (round_support n) (hf j).continuous).coeFn_toLp) EventuallyEq.rfl
  have hFS : Tendsto F atTop (𝓝 U₄) := by
    apply tendsto_toLp_of_norm_fourth_difference kf kU
    have hT := hfS.const_mul ((2*B)^2)
    rw [mul_zero] at hT
    refine squeeze_zero (fun _ => integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _) (fun j => ?_) hT
    have h₁ := ((kf j).sub kU).integrable_norm_pow (p := 4) (by norm_num)
    have h₂ := (((kf j).sub kU).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 4)).integrable_norm_pow (p := 2) (by norm_num)
    rw [← integral_const_mul]
    apply integral_mono_ae h₁ (h₂.const_mul _)
    filter_upwards [round_support n,hu] with x hx hy
    have h : ‖f j x-U x‖ ≤ 2*B := by
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans ((add_le_add (hfB j x hx) hy).trans_eq (by ring))
    change ‖f j x-U x‖^4 ≤ (2*B)^2*‖f j x-U x‖^2
    rw [show ‖f j x-U x‖^4 = ‖f j x-U x‖^2*‖f j x-U x‖^2 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg _)
  let pB (r : ℝ) (Y : Amb n) := r • Y
  have hpC : Continuous pB.uncurry := continuous_fst.smul continuous_snd
  have hpN (r : ℝ) (Y : Amb n) : ‖pB r Y‖ ≤ (↑(1:ℝ≥0):ℝ)*‖r‖*‖Y‖ := by simp [pB,norm_smul]
  let MP := fourthProduct (μ := μ) pB 1 hpC hpN
  let WP := fourthProduct (μ := μ) (wedgeComponents (n := n)) 2 continuous_wedgeComponents wedgeComponents_norm_le
  let p := MP U₄ DV₄
  let d := WP DU₄ DV₄
  have hp : p =ᵐ[μ] fun x => U x • DV x := by
    filter_upwards [fourthProduct_ae pB 1 hpC hpN U₄ DV₄,kU.coeFn_toLp,hDV.coeFn_toLp] with x h1 h2 h3
    rw [h1,h2,h3]
  have hd : d =ᵐ[μ] fun x => wedgeComponents (DU x) (DV x) := by
    filter_upwards [fourthProduct_ae wedgeComponents 2 continuous_wedgeComponents wedgeComponents_norm_le DU₄ DV₄,
      hDU.coeFn_toLp,hDV.coeFn_toLp] with x h1 h2 h3
    rw [h1,h2,h3]
  refine ⟨p,d,hp,hd,?_⟩
  let W (j : ℕ) (x : Amb n) := f j x • gradS (g j) x
  have hW (j : ℕ) : ContDiff ℝ ∞ (W j) := (hf j).smul (contDiff_gradS (hg j))
  refine ⟨W,hW,fun j x hx => ?_,?_,?_⟩
  · unfold W
    rw [real_inner_smul_left]
    have he : ⟪gradS (g j) x,x⟫_ℝ = 0 := by
      exact proj_tangent hn hx _
    rw [he,mul_zero]
  · have hP := fourthProduct_tendsto pB 1 hpC hpN
      (fun x y z => sub_smul x y z) (fun x y z => smul_sub x y z) hFS hGD
    apply hP.congr
    intro j
    apply Lp.ext
    filter_upwards [fourthProduct_ae pB 1 hpC hpN (F j) (GD j),(kf j).coeFn_toLp,
      (kg (g j) (hg j)).coeFn_toLp,classOf_ae (hW j)] with x h1 h2 h3 h4
    rw [h1,h2,h3,h4]
  · have hD := fourthProduct_tendsto wedgeComponents 2 continuous_wedgeComponents wedgeComponents_norm_le
      wedgeComponents_sub_left wedgeComponents_sub_right hFD hGD
    apply hD.congr
    intro j
    apply Lp.ext
    have he : dClass (hW j) =ᵐ[μ] fun x => Mixed.alternation (covD (W j) x) :=
      MemLp.coeFn_toLp _
    filter_upwards [fourthProduct_ae wedgeComponents 2 continuous_wedgeComponents wedgeComponents_norm_le
      (FD j) (GD j),(kg (f j) (hf j)).coeFn_toLp,(kg (g j) (hg j)).coeFn_toLp,
      he,round_support n] with x h1 h2 h3 h4 hx
    rw [h1,h2,h3,h4]
    exact (round_exterior_product_pointwise hn (hf j) (hg j) hx).symm

end YauGap.Endpoint
