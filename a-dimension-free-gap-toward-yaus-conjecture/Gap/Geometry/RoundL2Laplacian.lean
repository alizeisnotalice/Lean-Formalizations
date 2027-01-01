module

public import Gap.Endpoint.WeakLaplacianGraphRecognition

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace YauGap.Recovery YauGap.Selection YauGap.Moving YauGap.Limit
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ}

theorem round_l2_laplacian (hn : 0 < n) (u F : Lp ℝ 2 (round n))
    (hF : ∀ (f : SmoothSphereTests n),
      let z := smoothRoundH2 (round n) (round_support n) f.val f.property
      ⟪u,roundH2D n z⟫_ℝ = ⟪F,roundH2Value z⟫_ℝ) :
    ∃ y : RoundDomain n, roundH2Value y = u ∧ roundH2D n y = F := by
  let V := (roundH2Value : RoundDomain n →L[ℝ] Lp ℝ 2 (round n))
  let D := roundH2D n
  let T := shiftedRoundLoad (n := n) 1 1
  obtain ⟨y,hy⟩ := (bijective_shiftedRoundLoad hn zero_lt_one zero_lt_one).2 (u+F)
  change T y = u+F at hy
  have hT (z : RoundDomain n) : T z = V z+D z := by simp [T,V,D,shiftedRoundLoad]
  let S : Set (Lp ℝ 2 (round n)) := {w | ⟪u-V y,w⟫_ℝ = 0}
  have hS : IsClosed S := isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hTr : DenseRange (fun f : SmoothSphereTests n =>
      T (smoothRoundH2 (round n) (round_support n) f.val f.property)) :=
    (denseRange_shiftedRoundLoad hn zero_lt_one zero_le_one).comp
      (smoothRoundH2_denseRange (round_support n)) T.continuous
  have hu : u-V y ∈ S := by
    apply closure_minimal _ hS (hTr (u-V y))
    rintro _ ⟨f,rfl⟩
    let z := smoothRoundH2 (round n) (round_support n) f.val f.property
    change ⟪u-V y,T z⟫_ℝ = 0
    rw [inner_sub_left,← shiftedRoundLoad_symmetric_pair hn 1 y z,hy,hT z,inner_add_right,inner_add_left,hF f]
    ring
  have he : u=V y := sub_eq_zero.mp (inner_self_eq_zero.mp hu)
  exact ⟨y,he.symm,add_left_cancel (by rw [hT y,he] at hy; exact hy)⟩

theorem round_graph_gradient_energy (hn : 0 < n) (u : RoundDomain n) :
    ‖roundH2Gradient u‖^2 = ⟪roundH2D n u,roundH2Value u⟫_ℝ := by
  let S : Set (RoundDomain n) := {u | ‖roundH2Gradient u‖^2 = ⟪roundH2D n u,roundH2Value u⟫_ℝ}
  have hS : IsClosed S := isClosed_eq ((roundH2Gradient.continuous.norm).pow 2)
    ((roundH2D n).continuous.inner roundH2Value.continuous)
  apply closure_minimal _ hS ((smoothRoundH2_denseRange (round_support n)) u)
  rintro _ ⟨f,rfl⟩
  let z := smoothRoundH2 (round n) (round_support n) f.val f.property
  change ‖roundH2Gradient z‖^2 = ⟪roundH2D n z,roundH2Value z⟫_ℝ
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def]
  have hZ := (memLp_roundSupport (round_support n) (SmoothSphereTests.smooth f).continuous).coeFn_toLp
  have hG := (memLp_roundSupport (round_support n) (contDiff_gradS (SmoothSphereTests.smooth f)).continuous).coeFn_toLp
  have hD := roundH2D_smooth_ae (SmoothSphereTests.smooth f)
  have hLeft : (∫ x,⟪roundH2Gradient z x,roundH2Gradient z x⟫_ℝ ∂round n) =
      ∫ x,⟪gradS f.val x,gradS f.val x⟫_ℝ ∂round n := by
    apply integral_congr_ae
    filter_upwards [hG] with x hx
    change roundH2Gradient z x = gradS f.val x at hx
    rw [hx]
  rw [hLeft,round_green hn (SmoothSphereTests.smooth f) (SmoothSphereTests.smooth f),← integral_neg]
  apply integral_congr_ae
  filter_upwards [hZ,hD] with x hx hy
  change roundH2Value z x = f.val x at hx
  rw [hx,hy]
  change -(f.val x*lapS f.val x) = f.val x*(-lapS f.val x)
  ring

end YauGap.Geometry
