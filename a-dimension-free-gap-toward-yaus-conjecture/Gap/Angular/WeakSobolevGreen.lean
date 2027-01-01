module

public import Gap.Angular.ObstacleWeakHOne

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ}

/-- The physical positive Laplacian on the round H² graph acts on every
test in the strongly approximable round H¹ graph. -/
theorem round_graph_green_HOne (hn : 0 < n) (q : RoundDomain n)
    {F : Amb n → ℝ} {G : Amb n → Amb n} (h : VolumeHOne F G) :
    (∫ x, roundH2D n q x * F x ∂round n) =
      ∫ x, ⟪roundH2Gradient q x,G x⟫_ℝ ∂round n := by
  let μ := round n
  let D := roundH2D n q
  let V := roundH2Gradient q
  obtain ⟨hF,hG,f,hf,hM,hGrad⟩ := h
  let U j := smoothRoundH2 μ (round_support n) (f j) (hf j)
  have hl (j : ℕ) : MemLp (f j) 2 μ := memLp_roundSupport (round_support n) (hf j).continuous
  have hg (j : ℕ) : MemLp (gradS (f j)) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hf j)).continuous
  let F' := hF.toLp F
  let G' := hG.toLp G
  have hFA (j : ℕ) : roundH2Value (U j) =ᵐ[μ] f j := (hl j).coeFn_toLp
  have hGA (j : ℕ) : roundH2Gradient (U j) =ᵐ[μ] gradS (f j) := (hg j).coeFn_toLp
  have hFJ : Tendsto (fun j ↦ roundH2Value (U j)) atTop (𝓝 F') := by
    have hh := tendsto_toLp_of_norm_sq_difference hl hF (by
      simpa only [Real.norm_eq_abs,sq_abs] using hM)
    apply hh.congr
    intro j
    apply Lp.ext
    exact ((hl j).coeFn_toLp).trans (hFA j).symm
  have hGJ : Tendsto (fun j ↦ roundH2Gradient (U j)) atTop (𝓝 G') := by
    have hh := tendsto_toLp_of_norm_sq_difference hg hG hGrad
    apply hh.congr
    intro j
    apply Lp.ext
    exact ((hg j).coeFn_toLp).trans (hGA j).symm
  have hFirst := (tendsto_const_nhds (x := D)).inner (𝕜 := ℝ) hFJ
  have hSecond := (tendsto_const_nhds (x := V)).inner (𝕜 := ℝ) hGJ
  have hGreen (j : ℕ) : ⟪D, roundH2Value (U j)⟫_ℝ = ⟪V, roundH2Gradient (U j)⟫_ℝ := by
    rw [real_inner_comm, round_graph_green hn, real_inner_comm]
  have hEq := tendsto_nhds_unique hFirst (hSecond.congr (fun j ↦ (hGreen j).symm))
  rw [L2.inner_def,L2.inner_def] at hEq
  convert hEq using 1
  · apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp] with x hx
    change D x*F x = ⟪D x,F' x⟫_ℝ
    rw [show F' x = F x from hx,Real.inner_apply,mul_comm]
  · exact integral_congr_ae (hG.coeFn_toLp.mono fun x hx ↦ by
      change ⟪V x,G x⟫_ℝ = ⟪V x,G' x⟫_ℝ
      rw [show G' x = G x from hx])

end YauGap.Geometry
