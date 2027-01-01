module

public import Gap.Angular.WeakGraphCaccioppoli

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ}

/-- The gradient in the physical Sobolev graph is tangent a.e., through
the actual orthogonal projection and a strong L² approximating sequence. -/
theorem volumeHOne_gradient_tangent (hn : 0 < n)
    {u : Amb n → ℝ} {g : Amb n → Amb n} (h : VolumeHOne u g) :
    ∀ᵐ x ∂round n, ⟪g x,x⟫_ℝ = 0 := by
  let μ := round n
  obtain ⟨_,hg,f,hf,_,hG⟩ := h
  have hLp (j : ℕ) : MemLp (gradS (f j)) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hf j)).continuous
  let G j := (hLp j).toLp (gradS (f j))
  let H := hg.toLp g
  have hLim : Tendsto G atTop (𝓝 H) := tendsto_toLp_of_norm_sq_difference hLp hg hG
  obtain ⟨k,hk,hP⟩ := (tendstoInMeasure_of_tendsto_Lp hLim).exists_seq_tendsto_ae
  have hA : ∀ᵐ x ∂μ, ∀ j, G (k j) x = gradS (f (k j)) x :=
    ae_all_iff.mpr fun j ↦ (hLp (k j)).coeFn_toLp
  filter_upwards [hP,hA,hg.coeFn_toLp,round_support n] with x hx hEq hy hr
  have hGx : Tendsto (fun j ↦ G (k j) x) atTop (𝓝 (H x)) := hx
  rw [show H x=g x from hy] at hGx
  simp only [hEq] at hGx
  have hIn := hGx.inner (𝕜 := ℝ) (tendsto_const_nhds (x := x))
  have h0 (j : ℕ) : ⟪gradS (f (k j)) x,x⟫_ℝ = 0 := proj_tangent hn hr _
  exact tendsto_nhds_unique hIn
    (show Tendsto (fun j ↦ ⟪gradS (f (k j)) x,x⟫_ℝ) atTop (𝓝 (0:ℝ)) by
      simpa only [h0] using tendsto_const_nhds)

end YauGap.Geometry
