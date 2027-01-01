module
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith

/-! # Simultaneous uniform smoothing of a scalar function and its first derivative -/

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Convolution ContDiff Topology
namespace YauGap.Approximation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {ε : ℝ}

theorem compact_modulus {V : Type*} [MetricSpace V] {f : E → V} (hc : Continuous f)
    (hK : IsCompact K) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ ball x δ, dist (f y) (f x) ≤ ε := by
  have : UniformContinuousOn f (cthickening 1 K) :=
    hK.cthickening.uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp this ε hε
  refine ⟨min 1 δ,lt_min one_pos hδ,?_⟩
  intro x hx y hy
  rw [mem_ball,lt_min_iff] at hy
  exact (h y (mem_cthickening_of_dist_le _ x _ _ hx hy.1.le) x
    (self_subset_cthickening _ hx) hy.2).le

theorem smooth_compact_approx {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) (hK : IsCompact K) (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
      ∀ x ∈ K, dist (g x) (f x) ≤ ε ∧ dist (fderiv ℝ g x) (fderiv ℝ f x) ≤ ε := by
  borelize E
  let μ : Measure E := .addHaar
  have hd := hf.continuous_fderiv (by simp)
  obtain ⟨r,hr,h⟩ := compact_modulus hf.continuous hK hε
  obtain ⟨s,hs',h'⟩ := compact_modulus hd hK hε
  let δ := min r s
  have ha : 0 < δ := lt_min hr hs'
  let ψ : ContDiffBump (0 : E) := ⟨δ/2,δ,half_pos ha,half_lt_self ha⟩
  let L := lsmul ℝ ℝ (E := ℝ)
  let g := ψ.normed μ ⋆[L, μ] f
  have hU : ContDiff ℝ ∞ g := ψ.hasCompactSupport_normed.contDiff_convolution_left L
    ψ.contDiff_normed hf.continuous.locallyIntegrable
  refine ⟨g,hU,?_⟩
  intro x hx
  have hx' : fderiv ℝ g x =
      (ψ.normed μ ⋆[lsmul ℝ ℝ, μ] fderiv ℝ f) x := by
    have hh := hs.hasFDerivAt_convolution_right (μ := μ) L
      (ψ.contDiff_normed (n := ⊤) (μ := μ)).continuous.locallyIntegrable hf x
    unfold g
    rw [hh.fderiv]
    rfl
  rw [hx']
  exact ⟨ψ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
    (fun y hy => h x hx y (ball_subset_ball (min_le_left _ _) hy)),
    ψ.dist_normed_convolution_le hd.aestronglyMeasurable
    (fun y hy => h' x hx y (ball_subset_ball (min_le_right _ _) hy))⟩

theorem smooth_approx {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hK : IsCompact K) (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
      ∀ x ∈ K, dist (g x) (f x) ≤ ε ∧ dist (fderiv ℝ g x) (fderiv ℝ f x) ≤ ε := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (continuousOn_id (s := K))
  let ψ : ContDiffBump (0 : E) :=
    ⟨|R|+1,|R|+2,by positivity,by linarith⟩
  have hs : HasCompactSupport (fun x => ψ x*f x) := ψ.hasCompactSupport.mul_right
  obtain ⟨g,hg,ha⟩ := smooth_compact_approx (ψ.contDiff.mul hf) hs hK hε
  refine ⟨g,hg,?_⟩
  intro x hx
  have he : (fun y => ψ y*f y) =ᶠ[𝓝 x] f := by
    have hb : x ∈ ball (0:E) ψ.rIn := by
      rw [mem_ball,dist_zero_right]
      exact ((hR x hx).trans (le_abs_self R)).trans_lt (lt_add_one _)
    filter_upwards [ψ.eventuallyEq_one_of_mem_ball hb] with y hy
    simp only [hy,Pi.one_apply,one_mul]
  simpa only [he.eq_of_nhds,he.fderiv_eq (𝕜 := ℝ)] using ha x hx

end YauGap.Approximation
