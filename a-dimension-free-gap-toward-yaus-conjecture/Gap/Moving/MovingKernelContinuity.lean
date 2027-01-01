module

public import Gap.Moving.KernelSpatialTransport
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric YauGap.Recovery
open scoped Topology NNReal

namespace YauGap.Moving

variable {X Y F : Type*} [NormedAddCommGroup X] [ProperSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] [SecondCountableTopology Y] [BorelSpace Y] in
private theorem integral_norm_le_Lp2 {τ : Measure Y} [IsProbabilityMeasure τ] (f : Lp ℝ 2 τ) :
    (∫ y, ‖f y‖ ∂τ) ≤ ‖f‖ := by
  have hi := (Lp.memLp f).integrable (by norm_num)
  rw [integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable, ← eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

/-- Pair a continuously moving `L²` density against a jointly continuous
operator kernel on its compact support. -/
theorem continuousOn_moving_kernel_pairing {τ : Measure Y} [IsProbabilityMeasure τ]
    {S : Set Y} (hS : IsCompact S) (hτ : ∀ᵐ y ∂τ, y ∈ S)
    {U : Set X} (hU : IsClosed U) {K : X → Y → F}
    (hK : ContinuousOn (Function.uncurry K) (U ×ˢ S))
    {g : X → Lp ℝ 2 τ} (hg : ContinuousOn g U) :
    ContinuousOn (fun z => ∫ y, g z y • K z y ∂τ) U := by
  intro z hz
  let V := closedBall z 1 ∩ U
  have hVu : V ⊆ U := inter_subset_right
  have hV : IsCompact V := (isCompact_closedBall _ _).inter_right hU
  have hnear : V ∈ 𝓝[U] z := by
    simpa only [V,inter_comm] using inter_mem_nhdsWithin U (closedBall_mem_nhds z zero_lt_one)
  have hzV : z ∈ V := ⟨mem_closedBall_self zero_le_one,hz⟩
  have hKu : ContinuousOn (Function.uncurry K) (V ×ˢ S) := hK.mono (prod_mono_left hVu)
  have hKn := continuous_norm.comp_continuousOn hKu
  obtain ⟨B,hB⟩ := (hV.prod hS).bddAbove_image hKn
  let C := max 0 B
  have hC : 0 ≤ C := le_max_left _ _
  have hBound : ∀ z' ∈ V, ∀ y ∈ S, ‖K z' y‖ ≤ C := by
    intro z' hz' y hy
    have hm : (z',y) ∈ V ×ˢ S := ⟨hz',hy⟩
    exact (hB (mem_image_of_mem _ hm)).trans (le_max_right _ _)
  have hKz (z' : X) (hz' : z' ∈ U) : ContinuousOn (K z') S := hK.uncurry_left z' hz'
  have hKI (z' : X) (hz' : z' ∈ U) (v : Lp ℝ 2 τ) : Integrable (fun y => v y • K z' y) τ :=
    integrable_smul_of_continuousOn_compact_support hS hτ (hKz z' hz')
      ((Lp.memLp v).integrable (by norm_num))
  have hFixed : Tendsto (fun z' => ∫ y, g z y • K z' y ∂τ) (𝓝[U] z)
      (𝓝 (∫ y, g z y • K z y ∂τ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => C*‖g z y‖)
    · filter_upwards [self_mem_nhdsWithin] with z' hz'
      exact (hKI z' hz' (g z)).aestronglyMeasurable
    · filter_upwards [hnear] with z' hz'
      filter_upwards [hτ] with y hy
      rw [norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hBound z' hz' y hy) (norm_nonneg _)
    · exact ((Lp.memLp (g z)).integrable (by norm_num)).norm.const_mul C
    · filter_upwards [hτ] with y hy
      have hd : ContinuousWithinAt (fun z' => K z' y) U z := (hK.uncurry_right y hy) z hz
      exact (continuousWithinAt_const.smul hd).tendsto
  have hErr : Tendsto (fun z' => ∫ y, (g z' - g z) y • K z' y ∂τ) (𝓝[U] z) (𝓝 0) := by
    have hE := continuousAt_const (y := C) |>.continuousWithinAt.mul
      ((hg z hz).sub (continuousWithinAt_const (b := g z))).norm
    have hE' : Tendsto (fun z' => C*‖g z' - g z‖) (𝓝[U] z) (𝓝 0) := by
      change Tendsto (fun z' => C*‖g z' - g z‖) (𝓝[U] z) (𝓝 (C*‖g z - g z‖)) at hE
      simpa only [sub_self,norm_zero,mul_zero] using hE
    apply squeeze_zero_norm' _ hE'
    filter_upwards [hnear] with z' hz'
    let f := g z' - g z
    apply (norm_integral_le_integral_norm _).trans
    have hVf := (hKI z' (hVu hz') f).norm
    have hVnorm : Integrable (fun y => C*‖f y‖) τ :=
      ((Lp.memLp f).integrable (by norm_num)).norm.const_mul C
    have hb : (∫ y, ‖f y • K z' y‖ ∂τ) ≤ ∫ y, C*‖f y‖ ∂τ := by
      apply integral_mono_ae hVf hVnorm
      filter_upwards [hτ] with y hy
      rw [norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hBound z' hz' y hy) (norm_nonneg _)
    rw [integral_const_mul] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (integral_norm_le_Lp2 f) hC)
  have he := hErr.add hFixed
  rw [zero_add] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with z' hz'
  rw [← integral_add (hKI z' hz' (g z'-g z)) (hKI z' hz' (g z))]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (g z') (g z)] with y hy
  rw [hy]
  change ((g z') y - (g z) y) • K z' y + (g z) y • K z' y = (g z') y • K z' y
  rw [sub_smul,sub_add_cancel]

end YauGap.Moving
