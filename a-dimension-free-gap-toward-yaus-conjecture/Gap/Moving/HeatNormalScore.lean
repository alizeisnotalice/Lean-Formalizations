module

public import Gap.Core.Hamilton
public import Gap.Moving.KernelWeightedTime
public import Gap.Geometry.ChargeExtension

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace Set
open scoped InnerProductSpace ContDiff Topology

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Recovery

variable {n : ℕ} {τ : Measure (Amb n)} {A : Amb n → End n}
    {x : Amb n} {t : ℝ}

/-- Unweighted kernel score against the complementary stress. -/
def normalHeatScore (A : Amb n → End n) (t : ℝ) (x y : Amb n) : ℝ :=
  ⟪complement A y (gradS (kernel n t x) y), gradS (kernel n t x) y⟫_ℝ / kernel n t x y

theorem normalHeatScore_eq_log (hn : 0 < n) (ht : 0 < t)
    (hx : ‖x‖ = Real.sqrt n) {y : Amb n} (hy : ‖y‖ = Real.sqrt n) :
    normalHeatScore A t x y =
      kernel n t x y * ⟪complement A y (gradS (Real.log ∘ kernel n t x) y),
        gradS (Real.log ∘ kernel n t x) y⟫_ℝ := by
  have hk := kernel_positive hn ht hx hy
  have hs : ContDiff ℝ ∞ (kernel n t x) := (series_smooth hn 0 0 ht).comp (coord_smooth x)
  have hd := (Real.hasDerivAt_log hk.ne').comp_hasFDerivAt y
    (hs.differentiable (by simp) y).hasFDerivAt
  have he : gradS (Real.log ∘ kernel n t x) y =
      (kernel n t x y)⁻¹ • gradS (kernel n t x) y := by
    unfold gradS gradient
    rw [hd.fderiv, map_smul, map_smul]
  rw [normalHeatScore, he, map_smul, real_inner_smul_left, real_inner_smul_right]
  field_simp

theorem normalHeatScore_continuousOn (hn : 0 < n) (ht : 0 < t)
    (hx : ‖x‖ = Real.sqrt n) (hA : Continuous A) :
    ContinuousOn (normalHeatScore A t x) (Metric.sphere (0 : Amb n) (Real.sqrt n)) := by
  have hS : ContDiff ℝ ∞ (kernel n t x) := (series_smooth hn 0 0 ht).comp (coord_smooth x)
  have hG := (contDiff_gradS hS).continuous
  have hB : Continuous (complement A) := contDiff_proj.continuous.sub hA
  exact ((hB.clm_apply hG).inner hG).continuousOn.div hS.continuous.continuousOn
    (fun y hy => (kernel_positive hn ht hx (by simpa only [Metric.mem_sphere, dist_zero_right] using hy)).ne')

/-- Round heat convolution against the original stress law. -/
def stressHeatApply (τ : Measure (Amb n)) (f : Amb n → ℝ) (t : ℝ) (x : Amb n) : ℝ :=
  ∫ y, kernel n t x y * f y ∂τ

/-- The normal score is controlled by the actual scalar heat derivative
and the true stress differential pairing. The latter can be converted to
an L¹ source through weak Green identities. -/
theorem integrated_normalHeatScore_le (hn : 0 < n) (ht : 0 < t) (hx : ‖x‖ = Real.sqrt n)
    (hτ : IsStress τ A) (hA : Continuous A) {F : Amb n → ℝ} (hF : Integrable F τ)
    (hpos : ∀ᵐ y ∂τ, 0 ≤ F y) :
    (∫ y, normalHeatScore A t x y * F y ∂τ) ≤
      deriv (fun r => stressHeatApply τ F r x) t +
        (∫ y, Lop A (kernel n t x) y * F y ∂τ) +
        stressHeatApply τ F t x / (2*t) := by
  let S := Metric.sphere (0 : Amb n) (Real.sqrt n)
  have hS : IsCompact S := isCompact_sphere _ _
  have hτS : ∀ᵐ y ∂τ, y ∈ S := by
    simpa only [S, Metric.mem_sphere, dist_zero_right] using hτ.2.1
  have hK : ContDiff ℝ ∞ (kernel n t x) := (series_smooth hn 0 0 ht).comp (coord_smooth x)
  have mul_int {g : Amb n → ℝ} (hg : ContinuousOn g S) : Integrable (fun y => g y * F y) τ := by
    simpa only [smul_eq_mul, mul_comm] using integrable_smul_of_continuousOn_compact_support hS hτS hg hF
  have hN := mul_int (normalHeatScore_continuousOn hn ht hx hA)
  have hL := mul_int (continuous_Lop hA hK).continuousOn
  have hD := mul_int (YauGap.Geometry.contDiff_lapS hK).continuous.continuousOn
  have hKint := mul_int hK.continuous.continuousOn
  have hM := (hD.add hL).add (hKint.div_const (2*t))
  have hraw :
      (∫ y, normalHeatScore A t x y * F y ∂τ) ≤
        ∫ y, (lapS (kernel n t x) y * F y + Lop A (kernel n t x) y * F y) +
          (kernel n t x y * F y) / (2*t) ∂τ := by
    apply integral_mono_ae hN hM
    filter_upwards [hτ.2.1, hτ.2.2.2.1, hpos] with y hy hAy hFy
    have he := mul_le_mul_of_nonneg_right (complement_score_le hn ht hx hy hAy) hFy
    change normalHeatScore A t x y * F y ≤
      lapS (kernel n t x) y * F y + Lop A (kernel n t x) y * F y + kernel n t x y * F y / (2*t)
    unfold normalHeatScore
    convert he using 1 <;> ring
  have hsplit := integral_add (hD.add hL) (hKint.div_const (2*t))
  have hsplit' := integral_add hD hL
  simp only [Pi.add_apply] at hsplit hsplit'
  rw [hsplit, hsplit', integral_div] at hraw
  have hder := (heat_integral_hasDerivAt hn ht hx hτ.2.1 hF).deriv
  simpa only [stressHeatApply, hder] using hraw

end YauGap.Moving
