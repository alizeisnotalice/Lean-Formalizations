module
public import R552.ActualDiskCauchy
public import R552.ActualContactMonotonicity
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Complex.AbsMax
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal

theorem disk_boundary_radial_deriv_ge {f : ℝ→ℝ} {D : ℝ} (hd : HasDerivAt f D 1)
    (h : ∀ t∈Icc (0:ℝ) 1,f t≤f 1) : 0≤D := by
  by_contra! hD
  have ht := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono 1 (show Iio (1:ℝ)⊆({1}:Set ℝ)ᶜ from fun t ht => by simpa using ne_of_lt ht))
  have hev : ∀ᶠ t in 𝓝[<] (1:ℝ),slope f 1 t<0 := ht (Iio_mem_nhds hD)
  have heq : ∀ᶠ t in 𝓝[<] (1:ℝ),t∈Ioo (0:ℝ) 1 := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one),eventually_mem_nhdsWithin] with t ht ht'
    exact ⟨ht,ht'⟩
  haveI : NeBot (𝓝[<] (1:ℝ)) := nhdsWithin_Iio_neBot le_rfl
  obtain ⟨t,hsl,ht⟩ := (hev.and heq).exists
  rw [slope_def_field,div_lt_iff_of_neg (sub_neg.mpr ht.2)] at hsl
  linarith [h t ⟨ht.1.le,ht.2.le⟩]

theorem disk_boundary_radial_deriv_le {f : ℝ→ℝ} {D : ℝ} (hd : HasDerivAt f D 1)
    (h : ∀ t∈Icc (0:ℝ) 1,f 1≤f t) : D≤0 := by
  have H := disk_boundary_radial_deriv_ge hd.neg (fun t ht => neg_le_neg (h t ht))
  linarith

/-- Maximum modulus for an actual analytic function, used for the outward
normal derivative signs without positing them. -/
theorem actual_disk_norm_bound {f : ℂ→ℂ} (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 1))
    {C : ℝ} (hC : ∀z : ℂ,‖z‖=1→‖f z‖≤C) {w : ℂ} (hw : ‖w‖≤1) : ‖f w‖≤C := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U:=Metric.ball 0 1)
    Metric.isBounded_ball
  · refine ⟨fun z hz => (hf z (Metric.ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt,?_⟩
    rw [closure_ball _ (by norm_num : (1:ℝ)≠0)]
    exact hf.continuousOn
  · intro z hz
    rw [frontier_ball _ (by norm_num : (1:ℝ)≠0)] at hz
    exact hC z (by simpa [Metric.mem_sphere,dist_eq_norm] using hz)
  · rw [closure_ball _ (by norm_num : (1:ℝ)≠0)]
    simpa [Metric.mem_closedBall,dist_eq_norm] using hw

theorem actual_disk_nonzero_norm_lower {f : ℂ→ℂ} (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 1))
    (hn : ∀z : ℂ,‖z‖≤1→f z≠0) {c : ℝ} (hc : 0<c)
    (hC : ∀z : ℂ,‖z‖=1→c≤‖f z‖) {w : ℂ} (hw : ‖w‖≤1) : c≤‖f w‖ := by
  have hfinv : AnalyticOnNhd ℂ (fun z => (f z)⁻¹) (Metric.closedBall 0 1) :=
    fun z hz => (hf z hz).inv (hn z (by simpa [Metric.mem_closedBall,dist_eq_norm] using hz))
  have hi := actual_disk_norm_bound hfinv (C:=c⁻¹)
    (fun z hz => by rw [norm_inv]; exact inv_anti₀ hc (hC z hz)) hw
  rw [norm_inv] at hi
  exact (inv_le_inv₀ (norm_pos_iff.mpr (hn w hw)) hc).mp hi

def diskRadialU (J : ℂ→ℂ) (z : ℂ) (t : ℝ) : ℝ := Real.log ‖J ((t:ℂ)*z)‖
def diskRadialV (E : ℂ→ℂ) (z : ℂ) (t : ℝ) : ℝ := 2*Real.log ‖E ((t:ℂ)*z)‖

theorem actual_disk_DN_min_signs {J E : ℂ→ℂ}
    (hJ : AnalyticOnNhd ℂ J (Metric.closedBall 0 1))
    (hE : AnalyticOnNhd ℂ E (Metric.closedBall 0 1))
    (hJn : ∀z : ℂ,‖z‖≤1→J z≠0) (hEn : ∀z : ℂ,‖z‖≤1→E z≠0)
    (hJE : ∀z : ℂ,‖z‖=1→‖E z‖^2=1-‖J z‖^2)
    {z : ℂ} (hz : ‖z‖=1)
    (hmin : ∀w : ℂ,‖w‖=1→‖J z‖≤‖J w‖) {U V : ℝ}
    (hU : HasDerivAt (diskRadialU J z) U 1) (hV : HasDerivAt (diskRadialV E z) V 1) :
    U≤0 ∧ 0≤V := by
  have hc : 0<‖J z‖ := norm_pos_iff.mpr (hJn z hz.le)
  have hmax (w : ℂ) (hw : ‖w‖=1) : ‖E w‖≤‖E z‖ := by
    have h0 := hJE z hz
    have h1 := hJE w hw
    have h2 := hmin w hw
    nlinarith [norm_nonneg (J z),norm_nonneg (J w),norm_nonneg (E z),norm_nonneg (E w)]
  have hr (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖(t:ℂ)*z‖≤1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,hz,mul_one,abs_of_nonneg ht.1]
    exact ht.2
  constructor
  · apply disk_boundary_radial_deriv_le hU
    intro t ht
    simpa [diskRadialU] using Real.log_le_log hc (actual_disk_nonzero_norm_lower hJ hJn hc hmin (hr t ht))
  · apply disk_boundary_radial_deriv_ge hV
    intro t ht
    have he := actual_disk_norm_bound hE hmax (hr t ht)
    have hn := norm_pos_iff.mpr (hEn _ (hr t ht))
    exact (by simpa [diskRadialV] using mul_le_mul_of_nonneg_left (Real.log_le_log hn he) (by norm_num : (0:ℝ)≤2))

theorem actual_disk_DN_max_signs {J E : ℂ→ℂ}
    (hJ : AnalyticOnNhd ℂ J (Metric.closedBall 0 1))
    (hE : AnalyticOnNhd ℂ E (Metric.closedBall 0 1))
    (hJn : ∀z : ℂ,‖z‖≤1→J z≠0) (hEn : ∀z : ℂ,‖z‖≤1→E z≠0)
    (hJE : ∀z : ℂ,‖z‖=1→‖E z‖^2=1-‖J z‖^2)
    {z : ℂ} (hz : ‖z‖=1)
    (hmax : ∀w : ℂ,‖w‖=1→‖J w‖≤‖J z‖) {U V : ℝ}
    (hU : HasDerivAt (diskRadialU J z) U 1) (hV : HasDerivAt (diskRadialV E z) V 1) :
    0≤U ∧ V≤0 := by
  have hc : 0<‖E z‖ := norm_pos_iff.mpr (hEn z hz.le)
  have hmin (w : ℂ) (hw : ‖w‖=1) : ‖E z‖≤‖E w‖ := by
    have h0 := hJE z hz
    have h1 := hJE w hw
    have h2 := hmax w hw
    nlinarith [norm_nonneg (J z),norm_nonneg (J w),norm_nonneg (E z),norm_nonneg (E w)]
  have hr (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖(t:ℂ)*z‖≤1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,hz,mul_one,abs_of_nonneg ht.1]
    exact ht.2
  constructor
  · apply disk_boundary_radial_deriv_ge hU
    intro t ht
    have he := actual_disk_norm_bound hJ hmax (hr t ht)
    have hn := norm_pos_iff.mpr (hJn _ (hr t ht))
    simpa [diskRadialU] using Real.log_le_log hn he
  · apply disk_boundary_radial_deriv_le hV
    intro t ht
    have H := mul_le_mul_of_nonneg_left (Real.log_le_log hc (actual_disk_nonzero_norm_lower hE hEn hc hmin (hr t ht))) (by norm_num : (0:ℝ)≤2)
    simpa [diskRadialV] using H

/-- Exact mean-value receiver via actual analytic Jensen theorem. -/
theorem actual_disk_E_mean {E : ℂ→ℂ} {I : ℝ} (hI : 0<I)
    (hE : AnalyticOnNhd ℂ E (Metric.closedBall 0 1)) (hEn : ∀z : ℂ,‖z‖≤1→E z≠0)
    (hE0 : E 0=(1/Real.sqrt I:ℝ)) :
    (∫ t : CirclePoint,Real.log (‖E (AddCircle.toCircle t:ℂ)‖^2) ∂circleProbability)=Real.log I⁻¹ := by
  have h := AnalyticOnNhd.circleAverage_log_norm_of_ne_zero (R:=1) (c:=0)
    (by simpa using hE)
    (fun z hz => hEn z (by simpa [Metric.mem_closedBall,dist_eq_norm] using hz))
  rw [actual_circleAverage_haar,hE0,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)] at h
  simp_rw [Real.log_pow]
  rw [integral_const_mul,h,←Real.log_pow,show (1/Real.sqrt I)^2=I⁻¹ by
    rw [div_pow,one_pow,Real.sq_sqrt hI.le,one_div]]
end R552
