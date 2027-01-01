module
public import Gap.Core.Heat.EigenMoments
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The actual spherical kernel against arbitrary stationary probabilities -/

@[expose] public noncomputable section
open MeasureTheory Finset Filter
open scoped ContDiff InnerProductSpace Topology
namespace YauGap.Heat
open YauGap.Geometry

variable {n : ℕ} {x y : Amb n} {τ : Measure (Amb n)} {A : Amb n → End n} {f : Amb n → ℝ}
    {t : ℝ}

def kernel (n : ℕ) (t : ℝ) (x y : Amb n) := profile n t (coord x y)

theorem kernel_symm (t : ℝ) (x y : Amb n) : kernel n t x y = kernel n t y x := by
  rw [kernel,kernel,coord_comm]

theorem kernel_positive (hn : 0 < n) (ht : 0 < t) (hx : ‖x‖ = Real.sqrt n)
    (hy : ‖y‖ = Real.sqrt n) : 0 < kernel n t x y :=
  profile_pos hn ht (coord_range hn hx hy).1

theorem kernel_smooth (hn : 0 < n) (ht : 0 < t) :
    ContDiff ℝ ∞ (fun p : Amb n × Amb n => kernel n t p.1 p.2) :=
  (series_smooth hn _ _ ht).comp (coord_pair_smooth n)

theorem kernel_slice (hn : 0 < n) (ht : 0 < t) (x : Amb n) : ContDiff ℝ ∞ (kernel n t x) :=
  (series_smooth hn _ _ ht).comp (coord_smooth x)

theorem kernel_heat (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) (hy : ‖y‖ = Real.sqrt n)
    (ht : 0 < t) :
    HasDerivAt (fun v => kernel n v x y) (lapS (kernel n t x) y) t := by
  change HasDerivAt _ (lapS (profile n t ∘ coord x) y) t
  rw [profile_equation hn hx hy ht]
  exact series_deriv_t hn 0 0 ht _

theorem integrate_transform (h : IsStress τ A) (x : Amb n) (hf : Continuous f) (l : ℕ) :
    (∫ y, zonal n 0 l (coord x y) * f y ∂τ) = transform n l (tested τ x f) := by
  have hi (j : ℕ) : Integrable (fun y => powerJet n 0 (coord x y) j * f y) τ := by
    simp only [powerJet_zero]
    exact h.integrable (((power_smooth n j).continuous.comp (coord_smooth x).continuous).mul hf)
  simp only [zonal,transform,sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun j _ => (hi j).const_mul _)]
  simp only [integral_const_mul,tested]

theorem integrate_finite (h : IsStress τ A) (x : Amb n) (hf : Continuous f) (N : ℕ) (t : ℝ) :
    (∫ y, finiteProfile n N t (coord x y) * f y ∂τ) = evolve n N (tested τ x f) t := by
  have hi (l : ℕ) : Integrable (fun y => zonal n 0 l (coord x y) * f y) τ := by
    have hz : Continuous (zonal n 0 l) :=
      continuous_iff_continuousAt.mpr (fun r => (zonal_deriv n 0 l r).continuousAt)
    exact h.integrable ((hz.comp (coord_smooth x).continuous).mul hf)
  simp only [finiteProfile_eq,term,pow_zero,one_mul,sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun l _ => ((hi l).const_mul _).const_mul _)]
  simp only [integral_const_mul,integrate_transform h x hf,evolve]

theorem tested_limit (hn : 0 < n) (h : IsStress τ A) (hx : ‖x‖ = Real.sqrt n)
    (hf : Continuous f) (ht : 0 < t) :
    Tendsto (fun N => evolve n N (tested τ x f) t) atTop
      (𝓝 (∫ y, kernel n t x y * f y ∂τ)) := by
  let C := ∑' l, majorant n 1 1 t l
  have hm (N : ℕ) : Continuous (fun y => finiteProfile n N t (coord x y) * f y) :=
    ((finiteProfile_continuous n N t).comp (coord_smooth x).continuous).mul hf
  simp only [← integrate_finite h x hf]
  refine tendsto_integral_of_dominated_convergence (fun y => C * ‖f y‖)
    (fun N => (hm N).aestronglyMeasurable) ((h.integrable hf.norm).const_mul C) ?_ ?_
  · intro N
    filter_upwards [h.2.1] with y hy
    have hr := coord_range hn hx hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (finiteProfile_bound hn N ht (by rw [abs_of_nonneg hr.1]; exact hr.2)) (norm_nonneg _)
  · exact ae_of_all _ fun y => (finiteProfile_limit hn ht (coord x y)).mul_const (f y)

theorem mass_limit (hn : 0 < n) (h : IsStress τ A) (hx : ‖x‖ = Real.sqrt n) (ht : 0 < t) :
    Tendsto (fun N => evolve n N (moment τ x) t) atTop (𝓝 (∫ y, kernel n t x y ∂τ)) := by
  simpa only [tested_one, mul_one] using
    tested_limit hn h hx (continuous_const (y := (1:ℝ))) ht

end YauGap.Heat
