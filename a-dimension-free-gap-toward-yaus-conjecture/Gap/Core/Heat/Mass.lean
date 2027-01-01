module
public import Gap.Core.Heat.Kernel

/-! # Exact normalization, first moment, and the absolute stationary density bound -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace Topology
namespace YauGap.Heat
open YauGap.Geometry

variable {n : ℕ} {x : Amb n} {τ : Measure (Amb n)} {A : Amb n → End n} {t : ℝ}

theorem kernel_mass (hn : 0 < n) (ht : 0 < t) (hx : ‖x‖ = Real.sqrt n) :
    (∫ y, kernel n t x y ∂round n) = 1 := by
  have he := mass_limit hn (isotropic_round_stress hn) hx ht
  rw [show moment (round n) x = fun _ => 1 from funext (round_moment hn hx)] at he
  simp only [evolve_one hn] at he
  exact tendsto_nhds_unique he tendsto_const_nhds

theorem kernel_first (hn : 0 < n) (ht : 0 < t) (hx : ‖x‖ = Real.sqrt n) :
    (∫ y, kernel n t x y * (2 * coord x y - 1) ∂round n) = wave n 1 t := by
  have hc : Continuous (fun y => 2 * coord x y - 1) :=
    (continuous_const.mul (coord_smooth x).continuous).sub continuous_const
  have he := tested_limit hn (isotropic_round_stress hn) hx hc ht
  rw [tested_coord hn hx] at he
  simp only [evolve_coef hn] at he
  exact tendsto_nhds_unique he (by simpa using (coef_limit n 1).const_mul (wave n 1 t))

theorem kernel_displacement (hn : 0 < n) (ht : 0 < t) (hx : ‖x‖ = Real.sqrt n) :
    (∫ y, kernel n t x y * dist x y ^ 2 ∂round n) =
        2 * n * (1 - wave n 1 t) := by
  have hh := isotropic_round_stress hn
  have hk := (kernel_slice hn ht x).continuous
  have hi : Integrable (fun y => kernel n t x y * (2 * coord x y - 1)) (round n) :=
    hh.integrable (hk.mul ((continuous_const.mul (coord_smooth x).continuous).sub continuous_const))
  have hpoint : (fun y => kernel n t x y * dist x y ^ 2) =ᵐ[round n]
      fun y => 2 * n * (kernel n t x y - kernel n t x y * (2 * coord x y - 1)) := by
    filter_upwards [round_support n] with y hy
    rw [coord_dist hn hx hy]
    ring
  rw [integral_congr_ae hpoint, integral_const_mul, integral_sub (hh.integrable hk) hi,
    kernel_first hn ht hx, kernel_mass hn ht hx]

theorem mass_monotone (hn : 0 < n) (h : IsStress τ A) (hx : ‖x‖ = Real.sqrt n) :
    MonotoneOn (fun t => Real.sqrt t * ∫ y, kernel n t x y ∂τ) (Ioi 0) := by
  intro t ht v hv htv
  exact le_of_tendsto_of_tendsto'
    ((mass_limit hn h hx ht).const_mul (Real.sqrt t))
    ((mass_limit hn h hx hv).const_mul (Real.sqrt v))
    (fun N => evolve_sqrt_mono hn (moment_nonneg hn hx h) (initial_comparison hn hx h) N ht hv htv)

theorem mass_upper (hn : 0 < n) (h : IsStress τ A) (hx : ‖x‖ = Real.sqrt n)
    (ht : 0 < t) (h2 : t ≤ 2) : (∫ y, kernel n t x y ∂τ) ≤ 3 / Real.sqrt t :=
  le_of_tendsto (mass_limit hn h hx ht) (.of_forall fun N =>
    evolve_density_bound hn (moment_nonneg hn hx h) (initial_comparison hn hx h)
      (initial_bound hn hx h) N ht h2)

theorem mass_nonneg (hn : 0 < n) (h : IsStress τ A) (hx : ‖x‖ = Real.sqrt n) (ht : 0 < t) :
    0 ≤ ∫ y, kernel n t x y ∂τ :=
  integral_nonneg_of_ae (h.2.1.mono fun _ hy => (kernel_positive hn ht hx hy).le)

end YauGap.Heat
