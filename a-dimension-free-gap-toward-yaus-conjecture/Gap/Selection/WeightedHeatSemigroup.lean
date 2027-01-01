module

public import Gap.Selection.FirstVariationEvolution
public import Gap.Geometry.HeatTraceComposition

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric
open scoped ContDiff Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Heat

variable {n : ℕ} {σ : Measure (Amb n)}

theorem weightedHeatDensity_smooth [IsFiniteMeasure σ] (hn : 0 < n)
    (hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n) {t : ℝ} (ht : 0 < t)
    {w : Amb n → ℝ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (weightedHeatDensity (kernel n) σ w t) :=
  (finite_round_param hσ).smooth_integral ((kernel_smooth hn ht).mul (hw.comp contDiff_snd))

/-- The kernel-level semigroup identity obtained by testing against smooth
functions and using full support of round probability. -/
theorem kernel_semigroup_on_sphere (hn : 0 < n) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {x z : Amb n} (hx : ‖x‖ = Real.sqrt n) (hz : ‖z‖ = Real.sqrt n) :
    (∫ y, kernel n t x y * kernel n s y z ∂round n) = kernel n (t+s) x z := by
  let b (z : Amb n) := weightedHeatDensity (kernel n) (round n) (kernel n t x) s z
  let k := kernel n (t+s) x
  let J := fun z => b z-k z
  have hb : ContDiff ℝ ∞ b :=
    weightedHeatDensity_smooth hn (round_support n) hs (kernel_slice hn ht x)
  have hk : ContDiff ℝ ∞ k := kernel_slice hn (add_pos ht hs) x
  have hJ : ContDiff ℝ ∞ J := hb.sub hk
  have hB : (∫ z, b z * J z ∂round n) = heatApply (kernel n) t (heatApply (kernel n) s J) x := by
    let H (p : Amb n × Amb n) := kernel n s p.1 p.2 * kernel n t x p.2 * J p.1
    have hH : Continuous H :=
      ((kernel_smooth hn hs).continuous.mul ((kernel_slice hn ht x).continuous.comp continuous_snd)).mul
        (hJ.continuous.comp continuous_fst)
    have hi : Integrable (Function.uncurry (fun z y => H (z,y))) ((round n).prod (round n)) :=
      ((Smoothing.round_param n).prod (Smoothing.round_param n)).integrable hH
    have h := integral_integral_swap hi
    rw [heatApply,ite_eq_right ht.ne']
    calc
      _ = ∫ z, ∫ y, H (z,y) ∂round n ∂round n := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => (integral_mul_const _ _).symm
      _ = ∫ y, ∫ z, H (z,y) ∂round n ∂round n := h
      _ = _ := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          change (∫ z, H (z,y) ∂round n) = kernel n t x y * heatApply (kernel n) s J y
          rw [heatApply,ite_eq_right hs.ne',← integral_const_mul]
          apply integral_congr_ae
          exact ae_of_all _ fun z => by
            change kernel n s z y * kernel n t x y * J z = kernel n t x y * (kernel n s y z*J z)
            rw [kernel_symm s y z]
            ring
  have hComp := round_heatKernel_semigroup_smooth hn (actual_heat_kernel hn)
    (joint_laplacian hn) hJ hs ht hx
  have hI : (∫ z, J z^2 ∂round n) = 0 := by
    have hE : (fun z => J z^2) = fun z => b z * J z-k z*J z := by
      funext z
      unfold J
      ring
    have hR := isotropic_round_stress hn
    have hAdd : (∫ z, b z*J z-k z*J z ∂round n) =
        (∫ z,b z*J z ∂round n) - ∫ z,k z*J z ∂round n :=
      integral_sub (hR.integrable (hb.continuous.mul hJ.continuous))
        (hR.integrable (hk.continuous.mul hJ.continuous))
    rw [hE,hAdd,hB,← hComp,heatApply,ite_eq_right (add_pos ht hs).ne']
    exact sub_self _
  have hZero : J =ᵐ[round n] (fun _ => 0) :=
    ((integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (J z))
      ((isotropic_round_stress hn).integrable (hJ.continuous.pow 2))).mp hI).mono
      fun z hz => (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hz
  have hJz := round_eq_on_sphere_of_ae hn hJ.continuous continuous_const hZero hz
  have hBz : b z = k z := sub_eq_zero.mp hJz
  change _ = k z
  rw [← hBz]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change kernel n t x y * kernel n s y z = kernel n s z y * kernel n t x y
    rw [kernel_symm s y z,mul_comm]

theorem weightedHeatDensity_semigroup [IsFiniteMeasure σ] (hn : 0 < n)
    (hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {w : Amb n → ℝ} (hw : Continuous w) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    heatApply (kernel n) t (weightedHeatDensity (kernel n) σ w s) x =
      weightedHeatDensity (kernel n) σ w (t+s) x := by
  let P (p : Amb n × Amb n) :=
    kernel n t x p.1 * kernel n s p.1 p.2*w p.2
  have hc : Continuous P := (((kernel_slice hn ht x).continuous.comp continuous_fst).mul
    (kernel_smooth hn hs).continuous).mul (hw.comp continuous_snd)
  have hi : Integrable (Function.uncurry (fun y z => P (y,z))) ((round n).prod σ) :=
    ((Smoothing.round_param n).prod (finite_round_param hσ)).integrable hc
  rw [heatApply,ite_eq_right ht.ne']
  calc
    _ = ∫ y, ∫ z, P (y,z) ∂σ ∂round n := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        change kernel n t x y * (∫ z, kernel n s y z*w z ∂σ) = ∫ z, P (y,z) ∂σ
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun z => by ring
    _ = ∫ z, ∫ y, P (y,z) ∂round n ∂σ := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hσ] with z hz
      change (∫ y, kernel n t x y * kernel n s y z * w z ∂round n) = kernel n (t+s) x z*w z
      rw [integral_mul_const,kernel_semigroup_on_sphere hn hs ht hx hz]

theorem weightedHeatDensity_mass [IsFiniteMeasure σ] (hn : 0 < n)
    (hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n) {t : ℝ} (ht : 0 < t)
    {w : Amb n → ℝ} (hw : Continuous w) :
    (∫ x, weightedHeatDensity (kernel n) σ w t x ∂round n) = ∫ y, w y ∂σ :=
  (finite_weightedKernel_integral_mass hn hσ ht ((finite_round_param hσ).integrable hw)).2

end YauGap.Selection
