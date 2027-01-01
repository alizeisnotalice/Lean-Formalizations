module

public import Gap.Angular.RotationScalarHeat
public import Gap.Recovery.RoundActualHeat

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ}

theorem roundHeat_derivative_source (hn : 0 < n) {t : ℝ} (ht : 0 < t) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    HasDerivAt (fun s => heatApply (kernel n) s f x) (heatApply (kernel n) t (lapS f) x) t := by
  let K := kernel n t x
  have hK : ContDiff ℝ ∞ K := kernel_slice hn ht x
  have hd := (flow_deriv hn (isotropic_round_stress hn) ht hf.continuous hx).congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds ht] with t hr
    exact congrFun (heatApply_eq hr f) x)
  apply hd.congr_deriv
  have he : flow 1 (round n) f t x = ∫ y, f y * lapS K y ∂round n := by
    unfold flow
    apply integral_congr_ae
    filter_upwards [round_support n] with y hy
    change series n 1 0 t (coord x y) * f y = f y * lapS (profile n t ∘ coord x) y
    rw [profile_equation hn hx hy ht, mul_comm]
  have hg : (∫ y, f y * lapS K y ∂round n) = ∫ y, K y * lapS f y ∂round n := by
    apply neg_injective
    rw [← round_green hn hK hf, ← round_green hn hf hK]
    exact integral_congr_ae (Eventually.of_forall fun _ => real_inner_comm _ _)
  rw [he, hg, heatApply, ite_eq_right ht.ne']

theorem heat_one_sub_coord_eq (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    heatApply (kernel n) t (fun y => 1 - coord x y) x = (1 - wave n 1 t) / 2 := by
  have hk := (kernel_slice hn ht x).continuous
  have hf : Continuous (fun y => 2 * coord x y - 1) :=
    (continuous_const.mul (coord_smooth x).continuous).sub continuous_const
  have hKI := (isotropic_round_stress hn).integrable hk
  have hFI : Integrable (fun y => kernel n t x y * (2 * coord x y - 1)) (round n) :=
    (isotropic_round_stress hn).integrable (hk.mul hf)
  rw [heatApply, ite_eq_right ht.ne']
  have he (y : Amb n) :
      kernel n t x y * (1 - coord x y) =
      (kernel n t x y - kernel n t x y * (2 * coord x y - 1)) * (1/2) := by ring
  simp_rw [he]
  rw [integral_mul_const, integral_sub hKI hFI, kernel_mass hn ht hx, kernel_first hn ht hx]
  ring

theorem heat_one_sub_coord_le (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    heatApply (kernel n) t (fun y => 1 - coord x y) x ≤ t := by
  rw [heat_one_sub_coord_eq hn ht hx]
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hRate : rate n 1 ≤ 2 := by
    simp only [rate, Nat.cast_one, one_mul]
    apply (div_le_iff₀ hnpos).mpr
    linarith
  have hExp := Real.add_one_le_exp (-rate n 1 * t)
  unfold wave
  linarith [mul_le_mul_of_nonneg_right hRate ht.le]

theorem lap_one_sub_coord_sq_le (hn : 0 < n) {x y : Amb n}
    (hx : ‖x‖ = Real.sqrt n) (hy : ‖y‖ = Real.sqrt n) :
    lapS (fun z => (1 - coord x z) ^ 2) y ≤ 4 * (1 - coord x y) := by
  let f : ℝ → ℝ := fun r => (1-r)^2
  have hf : ContDiff ℝ ∞ f := (contDiff_const.sub contDiff_id).pow _
  have hd (r : ℝ) : deriv f r = -2*(1-r) := by
    have h : HasDerivAt (fun z : ℝ => 1-z) (-1) r := by
      exact ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).congr_deriv (by norm_num)
    have h₂ := (h.pow 2).deriv
    change deriv f r = _ at h₂
    rw [h₂]
    norm_num
  have hd₂ (r : ℝ) : deriv (deriv f) r = 2 := by
    rw [show deriv f = fun r => -2*(1-r) from funext hd]
    simp
  change lapS (f ∘ coord x) y ≤ _
  rw [lap_zonal hn hx hy hf, hd, hd₂]
  let r := coord x y
  have hr : 0 ≤ r ∧ r ≤ 1 := coord_range hn hx hy
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hInner : (2*r + ((n : ℝ)+1)*(2*r-1)) / n ≤ 4 := by
    apply (div_le_iff₀ hnpos).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (show 0 ≤ (n : ℝ)+1 by positivity)]
  have hEq : diffusion n r * 2 + drift n r * (-2 * (1-r)) =
      (1-r) * ((2*r + ((n : ℝ)+1)*(2*r-1))/n) := by
    unfold diffusion drift
    field_simp
    ring
  rw [hEq, mul_comm 4]
  exact mul_le_mul_of_nonneg_left hInner (sub_nonneg.mpr hr.2)

/-- The actual short-time fourth moment of the normalized scalar displacement.
The proof differentiates the square of the first zonal displacement. -/
theorem heat_one_sub_coord_sq_le (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    heatApply (kernel n) t (fun y => (1 - coord x y)^2) x ≤ 2*t^2 := by
  let f : Amb n → ℝ := fun y => (1 - coord x y)^2
  let J : ℝ → ℝ := fun r => 2*r^2 - heatApply (kernel n) r f x
  have hf : ContDiff ℝ ∞ f := (contDiff_const.sub (coord_smooth x)).pow 2
  have hMono : ContinuousOn J (Icc 0 t) := by
    have hOrbit := (heat_continuous hn hf).comp
      (continuous_id.prodMk continuous_const).continuousOn
      (show MapsTo (fun r : ℝ => (r,x)) (Icc 0 t)
        (Ici 0 ×ˢ {y | ‖y‖ = Real.sqrt n}) from fun _ hr => ⟨hr.1,hx⟩)
    exact ((continuous_id.pow 2).const_mul 2).continuousOn.sub hOrbit
  have hDer (r : ℝ) (hr : r ∈ Ioo 0 t) :
      HasDerivAt J (4*r - heatApply (kernel n) r (lapS f) x) r := by
    have h₂ := (((hasDerivAt_id' r).pow 2).const_mul (2 : ℝ)).sub
      (roundHeat_derivative_source hn hr.1 hx hf)
    convert h₂ using 1
    simp
    ring
  obtain ⟨r, hr, hSec⟩ := exists_hasDerivAt_eq_slope J _ ht hMono hDer
  have hDerBound : heatApply (kernel n) r (lapS f) x ≤ 4*r := by
    have hK := (kernel_slice hn hr.1 x).continuous
    have hL := (contDiff_lapS hf).continuous
    have hF : Continuous (fun y => 1 - coord x y) := continuous_const.sub (coord_smooth x).continuous
    calc
      _ = ∫ y, kernel n r x y * lapS f y ∂round n := by rw [heatApply, ite_eq_right hr.1.ne']
      _ ≤ ∫ y, kernel n r x y * (4 * (1 - coord x y)) ∂round n := by
        apply integral_mono_ae (round_integrable_of_continuous (hK.mul hL))
          (round_integrable_of_continuous (hK.mul (hF.const_mul 4)))
        exact (round_support n).mono fun y hy =>
          mul_le_mul_of_nonneg_left (lap_one_sub_coord_sq_le hn hx hy)
            (kernel_positive hn hr.1 hx hy).le
      _ = 4 * heatApply (kernel n) r (fun y => 1 - coord x y) x := by
        rw [heatApply, ite_eq_right hr.1.ne', ← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun _ => by ring
      _ ≤ 4*r := mul_le_mul_of_nonneg_left (heat_one_sub_coord_le hn hr.1 hx) (by positivity)
  have hSec' : 0 ≤ (J t - J 0)/t := by
    have h := sub_nonneg.mpr hDerBound
    rw [hSec] at h
    simpa only [sub_zero] using h
  have hJ0 : J 0 = 0 := by
    have hd := coord_dist hn hx hx
    rw [dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hd
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
    have hh : 1 - coord x x = 0 := (mul_eq_zero.mp hd.symm).resolve_left (by positivity)
    simp [J, f, heatApply, hh]
  have hJt : 0 ≤ J t := by
    rw [hJ0, sub_zero] at hSec'
    exact (le_div_iff₀ ht).mp hSec' |>.trans' (by rw [zero_mul])
  exact sub_nonneg.mp hJt

/-- The actual rotational heat fourth moment of every unit director is
bounded by the same numerical multiple of time squared. -/
theorem actual_rotation_fourth_displacement (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {a : Amb n} (ha : ‖a‖ = 1) :
    let L := roundRotationHeatLaw n hn
    (∫ g, ‖L.rotation g a - a‖ ^ 4 ∂L.law t) ≤ 32*t^2 := by
  let L := roundRotationHeatLaw n hn
  let r := Real.sqrt (n : ℝ)
  let x := r • a
  have hR : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr : r ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hx : ‖x‖ = Real.sqrt n := by rw [show x = r • a from rfl, norm_smul, Real.norm_of_nonneg hR.le, ha, mul_one]
  let f : Amb n → ℝ := fun y => (1 - coord x y)^2
  have hf : Continuous f := (continuous_const.sub (coord_smooth x).continuous).pow 2
  have he (g : _) : ‖L.rotation g a - a‖ ^ 4 = 16 * f (L.rotation g x) := by
    have hx' : ‖L.rotation g x‖ = Real.sqrt n := by rw [(L.rotation g).norm_map, hx]
    have hd := coord_dist hn hx hx'
    rw [dist_comm, dist_eq_norm] at hd
    have hnorm : ‖L.rotation g x - x‖ = r * ‖L.rotation g a - a‖ := by
      change ‖L.rotation g (r • a) - r • a‖ = _
      rw [map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg hR.le]
    rw [hnorm, mul_pow, hr] at hd
    have hEq : ‖L.rotation g a - a‖ ^ 2 = 4 * (1 - coord x (L.rotation g x)) := by
      apply mul_left_cancel₀ (show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne')
      linarith only [hd]
    change ‖L.rotation g a - a‖ ^ 4 = 16 * (1 - coord x (L.rotation g x)) ^ 2
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, hEq]
    ring
  change (∫ g, ‖L.rotation g a - a‖ ^ 4 ∂L.law t) ≤ _
  have hEqInt := integral_congr_ae (μ := L.law t) (Eventually.of_forall he)
  rw [hEqInt, integral_const_mul]
  change 16 * (∫ g, f ((roundRotationHeatLaw n hn).rotation g x)
    ∂(roundRotationHeatLaw n hn).law t) ≤ _
  rw [roundRotationHeat_integral_scalar hn ht hx hf.aestronglyMeasurable]
  change 16 * (∫ y, kernel n t x y * f y ∂round n) ≤ _
  rw [← show heatApply (kernel n) t f x = ∫ y, kernel n t x y * f y ∂round n by
    rw [heatApply, ite_eq_right ht.ne']]
  linarith only [mul_le_mul_of_nonneg_left (heat_one_sub_coord_sq_le hn ht hx) (by norm_num : (0 : ℝ) ≤ 16)]

end YauGap.Recovery
