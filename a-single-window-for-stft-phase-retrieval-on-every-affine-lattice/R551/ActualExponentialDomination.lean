module
public import R551.ActualDecaySlope
@[expose] public section
noncomputable section
namespace R551
open Filter Topology Set

theorem near_positive_log_bound {s q θ : ℝ} (hs : 0<s) (hθ : 0<θ)
    (hθ' : θ<1/100) (hq : |s-q| ≤ θ*s) :
    |Real.log q-Real.log s| ≤ 2*θ := by
  have hq' := abs_le.mp hq
  have hmin : s/2 ≤ min s q := by
    apply le_min <;> nlinarith
  have hp : 0<q := by nlinarith
  have hbd := abs_log_sub_bound hp hs
  apply hbd.trans
  rw [min_comm,abs_sub_comm q s]
  apply (div_le_iff₀ (by positivity : 0<min s q)).2
  have hh := mul_le_mul_of_nonneg_left hmin (show 0≤2*θ by positivity)
  linarith

theorem radialDecay_global_dom {s θ : ℝ} (k : ℕ) (hs : 0<s)
    (hθ : 0<θ) (hθ' : θ<1/100)
    (hlarge : 1≤θ^2*Real.sqrt s) (hlog : |Real.log s-2*Real.pi*k|≤2*θ) :
    ∀ u : ℝ, 0<u → radialDecay s-radialDecay u ≤ 6*θ*|s-u| := by
  intro u hu
  by_cases hnear : |s-u| ≤ θ*s
  · obtain ⟨q,hq,heq⟩ := radialDecay_slope_between hs hu
    have hqu : |s-q| ≤ θ*s := by
      rw [abs_le] at hnear ⊢
      have hq₁ := hq.1
      have hq₂ := hq.2
      rcases le_total s u with h|h
      · rw [min_eq_left h] at hq₁
        rw [max_eq_right h] at hq₂
        constructor <;> linarith
      · rw [min_eq_right h] at hq₁
        rw [max_eq_left h] at hq₂
        constructor <;> linarith
    have hlogq : |Real.log q - 2*Real.pi*k| ≤ 4*θ := by
      rw [show Real.log q - 2*Real.pi*k =
        (Real.log q-Real.log s)+(Real.log s-2*Real.pi*k) by ring]
      exact (abs_add_le _ _).trans (by linarith [near_positive_log_bound hs hθ hθ' hqu])
    have hqhalf : s/2≤q := by
      have hh := abs_le.mp hqu
      nlinarith
    have hqpos : 0<q := by linarith
    have hsq : Real.sqrt s/2 ≤ Real.sqrt q := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [Real.sq_sqrt hs.le]
    have hslope : 1/(2*Real.sqrt q) ≤ θ := by
      apply (div_le_iff₀ (by positivity)).2
      have hsmall : θ^2≤θ := by nlinarith
      have hm := mul_le_mul_of_nonneg_right hsmall (Real.sqrt_nonneg s)
      have hm' := mul_le_mul_of_nonneg_left hsq (show 0≤2*θ by positivity)
      linarith
    have habs : |radialSlope q|≤6*θ := by
      rw [radialSlope_periodic q k]
      apply (abs_add_le _ _).trans
      rw [abs_of_nonneg (by positivity : 0≤1/(2*Real.sqrt q))]
      linarith [slopeAngle_small hθ hθ' hlogq]
    rw [heq]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  · have hcos : 1-Real.cos (Real.log s) ≤ 2*θ^2 := by
      have he : Real.cos (Real.log s) = Real.cos (Real.log s-2*Real.pi*k) := by
        have h : Real.log s = Real.log s-2*Real.pi*k+(k:ℝ)*(2*Real.pi) := by ring
        conv_lhs => rw [h]
        exact Real.cos_add_nat_mul_two_pi _ _
      rw [he]
      have hsq : (Real.log s-2*Real.pi*k)^2 ≤ (2*θ)^2 := by
        rw [←sq_abs (Real.log s-2*Real.pi*k)]
        exact pow_le_pow_left₀ (abs_nonneg _) hlog 2
      nlinarith [Real.one_sub_sq_div_two_le_cos (x:=Real.log s-2*Real.pi*k)]
    have hs1 : Real.sqrt s ≤ θ^2*s := by
      have hmul := mul_le_mul_of_nonneg_right hlarge (Real.sqrt_nonneg s)
      rw [one_mul,mul_assoc,Real.mul_self_sqrt hs.le] at hmul
      exact hmul
    have hbound : radialDecay s ≤ 3*θ^2*s := by
      unfold radialDecay
      nlinarith [mul_le_mul_of_nonneg_left hcos hs.le]
    have hfar : θ*s < |s-u| := lt_of_not_ge hnear
    calc _ ≤ radialDecay s := sub_le_self _ (radialDecay_nonneg hu.le)
      _ ≤ 3*θ^2*s := hbound
      _ ≤ 6*θ*|s-u| := by
        have hh := mul_le_mul_of_nonneg_left hfar.le (show 0≤3*θ by positivity)
        nlinarith [abs_nonneg (s-u)]

theorem explicit_amplitude_uniform_dom {d : ℕ} (x : ℕ → Space d) (k : ℕ → ℕ)
    {θ : ℝ} (hθ : 0<θ) (hθ' : θ<1/100)
    (hR : Tendsto (fun j => radius (x j)) atTop atTop)
    (hlog : Tendsto (fun j => Real.log (radius (x j))-2*Real.pi*k j) atTop (𝓝 θ)) :
    ∀ᶠ j in atTop, ∀ t : Space d,
      Real.exp (decay (x j)-decay (x j-t)) ≤ Real.exp (6*θ*‖t‖) := by
  have hl := (Real.tendsto_sqrt_atTop.comp hR).eventually_ge_atTop (θ^2)⁻¹
  have hlog' : ∀ᶠ j in atTop, |Real.log (radius (x j))-2*Real.pi*k j|≤2*θ := by
    have hh := (hlog.abs).eventually (eventually_lt_nhds (by rw [abs_of_pos hθ]; linarith : |θ|<2*θ))
    exact hh.mono (fun j hj => hj.le)
  filter_upwards [hl,hlog'] with j hj hj'
  have hs : 0<radius (x j) := radius_pos _
  have hlarge : 1≤θ^2*Real.sqrt (radius (x j)) := by
    change (θ^2)⁻¹ ≤ Real.sqrt (radius (x j)) at hj
    have h := mul_le_mul_of_nonneg_left hj (sq_nonneg θ)
    rw [mul_inv_cancel₀ (by positivity : θ^2≠0)] at h
    exact h
  intro t
  apply Real.exp_le_exp.mpr
  rw [decay_eq_radial,decay_eq_radial]
  exact (radialDecay_global_dom (k j) hs hθ hθ' hlarge hj' _ (radius_pos _)).trans
    (mul_le_mul_of_nonneg_left (show |radius (x j)-radius (x j-t)|≤‖t‖ by rw [abs_sub_comm]; exact radius_increment_bound _ _) (by positivity))

end R551
