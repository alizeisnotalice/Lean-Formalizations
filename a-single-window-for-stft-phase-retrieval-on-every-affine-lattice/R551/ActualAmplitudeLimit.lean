module
public import R551.ActualExponentialDomination
@[expose] public section
noncomputable section
namespace R551
open Filter Topology Set
open scoped RealInnerProductSpace

theorem logarithmic_ray_angle {d : ℕ} (x : ℕ → Space d) (k : ℕ → ℕ) (θ : ℝ)
    (hratio : Tendsto (fun j => radius (x j)/Real.exp (2*Real.pi*k j+θ)) atTop (𝓝 1)) :
    Tendsto (fun j => Real.log (radius (x j))-2*Real.pi*k j) atTop (𝓝 θ) := by
  have ht := ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio).add_const θ
  apply (show Tendsto (fun j => Real.log (radius (x j)/Real.exp (2*Real.pi*k j+θ))+θ)
      atTop (𝓝 θ) by simpa using ht).congr
  intro j
  rw [Real.log_div (radius_pos _).ne' (Real.exp_pos _).ne',Real.log_exp]
  ring

theorem slope_between_close_radii {d : ℕ} (x : ℕ → Space d) (t : Space d)
    (k : ℕ → ℕ) (θ : ℝ) (q : ℕ → ℝ)
    (hq : ∀ j, q j ∈ Icc (min (radius (x j)) (radius (x j-t)))
      (max (radius (x j)) (radius (x j-t))))
    (hR : Tendsto (fun j => radius (x j)) atTop atTop)
    (hlog : Tendsto (fun j => Real.log (radius (x j))-2*Real.pi*k j) atTop (𝓝 θ)) :
    Tendsto (fun j => radialSlope (q j)) atTop (𝓝 (slopeAngle θ)) := by
  have hbound (j:ℕ) : |q j-radius (x j)|≤‖t‖ := by
    have h := abs_le.mp (radius_increment_bound (x j) t)
    have hq₁ := (hq j).1
    have hq₂ := (hq j).2
    rw [abs_le]
    rcases le_total (radius (x j)) (radius (x j-t)) with hrc|hrc
    · rw [min_eq_left hrc] at hq₁
      rw [max_eq_right hrc] at hq₂
      constructor <;> linarith
    · rw [min_eq_right hrc] at hq₁
      rw [max_eq_left hrc] at hq₂
      constructor <;> linarith
  have hqpos (j:ℕ) : 0<q j := (lt_min (radius_pos _) (radius_pos _)).trans_le (hq j).1
  have hqinf : Tendsto q atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [hR.eventually_ge_atTop (a+‖t‖)] with j hj
    linarith [(abs_le.mp (hbound j)).1]
  have hmininf : Tendsto (fun j => min (radius (x j)) (q j)) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [hR.eventually_ge_atTop a,hqinf.eventually_ge_atTop a] with j h1 h2
    exact le_min h1 h2
  have hlogdiff : Tendsto (fun j => Real.log (q j)-Real.log (radius (x j))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun j => ‖t‖/min (radius (x j)) (q j)) atTop (𝓝 0) by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hmininf.inv_tendsto_atTop)
      (fun _ => norm_nonneg _) (fun j => ?_)
    rw [Real.norm_eq_abs]
    have h := abs_log_sub_bound (hqpos j) (radius_pos (x j))
    rw [min_comm] at h
    exact h.trans (div_le_div_of_nonneg_right (hbound j) (le_min (radius_pos _).le (hqpos j).le))
  have hqlog : Tendsto (fun j => Real.log (q j)-2*Real.pi*k j) atTop (𝓝 θ) := by
    apply (show Tendsto (fun j => (Real.log (q j)-Real.log (radius (x j)))+
      (Real.log (radius (x j))-2*Real.pi*k j)) atTop (𝓝 θ) by simpa using hlogdiff.add hlog).congr
    intro j; ring
  have hc : Continuous slopeAngle := by unfold slopeAngle; fun_prop
  have hsqrt : Tendsto (fun j => 1/(2*Real.sqrt (q j))) atTop (𝓝 0) := by
    have ht : Tendsto (fun j => 2*Real.sqrt (q j)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp hqinf).const_mul_atTop (by norm_num : (0:ℝ)<2)
    exact ht.inv_tendsto_atTop.congr (fun j => (one_div _).symm)
  have ht := hsqrt.add ((hc.tendsto θ).comp hqlog)
  apply (show Tendsto (fun j => 1/(2*Real.sqrt (q j))+
    slopeAngle (Real.log (q j)-2*Real.pi*k j)) atTop (𝓝 (slopeAngle θ)) by simpa using ht).congr
  intro j
  exact (radialSlope_periodic (q j) (k j)).symm

theorem explicit_decay_difference_limit {d : ℕ} (x : ℕ → Space d)
    (k : ℕ → ℕ) (v t : Space d) (θ : ℝ)
    (hN : Tendsto (fun j => (radius (x j))⁻¹ • x j) atTop (𝓝 v))
    (hR : Tendsto (fun j => radius (x j)) atTop atTop)
    (hlog : Tendsto (fun j => Real.log (radius (x j))-2*Real.pi*k j) atTop (𝓝 θ)) :
    Tendsto (fun j => decay (x j)-decay (x j-t))
      atTop (𝓝 (slopeAngle θ*⟪v,t⟫)) := by
  choose q hq he using fun j => radialDecay_slope_between (radius_pos (x j)) (radius_pos (x j-t))
  have hs := slope_between_close_radii x t k θ q hq hR hlog
  have ht := ray_radius_difference_limit x v t hN hR
  exact (hs.mul ht).congr (fun j => (he j).symm)

theorem explicit_amplitude_limit {d : ℕ} (x : ℕ → Space d)
    (k : ℕ → ℕ) (v t : Space d) (θ : ℝ)
    (hN : Tendsto (fun j => (radius (x j))⁻¹ • x j) atTop (𝓝 v))
    (hR : Tendsto (fun j => radius (x j)) atTop atTop)
    (hlog : Tendsto (fun j => Real.log (radius (x j))-2*Real.pi*k j) atTop (𝓝 θ)) :
    Tendsto (fun j => Real.exp (decay (x j)-decay (x j-t)))
      atTop (𝓝 (Real.exp (slopeAngle θ*⟪v,t⟫))) :=
  Real.continuous_exp.continuousAt.tendsto.comp
    (explicit_decay_difference_limit x k v t θ hN hR hlog)

end R551
