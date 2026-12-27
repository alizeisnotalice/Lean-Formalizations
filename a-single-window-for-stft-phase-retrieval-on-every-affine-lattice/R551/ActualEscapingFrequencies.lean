module
public import R551.ActualSTFTIntegral
@[expose] public section
noncomputable section
namespace R551
open Filter Topology
open scoped RealInnerProductSpace

theorem actual_phase_gradient_norm_infty {d : ℕ} (x : ℕ → Space d)
    (hR : Tendsto (fun j => radius (x j)) atTop atTop) :
    Tendsto (fun j => ‖phaseGradient (x j)‖) atTop atTop := by
  have hs := (Real.tendsto_sqrt_atTop.comp hR).const_mul_atTop
    (by norm_num : (0:ℝ)<3/4)
  apply tendsto_atTop_mono' atTop _ hs
  filter_upwards [hR.eventually_ge_atTop 2] with j hj
  have hr := radius_pos (x j)
  have hp := Real.sqrt_pos.2 hr
  have hsq := Real.sq_sqrt hr.le
  have hnr := radius_le_norm_add_one (x j)
  simp only [phaseGradient,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(3/2:ℝ)),
    abs_of_nonneg (inv_nonneg.mpr hp.le)]
  change (3/4:ℝ)*Real.sqrt (radius (x j)) ≤ (3/2:ℝ)*((Real.sqrt (radius (x j)))⁻¹*‖x j‖)
  rw [←mul_assoc,←div_eq_mul_inv,show (3/2:ℝ)/Real.sqrt (radius (x j))*‖x j‖ =
    ((3/2:ℝ)*‖x j‖)/Real.sqrt (radius (x j)) by ring]
  apply (le_div_iff₀ hp).2
  nlinarith

theorem escape_both_frequencies {d : ℕ} (x ξ : ℕ → Space d) (lam : Space d)
    (hR : Tendsto (fun j => radius (x j)) atTop atTop)
    (hl : Tendsto (fun j => ξ j+phaseGradient (x j)) atTop (𝓝 lam)) :
    Tendsto (fun j => ‖ξ j‖) atTop atTop ∧
      Tendsto (fun j => ‖ξ j-phaseGradient (x j)‖) atTop atTop := by
  let p := fun j => phaseGradient (x j)
  have hp := actual_phase_gradient_norm_infty x hR
  have hb : ∀ᶠ j in atTop, ‖ξ j+p j‖ < ‖lam‖+1 :=
    hl.norm.eventually (eventually_lt_nhds (by linarith))
  constructor
  · apply tendsto_atTop.2
    intro a
    filter_upwards [hp.eventually_ge_atTop (a+‖lam‖+1), hb] with j hj hj'
    have h : ‖p j‖ ≤ ‖ξ j+p j‖+‖ξ j‖ := by
      have he := norm_sub_le (ξ j+p j) (ξ j)
      rwa [add_sub_cancel_left] at he
    change a+‖lam‖+1 ≤ ‖p j‖ at hj
    linarith
  · apply tendsto_atTop.2
    intro a
    filter_upwards [hp.eventually_ge_atTop (max 0 (a+‖lam‖+1)),hb] with j hj hj'
    have h : 2*‖p j‖ ≤ ‖ξ j+p j‖+‖ξ j-p j‖ := by
      have he := norm_sub_le (ξ j+p j) (ξ j-p j)
      rw [show ξ j+p j-(ξ j-p j) = (2:ℝ) • p j by module, norm_smul,
        Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
      exact he
    change max 0 (a+‖lam‖+1) ≤ ‖p j‖ at hj
    linarith [le_max_right 0 (a+‖lam‖+1),norm_nonneg (p j)]

end R551
