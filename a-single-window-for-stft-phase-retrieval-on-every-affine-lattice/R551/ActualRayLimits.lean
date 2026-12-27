module
public import R551.ActualChirpError
@[expose] public section
noncomputable section
namespace R551
open Filter Topology
open scoped RealInnerProductSpace

theorem ray_normalized_limit {d : ℕ} (x : ℕ → Space d) (R : ℕ → ℝ)
    (v : Space d) (D : ℝ) (hR : Tendsto R atTop atTop) (hRp : ∀ j, 0 < R j)
    (hnear : ∀ j, ‖x j - R j • v‖ ≤ D * Real.sqrt (R j)) :
    Tendsto (fun j => (R j)⁻¹ • x j) atTop (𝓝 v) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun j => D / Real.sqrt (R j)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul ((Real.tendsto_sqrt_atTop.comp hR).inv_tendsto_atTop :
        Tendsto (fun j => (Real.sqrt (R j))⁻¹) atTop (𝓝 0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => norm_nonneg _) (fun j => ?_)
  have h := hRp j
  rw [show (R j)⁻¹ • x j-v = (R j)⁻¹ • (x j-R j • v) by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ h.ne',one_smul]]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr h.le)]
  calc _ ≤ (R j)⁻¹*(D*Real.sqrt (R j)) := mul_le_mul_of_nonneg_left (hnear j) (by positivity)
    _ = _ := by
      have hsq := Real.sq_sqrt h.le
      have hs := Real.sqrt_pos.2 h
      field_simp
      rw [hsq]
      ring

theorem ray_radius_limits {d : ℕ} (x : ℕ → Space d) (R : ℕ → ℝ)
    (v : Space d) (D : ℝ) (hv : ‖v‖=1)
    (hR : Tendsto R atTop atTop) (hRp : ∀ j, 0 < R j)
    (hnear : ∀ j, ‖x j - R j • v‖ ≤ D * Real.sqrt (R j)) :
    Tendsto (fun j => radius (x j)/R j) atTop (𝓝 1) ∧
      Tendsto (fun j => (radius (x j))⁻¹ • x j) atTop (𝓝 v) ∧
      Tendsto (fun j => radius (x j)) atTop atTop := by
  have hvlim := ray_normalized_limit x R v D hR hRp hnear
  have hn : Tendsto (fun j => ‖x j‖/R j) atTop (𝓝 1) := by
    have hl := hvlim.norm
    rw [hv] at hl
    apply hl.congr
    intro j
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hRp j).le), div_eq_inv_mul]
  have hInv : Tendsto (fun j => (R j)⁻¹) atTop (𝓝 0) := hR.inv_tendsto_atTop
  have hratio : Tendsto (fun j => radius (x j)/R j) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hn
      (show Tendsto (fun j => (‖x j‖+1)/R j) atTop (𝓝 1) by
        simpa [add_div,one_div] using hn.add hInv)
    · intro j
      exact div_le_div_of_nonneg_right (norm_le_radius _) (hRp j).le
    · intro j
      exact div_le_div_of_nonneg_right (radius_le_norm_add_one _) (hRp j).le
  have hv' : Tendsto (fun j => (radius (x j))⁻¹ • x j) atTop (𝓝 v) := by
    have hrec := hratio.inv₀ one_ne_zero
    have hp := hrec.smul hvlim
    apply (show Tendsto (fun j => (radius (x j)/R j)⁻¹ • ((R j)⁻¹ • x j)) atTop (𝓝 v) by
      simpa using hp).congr
    intro j
    rw [smul_smul]
    congr 1
    field_simp [radius_pos (x j) |>.ne', (hRp j).ne']
  have hinfty : Tendsto (fun j => radius (x j)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (hR.atTop_div_const (by norm_num : (0:ℝ)<2))
    filter_upwards [hratio.eventually (eventually_gt_nhds (by norm_num : (1:ℝ)/2<1))] with j hj
    apply le_of_lt
    have hh := (lt_div_iff₀ (hRp j)).mp hj
    linarith
  exact ⟨hratio,hv',hinfty⟩

theorem ray_radius_difference_limit {d : ℕ} (x : ℕ → Space d) (v t : Space d)
    (hN : Tendsto (fun j => (radius (x j))⁻¹ • x j) atTop (𝓝 v))
    (hR : Tendsto (fun j => radius (x j)) atTop atTop) :
    Tendsto (fun j => radius (x j)-radius (x j-t)) atTop (𝓝 ⟪v,t⟫) := by
  have hdot : Tendsto (fun j => ⟪x j,t⟫ / radius (x j)) atTop (𝓝 ⟪v,t⟫) := by
    have hc : Continuous (fun y : Space d => ⟪y,t⟫) := continuous_id.inner continuous_const
    have h := (hc.tendsto v).comp hN
    apply h.congr
    intro j
    simp [Function.comp_def,real_inner_smul_left,div_eq_inv_mul]
  have he : Tendsto (fun j => radius (x j)-radius (x j-t)-⟪x j,t⟫ / radius (x j))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun j => ‖t‖^2/radius (x j)) atTop (𝓝 0) by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hR.inv_tendsto_atTop)
      (fun _ => norm_nonneg _) (fun j => ?_)
    rw [Real.norm_eq_abs,show radius (x j)-radius (x j-t)-⟪x j,t⟫ / radius (x j) =
      -(radius (x j-t)-radius (x j)+⟪x j,t⟫ / radius (x j)) by ring,abs_neg]
    exact radius_increment_linear _ _
  simpa using (he.add hdot).congr (fun j => by ring :
    ∀ j, (radius (x j)-radius (x j-t)-⟪x j,t⟫ / radius (x j))+
        ⟪x j,t⟫ / radius (x j) = radius (x j)-radius (x j-t))

theorem ray_phase_error_limit {d : ℕ} (x : ℕ → Space d) (t : Space d)
    (hR : Tendsto (fun j => radius (x j)) atTop atTop) :
    Tendsto (fun j => phase (x j-t)-phase (x j)+⟪phaseGradient (x j),t⟫)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hInv := (Real.tendsto_sqrt_atTop.comp hR).inv_tendsto_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun j => (5/2:ℝ)*‖t‖^2/Real.sqrt (radius (x j))) atTop (𝓝 0) by
      simpa [div_eq_mul_inv,Function.comp_def] using tendsto_const_nhds.mul hInv)
    (fun _ => norm_nonneg _) (fun j => ?_)
  rw [Real.norm_eq_abs]
  exact actual_phase_linear_error _ _

end R551
