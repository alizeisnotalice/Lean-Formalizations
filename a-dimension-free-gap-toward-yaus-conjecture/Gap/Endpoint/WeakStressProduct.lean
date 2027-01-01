module

public import Gap.Endpoint.WeakCorrectedDivergence

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {n : ℕ} {ρ e : Amb n → ℝ} {A : Amb n → End n}

private theorem stress_product_weak_gradient (hn : 0 < n) (h : SmoothPair ρ A)
    {z : Amb n → ℝ} (hz : ContDiff ℝ ∞ z) {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) :
    (∫ x, z x*(ρ x*stressDivTest A Y x) ∂round n) +
      ∫ x, ⟪gradS z x,ρ x • A x (Y x)⟫_ℝ ∂round n = 0 := by
  have hst := h.2.2.1.2.2.2.2 (fun x => z x • Y x) (hz.smul hY)
    (fun x hx => by rw [real_inner_smul_left,hTan x hx,mul_zero])
  rw [weighted_integral_eq_mul h] at hst
  have hEq : (fun x => ρ x*stressDivTest A (fun z₀ => z z₀ • Y z₀) x) =ᵐ[round n]
      fun x => z x*(ρ x*stressDivTest A Y x) + ⟪gradS z x,ρ x • A x (Y x)⟫_ℝ := by
    filter_upwards [round_support n] with x hx
    have hA := (h.2.2.2 x hx).2.1
    have hRank :
        ((A x).comp ((fderiv ℝ z x).smulRight (Y x))).toLinearMap =
          (fderiv ℝ z x).toLinearMap.smulRight (A x (Y x)) := by
      ext y
      simp
    unfold stressDivTest
    rw [fderiv_fun_smul (hz.differentiable (by simp) x) (hY.differentiable (by simp) x),
      ContinuousLinearMap.comp_add,ContinuousLinearMap.toLinearMap_add,map_add,hRank,
      LinearMap.trace_smulRight,ContinuousLinearMap.comp_smul,ContinuousLinearMap.toLinearMap_smul,
      map_smul,smul_eq_mul,real_inner_smul_right]
    have hg : (fderiv ℝ z x).toLinearMap (A x (Y x)) =
        ⟪gradient z x,A x (Y x)⟫_ℝ := by
      change fderiv ℝ z x (A x (Y x)) = _
      exact inner_gradient_left.symm
    rw [hg]
    have hProj : proj x (A x (Y x)) = A x (Y x) := by
      rw [proj_apply,← hA.2.1 x (Y x),hA.1,inner_zero_left,zero_smul,smul_zero,sub_zero]
    have he : ⟪gradS z x,A x (Y x)⟫_ℝ = ⟪gradient z x,A x (Y x)⟫_ℝ := by
      unfold gradS
      rw [proj_inner_swap,hProj]
    rw [he]
    ring
  have hD : Continuous (stressDivTest A Y) := by
    change Continuous (fun x => LinearMap.trace ℝ (Amb n) ((A x).comp (fderiv ℝ Y x)).toLinearMap)
    simp_rw [← Hodge.traceCLM_apply]
    exact (Hodge.traceCLM n).continuous.comp (h.2.1.continuous.clm_comp (hY.continuous_fderiv (by simp)))
  have hR := isotropic_round_stress hn
  have h1 : Integrable (fun x => z x*(ρ x*stressDivTest A Y x)) (round n) :=
    hR.integrable (hz.continuous.mul (h.1.continuous.mul hD))
  have hJ : Continuous (fun x => ρ x • A x (Y x)) :=
    h.1.continuous.smul (h.2.1.continuous.clm_apply hY.continuous)
  have h2 : Integrable (fun x => ⟪gradS z x,ρ x • A x (Y x)⟫_ℝ) (round n) :=
    hR.integrable ((contDiff_gradS hz).continuous.inner hJ)
  rwa [integral_congr_ae hEq,integral_add h1 h2] at hst

/-- Stationarity permits integration against the actual weak first
jet of a scalar charge, keeping exactly the same spherical stress. -/
theorem weak_round_stress_test (hn : 0 < n) (h : SmoothPair ρ A)
    {de : Amb n → Amb n} (he : VolumeHOne e de) {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) :
    (∫ x, e x*(ρ x*stressDivTest A Y x) ∂round n) +
      ∫ x, ⟪de x,ρ x • A x (Y x)⟫_ℝ ∂round n = 0 := by
  let μ := round n
  let D x := ρ x*stressDivTest A Y x
  let J x := ρ x • A x (Y x)
  have hD₀ : Continuous (stressDivTest A Y) := by
    change Continuous (fun x => LinearMap.trace ℝ (Amb n) ((A x).comp (fderiv ℝ Y x)).toLinearMap)
    simp_rw [← Hodge.traceCLM_apply]
    exact (Hodge.traceCLM n).continuous.comp (h.2.1.continuous.clm_comp (hY.continuous_fderiv (by simp)))
  have hD : MemLp D 2 μ := memLp_roundSupport (round_support n) (h.1.continuous.mul hD₀)
  have hJ : MemLp J 2 μ := memLp_roundSupport (round_support n)
    (h.1.continuous.smul (h.2.1.continuous.clm_apply hY.continuous))
  let DL := hD.toLp D
  let JL := hJ.toLp J
  obtain ⟨heL,hdeL,f,hf,hfL,hfG⟩ := he
  let EL := heL.toLp e
  let gL := hdeL.toLp de
  have hf₂ (j : ℕ) : MemLp (f j) 2 μ := memLp_roundSupport (round_support n) (hf j).continuous
  have hG₂ (j : ℕ) : MemLp (gradS (f j)) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hf j)).continuous
  let U j := (hf₂ j).toLp (f j)
  let V j := (hG₂ j).toLp (gradS (f j))
  have hU : Tendsto U atTop (𝓝 EL) := tendsto_toLp_of_norm_sq_difference hf₂ heL
    (by simpa only [Real.norm_eq_abs,sq_abs] using hfL)
  have hV : Tendsto V atTop (𝓝 gL) := tendsto_toLp_of_norm_sq_difference hG₂ hdeL hfG
  have hLim := ((tendsto_const_nhds (x := DL)).inner (𝕜 := ℝ) hU).add
    (hV.inner (𝕜 := ℝ) (tendsto_const_nhds (x := JL)))
  have hEq {v : Amb n → ℝ} {W : Lp ℝ 2 μ} (hv : W =ᵐ[μ] v) :
      ⟪DL,W⟫_ℝ = ∫ x,v x*D x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hD.coeFn_toLp,hv] with x hx hy
    change W x*DL x = _
    rw [show DL x=D x from hx,hy]
  have hEq' {d : Amb n → Amb n} {W : Lp (Amb n) 2 μ} (hd : W =ᵐ[μ] d) :
      ⟪W,JL⟫_ℝ = ∫ x,⟪d x,J x⟫_ℝ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hJ.coeFn_toLp,hd] with x hx hy
    change ⟪W x,JL x⟫_ℝ = _
    rw [show JL x=J x from hx,hy]
  have hPair (j : ℕ) : ⟪DL,U j⟫_ℝ+⟪V j,JL⟫_ℝ=0 := by
    rw [hEq (hf₂ j).coeFn_toLp,hEq' (hG₂ j).coeFn_toLp]
    exact stress_product_weak_gradient hn h (hf j) hY hTan
  have hZero := tendsto_nhds_unique hLim (tendsto_const_nhds.congr fun j => (hPair j).symm)
  rwa [hEq heL.coeFn_toLp,hEq' hdeL.coeFn_toLp] at hZero

end YauGap.Endpoint
