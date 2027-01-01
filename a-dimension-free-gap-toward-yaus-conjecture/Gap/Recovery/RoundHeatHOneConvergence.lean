module

public import Gap.Recovery.RoundHeatHOneSmoothing
public import Gap.Angular.BoundedSobolevApprox
public import Gap.Recovery.VectorHeatContinuity
public import Gap.Endpoint.ChargeDomination

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Metric Filter InnerProductSpace Geometry Selection Heat Moving
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

private theorem round_gradient_sub (f g : Amb n → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (x : Amb n) :
    gradS (f - g) x = gradS f x - gradS g x := by
  unfold gradS
  rw [grad_sub_apply hf hg, map_sub]

/-- An integrable charge and its bounded regularization have strongly
convergent heated gradient jets at each fixed positive time as soon as
their input charges converge in L¹. -/
theorem tendsto_round_heat_grad_of_lone (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f : Amb n → ℝ} (hf : Integrable f (round n))
    {F : ℕ → Amb n → ℝ} (hF : ∀ j, Integrable (F j) (round n))
    (h₁ : Tendsto (fun j => ∫ x, |F j x - f x| ∂round n) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, ‖gradS (heatApply (kernel n) t (F j)) x -
      gradS (heatApply (kernel n) t f) x‖^2 ∂round n) atTop (𝓝 0) := by
  obtain ⟨C,hC,hBound⟩ := round_heat_grad_lone_bound hn ht
  have hUp := (h₁.const_mul C).pow 2
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0)] at hUp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUp
    (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => ?_)
  have hg := round_heatApply_smooth_integrable hn ht hf
  have hgJ := round_heatApply_smooth_integrable hn ht (hF j)
  let B := (C * ∫ x, |F j x-f x| ∂round n)^2
  change _ ≤ B
  rw [show B = (∫ _ : Amb n, B ∂round n) by simp]
  apply integral_mono_ae (round_integrable_of_continuous
    (((contDiff_gradS hgJ).continuous.sub (contDiff_gradS hg).continuous).norm.pow 2))
    (integrable_const _)
  filter_upwards [round_support n] with x hx
  have hh := hBound ((hF j).sub hf) hx
  rw [round_heatApply_sub_integrable hn ht (hF j) hf,round_gradient_sub _ _ hgJ hg] at hh
  exact pow_le_pow_left₀ (norm_nonneg _) hh 2

/-- Contractivity of the true kernel between a closed volume H¹ jet and
a smooth volume test. The derivative is the ordinary heated derivative,
as identified from the kernel at positive times. -/
theorem round_heat_gradient_distance (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f : Amb n → ℝ} {df : Amb n → Amb n} (h : VolumeHOne f df)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) :
    (∫ x, ‖gradS (heatApply (kernel n) t f) x - gradS (heatApply (kernel n) t g) x‖^2 ∂round n) ≤
      ∫ x, ‖df x - gradS g x‖^2 ∂round n := by
  obtain ⟨hF,hD,F,hFs,hMass,hGrad⟩ := h
  let P := heatApply (kernel n) t
  let μ := round n
  have hF₂ (j : ℕ) : MemLp (F j) 2 μ := memLp_roundSupport (round_support n) (hFs j).continuous
  have hdf₂ (j : ℕ) : MemLp (gradS (F j)) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hFs j)).continuous
  have hDg₂ : MemLp (gradS g) 2 μ := memLp_roundSupport (round_support n) (contDiff_gradS hg).continuous
  have hF₁ (j : ℕ) : Integrable (F j) μ := (hF₂ j).integrable (by norm_num)
  have hWin : ∀ j, Integrable (fun x => |F j x-f x|) μ := fun j =>
    (((hF₂ j).sub hF).integrable (by norm_num)).abs
  have hSq : ∀ j, Integrable (fun x => (F j x-f x)^2) μ := fun j => ((hF₂ j).sub hF).integrable_sq
  have hLone : Tendsto (fun j => ∫ x,|F j x-f x| ∂μ) atTop (𝓝 0) :=
    Endpoint.tendsto_integral_abs_of_tendsto_integral_sq (fun _ => μ) (fun j x => F j x-f x)
      (by norm_num : 0 ≤ (1:ℝ)) (fun _ => by rw [measure_univ,ENNReal.toReal_one]) hWin hSq hMass
  have hP₁ : ContDiff ℝ ∞ (P f) := round_heatApply_smooth_integrable hn ht (hF.integrable (by norm_num))
  have hPJ (j : ℕ) : ContDiff ℝ ∞ (P (F j)) := round_heatApply_smooth_integrable hn ht (hF₁ j)
  have hPg : ContDiff ℝ ∞ (P g) := (heat_solves hn hg).2.1 t ht
  have hPD (j : ℕ) : MemLp (gradS (P (F j))) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hPJ j)).continuous
  have hPFD : MemLp (gradS (P f)) 2 μ := memLp_roundSupport (round_support n) (contDiff_gradS hP₁).continuous
  have hPgD : MemLp (gradS (P g)) 2 μ := memLp_roundSupport (round_support n) (contDiff_gradS hPg).continuous
  have hOutT := tendsto_toLp_of_norm_sq_difference hPD hPFD
    (tendsto_round_heat_grad_of_lone hn ht (hF.integrable (by norm_num)) hF₁ hLone)
  have hInT := tendsto_toLp_of_norm_sq_difference hdf₂ hD hGrad
  have hOut := ((hOutT.sub_const (hPgD.toLp _)).norm).pow 2
  have hIn := ((hInT.sub_const (hDg₂.toLp _)).norm).pow 2
  have hEq {U W : Amb n → Amb n} (hU : MemLp U 2 μ) (hW : MemLp W 2 μ) :
      ‖hU.toLp U - hW.toLp W‖^2 = ∫ x, ‖U x-W x‖^2 ∂μ := by
    apply lp_norm_sq_eq_of_ae
    filter_upwards [hU.coeFn_toLp,hW.coeFn_toLp,Lp.coeFn_sub (hU.toLp U) (hW.toLp W)] with x hu hw he
    rw [he, Pi.sub_apply,hu,hw]
  simp_rw [hEq] at hOut hIn
  refine le_of_tendsto_of_tendsto' hOut hIn fun j => ?_
  have hiF : Integrable g μ := (memLp_roundSupport (round_support n) hg.continuous).integrable (by norm_num)
  have hc := round_heat_grad_sq_contraction hn ht ((hFs j).sub hg)
  change (∫ x, ‖gradS (P (F j-g)) x‖^2 ∂μ) ≤ (∫ x, ‖gradS (F j-g) x‖^2 ∂μ) at hc
  rw [show P (F j-g) = P (F j)-P g from round_heatApply_sub_integrable hn ht (hF₁ j) hiF] at hc
  simpa only [funext (round_gradient_sub _ _ (hPJ j) hPg),
    funext (round_gradient_sub _ _ (hFs j) hg),Pi.sub_apply] using hc

end YauGap.Recovery
