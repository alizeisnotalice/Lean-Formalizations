module

public import Gap.Recovery.WeakHilbertHeatTests
public import Gap.Geometry.WeakVolumeKilling
public import Gap.Recovery.ClosedRecoveryCharge

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Moving Selection Heat Endpoint Limit TensorProduct InnerProductSpace
open scoped ContDiff Topology ENNReal TensorProduct InnerProductSpace

variable {n : ℕ}

/-- The true first-order graph projection of the entire closed round
second-order domain. -/
theorem roundDomain_volumeHOne (u : RoundDomain n) :
    VolumeHOne (roundH2Value u) (roundH2Gradient u) := by
  let μ := round n
  let lift := fun f : SmoothSphereTests n => smoothRoundH2 μ (round_support n) f.val f.property
  obtain ⟨z,hz,hL⟩ := mem_closure_iff_seq_limit.mp (smoothRoundH2_denseRange (round_support n) u)
  choose f hf using hz
  have hV : Tendsto (lift ∘ f) atTop (𝓝 u) := hL.congr fun j => (hf j).symm
  have hfSmooth (j : ℕ) : ContDiff ℝ ∞ (f j).val := (f j).property
  have hU (j : ℕ) : roundH2Value (lift (f j)) =ᵐ[μ] (f j).val :=
    (memLp_roundSupport (round_support n) (hfSmooth j).continuous).coeFn_toLp
  have hG (j : ℕ) : roundH2Gradient (lift (f j)) =ᵐ[μ] gradS (f j).val :=
    (memLp_roundSupport (round_support n) (contDiff_gradS (f j).property).continuous).coeFn_toLp
  refine ⟨Lp.memLp _,Lp.memLp _,fun j => (f j).val,fun j => (f j).property,?_,?_⟩
  · have hP := (roundH2Value (τ := μ) (hτ := round_support n)).continuous.continuousAt.tendsto.comp hV
    simpa only [Real.norm_eq_abs,sq_abs] using roundLp_sq_error_of_limit hP hU (EventuallyEq.rfl)
  · have hP := (roundH2Gradient (n := n)).continuous.continuousAt.tendsto.comp hV
    exact roundLp_sq_error_of_limit hP hG (EventuallyEq.rfl)

private theorem weak_round_volume_Killing_IBP (hn : 0 < n)
    {u : Amb n → ℝ} {W : Amb n → Amb n} (h : VolumeHOne u W)
    (a b : Amb n) {k : Amb n → ℝ} (hk : ContDiff ℝ ∞ k) :
    (∫ y,u y*fderiv ℝ k y (planeKilling a b y) ∂round n) =
      -(∫ y,k y*⟪W y,planeKilling a b y⟫_ℝ ∂round n) := by
  let c := (n : ℝ)/((n : ℝ)+1)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hc : 0 < c := div_pos hn' (by positivity)
  have hX (y : Amb n) : isotropicStress y (planeKilling a b y) = c • planeKilling a b y := by
    change c • proj y (planeKilling a b y) = _
    have hZero : ⟪y,planeKilling a b y⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans (planeKilling_tangent a b y)
    rw [proj_apply,hZero,zero_smul,smul_zero,sub_zero]
  have he := weak_volume_Killing_IBP (isotropic_round_smoothPair hn) h a b hk
  change (∫ y,u y*fderiv ℝ k y (isotropicStress y (planeKilling a b y)) ∂weighted (fun _ => 1)) =
    -(∫ y,k y*⟪W y,isotropicStress y (planeKilling a b y)⟫_ℝ ∂weighted (fun _ => 1)) at he
  simp only [weighted_one_eq_round,hX,map_smul,smul_eq_mul,real_inner_smul_right] at he
  have h₁ (y : Amb n) : u y*(c*fderiv ℝ k y (planeKilling a b y)) =
      c*(u y*fderiv ℝ k y (planeKilling a b y)) := by ring
  have h₂ (y : Amb n) : k y*(c*⟪W y,planeKilling a b y⟫_ℝ) =
      c*(k y*⟪W y,planeKilling a b y⟫_ℝ) := by ring
  simp only [h₁,h₂,integral_const_mul,← mul_neg] at he
  exact mul_left_cancel₀ hc.ne' he

/-- The actual positive heat commutes with the weak gradient bivector
on the full round first-order volume graph. -/
theorem round_heat_fixedBivector_gradient_weak (hn : 0 < n)
    {f : Amb n → ℝ} {W : Amb n → Amb n} (h : VolumeHOne f W)
    {t : ℝ} (ht : 0 < t) (x : Amb n) :
    sphereBivector n x (gradS (heatApply (kernel n) t f) x) =
      fixedBivectorHeat n t (fun y => sphereBivector n y (W y)) x := by
  let K := kernel n t x
  let L := fun y => K y • sphereBivectorCLM n y
  have hL : Continuous L := (kernel_slice hn ht x).continuous.smul (sphereBivectorCLM_continuous n)
  have hWi := h.2.1.integrable (by norm_num)
  obtain ⟨C,hC⟩ := norm_ae_bounded_round (F := Amb n →L[ℝ] Amb n ⊗[ℝ] Amb n)
    (round_support n) hL.continuousOn
  have hApply : Continuous (fun p : (Amb n →L[ℝ] Amb n ⊗[ℝ] Amb n) × Amb n => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hInt : Integrable (fun y => K y • sphereBivector n y (W y)) (round n) := by
    apply (hWi.norm.const_mul C).mono'
      (hApply.comp_aestronglyMeasurable (hL.aestronglyMeasurable.prodMk hWi.aestronglyMeasurable))
    filter_upwards [hC] with y hy
    change ‖L y (W y)‖ ≤ C*‖W y‖
    exact ((L y).le_opNorm _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
  apply tensor_eq_of_pairings
  intro a b
  let J := innerSL ℝ (a ⊗ₜ[ℝ] b)
  have he : ⟪fixedBivectorHeat n t (fun y => sphereBivector n y (W y)) x,a ⊗ₜ[ℝ] b⟫_ℝ =
      ∫ y,⟪K y • sphereBivector n y (W y),a ⊗ₜ[ℝ] b⟫_ℝ ∂round n := by
    unfold fixedBivectorHeat
    simp_rw [real_inner_comm (a ⊗ₜ[ℝ] b) _]
    exact (J.integral_comp_comm hInt).symm
  have hFi : Integrable f (weighted (fun _ : Amb n => 1)) := by
    rw [weighted_one_eq_round]
    exact h.1.integrable (by norm_num)
  have hEq := stressHeatApply_fderiv_Killing hn (isotropic_round_smoothPair hn) ht hFi x a b
  have hh : (fun z => stressHeatApply (weighted (fun _ : Amb n => 1)) f t z) =
      heatApply (kernel n) t f := by
    funext z
    rw [stressHeatApply,weighted_one_eq_round,heatApply,ite_eq_right ht.ne']
  rw [hh,weighted_one_eq_round] at hEq
  rw [he,sphereBivector_pairing,inner_gradS_planeKilling,hEq,
    weak_round_volume_Killing_IBP hn h a b (kernel_slice hn ht x),neg_neg,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    dsimp only
    rw [real_inner_smul_left _ (a ⊗ₜ[ℝ] b) (K y),sphereBivector_pairing]
    dsimp only [K]
    rw [real_inner_comm (W y)]
    ring

end YauGap.Recovery
