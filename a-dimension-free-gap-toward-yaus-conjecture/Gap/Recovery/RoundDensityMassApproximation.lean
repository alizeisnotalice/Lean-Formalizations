module

public import Gap.Recovery.AnnulusPositiveApproximation
public import Gap.Recovery.RoundHeatVolumeApproximation

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

theorem round_fixed_mul_ltwo_convergence {f η : Amb n → ℝ} {F : ℕ → Amb n → ℝ}
    (hf : MemLp f 2 (round n)) (hF : ∀ j, MemLp (F j) 2 (round n)) (hη : Continuous η)
    (hL : Tendsto (fun j => ∫ x,(F j x-f x)^2 ∂round n) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x,(η x*F j x-η x*f x)^2 ∂round n) atTop (𝓝 0) := by
  let μ := round n
  obtain ⟨B,hB⟩ := norm_ae_bounded_round (round_support n) hη.continuousOn
  have hT := hL.const_mul (B^2)
  rw [mul_zero] at hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT
    (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => ?_)
  have hηB : ∀ᵐ x ∂μ, |η x| ≤ B := hB.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx
  have hMem : MemLp (fun x => η x*(F j x-f x)) 2 μ :=
    memLp_round_bdd_smul hη.aestronglyMeasurable ((hF j).sub hf) hηB
  rw [← integral_const_mul]
  simp_rw [← mul_sub]
  apply integral_mono_ae hMem.integrable_sq (((hF j).sub hf).integrable_sq.const_mul _)
  filter_upwards [hηB] with x hx
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2) (sq_nonneg _)

theorem regularizedCharge_ltwo_convergence (hn : 0 < n) {ρ f : Amb n → ℝ}
    (D : RoundDensityBounds ρ) (hρ : ContDiff ℝ ∞ ρ) (hf : MemLp f 2 (round n))
    (hfρ : MemLp (ρ*f) 2 (round n)) :
    let t := fun j : ℕ => ((j:ℝ)+1)⁻¹
    Tendsto (fun j => ∫ x,(regularizedCharge D (t j) f x-f x)^2 ∂round n) atTop (𝓝 0) := by
  intro t
  let F := fun j => heatApply (kernel n) (t j) (ρ*f)
  have hT (j : ℕ) : 0 < t j := by dsimp [t]; positivity
  have hInf : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have ht : Tendsto t atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp hInf,Eventually.of_forall hT⟩
  have hL := (round_heat_mass_initial hn hfρ).comp ht
  have hF (j : ℕ) : MemLp (F j) 2 (round n) :=
    memLp_roundSupport (round_support n)
      (round_heatApply_smooth_integrable hn (hT j) (hfρ.integrable (by norm_num))).continuous
  have hR := (densityReciprocal_smooth D hρ).continuous
  have hLim := round_fixed_mul_ltwo_convergence hfρ hF hR hL
  apply hLim.congr
  intro j
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  change (densityReciprocal D x*F j x-densityReciprocal D x*(ρ x*f x))^2 =
    (F j x*densityReciprocal D x-f x)^2
  have he : densityReciprocal D x*ρ x = 1 := by
    rw [densityReciprocal_eq D hx,inv_mul_cancel₀ (D.lower_pos.trans_le (D.lower_le x hx)).ne']
  rw [← mul_assoc,he,one_mul,mul_comm _ (F j x)]

end YauGap.Recovery
