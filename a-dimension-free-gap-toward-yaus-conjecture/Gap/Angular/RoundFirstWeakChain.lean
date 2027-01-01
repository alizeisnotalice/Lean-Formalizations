module

public import Gap.Angular.LocalCaccioppoli
public import Gap.Moving.ObstacleVolumeGreen

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Limit

variable {n : ℕ}

private theorem round_weak_first_chain_smooth (hn : 0 < n) (u : RoundDomain n)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {M : ℝ} (hM : 0 ≤ M)
    (hφ₀ : ∀ a, |φ a| ≤ M) (hφ₁ : ∀ a, |deriv φ a| ≤ M) :
    (∫ x, φ (roundH2Value u x)*(-lapS g x) ∂round n) =
      ∫ x, deriv φ (roundH2Value u x)*⟪roundH2Gradient u x,gradS g x⟫_ℝ ∂round n := by
  let μ := round n
  let U : RoundDomain n →L[ℝ] Lp ℝ 2 μ := roundH2Value
  let G : RoundDomain n →L[ℝ] Lp (Amb n) 2 μ := roundH2Gradient
  let v := smoothRoundH2 μ (round_support n) g hg
  let D := roundH2D n v
  let B₀ := fun _ : Amb n ↦ ContinuousLinearMap.id ℝ ℝ
  let B₁ := fun _ : Amb n ↦ ContinuousLinearMap.id ℝ (Amb n)
  let lift (f : SmoothSphereTests n) := smoothRoundH2 μ (round_support n) f.val (SmoothSphereTests.smooth f)
  obtain ⟨z,hz,hZ⟩ := mem_closure_iff_seq_limit.mp (smoothRoundH2_denseRange (round_support n) u)
  choose f hf using hz
  have hLift : Tendsto (lift ∘ f) atTop (𝓝 u) :=
    hZ.congr fun j ↦ (hf j).symm
  have hData := U.continuous.continuousAt.tendsto.comp hLift
  obtain ⟨k,hk,hPoint⟩ := (tendstoInMeasure_of_tendsto_Lp hData).exists_seq_tendsto_ae
  let f' := f ∘ k
  let z' := lift ∘ f'
  have hSeq : Tendsto z' atTop (𝓝 u) := hLift.comp hk.tendsto_atTop
  have hAE : ∀ᵐ x ∂μ, Tendsto (fun j ↦ U (z' j) x) atTop (𝓝 (U u x)) := hPoint
  have hGrad := G.continuous.continuousAt.tendsto.comp hSeq
  have hD : D =ᵐ[μ] fun x ↦ -lapS g x := roundH2D_smooth_ae hg
  have hG : G v =ᵐ[μ] gradS g :=
    (memLp_roundSupport (round_support n) (contDiff_gradS hg).continuous).coeFn_toLp
  let c := lpOne μ
  have hc : c =ᵐ[μ] fun _ ↦ (1 : ℝ) := lpOne_ae μ
  have h₀ := tendsto_weighted_inner_coeff (fun j ↦ Lp.aestronglyMeasurable (U (z' j)))
    (Lp.aestronglyMeasurable (U u)) hAE hφ.continuous hM hφ₀ B₀ aestronglyMeasurable_const
    zero_le_one (ae_of_all _ fun _ ↦ ContinuousLinearMap.norm_id_le)
    (tendsto_const_nhds (x := D)) (tendsto_const_nhds (x := c))
  have h₁ := tendsto_weighted_inner_coeff (fun j ↦ Lp.aestronglyMeasurable (U (z' j)))
    (Lp.aestronglyMeasurable (U u)) hAE (hφ.continuous_deriv (by simp)) hM hφ₁ B₁ aestronglyMeasurable_const
    zero_le_one (ae_of_all _ fun _ ↦ ContinuousLinearMap.norm_id_le)
    hGrad (tendsto_const_nhds (x := G v))
  have hPair₀ (a : RoundDomain n) :
      (∫ x, φ (U a x)*⟪B₀ x (D x),c x⟫_ℝ ∂μ) = ∫ x, φ (U a x)*(-lapS g x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hD,hc] with x hx hy
    simp [B₀,hx,hy]
  have hPair₁ (a : RoundDomain n) :
      (∫ x, deriv φ (U a x)*⟪B₁ x (G a x),(G v) x⟫_ℝ ∂μ) =
      ∫ x, deriv φ (U a x)*⟪G a x,gradS g x⟫_ℝ ∂μ := by
    apply integral_congr_ae
    filter_upwards [hG] with x hx
    simp [B₁,hx]
  simp only [hPair₀] at h₀
  change Tendsto (fun j ↦ ∫ x, deriv φ (U (z' j) x)*⟪B₁ x (G (z' j) x),(G v) x⟫_ℝ ∂μ)
    atTop (𝓝 (∫ x, deriv φ (U u x)*⟪B₁ x (G u x),(G v) x⟫_ℝ ∂μ)) at h₁
  simp only [hPair₁] at h₁
  refine tendsto_nhds_unique h₀ (h₁.congr fun j ↦ ?_)
  let a := (f' j).val
  have ha := SmoothSphereTests.smooth (f' j)
  have hUj : U (z' j) =ᵐ[μ] a := (memLp_roundSupport (round_support n) ha.continuous).coeFn_toLp
  have hGj : G (z' j) =ᵐ[μ] gradS a :=
    (memLp_roundSupport (round_support n) (contDiff_gradS ha).continuous).coeFn_toLp
  have hF : (∫ x, deriv φ (a x)*⟪gradS a x,gradS g x⟫_ℝ ∂μ) =
      ∫ x, φ (a x)*(-lapS g x) ∂μ := by
    have he := round_green hn hg (hφ.comp ha)
    have hGradφ := round_gradient_chain (ha.differentiable (by simp)) (hφ.differentiable (by simp))
    rw [← integral_neg] at he
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans
      (he.trans (integral_congr_ae (ae_of_all _ fun x ↦ by
        change -(φ (a x)*lapS g x) = φ (a x)*(-lapS g x)
        ring)))
    rw [congrFun hGradφ x,real_inner_smul_right,real_inner_comm]
  have he₀ : (∫ x, φ (U (z' j) x)*(-lapS g x) ∂μ) = ∫ x, φ (a x)*(-lapS g x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hUj] with x hx
    rw [hx]
  have he₁ : (∫ x, deriv φ (U (z' j) x)*⟪G (z' j) x,gradS g x⟫_ℝ ∂μ) =
      ∫ x, deriv φ (a x)*⟪gradS a x,gradS g x⟫_ℝ ∂μ := by
    apply integral_congr_ae
    filter_upwards [hUj,hGj] with x hx hy
    rw [hx,hy]
  exact he₁.trans (hF.trans he₀.symm)

theorem round_weak_first_chain (hn : 0 < n) (u : RoundDomain n)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφC : HasCompactSupport φ) :
    (∫ x, φ (roundH2Value u x)*(-lapS g x) ∂round n) =
      ∫ x, deriv φ (roundH2Value u x)*⟪roundH2Gradient u x,gradS g x⟫_ℝ ∂round n := by
  let μ := round n
  let U := roundH2Value u
  let G := roundH2Gradient u
  have hφd : ContDiff ℝ 1 (deriv φ) := (show ContDiff ℝ (1+1) φ from hφ).deriv'
  obtain ⟨B₀,hb₀,hbφ₀⟩ := exists_abs_bound_of_compact_support hφ.continuous hφC
  obtain ⟨B₁,hb₁,hbφ₁⟩ := exists_abs_bound_of_compact_support hφd.continuous hφC.deriv
  obtain ⟨B₂,_,hbφ₂⟩ := exists_abs_bound_of_compact_support hφd.continuous_deriv_one hφC.deriv.deriv
  let M := max B₀ (max B₁ B₂)
  have hM : 0 ≤ M := hb₀.trans (le_max_left _ _)
  obtain ⟨φs,hS,hB,hL⟩ := exists_smooth_scalar_twojet_approx hφC hφ
    (fun a ↦ (hbφ₀ a).trans (le_max_left _ _))
    (fun a ↦ (hbφ₁ a).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun a ↦ (hbφ₂ a).trans ((le_max_right _ _).trans (le_max_right B₀ (max B₁ B₂))))
  have h₀I : Integrable (fun x ↦ -lapS g x) μ :=
    (isotropic_round_stress hn).integrable (contDiff_lapS hg).continuous.neg
  let v := (memLp_roundSupport (round_support n) (contDiff_gradS hg).continuous).toLp (gradS g)
  have hV : v =ᵐ[μ] gradS g := MemLp.coeFn_toLp _
  have h₁I : Integrable (fun x ↦ ⟪G x,gradS g x⟫_ℝ) μ :=
    (L2.integrable_inner (𝕜 := ℝ) G v).congr (hV.mono fun x hx ↦ by
      change ⟪G x,v x⟫_ℝ = ⟪G x,gradS g x⟫_ℝ
      rw [hx])
  have h₀ := integral_bounded_multiplier_tendsto (Lp.aestronglyMeasurable U)
    (fun j ↦ (hS j).continuous) (fun j a ↦ (hB j a).1) (fun a ↦ (hL a).1) h₀I
  have h₁ := integral_bounded_multiplier_tendsto (Lp.aestronglyMeasurable U)
    (fun j ↦ (hS j).continuous_deriv (by simp)) (fun j a ↦ (hB j a).2.1)
    (fun a ↦ (hL a).2.1) h₁I
  exact tendsto_nhds_unique h₀ (h₁.congr fun j ↦
    (round_weak_first_chain_smooth hn u hg (hS j) hM (fun a ↦ (hB j a).1)
      (fun a ↦ (hB j a).2.1)).symm)

end YauGap.Geometry
