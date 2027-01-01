module

public import Gap.Recovery.AnnulusWeakConvergence
public import Gap.Angular.SobolevMultiplierLimit
public import Gap.Angular.WeakSobolevProduct

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n : ℕ}

def weakFisherDensity (A : Amb n → End n) (v : Amb n → ℝ) (dv : Amb n → Amb n) (x : Amb n) :=
  ⟪A x (dv x),dv x⟫_ℝ/v x

private theorem inverse_sqrt_padded_sq {u ε : ℝ} (hε : 0 < ε) (hu : 0 ≤ u) :
    ((Real.sqrt (u+ε))⁻¹)^2 = (u+ε)⁻¹ := by
  rw [inv_pow,Real.sq_sqrt (add_nonneg hu hε.le)]

/-- The regularized Fisher term is continuous under strong first
volume jets and almost-everywhere bounded value convergence, at each
fixed positive denominator padding. -/
theorem padded_fisher_convergence {ρ v : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (D : RoundDensityBounds ρ)
    {dv : Amb n → Amb n} (hV : MemLp v 2 (round n)) (hd : MemLp dv 2 (round n))
    (hV₀ : 0 ≤ᵐ[round n] v) {W : ℕ → Amb n → ℝ}
    (hW : ∀ j, ContDiff ℝ ∞ (W j)) (hW₀ : ∀ j, 0 ≤ᵐ[round n] W j)
    (hPoint : ∀ᵐ x ∂round n, Tendsto (fun j => W j x) atTop (𝓝 (v x)))
    (hGrad : Tendsto (fun j => ∫ x, ‖gradS (W j) x-dv x‖^2 ∂round n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun j => ∫ x,weakFisherDensity A (fun y => W j y+ε) (gradS (W j)) x ∂weighted ρ)
      atTop (𝓝 (∫ x,weakFisherDensity A (fun y => v y+ε) dv x ∂weighted ρ)) := by
  let μ := round n
  let c := fun u : ℝ => (Real.sqrt (u+ε))⁻¹
  let B := (Real.sqrt ε)⁻¹
  have hB : 0 ≤ B := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hc {u : ℝ} (hu : 0 ≤ u) : ContinuousAt c u := by
    unfold c
    exact (Real.continuous_sqrt.continuousAt.comp (continuous_id.add continuous_const).continuousAt).inv₀
      ((Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hu hε)).ne')
  have hcb {u : ℝ} (hu : 0 ≤ u) : |c u| ≤ B := by
    unfold c B
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact (inv_le_inv₀ (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hu hε)) (Real.sqrt_pos.mpr hε)).2
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left hu))
  have hcm : Measurable c :=
    measurable_inv.comp (Real.continuous_sqrt.measurable.comp (continuous_id.add continuous_const).measurable)
  let G := fun j x => c (W j x) • gradS (W j) x
  let G₀ := fun x => c (v x) • dv x
  have hg₀ : MemLp G₀ 2 μ :=
    memLp_round_bdd_smul (hcm.comp_aemeasurable hV.aemeasurable).aestronglyMeasurable hd
      (hV₀.mono fun _ hx => hcb hx)
  have hWgrad (j : ℕ) : MemLp (gradS (W j)) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hW j)).continuous
  have hg (j : ℕ) : MemLp (G j) 2 μ :=
    memLp_round_bdd_smul (hcm.comp (hW j).continuous.measurable).aestronglyMeasurable (hWgrad j)
      ((hW₀ j).mono fun _ hx => hcb hx)
  have hP : ∀ᵐ x ∂μ, Tendsto (fun j => c (W j x)) atTop (𝓝 (c (v x))) := by
    filter_upwards [hV₀,hPoint] with x hx hh
    exact (hc hx).tendsto.comp hh
  have hGrad' := strongLTwo_smul_convergence
    (fun j => (hcm.comp (hW j).continuous.measurable).aestronglyMeasurable)
    (hcm.comp_aemeasurable hV.aemeasurable).aestronglyMeasurable hB
    (fun j => (hW₀ j).mono fun _ hx => hcb hx) (hV₀.mono fun _ hx => hcb hx) hP hWgrad hd hGrad
  have hConv := weak_stress_gradient_energy_convergence h D hg hg₀ hGrad'
  have hPt (u : Amb n → ℝ) (du : Amb n → Amb n) (x : Amb n) (hx : 0 ≤ u x) :
      ⟪A x (c (u x) • du x),c (u x) • du x⟫_ℝ =
        weakFisherDensity A (fun y => u y+ε) du x := by
    unfold weakFisherDensity
    rw [map_smul,real_inner_smul_left,real_inner_smul_right]
    change c (u x)*(c (u x)*⟪A x (du x),du x⟫_ℝ) = _
    rw [← mul_assoc,← pow_two]
    change ((Real.sqrt (u x+ε))⁻¹)^2*⟪A x (du x),du x⟫_ℝ = _
    rw [inverse_sqrt_padded_sq hε hx,div_eq_mul_inv,mul_comm]
  have hAC : ae (weighted ρ) ≤ ae (round n) := (Measure.absolutelyContinuous_of_le_smul D.weighted_le).ae_le
  have hJ (j : ℕ) : (∫ x,⟪A x (G j x),G j x⟫_ℝ ∂weighted ρ) =
      ∫ x,weakFisherDensity A (fun y => W j y+ε) (gradS (W j)) x ∂weighted ρ := by
    have hb : ∀ᵐ x ∂weighted ρ, 0 ≤ W j x := hAC (hW₀ j)
    exact integral_congr_ae (hb.mono fun x hx => hPt _ _ x hx)
  have hJ₀ : (∫ x,⟪A x (G₀ x),G₀ x⟫_ℝ ∂weighted ρ) =
      ∫ x,weakFisherDensity A (fun y => v y+ε) dv x ∂weighted ρ := by
    have hb : ∀ᵐ x ∂weighted ρ, 0 ≤ v x := hAC hV₀
    exact integral_congr_ae (hb.mono fun x hx => hPt _ _ x hx)
  simpa only [hJ,hJ₀] using hConv

/-- A nonnegative intrinsic Fisher majorant uniformly dominates every
strictly padded quotient. In particular this covers a finite
extended-real Fisher integral with the natural zero convention. -/
theorem padded_fisher_le_majorant {ρ v : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (D : RoundDensityBounds ρ) {dv : Amb n → Amb n}
    (hd : MemLp dv 2 (round n)) (hm : Measurable v) (hV₀ : 0 ≤ᵐ[weighted ρ] v)
    {F : Amb n → ℝ} (hF : Integrable F (weighted ρ))
    (hF₀ : 0 ≤ᵐ[weighted ρ] F) (hDom : ∀ᵐ x ∂weighted ρ, ⟪A x (dv x),dv x⟫_ℝ ≤ v x*F x)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ x,weakFisherDensity A (fun y => v y+ε) dv x ∂weighted ρ) ≤ ∫ x,F x ∂weighted ρ := by
  let μ := weighted ρ
  have hdl := hd.of_measure_le_smul ENNReal.ofReal_ne_top D.weighted_le
  have hMeas : AEStronglyMeasurable (weakFisherDensity A (fun y => v y+ε) dv) μ := by
    have hh := ((ContinuousLinearMap.apply ℝ (Amb n)).flip.aestronglyMeasurable_comp₂
      h.2.1.continuous.aestronglyMeasurable hdl.aestronglyMeasurable).inner
      (𝕜 := ℝ) hdl.aestronglyMeasurable
    exact (hh.aemeasurable.div (hm.add measurable_const).aemeasurable).aestronglyMeasurable
  have hB : ∀ᵐ x ∂μ, 0 ≤ weakFisherDensity A (fun y => v y+ε) dv x ∧
      weakFisherDensity A (fun y => v y+ε) dv x ≤ F x := by
    filter_upwards [h.2.2.1.2.2.2.1,hV₀,hF₀,hDom] with x hx hv hFx hDx
    have hDen := add_pos_of_nonneg_of_pos hv hε
    refine ⟨div_nonneg (hx.2.2.1 _) hDen.le,(div_le_iff₀ hDen).2 ?_⟩
    exact hDx.trans (by nlinarith only [mul_nonneg hε.le hFx])
  have hi : Integrable (weakFisherDensity A (fun y => v y+ε) dv) μ := by
    apply hF.mono' hMeas
    exact hB.mono fun x hx => by rw [Real.norm_of_nonneg hx.1]; exact hx.2
  exact integral_mono_ae hi hF (hB.mono fun _ hx => hx.2)

end YauGap.Recovery
