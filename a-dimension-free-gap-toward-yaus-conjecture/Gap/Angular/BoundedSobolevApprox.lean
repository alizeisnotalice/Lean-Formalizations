module

public import Gap.Angular.SobolevIdentityCap
public import Gap.Angular.SobolevMultiplierLimit

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ}

/-- A bounded physical H¹ function can be approximated by uniformly
bounded actual smooth tests, with strong convergence of both jets. -/
theorem volumeHOne_bounded_approx {v : Amb n → ℝ} {dv : Amb n → Amb n}
    (h : VolumeHOne v dv) {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ᵐ x ∂round n, |v x| ≤ M) :
    ∃ B : ℝ, M ≤ B ∧ ∃ F : ℕ → Amb n → ℝ,
      (∀ j, ContDiff ℝ ∞ (F j)) ∧ (∀ j x, |F j x| ≤ B) ∧
      (∀ᵐ x ∂round n, Tendsto (fun j ↦ F j x) atTop (𝓝 (v x))) ∧
      Tendsto (fun j ↦ ∫ x, (F j x-v x)^2 ∂round n) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ ∫ x, ‖gradS (F j) x-dv x‖^2 ∂round n) atTop (𝓝 0) := by
  let μ := round n
  let φ := sobolevIdentityCap M
  have hφ := sobolevIdentityCap_smooth M
  have hφd : ContDiff ℝ ∞ (deriv φ) := (show ContDiff ℝ ((∞ : ℕ∞ω)+1) φ by simpa using hφ).deriv'
  have hφc := sobolevIdentityCap_support M
  obtain ⟨C₀,_,hC₀⟩ := exists_abs_bound_of_compact_support hφ.continuous hφc
  obtain ⟨C₁,_,hC₁⟩ := exists_abs_bound_of_compact_support hφd.continuous hφc.deriv
  obtain ⟨hV,hDV,f,hf,hMass,hGrad⟩ := h
  have hLp (j : ℕ) : MemLp (f j) 2 μ := memLp_roundSupport (round_support n) (hf j).continuous
  have hLpd (j : ℕ) : MemLp (gradS (f j)) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hf j)).continuous
  let U j := (hLp j).toLp (f j)
  let V := hV.toLp v
  have hF : Tendsto U atTop (𝓝 V) := tendsto_toLp_of_norm_sq_difference hLp hV (by
    simpa only [Real.norm_eq_abs,sq_abs] using hMass)
  obtain ⟨k,hk,hA⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  have hUF : ∀ᵐ x ∂μ, ∀ j, U (k j) x = f (k j) x :=
    ae_all_iff.mpr fun j ↦ (hLp (k j)).coeFn_toLp
  have hP : ∀ᵐ x ∂μ, Tendsto (fun j ↦ f (k j) x) atTop (𝓝 (v x)) := by
    filter_upwards [hA,hV.coeFn_toLp,hUF] with x hx hy hz
    have hh : Tendsto (fun j ↦ U (k j) x) atTop (𝓝 (V x)) := hx
    rw [show V x = v x from hy] at hh
    simpa only [hz] using hh
  let F j := φ ∘ f (k j)
  let B := max C₀ M
  have hFb (j : ℕ) (x : Amb n) : |F j x| ≤ B := (hC₀ _).trans (le_max_left _ _)
  have hFs (j : ℕ) : ContDiff ℝ ∞ (F j) := hφ.comp (hf (k j))
  have hFp : ∀ᵐ x ∂μ, Tendsto (fun j ↦ F j x) atTop (𝓝 (v x)) := by
    filter_upwards [hP,hvM] with x hx hv
    have hP' := hφ.continuous.continuousAt.tendsto.comp hx
    simpa only [F,φ,Function.comp_def,(sobolevIdentityCap_agree hv).1] using hP'
  refine ⟨B,le_max_right _ _,F,hFs,hFb,hFp,?_,?_⟩
  · have hz : (∫ _ : Amb n, (0:ℝ) ∂μ) = 0 := integral_zero _ _
    rw [← hz]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : Amb n ↦ (B+M)^2) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun j ↦ ((hFs j).continuous.aestronglyMeasurable.sub hV.aestronglyMeasurable).pow 2
    · refine Eventually.of_forall fun j ↦ hvM.mono fun x hx ↦ ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have hh : |F j x-v x| ≤ B+M := (abs_sub _ _).trans (add_le_add (hFb j x) hx)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
    · filter_upwards [hFp] with x hx
      simpa only [sub_self,zero_pow (by decide : 2 ≠ 0)] using (hx.sub_const (v x)).pow 2
  · have hT : ∀ᵐ x ∂μ, Tendsto (fun j ↦ deriv φ (f (k j) x)) atTop (𝓝 (1:ℝ)) := by
      filter_upwards [hP,hvM] with x hx hy
      have hh := hφd.continuous.continuousAt.tendsto.comp hx
      simpa only [φ,Function.comp_def,(sobolevIdentityCap_agree hy).2] using hh
    let L := max C₁ 1
    have hL : 0 ≤ L := zero_le_one.trans (le_max_right _ _)
    have hDer := strongLTwo_smul_convergence
      (fun j ↦ (hφd.continuous.comp (hf (k j)).continuous).aestronglyMeasurable)
      (aestronglyMeasurable_const (b := (1:ℝ))) hL
      (fun j ↦ ae_of_all μ fun x ↦ (hC₁ (f (k j) x)).trans (le_max_left _ _))
      (ae_of_all μ fun x ↦ by simpa only [abs_one] using le_max_right C₁ (1:ℝ)) hT
      (fun j ↦ hLpd (k j)) hDV (hGrad.comp hk.tendsto_atTop)
    have hEq (j : ℕ) (x : Amb n) : gradS (F j) x = deriv φ (f (k j) x) • gradS (f (k j)) x :=
      congrFun (round_gradient_chain ((hf (k j)).differentiable (by simp))
        (hφ.differentiable (by simp))) x
    simpa only [hEq,one_smul,Function.comp_apply] using hDer

end YauGap.Geometry
