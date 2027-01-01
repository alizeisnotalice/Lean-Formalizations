module

public import Gap.Endpoint.BoundedWeakSquare
public import Gap.Angular.UniformVolumeHOne

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Geometry Moving Selection
open scoped ContDiff InnerProductSpace Topology

/-- Simultaneous uniform smooth approximation of all three physical
jets suffices for the closed first-order graph and the weak scalar
Laplacian on the round sphere. -/
private theorem abs_le_abs_difference_add_abs (a b : ℝ) : |a| ≤ |a-b|+|b| := by
  simpa only [sub_add_cancel] using abs_add_le (a-b) b

theorem bounded_weak_round_of_uniform_jet {n : ℕ} (hn : 0 < n)
    {v : Amb n → ℝ} {dv : Amb n → Amb n} {Lv : Amb n → ℝ} {M : ℝ}
    (hM : ∀ᵐ y ∂round n, |v y| ≤ M)
    (hA : ∀ ε > 0, ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧
      ∀ y, ‖y‖ = Real.sqrt n →
        |v y-f y| ≤ ε ∧ ‖dv y-gradS f y‖ ≤ ε ∧ |Lv y-lapS f y| ≤ ε) :
    BoundedWeakRound v dv Lv M := by
  let μ := round n
  have hV : VolumeHOne v dv := volumeHOne_of_uniform_jet_approx fun ε hε => by
    obtain ⟨f,hf,hb⟩ := hA ε hε
    exact ⟨f,hf,fun y hy => ⟨(hb y hy).1,(hb y hy).2.1⟩⟩
  let δ (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  have hδ (j : ℕ) : 0 < δ j := by unfold δ; positivity
  have hδ₁ (j : ℕ) : δ j ≤ 1 := by
    unfold δ
    apply (div_le_one (by positivity)).mpr
    have hj : 0 ≤ (j:ℝ) := by positivity
    linarith only [hj]
  have hLim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f hf hA₀ using fun j => hA (δ j) (hδ j)
  have hA₁ : ∀ᵐ x ∂μ, ∀ j, |f j x - v x| ≤ δ j ∧ |lapS (f j) x - Lv x| ≤ δ j :=
    (round_support n).mono fun x hx j => by
      simpa only [abs_sub_comm] using ⟨(hA₀ j x hx).1,(hA₀ j x hx).2.2⟩
  obtain ⟨C,hC⟩ := norm_ae_bounded_round (round_support n) (Geometry.contDiff_lapS (hf 0)).continuous.continuousOn
  have hB : ∀ᵐ x ∂μ, |Lv x| ≤ C+1 := by
    filter_upwards [hA₁,hC] with x hx hCx
    exact (abs_le_abs_difference_add_abs (Lv x) (lapS (f 0) x)).trans
      (by have hd := (hx 0).2.trans (hδ₁ 0); rw [abs_sub_comm] at hd
          linarith only [hd,Real.norm_eq_abs (lapS (f 0) x) ▸ hCx])
  have hVt : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (v x)) := hA₁.mono fun x hx => by
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
      (fun _ => dist_nonneg) (fun j => by rw [Real.dist_eq]; exact (hx j).1)
  have hLt : ∀ᵐ x ∂μ, Tendsto (fun j => lapS (f j) x) atTop (𝓝 (Lv x)) := hA₁.mono fun x hx => by
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
      (fun _ => dist_nonneg) (fun j => by rw [Real.dist_eq]; exact (hx j).2)
  have hLm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun j => (Geometry.contDiff_lapS (hf j)).continuous.aestronglyMeasurable) hLt
  have hL : Integrable Lv μ := Integrable.of_bound hLm _ (hB.mono fun _ hx => Real.norm_eq_abs _ ▸ hx)
  refine ⟨hV,hL,hM,fun g hg => ?_⟩
  obtain ⟨DG,hDG⟩ := norm_ae_bounded_round (round_support n) hg.continuous.continuousOn
  obtain ⟨DL,hDL⟩ := norm_ae_bounded_round (round_support n) (Geometry.contDiff_lapS hg).continuous.continuousOn
  have hI₁ : Tendsto (fun j => ∫ x, f j x*lapS g x ∂μ) atTop (𝓝 (∫ x, v x*lapS g x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (M+1)*DL)
    · exact fun j => (hf j).continuous.aestronglyMeasurable.mul (Geometry.contDiff_lapS hg).continuous.aestronglyMeasurable
    · exact integrable_const _
    · intro j
      filter_upwards [hA₁,hM,hDL] with x hx hMx hDLx
      have hb := (abs_le_abs_difference_add_abs (f j x) (v x)).trans (add_le_add ((hx j).1.trans (hδ₁ j)) hMx)
      rw [norm_mul]
      have hb' : ‖f j x‖ ≤ M+1 := by
        rw [Real.norm_eq_abs]
        exact hb.trans_eq (add_comm _ _)
      exact mul_le_mul hb' hDLx (norm_nonneg _) ((norm_nonneg _).trans hb')
    · exact hVt.mono fun x hx => hx.mul_const (lapS g x)
  have hI₂ : Tendsto (fun j => ∫ x, lapS (f j) x*g x ∂μ) atTop (𝓝 (∫ x, Lv x*g x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (C+2)*DG)
    · exact fun j => (Geometry.contDiff_lapS (hf j)).continuous.aestronglyMeasurable.mul hg.continuous.aestronglyMeasurable
    · exact integrable_const _
    · intro j
      filter_upwards [hA₁,hB,hDG] with x hx hLx hDGx
      have hb := (abs_le_abs_difference_add_abs (lapS (f j) x) (Lv x)).trans (add_le_add ((hx j).2.trans (hδ₁ j)) hLx)
      have hb' : |lapS (f j) x| ≤ C+2 := by linarith only [hb]
      rw [norm_mul,Real.norm_eq_abs (lapS (f j) x)]
      exact mul_le_mul hb' hDGx (norm_nonneg _) ((abs_nonneg _).trans hb')
    · exact hLt.mono fun x hx => hx.mul_const (g x)
  have hEq (j : ℕ) : (∫ x, f j x*lapS g x ∂μ) = ∫ x, lapS (f j) x*g x ∂μ :=
    (BoundedWeakRound.smooth (hn := hn) (hf j)
      (show ∀ᵐ x ∂μ, |f j x| ≤ 1+M from by
        filter_upwards [hA₁,hM] with x hx hMx
        exact (abs_le_abs_difference_add_abs _ _).trans (add_le_add ((hx j).1.trans (hδ₁ j)) hMx))).weak g hg
  exact tendsto_nhds_unique hI₁ (hI₂.congr fun j => (hEq j).symm)

end YauGap.Endpoint
