module

public import Gap.Angular.UniformIntegralPairing
public import Gap.Angular.WeakHOneProduct

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ}

/-- Test an upper weak Laplacian bound with the nonnegative potential times
one smooth cutoff. The test is obtained by positive smooth approximation on
the sphere, with pointwise preservation of its ambient support. -/
theorem weak_potential_test_self_cutoff {V H : Amb n → ℝ} {D : Amb n → Amb n}
    (hV : VolumeHOne V D) (hPos : ∀ᵐ x ∂round n, 0 ≤ V x) (hH : Integrable H (round n))
    (hApprox : ∀ δ > 0, ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x, ‖x‖ = Real.sqrt n → |V x-f x| ≤ δ ∧ ‖D x-gradS f x‖ ≤ δ)
    {S : Set (Amb n)}
    (hDist : ∀ {ψ : Amb n → ℝ}, ContDiff ℝ ∞ ψ → (∀ᵐ x ∂round n, 0 ≤ ψ x) →
      (∀ x ∉ S, ψ x = 0) → (∫ x, ⟪D x,gradS ψ x⟫_ℝ ∂round n) ≤
        ∫ x, H x*ψ x ∂round n)
    {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η) (hηS : ∀ x ∉ S, η x = 0)
    (hηPos : ∀ᵐ x ∂round n, 0 ≤ η x) :
    (∫ x, ⟪D x,η x • D x + V x • gradS η x⟫_ℝ ∂round n) ≤
      ∫ x, H x*(V x*η x) ∂round n := by
  let μ := round n
  let δ (j : ℕ) : ℝ := 1/(↑j+1)
  have hδ j : 0 < δ j := by unfold δ; positivity
  have hδ₁ (j : ℕ) : δ j ≤ 1 := by
    dsimp [δ]
    exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg j))
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f hf hA using fun j ↦ hApprox (δ j) (hδ j)
  have hValue (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : Tendsto (fun j ↦ f j x) atTop (𝓝 (V x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδlim (fun _ ↦ dist_nonneg)
      (fun j ↦ by simpa only [dist_eq_norm,Real.norm_eq_abs,abs_sub_comm] using (hA j x hx).1)
  have hGrad (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : Tendsto (fun j ↦ gradS (f j) x) atTop (𝓝 (D x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδlim (fun _ ↦ dist_nonneg)
      (fun j ↦ by simpa only [dist_eq_norm,norm_sub_rev] using (hA j x hx).2)
  let G j := f j + fun _ ↦ δ j
  let Ψ j := G j * η
  have hG (j : ℕ) : ContDiff ℝ ∞ (G j) := (hf j).add contDiff_const
  have hΨ (j : ℕ) : ContDiff ℝ ∞ (Ψ j) := (hG j).mul hη
  have hΨD (j : ℕ) (x : Amb n) : gradS (Ψ j) x =
      η x • gradS (f j) x + (f j x+δ j) • gradS η x := by
    have hz : gradS (fun _ : Amb n ↦ δ j) = 0 := by funext y; simp [gradS,gradient]
    rw [gradS_product_apply (hG j) hη,gradS_add (hf j) contDiff_const,hz,add_zero]
    rfl
  have hΨPos (j : ℕ) : ∀ᵐ x ∂μ, 0 ≤ Ψ j x := by
    filter_upwards [round_support n,hPos,hηPos] with x hx hxPos hηx
    have ha := (abs_le.mp (hA j x hx).1).2
    change 0 ≤ (f j x+δ j)*η x
    exact mul_nonneg (by linarith only [ha,hxPos]) hηx
  have hΨs (j : ℕ) : ∀ x ∉ S, Ψ j x = 0 := fun x hx ↦ by simp [Ψ,hηS x hx]
  obtain ⟨C,hC⟩ := norm_ae_bounded_round (round_support n) (hf 0).continuous.continuousOn
  obtain ⟨E,hE⟩ := norm_ae_bounded_round (round_support n) (contDiff_gradS (hf 0)).continuous.continuousOn
  obtain ⟨P,hP⟩ := norm_ae_bounded_round (round_support n) hη.continuous.continuousOn
  obtain ⟨Q,hQ⟩ := norm_ae_bounded_round (round_support n) (contDiff_gradS hη).continuous.continuousOn
  let X := |C|+3
  let Y := |E|+2
  have hX₀ : 0 ≤ X := by unfold X; positivity
  have hB (j : ℕ) : ∀ᵐ x ∂μ, ‖f j x+δ j‖ ≤ X ∧ ‖gradS (f j) x‖ ≤ Y := by
    filter_upwards [round_support n,hC,hE] with x hx hc he
    have hval (k : ℕ) : ‖f k x-V x‖ ≤ δ k := by
      simpa only [Real.norm_eq_abs,abs_sub_comm] using (hA k x hx).1
    have hd (k : ℕ) : ‖gradS (f k) x-D x‖ ≤ δ k := by
      simpa only [norm_sub_rev] using (hA k x hx).2
    have hVb : ‖V x‖ ≤ δ 0+|C| := (norm_le_norm_sub_add (V x) (f 0 x)).trans
      (add_le_add (by simpa only [norm_sub_rev] using hval 0) (hc.trans (le_abs_self _)))
    have hDb : ‖D x‖ ≤ δ 0+|E| := (norm_le_norm_sub_add (D x) (gradS (f 0) x)).trans
      (add_le_add (by simpa only [norm_sub_rev] using hd 0) (he.trans (le_abs_self _)))
    refine ⟨?_,?_⟩
    · refine (norm_add_le _ _).trans ?_
      rw [Real.norm_of_nonneg (hδ j).le]
      have hh := (norm_le_norm_sub_add (f j x) (V x)).trans (add_le_add (hval j) hVb)
      simp only [Real.norm_eq_abs] at hh
      dsimp [X]
      linarith only [hh,hδ₁ j,hδ₁ 0]
    · have hh := (norm_le_norm_sub_add (gradS (f j) x) (D x)).trans (add_le_add (hd j) hDb)
      dsimp [Y]
      linarith only [hh,hδ₁ j,hδ₁ 0]
  have hBΨ (j : ℕ) : ∀ᵐ x ∂μ, ‖Ψ j x‖ ≤ X*|P| := by
    filter_upwards [hB j,hP] with x hb hp
    change ‖(f j x+δ j)*η x‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul hb.1 (hp.trans (le_abs_self _)) (norm_nonneg _) hX₀
  have hBD (j : ℕ) : ∀ᵐ x ∂μ, ‖gradS (Ψ j) x‖ ≤ |P| * Y+X*|Q| := by
    filter_upwards [hB j,hP,hQ] with x hb hp hq
    rw [hΨD]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul]
    exact add_le_add (mul_le_mul (hp.trans (le_abs_self _)) hb.2 (norm_nonneg _) (abs_nonneg _))
      (mul_le_mul hb.1 (hq.trans (le_abs_self _)) (norm_nonneg _) hX₀)
  have hPt : ∀ᵐ x ∂μ, Tendsto (fun j ↦ Ψ j x) atTop (𝓝 (V x*η x)) := by
    filter_upwards [round_support n] with x hx
    simpa [Ψ,G] using ((hValue x hx).add hδlim).mul_const (η x)
  have hPtD : ∀ᵐ x ∂μ, Tendsto (fun j ↦ gradS (Ψ j) x) atTop (𝓝 (η x • D x+V x • gradS η x)) := by
    filter_upwards [round_support n] with x hx
    have hF := (tendsto_const_nhds (x := η x)).smul (hGrad x hx)
    have hG := ((hValue x hx).add hδlim).smul (tendsto_const_nhds (x := gradS η x))
    simpa only [hΨD,add_zero] using hF.add hG
  have hLD := round_integral_inner_of_ae_uniform_bound (hV.2.1.integrable (by norm_num))
    (fun j ↦ (contDiff_gradS (hΨ j)).continuous.aestronglyMeasurable)
    (show 0 ≤ |P| * Y+X*|Q| by positivity) hBD hPtD
  have hLR := round_integral_inner_of_ae_uniform_bound hH
    (fun j ↦ (hΨ j).continuous.aestronglyMeasurable) (mul_nonneg hX₀ (abs_nonneg _)) hBΨ hPt
  have hLR' : Tendsto (fun j ↦ ∫ x,H x*Ψ j x ∂μ) atTop (𝓝 (∫ x,H x*(V x*η x) ∂μ)) := by
    simpa only [Real.inner_apply] using hLR
  exact le_of_tendsto_of_tendsto hLD hLR' (Eventually.of_forall fun j ↦ hDist (hΨ j) (hΨPos j) (hΨs j))

end YauGap.Geometry
