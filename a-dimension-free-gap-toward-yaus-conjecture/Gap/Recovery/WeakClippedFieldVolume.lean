module

public import Gap.Recovery.WeakChargeClipping

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weak clipped mass and energy with localization to the exact support
of the cutoff value. -/
theorem weak_clipped_field_volume {β : Amb n → ℝ} {dβ : Amb n → Amb n}
    (hβ : VolumeHOne β dβ) (hβm : Measurable β)
    (hBox : ∀ᵐ x ∂round n, 0 ≤ β x ∧ β x ≤ 1)
    {F : Amb n → H} {D : Amb n → Fin (n+2) → H} (hF : VolumeFixedHilbertHOne F D)
    {K s t : ℝ} (hK : 0 < K) (hs : 0 < s) (ht : 0 < t) :
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    let X := {x | 0 < β x}
    let Y := fun x => β x • radialDetector K (F x)
    let DY := fun x i => β x • fderiv ℝ (radialDetector K) (F x) (D x i)+
      ⟪dβ x,e i⟫_ℝ • radialDetector K (F x)
    VolumeFixedHilbertHOne Y DY ∧
      (s/t)*(∫ x,‖Y x‖^2 ∂round n) ≤ (s/t)*(∫ x in X,‖F x‖^2 ∂round n) ∧
      s*(∫ x,∑ i,‖DY x i‖^2 ∂round n) ≤
        8*K^2*s*(∫ x,‖dβ x‖^2 ∂round n)+8*s*(∫ x in X,∑ i,‖D x i‖^2 ∂round n) := by
  intro e X Y DY
  let μ := round n
  have hX : MeasurableSet X := measurableSet_lt measurable_const hβm
  have hY : VolumeFixedHilbertHOne Y DY := weak_charge_clipped_jet hF hβ hBox hK
  refine ⟨hY,?_,?_⟩
  · apply mul_le_mul_of_nonneg_left _ (div_nonneg hs.le ht.le)
    rw [← integral_indicator hX]
    refine integral_mono_ae (hY.1.integrable_norm_pow (p := 2) (by norm_num))
      ((hF.1.integrable_norm_pow (p := 2) (by norm_num)).indicator hX) ?_
    filter_upwards [hBox] with x hx
    have hPt := (weak_charge_clipped_jet_pointwise hx.1 (dβ x) (F x) (D x) hK).1
    refine hPt.trans ?_
    by_cases hh : x ∈ X
    · rw [indicator_of_mem hh]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hx.1 hx.2)
    · have hZero : β x = 0 := le_antisymm (le_of_not_gt hh) hx.1
      simp [indicator_of_notMem hh,hZero]
  · let F₂ := fun x => ∑ i,‖D x i‖^2
    have hβi : Integrable (fun x => ‖dβ x‖^2) μ :=
      hβ.2.1.integrable_norm_pow (p := 2) (by norm_num)
    have hVi : Integrable F₂ μ :=
      integrable_finsetSum _ fun i _ => (hF.2.1 i).integrable_norm_pow (p := 2) (by norm_num)
    have hYi : Integrable (fun x => ∑ i,‖DY x i‖^2) μ :=
      integrable_finsetSum _ fun i _ => (hY.2.1 i).integrable_norm_pow (p := 2) (by norm_num)
    have hE : (∫ x,∑ i,‖DY x i‖^2 ∂μ) ≤
        ∫ x, (8*K^2)*‖dβ x‖^2+8*(X.indicator F₂) x ∂μ := by
      refine integral_mono_ae hYi ((hβi.const_mul _).add ((hVi.indicator hX).const_mul _)) ?_
      filter_upwards [hBox] with x hx
      have he := (weak_charge_clipped_jet_pointwise hx.1 (dβ x) (F x) (D x) hK).2
      refine he.trans (add_le_add_right ?_ _)
      change (8*β x^2)*F₂ x ≤ 8*(X.indicator F₂) x
      by_cases hh : x ∈ X
      · rw [indicator_of_mem hh,mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) (pow_le_one₀ hx.1 hx.2))
          (by norm_num)
      · have hZero : β x = 0 := le_antisymm (le_of_not_gt hh) hx.1
        simp [indicator_of_notMem hh,hZero]
    rw [integral_add (hβi.const_mul _) ((hVi.indicator hX).const_mul _),integral_const_mul,
      integral_const_mul,integral_indicator hX] at hE
    refine (mul_le_mul_of_nonneg_left hE hs.le).trans_eq ?_
    change s*((8*K^2)*(∫ x,‖dβ x‖^2 ∂μ)+8*(∫ x in X,F₂ x ∂μ)) =
      8*K^2*s*(∫ x,‖dβ x‖^2 ∂μ)+8*s*(∫ x in X,F₂ x ∂μ)
    ring

end YauGap.Recovery
