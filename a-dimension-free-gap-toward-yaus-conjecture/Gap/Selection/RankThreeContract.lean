module

public import Gap.Selection.RankThreeDaviesNorm
public import Gap.Selection.RotationTensorContract

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem rankThreeRotationHeat_jet_time_derivative (hn : 0 < n)
    {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) {r : ℝ} (hr : 0 < r) (x : Amb n) :
    let W := fun l => rankThreeRotationHeat hn (Real.toNNReal l) V
    HasDerivAt (fun l => rankThreeJet (W l) x) (rankThreeJet (rankThreeCasimir (W r)) x) r := by
  let W l := rankThreeRotationHeat hn (Real.toNNReal l) V
  exact rankThreeJet_time_derivative (rankThreeHeat_derivative hn hV x hr)
    (rankThreeHeat_fderiv_time_derivative hn hV hr x)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem rankThreeRoundH1_heat_contract (hn : 0 < n) {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V)
    {t l : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ l) :
    rankThreeRoundH1 t (rankThreeRotationHeat hn (Real.toNNReal l) V) ≤ rankThreeRoundH1 t V := by
  let W l := rankThreeRotationHeat hn (Real.toNNReal l) V
  let G l := rankThreeCasimir (W l)
  let U l x := W l x
  let P l x := G l x
  let U₁ l := rankThreeJet (W l)
  let P₁ l := rankThreeJet (G l)
  let M l := ∫ x,‖U l x‖^2 ∂round n
  let K l := ∫ x,‖U₁ l x‖^2 ∂round n
  have hWc : Continuous (Function.uncurry W) := rankThreeRotationHeat_joint_continuous hn hV
  have hGc : Continuous (Function.uncurry G) := rankThreeCasimir_heat_joint_continuous hn hV
  have hUc : Continuous (Function.uncurry U) := hWc
  have hPc : Continuous (Function.uncurry P) := hGc
  have hU₁c : Continuous (Function.uncurry U₁) := rankThreeJet_joint_continuous hWc
    (rankThreeRotationHeat_fderiv_joint_continuous hn hV)
  have hP₁c : Continuous (Function.uncurry P₁) := rankThreeJet_joint_continuous hGc
    (rankThreeCasimirHeat_fderiv_joint_continuous hn hV)
  have hW (r : ℝ) : ContDiff ℝ ∞ (W r) := rankThreeRotationHeat_contDiff hn _ hV
  have hG (r : ℝ) : ContDiff ℝ ∞ (G r) := rankThreeCasimir_contDiff (hW r)
  have hMc : Continuous M := by
    apply (Smoothing.round_param n).continuous_integral (f := fun l x => ‖U l x‖^2)
    change Continuous (fun p : ℝ × Amb n => ‖U p.1 p.2‖^2)
    exact hUc.norm.pow 2
  have hM : AntitoneOn M (Ici 0) := by
    apply antitoneOn_heat_energy hMc
    intro r hr
    have h := round_normSq_derivative hUc hPc hr (fun l hl x _ =>
      rankThreeHeat_derivative hn hV x hl)
    refine ⟨_,?_,h⟩
    have he := round_rankThreeJet_green hn (hW r) (hW r)
    change (∫ x,⟪-(G r x),U r x⟫_ℝ ∂round n) = (∫ x,⟪U₁ r x,U₁ r x⟫_ℝ ∂round n) at he
    simp only [inner_neg_left,integral_neg,real_inner_self_eq_norm_sq] at he
    change -(∫ x,⟪P r x,U r x⟫_ℝ ∂round n) = K r at he
    have hEq : (∫ x,⟪U r x,P r x⟫_ℝ ∂round n) = -(K r) := by
      rw [← he,neg_neg]
      exact integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)
    rw [hEq]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr (integral_nonneg fun _ => sq_nonneg _))
  have hKc : Continuous K := by
    apply (Smoothing.round_param n).continuous_integral (f := fun l x => ‖U₁ l x‖^2)
    change Continuous (fun p : ℝ × Amb n => ‖U₁ p.1 p.2‖^2)
    exact hU₁c.norm.pow 2
  have hK : AntitoneOn K (Ici 0) := by
    apply antitoneOn_heat_energy hKc
    intro r hr
    have h := round_normSq_derivative hU₁c hP₁c hr (fun l hl x _ => rankThreeRotationHeat_jet_time_derivative hn hV hl x)
    refine ⟨_,?_,h⟩
    have he := round_rankThreeJet_green hn (hW r) (hG r)
    change (∫ x,⟪-(G r x),P r x⟫_ℝ ∂round n) = ∫ x,⟪U₁ r x,P₁ r x⟫_ℝ ∂round n at he
    simp only [inner_neg_left,integral_neg] at he
    change -(∫ x,⟪P r x,P r x⟫_ℝ ∂round n) = _ at he
    simp only [real_inner_self_eq_norm_sq] at he
    rw [← he]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr (integral_nonneg fun _ => sq_nonneg _))
  have h₀ : W 0 = V := by simp [W]
  have h := add_le_add (hK (show (0:ℝ) ∈ Ici 0 from le_rfl) (show l ∈ Ici 0 from hl) hl)
    (mul_le_mul_of_nonneg_left (hM (show (0:ℝ) ∈ Ici 0 from le_rfl) (show l ∈ Ici 0 from hl) hl) (inv_nonneg.mpr ht))
  unfold rankThreeRoundH1
  apply Real.sqrt_le_sqrt
  change K l+t⁻¹*M l ≤ (∫ x,‖rankThreeJet V x‖^2 ∂round n) +
    t⁻¹*(∫ x,‖V x‖^2 ∂round n)
  simpa only [K,M,U,U₁,h₀] using h

end YauGap.Selection
