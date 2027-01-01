module

public import Gap.Paper.FixedRankDaviesNorm
public import Gap.Selection.RotationTensorContract

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem fixedRankRotationHeat_jet_time_derivative (hn : 0 < n)
    {V : Amb n → FixedRank n rank} (hV : ContDiff ℝ ∞ V) {r : ℝ} (hr : 0 < r) (x : Amb n) :
    let W := fun l => fixedRankRotationHeat hn (Real.toNNReal l) V
    HasDerivAt (fun l => fixedRankJet (W l) x) (fixedRankJet (fixedRankCasimir (W r)) x) r := by
  let W l := fixedRankRotationHeat hn (Real.toNNReal l) V
  exact fixedRankJet_time_derivative (fun r=>fixedRankRotationHeat_contDiff hn _ hV)
    (fixedRankCasimir_contDiff (fixedRankRotationHeat_contDiff hn _ hV)) (fixedRankHeat_derivative hn hV x hr)
    (fixedRankHeat_fderiv_time_derivative hn hV hr x)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem fixedRankRoundH1_heat_contract (hn : 0 < n) {V : Amb n → FixedRank n rank} (hV : ContDiff ℝ ∞ V)
    {t l : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ l) :
    fixedRankRoundH1 t (fixedRankRotationHeat hn (Real.toNNReal l) V) ≤ fixedRankRoundH1 t V := by
  let W l := fixedRankRotationHeat hn (Real.toNNReal l) V
  let G l := fixedRankCasimir (W l)
  let U l x := W l x
  let P l x := G l x
  let U₁ l := fixedRankJet (W l)
  let P₁ l := fixedRankJet (G l)
  let M l := ∫ x,‖U l x‖^2 ∂round n
  let K l := ∫ x,‖U₁ l x‖^2 ∂round n
  have hWc : Continuous (Function.uncurry W) := fixedRankRotationHeat_joint_continuous hn hV
  have hGc : Continuous (Function.uncurry G) := fixedRankCasimir_heat_joint_continuous hn hV
  have hUc : Continuous (Function.uncurry U) := hWc
  have hPc : Continuous (Function.uncurry P) := hGc
  have hU₁c : Continuous (Function.uncurry U₁) := fixedRankJet_joint_continuous (fun r=>fixedRankRotationHeat_contDiff hn _ hV) hWc
    (fixedRankRotationHeat_fderiv_joint_continuous hn hV)
  have hP₁c : Continuous (Function.uncurry P₁) := fixedRankJet_joint_continuous (fun r=>fixedRankCasimir_contDiff (fixedRankRotationHeat_contDiff hn _ hV)) hGc
    (fixedRankCasimirHeat_fderiv_joint_continuous hn hV)
  have hW (r : ℝ) : ContDiff ℝ ∞ (W r) := fixedRankRotationHeat_contDiff hn _ hV
  have hG (r : ℝ) : ContDiff ℝ ∞ (G r) := fixedRankCasimir_contDiff (hW r)
  have hMc : Continuous M := by
    apply (Smoothing.round_param n).continuous_integral (f := fun l x => ‖U l x‖^2)
    change Continuous (fun p : ℝ × Amb n => ‖U p.1 p.2‖^2)
    exact hUc.norm.pow 2
  have hM : AntitoneOn M (Ici 0) := by
    apply antitoneOn_heat_energy hMc
    intro r hr
    have h := round_normSq_derivative hUc hPc hr (fun l hl x _ =>
      fixedRankHeat_derivative hn hV x hl)
    refine ⟨_,?_,h⟩
    have he := round_fixedRankJet_green hn (hW r) (hW r)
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
    have h := round_normSq_derivative hU₁c hP₁c hr (fun l hl x _ => fixedRankRotationHeat_jet_time_derivative hn hV hl x)
    refine ⟨_,?_,h⟩
    have he := round_fixedRankJet_green hn (hW r) (hG r)
    change (∫ x,⟪-(G r x),P r x⟫_ℝ ∂round n) = ∫ x,⟪U₁ r x,P₁ r x⟫_ℝ ∂round n at he
    simp only [inner_neg_left,integral_neg] at he
    change -(∫ x,⟪P r x,P r x⟫_ℝ ∂round n) = _ at he
    simp only [real_inner_self_eq_norm_sq] at he
    rw [← he]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr (integral_nonneg fun _ => sq_nonneg _))
  have h₀ : W 0 = V := by simp [W]
  have h := add_le_add (hK (show (0:ℝ) ∈ Ici 0 from le_rfl) (show l ∈ Ici 0 from hl) hl)
    (mul_le_mul_of_nonneg_left (hM (show (0:ℝ) ∈ Ici 0 from le_rfl) (show l ∈ Ici 0 from hl) hl) (inv_nonneg.mpr ht))
  unfold fixedRankRoundH1
  apply Real.sqrt_le_sqrt
  change K l+t⁻¹*M l ≤ (∫ x,‖fixedRankJet V x‖^2 ∂round n) +
    t⁻¹*(∫ x,‖V x‖^2 ∂round n)
  simpa only [K,M,U,U₁,h₀] using h

end YauGap.Selection
