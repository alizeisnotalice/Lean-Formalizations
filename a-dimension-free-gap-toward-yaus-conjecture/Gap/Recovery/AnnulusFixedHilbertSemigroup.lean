module

public import Gap.Recovery.AnnulusFixedHilbertHeat

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem fixedSpaceHeat_L2_contraction (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {F : Amb n → V} (hF : Continuous F) :
    (∫ x, ‖fixedSpaceHeat n t F x‖^2 ∂round n) ≤ ∫ x, ‖F x‖^2 ∂round n := by
  let g := fun y => ‖F y‖^2
  have hg : Continuous g := hF.norm.pow 2
  have hP : Continuous (heatApply (Heat.kernel n) t g) := by
    have he : heatApply (Heat.kernel n) t g = fun x => ∫ y, Heat.kernel n t x y * g y ∂round n := by
      funext x
      rw [heatApply,ite_eq_right ht.ne']
    rw [he]
    exact (Smoothing.round_param n).continuous_integral
      (((kernel_smooth hn ht).continuous.mul (hg.comp continuous_snd)))
  have hi := integral_mono_ae
    (round_integrable_of_continuous ((fixedSpaceHeat_continuous hn ht hF).norm.pow 2))
    (round_integrable_of_continuous hP) ((round_support n).mono fun x hx => by
      have h := pow_le_pow_left₀ (norm_nonneg _) (fixedSpaceHeat_norm_le hn ht hF hx) 2
      exact h.trans (round_heat_jensen_square hn ht hF.norm hx))
  refine hi.trans_eq ?_
  calc
    _ = ∫ x, scalarRotationHeat hn t.toNNReal g x ∂round n := by
      apply integral_congr_ae
      exact (round_support n).mono fun x hx => (scalarRotationHeat_eq_heatApply hn ht hg hx).symm
    _ = _ := scalarRotationHeat_mean hn t.toNNReal hg

theorem fixedSpaceHeat_pair (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {F G : Amb n → V} (hF : Continuous F) (hG : Continuous G) :
    (∫ x, ⟪fixedSpaceHeat n t F x,G x⟫_ℝ ∂round n) =
      ∫ x, ⟪F x,fixedSpaceHeat n t G x⟫_ℝ ∂round n := by
  let area := round n
  let J := fun p : Amb n × Amb n => kernel n t p.1 p.2 * ⟪F p.2,G p.1⟫_ℝ
  have hj : Continuous J := ((kernel_smooth hn ht).continuous.mul
    ((hF.comp continuous_snd).inner (𝕜 := ℝ) (hG.comp continuous_fst)))
  have hi : Integrable J (area.prod area) :=
    ((Smoothing.round_param n).prod (Smoothing.round_param n)).integrable hj
  have hSwap := integral_integral_swap (f := fun x y => J (x,y)) (μ := area) (ν := area) hi
  have hL (x : Amb n) : ⟪fixedSpaceHeat n t F x,G x⟫_ℝ = ∫ y, J (x,y) ∂area := by
    rw [real_inner_comm]
    change ((innerSL ℝ (G x)) ∘ fixedSpaceHeat n t F) x = _
    rw [fixedSpaceHeat_linear_probe hn ht hF,heatApply,ite_eq_right ht.ne']
    apply integral_congr_ae
    exact ae_of_all _ fun y => congrArg (kernel n t x y * ·) (real_inner_comm (F y) (G x))
  have hR (y : Amb n) : ⟪F y,fixedSpaceHeat n t G y⟫_ℝ = ∫ x, J (x,y) ∂area := by
    change ((innerSL ℝ (F y)) ∘ fixedSpaceHeat n t G) y = _
    rw [fixedSpaceHeat_linear_probe hn ht hG,heatApply,ite_eq_right ht.ne']
    apply integral_congr_ae
    exact ae_of_all _ fun x => congrArg (· * ⟪F y,G x⟫_ℝ) (kernel_symm t y x)
  simp_rw [hL,hR]
  exact hSwap

theorem fixedSpaceHeat_semigroup (hn : 0 < n) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {F : Amb n → V} (hF : ContDiff ℝ ∞ F) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    fixedSpaceHeat n (t+s) F x = fixedSpaceHeat n t (fixedSpaceHeat n s F) x := by
  apply ext_inner_left ℝ
  intro v
  let A := innerSL ℝ v
  change (A ∘ fixedSpaceHeat n (t+s) F) x = (A ∘ fixedSpaceHeat n t (fixedSpaceHeat n s F)) x
  rw [fixedSpaceHeat_linear_probe hn (add_pos ht hs) hF.continuous,
    fixedSpaceHeat_linear_probe hn ht (fixedSpaceHeat_continuous hn hs hF.continuous),
    fixedSpaceHeat_linear_probe hn hs hF.continuous]
  exact round_heatKernel_semigroup_smooth hn (actual_heat_kernel hn) (joint_laplacian hn)
    (A.contDiff.comp hF) hs ht hx

end YauGap.Recovery
