module

public import Gap.Geometry.PointwiseRoundBochner
public import Gap.Moving.JointHeatKernel
public import Gap.Recovery.RoundJointHeat

/-! # The gradient of the real scalar heat and its time derivative -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
open YauGap.Selection YauGap.Recovery

namespace YauGap.Geometry

variable {n : ℕ}

theorem roundHeatApply_joint_smooth (hn : 0 < n) {f : Amb n → ℝ}
    (hf : Continuous f) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t => heatApply (Heat.kernel n) t f)) (Ioi (0 : ℝ) ×ˢ univ) :=
  contDiffOn_roundHeatApply_of_integrable _ (Moving.kernel_joint_smooth hn)
    (round_integrable_of_continuous hf) hf.measurable

theorem gradS_roundHeatApply_joint_smooth (hn : 0 < n) {f : Amb n → ℝ}
    (hf : Continuous f) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t => gradS (heatApply (Heat.kernel n) t f)))
      (Ioi (0 : ℝ) ×ˢ univ) := by
  have hU : ContDiffOn ℝ (∞+1) (Function.uncurry (fun t => heatApply (Heat.kernel n) t f))
      (Ioi (0 : ℝ) ×ˢ univ) := roundHeatApply_joint_smooth hn hf
  let J := (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv
  exact (contDiff_proj.comp contDiff_snd).contDiffOn.clm_apply
    (J.contDiff.comp_contDiffOn (hU.fderiv_right (n := ∞) isOpen_univ))

theorem lapS_roundHeatApply_eq (hn : 0 < n) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) {t : ℝ} (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    lapS (heatApply (Heat.kernel n) t f) x = heatApply (Heat.kernel n) t (lapS f) x := by
  have h := lapS_eqOn_round hn (scalarRotationHeat_contDiff hn _ hf)
    ((Heat.heat_solves hn hf).2.1 t ht)
    (fun y hy => scalarRotationHeat_eq_heatApply hn ht hf.continuous hy) hx
  rw [← h,lapS_rotationHeat hn _ hf,
    scalarRotationHeat_eq_heatApply hn ht (contDiff_lapS hf).continuous hx]

private theorem gradS_roundHeatApply_derivative_lap (hn : 0 < n) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) {t : ℝ} (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    HasDerivAt (fun r => gradS (heatApply (Heat.kernel n) r f) x)
      (gradS (lapS (heatApply (Heat.kernel n) t f)) x) t := by
  let u := fun r => heatApply (Heat.kernel n) r f
  let W : Amb n × ℝ → ℝ := fun p => u (Real.exp p.2) p.1
  let s := Real.log t
  have hs : Real.exp s = t := Real.exp_log ht
  have hW : ContDiff ℝ ∞ W := by
    apply contDiffOn_univ.mp
    have hP : ContDiff ℝ ∞ (fun p : Amb n × ℝ => (Real.exp p.2,p.1)) :=
      (Real.contDiff_exp.comp contDiff_snd).prodMk contDiff_fst
    exact (roundHeatApply_joint_smooth hn hf.continuous).comp hP.contDiffOn
      (fun p _ => ⟨Real.exp_pos _, mem_univ _⟩)
  let D := fun y => fderiv ℝ (fun r : ℝ => W (y,r)) s 1
  have hD : ContDiff ℝ ∞ D := by
    have hW' : ContDiffOn ℝ (∞+1) (Function.uncurry (fun y r => W (y,r))) (univ ×ˢ univ) :=
      hW.contDiffOn
    have hD' : ContDiff ℝ ∞ (fun p : Amb n × ℝ => fderiv ℝ (fun r => W (p.1,r)) p.2) := by
      apply contDiffOn_univ.mp
      simpa only [Function.uncurry,univ_prod_univ] using hW'.fderiv_right (n := ∞) isOpen_univ
    exact (hD'.comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
  have hDu (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) : D y = (t • lapS (u t)) y := by
    have hh := (Heat.heat_solves hn hf).2.2.2 t ht y hy
    have hd := hh.scomp_of_eq s (Real.hasDerivAt_exp s) hs.symm
    change HasDerivAt (fun r => W (y,r)) (Real.exp s • lapS (u t) y) s at hd
    rw [hs] at hd
    change D y = t • lapS (u t) y
    have hOne := DFunLike.congr_fun hd.hasFDerivAt.fderiv (1 : ℝ)
    simpa only [D,ContinuousLinearMap.toSpanSingleton_apply,one_smul] using hOne
  have hDgrad : gradS D x = t • gradS (lapS (u t)) x :=
    (gradS_eqOn_round hn hD ((contDiff_lapS ((Heat.heat_solves hn hf).2.1 t ht)).const_smul t)
      hDu hx).trans (gradS_const_smul t _ _)
  let Z := fun r => fderiv ℝ (fun y => W (y,r)) x
  have hZ : ContDiff ℝ ∞ Z := contDiff_fderiv_prod_left hW x
  have hZD : HasDerivAt Z (fderiv ℝ D x) s := by
    have hh := ((hZ.differentiable (by simp) s).hasFDerivAt).hasDerivAt
    change HasDerivAt Z (fderiv ℝ (fun r => fderiv ℝ (fun y => W (y,r)) x) s 1) s at hh
    rw [fderiv_fderiv_prod_comm_clm hW x s 1] at hh
    exact hh
  let J := (proj x).comp (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h := J.hasFDerivAt.comp_hasDerivAt s hZD
  change HasDerivAt (fun r => gradS (u (Real.exp r)) x) (gradS D x) s at h
  rw [hDgrad] at h
  have hd := h.scomp_of_eq t (Real.hasDerivAt_log ht.ne') (show s = Real.log t from rfl)
  rw [smul_smul,inv_mul_cancel₀ ht.ne',one_smul] at hd
  have he : (fun r => gradS (u r) x) =ᶠ[𝓝 t] (fun r => gradS (u (Real.exp r)) x) ∘ Real.log := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    change gradS (u r) x = gradS (u (Real.exp (Real.log r))) x
    rw [Real.exp_log hr]
  exact hd.congr_of_eventuallyEq he

theorem gradS_roundHeatApply_derivative (hn : 0 < n) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) {t : ℝ} (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    HasDerivAt (fun r => gradS (heatApply (Heat.kernel n) r f) x)
      (gradS (heatApply (Heat.kernel n) t (lapS f)) x) t := by
  have h := gradS_roundHeatApply_derivative_lap hn hf ht hx
  rw [gradS_eqOn_round hn (contDiff_lapS ((Heat.heat_solves hn hf).2.1 t ht))
    ((Heat.heat_solves hn (contDiff_lapS hf)).2.1 t ht)
    (fun _ hy => lapS_roundHeatApply_eq hn hf ht hy) hx] at h
  exact h

end YauGap.Geometry
