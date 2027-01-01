module

public import Gap.Angular.LocalHeatTimePairing

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ}

theorem scalarRotationHeat_timeSpace_continuous (hn : 0 < n)
    {f : Amb n → ℝ} (hf : Continuous f) :
    Continuous (fun p : ℝ × Amb n ↦ scalarRotationHeat hn (Real.toNNReal p.1) f p.2) := by
  let a : Amb n × TensorRotationGroup n → Amb n := fun p ↦ (p.2 : End n) p.1
  have ha : Continuous a :=
    (continuous_subtypeVal.comp continuous_snd).clm_apply continuous_fst
  exact rotation_integral_joint_continuous hn (hf.comp ha)

theorem local_scalarHeat_joint_laplacian (hn : 0 < n)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (fun p : ℝ × Amb n ↦ lapS (scalarRotationHeat hn (Real.toNNReal p.1) f) p.2) := by
  simp_rw [lapS_rotationHeat hn _ hf]
  exact scalarRotationHeat_timeSpace_continuous hn (contDiff_lapS hf).continuous

theorem scalar_rotation_heat_linearFTC (hn : 0 < n) {f g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : Continuous g) {t : ℝ} (ht : 0 ≤ t) :
    let H r := scalarRotationHeat hn (Real.toNNReal r) f
    (∫ x,g x*H t x ∂round n)-(∫ x,g x*f x ∂round n) =
      ∫ r in 0..t, ∫ x,g x*lapS (H r) x ∂round n := by
  let H r := scalarRotationHeat hn (Real.toNNReal r) f
  let d (p : Amb n × ℝ) := g p.1*lapS (H p.2) p.1
  let C : ℝ × Amb n → ℝ := fun p ↦ lapS (H p.1) p.2
  let Cs : Amb n × ℝ → ℝ := C ∘ Prod.swap
  have hC : Continuous C := local_scalarHeat_joint_laplacian hn hf
  have hCs : Continuous Cs := hC.comp (continuous_swap : Continuous (Prod.swap : Amb n × ℝ → ℝ × Amb n))
  let gs : Amb n × ℝ → ℝ := g ∘ Prod.fst
  have hg' : Continuous gs := hg.comp continuous_fst
  have hD : Continuous d := hg'.mul hCs
  let hVol := isotropic_round_stress hn
  have hIt : Integrable (fun x ↦ g x*H t x) (round n) :=
    hVol.integrable (hg.mul (scalarRotationHeat_contDiff hn _ hf).continuous)
  have hI₀ : Integrable (fun x ↦ g x*f x) (round n) := hVol.integrable (hg.mul hf.continuous)
  have hPt (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      g x*H t x-g x*f x = ∫ r in 0..t, d (x,r) := by
    have hQ : Continuous (fun r : ℝ ↦ g x*H r x) := continuous_const.mul
      ((scalarRotationHeat_timeSpace_continuous hn hf.continuous).comp
        (continuous_id.prodMk continuous_const))
    have hDx : Continuous (fun r ↦ d (x,r)) := hD.comp (continuous_const.prodMk continuous_id)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hQ.continuousOn
      (fun r hr ↦ ((scalarRotationHeat_derivative hn hf hx hr.1).const_mul (g x)).hasDerivWithinAt)
      (hDx.intervalIntegrable 0 t)
    have hZ : H 0 x = f x := by simp [H,scalarRotationHeat,tensorHeatLaw_zero,integral_dirac]
    simpa only [hZ] using hFTC.symm
  exact local_integrate_round_pointwise_time ht hIt hI₀ hD hPt

end YauGap.Geometry
