module

public import Gap.Moving.ActualSpatialScale
public import Gap.Geometry.HeatTraceCommutation
public import Gap.Recovery.RoundJointHeat
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric InnerProductSpace
open scoped ContDiff Topology

namespace YauGap.Moving

open YauGap.Geometry YauGap.Recovery

/-- Continuity of the contracted Hessian follows from the spatial jet
continuity, on the same joint time-space domain. -/
theorem round_lap_joint_continuous {n : ℕ} {J : Set ℝ} {H : ℝ → Amb n → ℝ}
    (hH : ContinuousOn (fun r : Amb n × ℝ => fderiv ℝ (gradS (H r.2)) r.1) (univ ×ˢ J)) :
    ContinuousOn (fun r : Amb n × ℝ => lapS (H r.2) r.1) (univ ×ˢ J) := by
  have hP : Continuous (fun x : Amb n => roundLapPost x) := continuous_roundLapPost
  have hc : ContinuousOn (fun r : Amb n × ℝ => roundLapPost r.1) (univ ×ˢ J) :=
    (hP.comp continuous_fst).continuousOn
  change ContinuousOn (fun r : Amb n × ℝ => roundLapPost r.1
    (fderiv ℝ (gradS (H r.2)) r.1)) (univ ×ˢ J)
  exact hc.clm_apply hH

/-- Integrating a continuous compact-time family over a time slab
produces an integrable function on the sphere. -/
theorem round_interval_integrable {n : ℕ} {a t : ℝ} (hat : a ≤ t)
    {F : ℝ → Amb n → ℝ}
    (hF : ContinuousOn (fun r : Amb n × ℝ => F r.2 r.1) (univ ×ˢ Icc a t)) :
    Integrable (fun x => ∫ l in a..t, F l x) (round n) := by
  let S := sphere (0 : Amb n) (Real.sqrt n)
  let J := Icc a t
  let ν := volume.restrict (Ioc a t)
  let : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact measure_Ioc_lt_top⟩
  have hS : ∀ᵐ x ∂round n, x ∈ S := by
    simpa only [S,mem_sphere,dist_zero_right] using round_support n
  have hJ : ∀ᵐ l ∂ν, l ∈ J := (ae_restrict_mem measurableSet_Ioc).mono
    (fun _ hl => Ioc_subset_Icc_self hl)
  have hSupport : ∀ᵐ r ∂(round n).prod ν, r ∈ S ×ˢ J :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (isClosed_sphere.measurableSet.prod measurableSet_Icc)).mpr
      (hS.mono fun x hx => hJ.mono fun l hl => ⟨hx,hl⟩)
  have hI := (hF.mono (prod_mono_left (subset_univ S))).integrableOn_compact
    (μ := (round n).prod ν) ((isCompact_sphere _ _).prod (isCompact_Icc (a := a) (b := t)))
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hSupport] at hI
  simp_rw [intervalIntegral.integral_of_le hat]
  exact hI.integral_prod_left

/-- Compact physical time integration and testing with the actual round
Laplacian. This form avoids requiring a smooth time primitive. -/
theorem round_interval_laplacian_test {n : ℕ} (hn : 0 < n) {a t : ℝ} (hat : a ≤ t)
    {H : ℝ → Amb n → ℝ} (hH : ∀ l ∈ Icc a t, ContDiff ℝ ∞ (H l))
    (hHc : ContinuousOn (fun r : Amb n × ℝ => H r.2 r.1) (univ ×ˢ Icc a t))
    (hΔc : ContinuousOn (fun r : Amb n × ℝ => lapS (H r.2) r.1) (univ ×ˢ Icc a t))
    {ψ : Amb n → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    (∫ x, (∫ l in a..t, H l x)*(-lapS ψ x) ∂round n) =
      ∫ x, (-(∫ l in a..t, lapS (H l) x))*ψ x ∂round n := by
  let μ := round n
  let ν := volume.restrict (Ioc a t)
  let S := sphere (0 : Amb n) (Real.sqrt n)
  let J := Icc a t
  let F := fun r : Amb n × ℝ => H r.2 r.1*(-lapS ψ r.1)
  let G := fun r : Amb n × ℝ => (-lapS (H r.2) r.1)*ψ r.1
  have hS : ∀ᵐ x ∂μ, x ∈ S := by simpa only [S,mem_sphere,dist_zero_right] using round_support n
  have hJ : ∀ᵐ l ∂ν, l ∈ J := (ae_restrict_mem measurableSet_Ioc).mono
    (fun _ hl => Ioc_subset_Icc_self hl)
  have hJm : MeasurableSet J := measurableSet_Icc
  have hSm : MeasurableSet S := isClosed_sphere.measurableSet
  have hSupport : ∀ᵐ r ∂μ.prod ν, r ∈ S ×ˢ J :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hSm.prod hJm)).mpr (hS.mono fun x hx => hJ.mono fun l hl => ⟨hx,hl⟩)
  let : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact measure_Ioc_lt_top⟩
  have hCompact : IsCompact (S ×ˢ J) := (isCompact_sphere _ _).prod isCompact_Icc
  have hReg (f : Amb n × ℝ → ℝ) (hf : ContinuousOn f (S ×ˢ J)) :
      Integrable f (μ.prod ν) := by
    have hi := hf.integrableOn_compact (μ := μ.prod ν) hCompact
    rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hSupport] at hi
    exact hi
  have hFi := hReg F ((hHc.mono (prod_mono_left (subset_univ _))).mul
    (((YauGap.Geometry.contDiff_lapS hψ).continuous.neg.comp continuous_fst).continuousOn))
  have hGi := hReg G ((hΔc.mono (prod_mono_left (subset_univ _))).neg.mul
    ((hψ.continuous.comp continuous_fst).continuousOn))
  have hI (x : Amb n) : (∫ l in a..t, H l x)*(-lapS ψ x) = ∫ l, F (x,l) ∂ν := by
    rw [intervalIntegral.integral_of_le hat,← integral_mul_const]
  have hI₂ (x : Amb n) : (-(∫ l in a..t, lapS (H l) x))*ψ x = ∫ l, G (x,l) ∂ν := by
    rw [intervalIntegral.integral_of_le hat,← integral_neg,← integral_mul_const]
  simp_rw [hI,hI₂]
  rw [integral_integral_swap (f := fun x l => F (x,l)) hFi,
    integral_integral_swap (f := fun x l => G (x,l)) hGi]
  apply integral_congr_ae
  filter_upwards [hJ] with l hl
  change (∫ x, H l x*(-lapS ψ x) ∂round n) = ∫ x, (-lapS (H l) x)*ψ x ∂round n
  simp_rw [mul_neg,neg_mul,integral_neg]
  exact congrArg Neg.neg (round_lap_pair_symm hn (hH l hl) hψ).symm

end YauGap.Moving
