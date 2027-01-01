module

public import Gap.Moving.RoundChain
public import Gap.Recovery.RoundKernelDifferentiation
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Moving

open YauGap.Geometry YauGap.Recovery

/-- Move the round gradient through a compact heat-time integration. -/
theorem roundGrad_time_integral {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → Amb n → ℝ}
    (hg : ∀ r ∈ Icc a b, Differentiable ℝ (g r))
    (h₀ : ContinuousOn (fun p : Amb n × ℝ => g p.2 p.1) (univ ×ˢ Icc a b))
    (h₁ : ContinuousOn (fun p : Amb n × ℝ => fderiv ℝ (g p.2) p.1) (univ ×ˢ Icc a b))
    (x : Amb n) : gradS (fun y => ∫ r in a..b, g r y) x = ∫ r in a..b, gradS (g r) x := by
  have hI : volume (Ioc a b) ≠ ⊤ := measure_Ioc_lt_top.ne
  have hd := hasFDerivAt_integral_of_continuousOn_fderiv
    (F := fun (y : Amb n) (l : ℝ) => g l y) (x₀ := x) univ_mem isCompact_Icc
    measurableSet_Ioc hI Ioc_subset_Icc_self h₀ (fun l hl => (hg l hl).differentiableOn) h₁
  let L : (Amb n →L[ℝ] ℝ) →L[ℝ] Amb n :=
    (proj x).comp (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  simp only [intervalIntegral.integral_of_le hab]
  unfold gradS gradient
  rw [hd.fderiv]
  change L (∫ l in Ioc a b, fderiv ℝ (g l) x) = ∫ l in Ioc a b, L (fderiv ℝ (g l) x)
  have h₁x : ContinuousOn (fun l => fderiv ℝ (g l) x) (Icc a b) :=
    h₁.comp (continuous_const.prodMk continuous_id).continuousOn (fun l hl => ⟨mem_univ _,hl⟩)
  have hInt : IntegrableOn (fun l => fderiv ℝ (g l) x) (Ioc a b) :=
    h₁x.integrableOn_of_subset_isCompact isCompact_Icc
      measurableSet_Ioc Ioc_subset_Icc_self hI
  exact (L.integral_comp_comm hInt).symm

/-- Move the round Laplacian through the same compact heat-time integration. -/
theorem roundLap_time_integral {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → Amb n → ℝ}
    (hg : ∀ r ∈ Icc a b, ContDiff ℝ ∞ (g r))
    (h₀ : ContinuousOn (fun p : Amb n × ℝ => g p.2 p.1) (univ ×ˢ Icc a b))
    (h₁ : ContinuousOn (fun p : Amb n × ℝ => fderiv ℝ (g p.2) p.1) (univ ×ˢ Icc a b))
    (h₂ : ContinuousOn (fun p : Amb n × ℝ => fderiv ℝ (gradS (g p.2)) p.1) (univ ×ˢ Icc a b))
    (x : Amb n) : lapS (fun y => ∫ r in a..b, g r y) x = ∫ r in a..b, lapS (g r) x := by
  let L := (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv
  have hG : ContinuousOn (fun p : Amb n × ℝ => gradS (g p.2) p.1) (univ ×ˢ Icc a b) :=
    (contDiff_roundProj.continuous.comp_continuousOn continuousOn_fst).clm_apply
      (L.continuous.comp_continuousOn h₁)
  have hI : volume (Ioc a b) ≠ ⊤ := measure_Ioc_lt_top.ne
  have hd := hasFDerivAt_integral_of_continuousOn_fderiv
    (F := fun (y : Amb n) (l : ℝ) => gradS (g l) y) (x₀ := x) univ_mem isCompact_Icc
    measurableSet_Ioc hI Ioc_subset_Icc_self hG
      (fun r hr => ((contDiff_roundGrad (hg r hr)).differentiable (by simp)).differentiableOn) h₂
  have hgrad := funext (roundGrad_time_integral hab
    (fun l hl => (hg l hl).differentiable (by simp)) h₀ h₁)
  change roundLapPost x (fderiv ℝ (gradS (fun y => ∫ l in a..b, g l y)) x) =
    ∫ l in a..b, roundLapPost x (fderiv ℝ (gradS (g l)) x)
  rw [hgrad]
  simp only [intervalIntegral.integral_of_le hab]
  rw [hd.fderiv]
  have h₂x : ContinuousOn (fun l => fderiv ℝ (gradS (g l)) x) (Icc a b) :=
    h₂.comp (continuous_const.prodMk continuous_id).continuousOn (fun l hl => ⟨mem_univ _,hl⟩)
  have hInt : IntegrableOn (fun l => fderiv ℝ (gradS (g l)) x) (Ioc a b) :=
    h₂x.integrableOn_of_subset_isCompact isCompact_Icc
      measurableSet_Ioc Ioc_subset_Icc_self hI
  exact ((roundLapPost x).integral_comp_comm hInt).symm

/-- Combine the spatial averaging rule with a scalar multiplier and a
spatially constant tail. -/
theorem round_time_integral_affine {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → Amb n → ℝ}
    (hg : ∀ r ∈ Icc a b, ContDiff ℝ ∞ (g r))
    (h₀ : ContinuousOn (fun p : Amb n × ℝ => g p.2 p.1) (univ ×ˢ Icc a b))
    (h₁ : ContinuousOn (fun p : Amb n × ℝ => fderiv ℝ (g p.2) p.1) (univ ×ˢ Icc a b))
    (h₂ : ContinuousOn (fun p : Amb n × ℝ => fderiv ℝ (gradS (g p.2)) p.1) (univ ×ˢ Icc a b))
    (α β : ℝ) (x : Amb n) :
    let F := fun y => α*((∫ r in a..b, g r y)+β)
    gradS F x = α • (∫ r in a..b, gradS (g r) x) ∧
    lapS F x = α * (∫ r in a..b, lapS (g r) x) ∧
      Differentiable ℝ F ∧ DifferentiableAt ℝ (gradS F) x := by
  let f := fun y => ∫ r in a..b, g r y
  let F := fun y => α*(f y+β)
  let L := (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv
  have hG : ContinuousOn (fun p : Amb n × ℝ => gradS (g p.2) p.1) (univ ×ˢ Icc a b) :=
    (contDiff_roundProj.continuous.comp_continuousOn continuousOn_fst).clm_apply
      (L.continuous.comp_continuousOn h₁)
  have hI : volume (Ioc a b) ≠ ⊤ := measure_Ioc_lt_top.ne
  have hDf (z : Amb n) : DifferentiableAt ℝ f z := by
    rw [show f = (fun y => ∫ l in Ioc a b, g l y) from funext fun y => intervalIntegral.integral_of_le hab]
    exact (hasFDerivAt_integral_of_continuousOn_fderiv
      (F := fun (y : Amb n) (l : ℝ) => g l y) (x₀ := z) univ_mem isCompact_Icc
      measurableSet_Ioc hI Ioc_subset_Icc_self h₀
      (fun l hl => ((hg l hl).differentiable (by simp)).differentiableOn) h₁).differentiableAt
  have hDg : DifferentiableAt ℝ (gradS f) x := by
    rw [funext (roundGrad_time_integral hab (fun l hl => (hg l hl).differentiable (by simp)) h₀ h₁)]
    simp only [intervalIntegral.integral_of_le hab]
    exact (hasFDerivAt_integral_of_continuousOn_fderiv
      (F := fun (y : Amb n) (l : ℝ) => gradS (g l) y) (x₀ := x) univ_mem isCompact_Icc
      measurableSet_Ioc hI Ioc_subset_Icc_self hG
      (fun l hl => ((contDiff_roundGrad (hg l hl)).differentiable (by simp)).differentiableOn) h₂).differentiableAt
  have hGrad : gradS F = α • gradS f := by
    funext z
    unfold gradS gradient
    change proj z (L (fderiv ℝ F z)) = α • proj z (L (fderiv ℝ f z))
    have hd := ((hDf z).hasFDerivAt.add_const β).const_smul α
    change HasFDerivAt F _ z at hd
    rw [hd.fderiv,map_smul,map_smul]
  constructor
  · rw [show gradS (fun y => α*((∫ r in a..b, g r y)+β)) = gradS F from rfl,
      hGrad,Pi.smul_apply,roundGrad_time_integral hab (fun l hl => (hg l hl).differentiable (by simp)) h₀ h₁]
  · refine ⟨?_,?_,?_⟩
    · change lapS F x = _
      have hLap : lapS F x = α * lapS f x := by
        change roundLapPost x (fderiv ℝ (gradS F) x) = α * roundLapPost x (fderiv ℝ (gradS f) x)
        rw [hGrad,fderiv_const_smul hDg,map_smul,smul_eq_mul]
      rw [hLap,roundLap_time_integral hab hg h₀ h₁ h₂]
    · intro y
      exact (((hDf y).hasFDerivAt.add_const β).const_smul α).differentiableAt
    · change DifferentiableAt ℝ (gradS F) x
      rw [hGrad]
      exact hDg.const_smul α

end YauGap.Moving
