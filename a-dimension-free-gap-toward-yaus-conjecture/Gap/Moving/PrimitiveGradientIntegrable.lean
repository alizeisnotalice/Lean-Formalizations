module

public import Gap.Moving.StressHeatPointBounds

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace
open scoped Topology InnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry

/-- Justification of the true Bochner gradient integral down to zero
for a bounded nonnegative source. -/
theorem stressHeatPrimitive_gradient_integrable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {F : Amb n → ℝ} (hFi : Integrable F (weighted ρ)) (hF : MemLp F 2 (weighted ρ))
    {M : ℝ} (hM : 0 ≤ M) (hF₀ : 0 ≤ᵐ[weighted ρ] F) (hF₁ : ∀ᵐ y ∂weighted ρ, F y ≤ M)
    {t L : ℝ} (ht : 0 < t) (hL : 0 < L) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let τ := weighted ρ
    IntegrableOn (fun l => timeKernel t l • gradS (stressHeatApply τ F l) x) (Ioo 0 L) := by
  let τ := weighted ρ
  let J := Ioo (0:ℝ) L
  let H := stressHeatApply τ F
  let f := hF.toLp F
  let Z := fun l => gradS (H l) x
  let C := M*p.upper
  have hC : 0 ≤ C := mul_nonneg hM ((p.lower_pos.le.trans (p.lower_le x hx)).trans (p.le_upper x hx))
  have he (l : ℝ) : stressHeatApply τ (f : Amb n → ℝ) l = H l := by
    funext y
    exact integral_congr_ae (hF.coeFn_toLp.mono (fun z hz => congrArg (kernel n l y z * ·) hz))
  have hCont (a : ℝ) (ha : 0 < a) : ContinuousOn Z (Icc a L) := by
    have hh := (moving_heat_spatial_jets hn pair ha (continuousOn_const (c := f) (s := Icc a L))).2.1
    change ContinuousOn (fun r : Amb n × ℝ => fderiv ℝ (stressHeatApply τ (f : Amb n → ℝ) r.2) r.1)
      (univ ×ˢ Icc a L) at hh
    simp_rw [he] at hh
    let P := (proj x).comp ((toDual ℝ (Amb n)).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    change ContinuousOn (P ∘ (fun l => fderiv ℝ (H l) x)) (Icc a L)
    have h : ContinuousOn ((fun r : Amb n × ℝ => fderiv ℝ (H r.2) r.1) ∘ (fun l : ℝ => (x,l))) (Icc a L) :=
      hh.comp (continuous_const.prodMk continuous_id).continuousOn (fun l hl => ⟨mem_univ _,hl⟩)
    exact P.continuous.comp_continuousOn h
  have hZ : ContinuousOn Z J := by
    intro l hl
    exact ((hCont (l/2) (half_pos hl.1) l ⟨(half_lt_self hl.1).le,hl.2.le⟩).continuousAt
      (Icc_mem_nhds (half_lt_self hl.1) hl.2)).continuousWithinAt
  have hK : Measurable (timeKernel t) := by unfold timeKernel; fun_prop
  have hZk : AEStronglyMeasurable (fun l => timeKernel t l • Z l) (volume.restrict J) :=
    hK.aestronglyMeasurable.smul (hZ.aestronglyMeasurable measurableSet_Ioo)
  have hI : IntegrableOn (fun l => C*l^(-(1/2:ℝ))) J :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hL).mpr (by norm_num)).const_mul _
  refine hI.mono' hZk ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo] with l hl
  have hB := (stressHeatApply_bounded_positive hn p pair hFi hM hF₀ hF₁ hl.1 hx).2.2
  have hk : timeKernel t l ∈ Icc (0:ℝ) 1 := by
    unfold timeKernel
    exact ⟨le_min zero_le_one (pow_nonneg (div_nonneg ht.le hl.1.le) _),min_le_left _ _⟩
  change ‖timeKernel t l • Z l‖ ≤ C*l^(-(1/2:ℝ))
  rw [norm_smul,Real.norm_of_nonneg hk.1]
  refine (mul_le_of_le_one_left (norm_nonneg _) hk.2).trans (hB.trans_eq ?_)
  rw [Real.rpow_neg hl.1.le,← Real.sqrt_eq_rpow]
  rfl

end YauGap.Moving
