module

public import Gap.Geometry.CommonPrimitivePareto
public import Gap.Geometry.CommonCutoffEnergyIdentity
public import Gap.Endpoint.CommonScaleVolumeDensity

@[expose] public noncomputable section

open Filter MeasureTheory Set YauGap.Moving YauGap.Endpoint
open scoped ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem common_early_obstacle_mass_budget (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t C : ℝ} (ht : 0 < t) (hC : 0 < C) (ht₁ : t ≤ 1) (htU : 2*t ≤ Q.U)
    (hCut : 4*cutoffTime t ≤ Q.U) (htSmall : C*(2^52 : ℝ)*t^48 ≤ 1)
    (hSmall : C*(2^196 : ℝ)*t^36 ≤ 1) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hv : Q.scale t x ≤ C*s) :
    (∫⁻ l in Ioo 0 (cutoffTime t), ENNReal.ofReal
      (timeKernel t l*stressHeatApply (weighted ρ) Q.weight l x)) ≤
      ENNReal.ofReal (4*Q.scale t x) := by
  let I := Ioo (0:ℝ) (cutoffTime t)
  let F := (Iio (cutoffTime t)).indicator (fun l => ENNReal.ofReal (Q.density l x))
  have hF : Measurable F := ((Q.density_measurable_bounded hs hx).1.ennreal_ofReal).indicator measurableSet_Iio
  have hK (l : ℝ) (hl : 0 < l) : 0 ≤ timeKernel t l := by
    unfold timeKernel
    positivity
  have hP := actual_common_early_density_pareto Q hs ht hC htU hCut htSmall hSmall hx hv
  have he (z : ℝ) : (∫⁻ l in Ioo 0 (min (z*t) (cutoffTime t)), ENNReal.ofReal (Q.density l x)) =
      ∫⁻ l in Ioo 0 (z*t),F l := by
    have hI : Iio (cutoffTime t) ∩ Ioo 0 (z*t) = Ioo 0 (min (z*t) (cutoffTime t)) := by
      ext l
      simp only [mem_inter_iff,mem_Iio,mem_Ioo,lt_min_iff]
      tauto
    rw [show F = (Iio (cutoffTime t)).indicator (fun l => ENNReal.ofReal (Q.density l x)) from rfl,
      lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,hI]
  simp_rw [he] at hP
  rw [movingPareto_primitive ht hF] at hP
  have hW := commonWeight_integrable Q hs.le
  have hLt : t ≤ cutoffTime t :=
    (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num : (11/12:ℝ) ≤ 1)).trans_eq'
      (Real.rpow_one _)
  have hL₂ : cutoffTime t ≤ 2*cutoffTime t := by
    have hl := ht.trans_le hLt
    linarith only [hl]
  have hlin := (actual_common_central_early_linear Q hs ht hC htU hCut htSmall hSmall
    hx hv t ⟨ht,hLt.trans hL₂⟩).1
  have hPrim := (actual_common_primitive_bounds Q hs ht htU hx).2.2 hlin
  have hBound : (∫⁻ l in I, ENNReal.ofReal
      (timeKernel t l*stressHeatApply (weighted ρ) Q.weight l x)) ≤
      ∫⁻ l in I,ENNReal.ofReal (timeKernel t l)*F l := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := I) measurableSet_Ioo] with l hl
    have hLU : l ≤ Q.U := by linarith only [hl.2,hLt,ht,hCut]
    obtain ⟨hi,h₀,_⟩ := Q.correction_integral_bound (show l ∈ Ioc 0 Q.U from ⟨hl.1,hLU⟩)
    have hH : stressHeatApply (weighted ρ) Q.weight l x ≤ Q.density l x := by
      rw [Q.density_eq_stressHeat hs.le ⟨hl.1,hLU⟩]
      exact stressHeatApply_mono hn hl.1 hx pair.2.2.1.2.1 hW (hW.add hi)
        (h₀.mono fun y hy => le_add_of_nonneg_right hy)
    rw [show F l = ENNReal.ofReal (Q.density l x) from indicator_of_mem hl.2 _,
      ← ENNReal.ofReal_mul (hK l hl.1)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hH (hK l hl.1))
  exact hBound.trans ((lintegral_mono_set Ioo_subset_Ioi_self).trans
    (hP.trans (ENNReal.ofReal_le_ofReal hPrim)))

end YauGap.Geometry
