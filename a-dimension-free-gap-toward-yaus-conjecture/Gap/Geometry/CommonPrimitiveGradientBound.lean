module

public import Gap.Geometry.CommonPrimitiveInitial
public import Gap.Angular.CommonPrimitiveBorel

/-! # A fixed-input bound for the true cumulative derivative -/

@[expose] public noncomputable section

open Filter MeasureTheory Set YauGap.Moving YauGap.Endpoint

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1200000 in
theorem actual_common_primitive_gradient_initial_bound (S : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {T : ℝ} (hT : 0 < T) (hTU : 2*T ≤ S.U) :
    ∃ L ≥ 0, ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n →
      IntegrableOn (fun r => r⁻¹ • gradS (S.scale r) x) (Ioo 0 t) ∧ ‖scalePrimitiveGradient S.scale t x‖ ≤ L := by
  obtain ⟨K,hK,hLin⟩ := actual_common_scale_initial_linear S hs
  let P (r : ℝ) := (68*K)*r^(-(1/2 : ℝ))
  have hP : IntegrableOn P (Ioo 0 T) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hT).mpr (by norm_num)).const_mul _
  have hPn (r : ℝ) (hr : r ∈ Ioo (0:ℝ) T) : 0 ≤ P r :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hr.1.le _)
  refine ⟨∫ r in Ioo 0 T,P r,setIntegral_nonneg measurableSet_Ioo hPn,?_⟩
  intro t ht x hx
  have hSub : Ioo (0:ℝ) t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  have hPt := hP.mono_set hSub
  let G (r : ℝ) := r⁻¹ • gradS (S.scale r) x
  have hG (r : ℝ) (hr : r ∈ Ioo (0:ℝ) t) : ‖G r‖ ≤ P r := by
    have hr2 := hSub hr
    have hrU : 2*r ≤ S.U := (mul_le_mul_of_nonneg_left hr2.2.le (by norm_num : (0:ℝ) ≤ 2)).trans hTU
    have hv : 0 < S.scale r x := (S.temporal hs hx hr.1 hrU).1
    have hR : r ≤ S.U := by linarith only [hr.1,hrU]
    have hD := (S.spatial hs hr.1 hR hx).1
    have hsr := Real.sqrt_pos.mpr hr.1
    have he : ‖gradS (S.scale r) x‖ ≤ 68*(S.scale r x)/Real.sqrt r := by
      apply (le_div_iff₀ hsr).2
      have hsq : (‖gradS (S.scale r) x‖*Real.sqrt r)^2 ≤ (68*(S.scale r x))^2 := by
        rw [mul_pow,Real.sq_sqrt hr.1.le,mul_comm (‖gradS (S.scale r) x‖^2)]
        nlinarith only [hD,sq_nonneg (S.scale r x)]
      exact le_of_sq_le_sq hsq (by positivity)
    unfold G
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.1.le)]
    have h₁ := mul_le_mul_of_nonneg_left (he.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hLin r hr.1 x hx) (by norm_num)) hsr.le)) (inv_nonneg.mpr hr.1.le)
    refine h₁.trans_eq ?_
    dsimp [P]
    rw [Real.rpow_neg hr.1.le,← Real.sqrt_eq_rpow]
    field_simp [hr.1.ne',hsr.ne']
  have hAe : ∀ᵐ r ∂volume.restrict (Ioo (0:ℝ) t), ‖G r‖ ≤ P r :=
    (ae_restrict_mem measurableSet_Ioo).mono hG
  have hGl : Measurable (fun l : ℝ => if l ∈ Ioc 0 S.U then gradS (S.scale l) x else 0) :=
    (common_scale_gradient_borel S hs).comp (measurable_id.prodMk measurable_const)
  have hGA : AEStronglyMeasurable G (volume.restrict (Ioo 0 t)) := by
    apply (measurable_id.inv.smul hGl).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with l hl
    have hU : l ≤ S.U := by linarith only [(hSub hl).2,(hSub hl).1,hTU]
    change l⁻¹ • (if l ∈ Ioc 0 S.U then gradS (S.scale l) x else 0) = G l
    simp only [G,ite_eq_left (show l ∈ Ioc 0 S.U from ⟨hl.1,hU⟩)]
  refine ⟨hPt.mono' hGA hAe,?_⟩
  change ‖∫ r in Ioo (0:ℝ) t,G r‖ ≤ _
  exact (norm_integral_le_of_norm_le hPt hAe).trans (setIntegral_mono_set hP
    ((ae_restrict_mem measurableSet_Ioo).mono hPn) (Filter.Eventually.of_forall hSub))

end YauGap.Geometry
