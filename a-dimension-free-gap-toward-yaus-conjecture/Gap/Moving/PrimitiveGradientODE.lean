module

public import Gap.Moving.HeatErrorMoments
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace YauGap.Moving

/-- Integrate the time equation of the moving gradient from its true
zero-time boundary. -/
theorem primitive_gradient_ode {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {t C : ℝ} (ht : 0 < t) {G H : ℝ → V}
    (hB : IntegrableOn (fun l => l⁻¹ • G l) (Ioo 0 t))
    (hH : IntegrableOn H (Ioo 0 t))
    (hD : ∀ l ∈ Ioo 0 t, HasDerivAt G ((96/l) • (G l-l • H l)) l)
    (hC : ∀ l ∈ Ioc 0 t, ‖G l‖ ≤ C*Real.sqrt l)
    (hEnd : ContinuousWithinAt G (Ioc 0 t) t) :
    (∫ l in Ioo 0 t, l⁻¹ • G l) = (∫ l in Ioo 0 t, H l)+(1/96:ℝ) • G t := by
  let F := fun l : ℝ => if l = 0 then 0 else (1/96:ℝ) • G l
  let B := fun l : ℝ => l⁻¹ • G l
  let I := Icc 0 t
  have hDer (l : ℝ) (hl : l ∈ Ioo 0 t) : HasDerivAt F (B l-H l) l := by
    have h := (hD l hl).const_smul (1/96:ℝ)
    have he : F =ᶠ[𝓝 l] fun r => (1/96:ℝ) • G r := by
      filter_upwards [lt_mem_nhds hl.1] with r hr
      exact ite_eq_right hr.ne'
    have hh := h.congr_of_eventuallyEq he
    rw [smul_smul,show (1/96:ℝ)*(96/l)=l⁻¹ by ring,smul_sub,smul_smul,inv_mul_cancel₀ hl.1.ne',one_smul] at hh
    exact hh
  have hAtZero : F 0 = 0 := ite_eq_left rfl
  have hAtT : F t = (1/96:ℝ) • G t := ite_eq_right ht.ne'
  have hF : ContinuousOn F I := by
    intro l hl
    rcases eq_or_lt_of_le hl.1 with h₀|h₀
    · subst l
      rw [ContinuousWithinAt,hAtZero,tendsto_iff_dist_tendsto_zero]
      simp_rw [dist_zero_right]
      have hR : Tendsto (fun l : ℝ => (C/96)*Real.sqrt l) (𝓝[I] 0) (𝓝 0) := by
        have hh : Continuous (fun l : ℝ => (C/96) * Real.sqrt l) := by fun_prop
        have hcont := hh.continuousAt.continuousWithinAt (s := I) (x := 0)
        simpa only [Real.sqrt_zero,mul_zero] using hcont.tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR
        (Eventually.of_forall fun _ => norm_nonneg _) ?_
      filter_upwards [self_mem_nhdsWithin (s := I) (a := (0:ℝ))] with r hr
      rcases eq_or_lt_of_le hr.1 with he|he
      · rw [← he,hAtZero,norm_zero,Real.sqrt_zero,mul_zero]
      · rw [show F r = (1/96:ℝ) • G r from ite_eq_right he.ne',norm_smul,
          Real.norm_of_nonneg (by norm_num : 0 ≤ (1/96:ℝ))]
        exact (mul_le_mul_of_nonneg_left (hC r ⟨he,hr.2⟩) (by norm_num)).trans_eq (by ring)
    · rcases lt_or_eq_of_le hl.2 with hl'|he
      · exact (hDer l ⟨h₀,hl'⟩).continuousAt.continuousWithinAt
      · subst l
        have hNear : F =ᶠ[𝓝[Ioc 0 t] t] fun l => (1/96:ℝ) • G l := by
          filter_upwards [self_mem_nhdsWithin (s := Ioc (0:ℝ) t) (a := t)] with r hr
          exact ite_eq_right hr.1.ne'
        have hc : ContinuousWithinAt F (Ioc 0 t) t := by
          unfold ContinuousWithinAt
          rw [hAtT]
          exact (continuousWithinAt_const.smul hEnd).tendsto.congr' hNear.symm
        have hSet : 𝓝[I] t ≤ 𝓝[Ioc 0 t] t := by
          apply le_inf nhdsWithin_le_nhds
          apply le_principal_iff.mpr
          filter_upwards [self_mem_nhdsWithin (s := I) (a := t),
            nhdsWithin_le_nhds (lt_mem_nhds ht : Ioi (0:ℝ) ∈ 𝓝 t)] with y hI hY
          exact ⟨hY,hI.2⟩
        exact hc.tendsto.mono_left hSet
  have hI : IntervalIntegrable (fun l => B l-H l) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    unfold IntegrableOn
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact hB.sub hH
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hF hDer hI
  rw [intervalIntegral.integral_of_le ht.le,← restrict_Ioo_eq_restrict_Ioc,integral_sub hB hH,
    hAtT,hAtZero,sub_zero] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

end YauGap.Moving
