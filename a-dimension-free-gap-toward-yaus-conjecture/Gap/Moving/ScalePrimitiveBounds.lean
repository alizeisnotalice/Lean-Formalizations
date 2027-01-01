module

public import Gap.Moving.ActualTemporalScale
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace YauGap.Moving

/-- A lower log-time speed forces a power upper envelope toward zero. -/
theorem scale_power_upper {v : ℝ → ℝ} {l t a : ℝ} (hl : 0 < l) (hlt : l ≤ t)
    (h : ∀ r ∈ Icc l t, 0 < v r ∧ DifferentiableAt ℝ (fun z => Real.log (v z)) r ∧
      a ≤ r*deriv (fun z => Real.log (v z)) r) :
    v l ≤ v t*(l/t)^a := by
  let F := fun r => Real.log (v r)-a*Real.log r
  have ht := hl.trans_le hlt
  have hF (r : ℝ) (hr : r ∈ Icc l t) :
      HasDerivAt F ((r*deriv (fun z => Real.log (v z)) r-a)/r) r := by
    have hr₀ := hl.trans_le hr.1
    have hDer := ((h r hr).2.1.hasDerivAt).sub ((Real.hasDerivAt_log hr₀.ne').const_mul a)
    convert hDer using 1
    field_simp
  have hFmono : MonotoneOn F (Icc l t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun r hr => (hF r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hF r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    intro r hr
    have hr' := interior_subset hr
    rw [(hF r hr').deriv]
    exact div_nonneg (sub_nonneg.mpr (h r hr').2.2) (hl.trans_le hr'.1).le
  have hM := hFmono (left_mem_Icc.mpr hlt) (right_mem_Icc.mpr hlt) hlt
  have hL := (h l (left_mem_Icc.mpr hlt)).1
  have hT := (h t (right_mem_Icc.mpr hlt)).1
  have he : Real.log (v l) ≤ Real.log (v t) + a*Real.log (l/t) := by
    dsimp [F] at hM
    rw [Real.log_div hl.ne' ht.ne']
    linarith only [hM]
  have he' := Real.exp_le_exp.mpr he
  rw [Real.exp_log hL,Real.exp_add,Real.exp_log hT,mul_comm a,← Real.rpow_def_of_pos (div_pos hl ht)] at he'
  exact he'

theorem scale_power_lower {v : ℝ → ℝ} {l t a : ℝ} (hl : 0 < l) (hlt : l ≤ t)
    (h : ∀ r ∈ Icc l t, 0 < v r ∧ DifferentiableAt ℝ (fun z => Real.log (v z)) r ∧
      r*deriv (fun z => Real.log (v z)) r ≤ a) :
    v t*(l/t)^a ≤ v l := by
  let F := fun r => a*Real.log r-Real.log (v r)
  have ht := hl.trans_le hlt
  have hF (r : ℝ) (hr : r ∈ Icc l t) :
      HasDerivAt F ((a-r*deriv (fun z => Real.log (v z)) r)/r) r := by
    have hr₀ := hl.trans_le hr.1
    have hDer := ((Real.hasDerivAt_log hr₀.ne').const_mul a).sub ((h r hr).2.1.hasDerivAt)
    convert hDer using 1
    field_simp
  have hFmono : MonotoneOn F (Icc l t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun r hr => (hF r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hF r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    intro r hr
    have hr' := interior_subset hr
    rw [(hF r hr').deriv]
    exact div_nonneg (sub_nonneg.mpr (h r hr').2.2) (hl.trans_le hr'.1).le
  have hM := hFmono (left_mem_Icc.mpr hlt) (right_mem_Icc.mpr hlt) hlt
  have hL := (h l (left_mem_Icc.mpr hlt)).1
  have hT := (h t (right_mem_Icc.mpr hlt)).1
  have he : Real.log (v t) + a*Real.log (l/t) ≤ Real.log (v l) := by
    dsimp [F] at hM
    rw [Real.log_div hl.ne' ht.ne']
    linarith only [hM]
  have he' := Real.exp_le_exp.mpr he
  rw [Real.exp_log hL,Real.exp_add,Real.exp_log hT,mul_comm a,← Real.rpow_def_of_pos (div_pos hl ht)] at he'
  exact he'

private theorem integrating_power_envelope {t a V : ℝ} (ht : 0 < t) (ha : 0 < a) :
    IntegrableOn (fun l => V*(l/t)^a/l) (Ioo 0 t) ∧
      (∫ l in Ioo 0 t, V*(l/t)^a/l) = V/a := by
  let C := V/t^a
  have hC (l : ℝ) (hl : l ∈ Ioo 0 t) : V*(l/t)^a/l = C*l^(a-1) := by
    rw [Real.div_rpow hl.1.le ht.le, Real.rpow_sub_one hl.1.ne']
    dsimp [C]
    ring
  have hi : IntervalIntegrable (fun l => l^(a-1 : ℝ)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith only [ha])
  have hi' : IntegrableOn (fun l => l^(a-1 : ℝ)) (Ioo 0 t) := hi.1.mono_set Ioo_subset_Ioc_self
  have hIi : IntegrableOn (fun l => C*l^(a-1 : ℝ)) (Ioo 0 t) := hi'.const_mul C
  refine ⟨hIi.congr_fun (fun l hl => (hC l hl).symm) measurableSet_Ioo,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hC,integral_const_mul,restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le ht.le, integral_rpow (Or.inl (by linarith only [ha]))]
  rw [show a-1+1=a by ring, Real.zero_rpow ha.ne',sub_zero]
  dsimp [C]
  field_simp [(Real.rpow_pos_of_pos ht a).ne',ha.ne']

theorem scale_primitive_comparison {v : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (h : ∀ r ∈ Ioc 0 t, 0 < v r ∧ DifferentiableAt ℝ (fun z => Real.log (v z)) r ∧
      (1/4 ≤ r*deriv (fun z => Real.log (v z)) r ∧ r*deriv (fun z => Real.log (v z)) r ≤ 96)) :
    IntegrableOn (fun l => v l/l) (Ioo 0 t) ∧
      v t/96 ≤ (∫ l in Ioo 0 t, v l/l) ∧ (∫ l in Ioo 0 t, v l/l) ≤ 4*v t := by
  have hpos := (h t ⟨ht,le_rfl⟩).1
  have hU (l : ℝ) (hl : l ∈ Ioo 0 t) : v l ≤ v t*(l/t)^(1/4 : ℝ) :=
    scale_power_upper hl.1 hl.2.le fun r hr => by
      have h' := h r ⟨hl.1.trans_le hr.1,hr.2⟩
      exact ⟨h'.1,h'.2.1,h'.2.2.1⟩
  have hL (l : ℝ) (hl : l ∈ Ioo 0 t) : v t*(l/t)^(96 : ℝ) ≤ v l :=
    scale_power_lower hl.1 hl.2.le fun r hr => by
      have h' := h r ⟨hl.1.trans_le hr.1,hr.2⟩
      exact ⟨h'.1,h'.2.1,h'.2.2.2⟩
  have hVU : ContinuousOn v (Ioo 0 t) := by
    intro l hl
    have hc : ContinuousWithinAt (Real.exp ∘ fun z => Real.log (v z)) (Ioo 0 t) l :=
      (Real.continuous_exp.continuousAt.comp (h l ⟨hl.1,hl.2.le⟩).2.1.continuousAt).continuousWithinAt
    have heq : EqOn v (Real.exp ∘ fun z => Real.log (v z)) (Ioo 0 t) :=
      fun r hr => (Real.exp_log (h r ⟨hr.1,hr.2.le⟩).1).symm
    exact hc.congr_of_mem heq hl
  have hVc := hVU.div continuousOn_id (fun l hl => hl.1.ne')
  have hA := integrating_power_envelope (V := v t) ht (by norm_num : (0 : ℝ) < 1/4)
  have hB := integrating_power_envelope (V := v t) ht (by norm_num : (0 : ℝ) < 96)
  have hi : IntegrableOn (fun l => v l/l) (Ioo 0 t) := by
    apply hA.1.mono' (hVc.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    change ‖v l/l‖ ≤ v t*(l/t)^(1/4 : ℝ)/l
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (h l ⟨hl.1,hl.2.le⟩).1.le hl.1.le)]
    exact div_le_div_of_nonneg_right (hU l hl) hl.1.le
  have hu := setIntegral_mono_on hi hA.1 measurableSet_Ioo
    (fun l hl => div_le_div_of_nonneg_right (hU l hl) hl.1.le)
  have hl := setIntegral_mono_on hB.1 hi measurableSet_Ioo
    (fun l hl => div_le_div_of_nonneg_right (hL l hl) hl.1.le)
  rw [hA.2] at hu
  rw [hB.2] at hl
  exact ⟨hi,hl,by linarith only [hu]⟩

end YauGap.Moving
