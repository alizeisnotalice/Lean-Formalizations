module

public import Gap.Geometry.CommonTimeSquareIntegral
public import Gap.Angular.ActualCommonCentralMultiplier

/-! # Integrate from the actual zero lower boundary in logarithmic time -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Moving YauGap.Endpoint YauGap.Selection
open scoped ContDiff Topology TensorProduct InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

theorem integral_Iic_of_zero_before {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hzero : ∀ r ≤ a, F r = 0) (hI : IntervalIntegrable F volume a b) :
    IntegrableOn F (Iic b) ∧ (∫ r in Iic b,F r) = ∫ r in a..b,F r := by
  have hZ : F =ᵐ[volume.restrict (Iic a)] (fun _ => 0) :=
    (ae_restrict_mem (μ := volume) measurableSet_Iic).mono hzero
  have hZ' : IntegrableOn F (Iic a) := (integrable_zero ℝ ℝ (volume.restrict (Iic a))).congr hZ.symm
  have hI' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hI
  rw [← Iic_union_Ioc_eq_Iic hab]
  refine ⟨hZ'.union hI',?_⟩
  rw [setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hZ' hI',
    integral_congr_ae hZ,integral_zero,zero_add,intervalIntegral.integral_of_le hab]

set_option maxHeartbeats 1200000 in
theorem actual_common_time_square_log_time (B : Transport.Range S c C T)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (e : Amb n ⊗[ℝ] Amb n)
    {a b : ℝ} (ha : 0 < a) (hb : 96*b ≤ C)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfPos : ∀ u, 0 ≤ f u)
    (hSupp : ∀ u ∉ Icc a b, f u = 0) (I : ℝ → ℝ) :
    let L := (lineComplement e).comp (sphereBivectorCLM n x)
    let v r := S.scale (Real.exp r) x
    let V r := scalePrimitive S.scale (Real.exp r) x
    let M r := L (scalePrimitiveGradient S.scale (Real.exp r) x)
    let D r := L (gradS (S.scale (Real.exp r)) x)
    let b' r := 96*(v r-saturatedScale s S.U heatCutoff S.density (Real.exp r) x)-(49/200 : ℝ)*v r
    let H r := f (V r/s)
    let E r := H r*(I r+‖M r‖^2/v r)
    let F r := H r*I r+(deriv f (V r/s)/s)*‖M r‖^2
    (∀ r ≤ Real.log T, H r ≠ 0 → ‖D r‖^2 ≤ I r*b' r) →
    IntegrableOn (fun r => H r*I r) (Iic (Real.log T)) →
    IntegrableOn E (Iic (Real.log T)) ∧ IntegrableOn F (Iic (Real.log T)) ∧
      (1/1600 : ℝ)*(∫ r in Iic (Real.log T),E r) ≤ ∫ r in Iic (Real.log T),F r := by
  intro L v V M D b' H E F hScore hI
  have hTU := (B.time (show T ∈ Ioc 0 T from ⟨B.hT,le_rfl⟩)).1
  obtain ⟨δ,hδ,hZero⟩ := actual_common_primitive_cutoff_initial_zero S B.hs ha f
    (fun r hr => hSupp r fun h => hr.not_ge h.1)
  let t₀ := min δ T
  have ht₀ : 0 < t₀ := lt_min hδ B.hT
  let r₀ := Real.log t₀
  let R := Real.log T
  have hr₀ : r₀ ≤ R := Real.log_le_log ht₀ (min_le_right _ _)
  have hH₀ (r : ℝ) (hr : r ≤ r₀) : H r = 0 := by
    have h := (Real.le_log_iff_exp_le ht₀).mp hr
    exact hZero (Real.exp r) ⟨Real.exp_pos r,h.trans (min_le_left _ _)⟩ x hx
  have hF₀ (r : ℝ) (hr : r ≤ r₀) : F r = 0 := by
    have h := hH₀ r hr
    have hMin : IsLocalMin f (V r/s) := Filter.Eventually.of_forall fun y => by
      change f (V r/s) ≤ f y
      rw [show f (V r/s) = 0 from h]
      exact hfPos y
    simp only [F,h,hMin.deriv_eq_zero,zero_mul,zero_div,add_zero]
  have hE₀ (r : ℝ) (hr : r ≤ r₀) : E r = 0 := by simp only [E,hH₀ r hr,zero_mul]
  have hTime : 2*Real.exp R ≤ S.U := by rw [Real.exp_log B.hT]; exact hTU
  have hA (r : ℝ) (hr : r ∈ Icc r₀ R) (h : H r ≠ 0) :
      v r ≤ scaleCeiling s (Real.exp r)/(2^52 : ℝ) ∧ ‖D r‖^2 ≤ I r*b' r := by
    have ht : Real.exp r ∈ Ioc 0 T := ⟨Real.exp_pos r,(Real.le_log_iff_exp_le B.hT).mp hr.2⟩
    have hF : V r/s ∈ Icc a b := by by_contra ho; exact h (hSupp _ ho)
    have hV := (actual_common_primitive_bounds S B.hs ht.1 (B.time ht).1 hx).2.1
    have hVb := (div_le_iff₀ B.hs).1 hF.2
    have hvb : v r ≤ (96*b)*s := by
      change v r/96 ≤ V r at hV
      nlinarith only [hV,hVb]
    have hC := common_central_ceiling B.hs ht.1 (B.hc.le.trans B.hcc) (B.time ht).2
    exact ⟨hvb.trans ((mul_le_mul_of_nonneg_right hb B.hs.le).trans hC),hScore r hr.2 h⟩
  have hI' : IntervalIntegrable (fun r => H r*I r) volume r₀ R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr₀).mpr
      (hI.mono_set fun r hr => hr.2)
  obtain ⟨hEI,hFI,hBd⟩ := actual_common_time_square_integral S B.hs hx e hr₀ hTime hf hfPos I
    (hH₀ r₀ le_rfl) hA hI'
  obtain ⟨hE',he⟩ := integral_Iic_of_zero_before hr₀ hE₀ hEI
  obtain ⟨hF',hf'⟩ := integral_Iic_of_zero_before hr₀ hF₀ hFI
  exact ⟨hE',hF',by rw [he,hf']; exact hBd⟩

end YauGap.Geometry
