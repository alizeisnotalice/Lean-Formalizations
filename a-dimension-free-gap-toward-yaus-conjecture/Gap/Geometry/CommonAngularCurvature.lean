module

public import Gap.Geometry.CommonScalarHeatBudget
public import Gap.Geometry.CommonLocalTensorTimeBudget

/-! # Actual common curvature error under the original physical time average -/

@[expose] public noncomputable section

open Filter MeasureTheory Set YauGap.Endpoint YauGap.Moving YauGap.Comparison YauGap.Transfer YauGap.Heat
open scoped ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1400000 in
theorem actual_common_angular_curvature_pareto (S : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t C b : ℝ} (ht : 0 < t) (hC : 0 < C) (htU : 2*t ≤ S.U)
    (hCut : 4*cutoffTime t ≤ S.U) (htSmall : C*(2^52 : ℝ)*t^48 ≤ 1)
    (hSmall : C*(2^196 : ℝ)*t^36 ≤ 1)
    {F W : Amb n → ℝ} (hF : Charge F) (hW : Charge W) (hLaw : raw (ρ*W) ≤ S.law)
    (hG : ∀ᵐ x ∂weighted ρ, F x ≠ 0 → S.scale t x ≤ C*s ∧ scalePrimitive S.scale t x ≤ b*s) :
    movingPareto (fun z => ENNReal.ofReal |physicalAngularCurvature hn ρ A 0 (min (z*t) (cutoffTime t)) F W|) ≤
      ENNReal.ofReal (4*b*s)*(∫⁻ x,ENNReal.ofReal (F x) ∂weighted ρ) := by
  let τ := weighted ρ
  let ν := volume.restrict (Ioi (1:ℝ))
  let Q (z : ℝ) := min (z*t) (cutoffTime t)
  let k (z : ℝ) := ENNReal.ofReal (96/z^97)
  let H (z : ℝ) (x : Amb n) := ∫⁻ l in Ioo 0 (Q z), ENNReal.ofReal (S.density l x)
  let f (x : Amb n) := ENNReal.ofReal (F x)
  let D : ℝ≥0∞ := ENNReal.ofReal 4
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  have hk : Measurable k := by unfold k; fun_prop
  have hf : Measurable f := hF.meas.ennreal_ofReal
  have hQ : Measurable Q := (measurable_id.mul_const t).min measurable_const
  have hd : Measurable (Function.uncurry S.density) := S.density_joint_measurable hs.le
  have hHm : Measurable (Function.uncurry H) := by
    let I := {q : (ℝ × Amb n) × ℝ | 0 < q.2 ∧ q.2 < Q q.1.1}
    let B (q : (ℝ × Amb n) × ℝ) := ENNReal.ofReal (S.density q.2 q.1.2)
    have hI : MeasurableSet I := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hQ.comp (measurable_fst.comp measurable_fst)))
    have hB : Measurable B :=
      (hd.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).ennreal_ofReal
    have hE (q : ℝ × Amb n) :
        H q.1 q.2 = ∫⁻ l, I.indicator B (q,l) ∂volume := by
      unfold H
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro l
      by_cases hl : l ∈ Ioo 0 (Q q.1)
      · rw [indicator_of_mem hl,indicator_of_mem (show (q,l) ∈ I from hl)]
      · rw [indicator_of_notMem hl,indicator_of_notMem (show (q,l) ∉ I from hl)]
    change Measurable (fun q : ℝ × Amb n => H q.1 q.2)
    simp_rw [hE]
    exact (hB.indicator hI).lintegral_prod_right'
  have hp : (∫⁻ z,k z*ENNReal.ofReal |physicalAngularCurvature hn ρ A 0 (Q z) F W| ∂ν) ≤
      ∫⁻ z, k z*(D*∫⁻ x,f x*H z x ∂τ) ∂ν := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1:ℝ)) measurableSet_Ioi] with z hz
    have hQ₀ : 0 ≤ Q z :=
      le_min (mul_nonneg ((zero_lt_one.trans hz).le) ht.le) (Real.rpow_nonneg ht.le _)
    have hc₀ : 0 ≤ cutoffTime t := Real.rpow_nonneg ht.le _
    have hQU : Q z ≤ S.U := (min_le_right _ _).trans (by linarith only [hCut,hc₀])
    apply mul_le_mul_right _ _
    have he := physicalAngularCurvature_abs_le hn p pair hQ₀ hF hW
    rw [← physicalScalarTimePair_eq_heat hn p pair hQ₀ hF hW] at he
    refine (ENNReal.ofReal_le_ofReal he).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
    exact mul_le_mul_right (actual_common_scalar_time_pair_le S hs hF hW hLaw hQ₀ hQU) _
  refine hp.trans ?_
  have hSwap : (∫⁻ z,k z*(D*∫⁻ x,f x*H z x ∂τ) ∂ν) =
      ∫⁻ x,D*f x*movingPareto (fun z => H z x) ∂τ := by
    have hEq (z : ℝ) : k z*(D*∫⁻ x,f x*H z x ∂τ) =
        ∫⁻ x,k z*(D*(f x*H z x)) ∂τ := by
      have hHz : Measurable (H z) := hHm.comp (measurable_const.prodMk measurable_id)
      have hZ : Measurable (fun x => f x*H z x) := hf.mul hHz
      have hDZ : Measurable (fun x => D*(f x*H z x)) := hZ.const_mul D
      rw [lintegral_const_mul _ hDZ,lintegral_const_mul _ hZ]
    simp_rw [hEq]
    have hB : Measurable (fun q : ℝ × Amb n => k q.1*(D*(f q.2*H q.1 q.2))) :=
      (hk.comp measurable_fst).mul (((hf.comp measurable_snd).mul hHm).const_mul D)
    rw [lintegral_lintegral_swap hB.aemeasurable]
    apply lintegral_congr
    intro x
    have hHx : Measurable (fun z => H z x) := hHm.comp (measurable_id.prodMk measurable_const)
    have he (z : ℝ) : k z*(D*(f x*H z x)) = (D*f x)*(k z*H z x) := by ac_rfl
    simp_rw [he]
    have hZ : Measurable (fun z => k z*H z x) := hk.mul hHx
    rw [lintegral_const_mul _ hZ]
    rfl
  rw [hSwap,← lintegral_const_mul _ hf]
  apply lintegral_mono_ae
  filter_upwards [hG,pair.2.2.1.2.1] with x hx hxR
  by_cases hFx : F x = 0
  · simp only [f,hFx,ENNReal.ofReal_zero,mul_zero,zero_mul,le_refl]
  · have hh := actual_common_early_density_pareto S hs ht hC htU hCut htSmall hSmall hxR (hx hFx).1
    have hh' : movingPareto (fun z => H z x) ≤ ENNReal.ofReal (b*s) :=
      hh.trans (ENNReal.ofReal_le_ofReal (hx hFx).2)
    have he : D*f x*ENNReal.ofReal (b*s) = ENNReal.ofReal (4*b*s)*f x := by
      rw [show (4 : ℝ)*b*s = 4*(b*s) by ring,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
      unfold D
      ac_rfl
    exact (mul_le_mul_right hh' _).trans_eq he

end YauGap.Geometry
