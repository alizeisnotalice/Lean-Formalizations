module

public import Gap.Geometry.CommonAuxiliaryScore
public import Gap.Geometry.CommonPhysicalEarlyLinear
public import Gap.Geometry.CommonCutoffEnergyIdentity
public import Gap.Moving.ActualAuxiliaryTimeBudget

@[expose] public noncomputable section

open Filter MeasureTheory Set YauGap.Moving YauGap.Endpoint
open scoped Topology

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem common_auxiliary_time_budget (S : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t L C₀ : ℝ} (ht : 0 < t) (hC : 0 < C₀) (htL : t ≤ L)
    (hL : L ≤ 2*cutoffTime t) (htU : 2*t ≤ S.U) (hCut : 4*cutoffTime t ≤ S.U)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hv : S.scale t x ≤ C₀*s) :
    let Q l := l*commonHeatedCorrection S l x
    IntervalIntegrable (fun l => ((t/l)^96)*deriv Q l) volume t L ∧
      (∀ l ∈ Icc t L, 0 ≤ deriv Q l) ∧
      (∫ l in t..L, ((t/l)^96)*deriv Q l) ≤ (5/2)*S.scale t x := by
  intro Q
  let U := S.U
  let d := S.density
  let m l := saturatedScale s U heatCutoff d l x
  let v := S.scale
  let τ := weighted ρ
  have hLU : 2*L ≤ U := by linarith only [hL,hCut]
  have hL₀ := ht.trans_le htL
  have hLM (l : ℝ) (hl : l ∈ Icc t L) : 0 < l ∧ 2*l ≤ U :=
    ⟨ht.trans_le hl.1,by linarith only [hl.2,hLU]⟩
  have hQ (l : ℝ) (hl : l ∈ Icc t L) : HasDerivAt Q (deriv Q l) l ∧
      0 ≤ Q l ∧ 0 ≤ deriv Q l := by
    have hl₀ := (hLM l hl).1
    have hlU : l ≤ U := by have h := (hLM l hl).2; linarith only [h,hl₀]
    obtain ⟨hd,hp,hD,_⟩ := common_auxiliary_score S hl₀ hlU hx
    have he := (hasDerivAt_id l).mul hd.hasDerivAt
    exact ⟨he.deriv.symm ▸ he,mul_nonneg hl₀.le hp,
      he.deriv.symm ▸ add_nonneg (mul_nonneg zero_le_one hp) (mul_nonneg hl₀.le hD)⟩
  have hLinear := actual_common_central_early_linear S hs ht hC htU hCut htSmall hSmall hx hv
  have hw : ∀ l ∈ Icc t L, Q l ≤ m l := by
    intro l hl
    have hl₀ := (hLM l hl).1
    have hlU : l ≤ U := by have h := (hLM l hl).2; linarith only [h,hl₀]
    have hWi := commonWeight_integrable S hs.le
    have hRi := (S.correction_integral_bound (show l ∈ Ioc 0 S.U from ⟨hl₀,hlU⟩)).1
    have hHR : commonHeatedCorrection S l x ≤ d l x := by
      change commonHeatedCorrection S l x ≤ S.density l x
      rw [S.density_eq_stressHeat hs.le ⟨hl₀,hlU⟩]
      exact stressHeatApply_mono hn hl₀ hx pair.2.2.1.2.1 hRi (hWi.add hRi)
        (ae_of_all _ fun y => le_add_of_nonneg_left ((S.weight_bounded hs.le).1 y))
    rw [show m l = l*d l x from (hLinear l ⟨hl₀,hl.2.trans hL⟩).2]
    exact mul_le_mul_of_nonneg_left hHR hl₀.le
  obtain ⟨hdM,hdP,_,_⟩ := S.density_measurable_bounded hs hx
  have hMoment := positive_derivative_interval_moment ht htL (fun l hl => (hQ l hl).1)
    (fun l hl => (hQ l hl).2.2)
  have hMi : IntegrableOn (fun l => m l/l^97) (Ioi t) :=
    saturatedScale_integrable (U := U) hs hdP hdM ht
  have hM₀ : 0 ≤ᵐ[volume.restrict (Ioi t)] fun l => m l/l^97 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
    have hl₀ := ht.trans hl
    have hc := scaleCeiling_pos hs hl₀
    have hh : 0 ≤ m l := by
      by_cases hU' : l ≤ U
      · dsimp only [m,saturatedScale]
        rw [ite_eq_left hU']
        exact mul_nonneg hc.le (heatCutoff_nonneg (div_nonneg (mul_nonneg hl₀.le (hdP l hl₀)) hc.le))
      · dsimp only [m,saturatedScale]
        rw [ite_eq_right hU']
        exact hc.le
    exact div_nonneg hh (pow_nonneg hl₀.le _)
  have hQi : IntegrableOn (fun l => Q l/l^97) (Ioc t L) :=
    (((show ContinuousOn Q (Icc t L) from fun l hl => (hQ l hl).1.continuousAt.continuousWithinAt).div
      (continuousOn_id.pow 97) (fun l hl => pow_ne_zero _ (ht.trans_le hl.1).ne')).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hSub : Ioc t L ⊆ Ioi t := fun _ hl => hl.1
  have hIn : (∫ l in t..L, Q l/l^97) ≤ ∫ l in Ioi t, m l/l^97 := by
    rw [intervalIntegral.integral_of_le htL]
    refine (integral_mono_ae hQi (hMi.mono_set hSub) ?_).trans
      (setIntegral_mono_set hMi hM₀ (ae_of_all _ hSub))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl
    exact div_le_div_of_nonneg_right (hw l ⟨hl.1.le,hl.2⟩) (pow_nonneg (ht.trans hl.1).le _)
  have hPart : (96*t^96)*(∫ l in t..L, Q l/l^97) ≤ v t x :=
    mul_le_mul_of_nonneg_left hIn (by positivity)
  have hSizeL : (t/L)^96*Q L ≤ (3/2)*v t x := by
    have hLin := (hLinear L ⟨hL₀,hL⟩).1
    have hmL : m L ≤ (3/2)*v L x := by
      have hLU' : L ≤ S.U := by linarith only [hL₀,hLU]
      have hMono (r : ℝ) (hr : r ∈ Icc L S.U) : L*S.density L x ≤ r*S.density r x :=
        (le_mul_of_one_le_left (mul_nonneg hL₀.le (hdP L hL₀))
        (Real.one_le_rpow ((one_le_div hL₀).mpr hr.1) (by norm_num : (0:ℝ) ≤ 199/400))).trans
          (S.density_growth hs.le hx hL₀ hr.1 hr.2)
      rw [show m L = L*S.density L x from (hLinear L ⟨hL₀,hL⟩).2]
      exact movingScale_raw_le_of_small_ceiling hs hdP hdM hL₀ hLU' hMono hLin
    refine (mul_le_mul_of_nonneg_left ((hw L (right_mem_Icc.mpr htL)).trans hmL)
      (pow_nonneg (div_nonneg ht.le hL₀.le) _)).trans ?_
    have hV := actual_common_scale_time_upper S hs ht htL hx
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV (by norm_num))
      (pow_nonneg (div_nonneg ht.le hL₀.le) _)).trans_eq ?_
    rw [div_pow,div_pow]
    field_simp [ht.ne',hL₀.ne']
    <;> ring
  have hFi : IntervalIntegrable (fun l => (t/l)^96*deriv Q l) volume t L := by
    apply (hMoment.1.const_mul (t^96)).congr
    intro l _
    change t^96*(deriv Q l/l^96) = (t/l)^96*deriv Q l
    rw [div_pow]
    ring
  have hVal : (∫ l in t..L, (t/l)^96*deriv Q l) =
      (t/L)^96*Q L-Q t+(96*t^96)*(∫ l in t..L, Q l/l^97) := by
    have he : (∫ l in t..L, (t/l)^96*deriv Q l) = ∫ l in t..L, t^96*(deriv Q l/l^96) := by
      apply intervalIntegral.integral_congr
      intro l _
      change (t/l)^96*deriv Q l = t^96*(deriv Q l/l^96)
      rw [div_pow]
      ring
    rw [he,intervalIntegral.integral_const_mul,hMoment.2]
    field_simp [ht.ne',hL₀.ne']
    <;> ring
  refine ⟨hFi,fun l hl => (hQ l hl).2.2,?_⟩
  rw [hVal]
  linarith only [hSizeL,hPart,(hQ t (left_mem_Icc.mpr htL)).2.1]

end YauGap.Geometry
