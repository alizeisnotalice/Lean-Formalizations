module

public import Gap.Moving.PrimitiveMellin
public import Gap.Angular.CommonPrimitiveComparison
public import Gap.Angular.CommonWeakInitial
public import Gap.Endpoint.ActualTemporalActivation

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Moving YauGap.Selection

/-- Exact early and late decomposition of the actual common primitive on
its genuine active region. -/
theorem actual_common_central_primitive_split {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ} {ι : Type*}
    (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ Q.U) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let H := Q.density
    let v := Q.scale
    v t x ≤ scaleCeiling s t/(2^52 : ℝ) →
      IntegrableOn (fun l => H l x) (Ioo 0 t) ∧
      scalePrimitive v t x = (∫ l in Ioo 0 t, H l x)+v t x/96 := by
  let U := Q.U
  let d := Q.density
  let v := Q.scale
  let m := fun l => saturatedScale s U heatCutoff d l x
  let H := Q.density
  let g := fun l => v l x/l
  let k := fun l => timeKernel t l*m l/l
  let J := Ioo 0 t
  change v t x ≤ scaleCeiling s t/(2^52 : ℝ) → IntegrableOn (fun l => H l x) J ∧
    scalePrimitive v t x = (∫ l in J, H l x)+v t x/96
  intro hv
  have hTemp := actual_common_primitive_bounds Q hs ht htU hx
  have htU' : t < U := by unfold U; linarith only [ht,htU]
  have hEarlier := Q.scale_small_earlier hs hx htU hv
  obtain ⟨hdM,hdP,_,_⟩ := Q.density_measurable_bounded hs hx
  have hc : ContinuousOn (fun l ↦ H l x) (Ioc 0 U) := by
    intro l hl
    apply (Q.density_derivative hs.le hx hl).1.continuousAt.continuousWithinAt.congr
    intro r hr
    change Q.density r x = (∑ i ∈ Q.indices,Q.c i*(Q.component i).density r x)
    rw [CommonPhysicalSources.density,ite_eq_left hr]
    change Q.density l x = _
    rw [CommonPhysicalSources.density,ite_eq_left hl]
  have hm : Measurable m := by
    have hCeil : Measurable (scaleCeiling s) := by unfold scaleCeiling; fun_prop
    unfold m saturatedScale
    exact Measurable.ite measurableSet_Iic
      (hCeil.mul (heatCutoff_smooth.continuous.measurable.comp ((measurable_id.mul hdM).div hCeil))) hCeil
  have hm₀ (l : ℝ) (hl : 0 < l) : 0 ≤ m l := by
    by_cases hU : l ≤ U
    · dsimp only [m,saturatedScale]
      rw [ite_eq_left hU]
      have hCeil := (scaleCeiling_pos hs hl).le
      exact mul_nonneg hCeil (heatCutoff_nonneg (div_nonneg (mul_nonneg hl.le (hdP l hl)) hCeil))
    · dsimp only [m,saturatedScale]
      rw [ite_eq_right hU]
      exact (scaleCeiling_pos hs hl).le
  have hMi (r : ℝ) (hr : 0 < r) : IntegrableOn (fun l => m l/l^97) (Ioi r) :=
    saturatedScale_integrable (U := U) hs hdP hdM hr
  have hMel := scaleAverage_primitive_lintegral hm hm₀ hMi ht
  have hInt : IntegrableOn g J := hTemp.1
  have hg₀ : 0 ≤ᵐ[volume.restrict J] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    exact div_nonneg (Q.temporal hs hx hl.1 (by linarith only [hl.2,htU])).1.le hl.1.le
  obtain ⟨B,hB,hBH⟩ := common_density_uniform_bound Q hs
  have hHi : IntegrableOn (fun l => H l x) J := by
    have hi : IntegrableOn (fun _ : ℝ => B) J := integrableOn_const measure_Ioo_lt_top.ne
    have hCS : ContinuousOn (fun l => H l x) J := hc.mono (fun l hl => ⟨hl.1,hl.2.le.trans htU'.le⟩)
    apply hi.mono' (hCS.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo] with l hl
    simpa only [Real.norm_eq_abs] using hBH l ⟨hl.1,hl.2.le.trans htU'.le⟩ x hx
  have hK₁ (l : ℝ) (hl : l ∈ J) : k l = H l x := by
    have hlU : l ≤ U := hl.2.le.trans htU'.le
    have hlU' : 2*l ≤ Q.U := by linarith only [hl.2,htU]
    have hsm := hEarlier l ⟨hl.1,hl.2.le⟩
    have hRaw := ((Q.temporal hs hx hl.1 hlU').2.2 hsm).2 l ⟨hl.1,le_rfl⟩
    rw [← Q.density_eq_stressHeat hs.le ⟨hl.1,hlU⟩,div_self hl.1.ne',Real.one_rpow,mul_one] at hRaw
    have hCeil := scaleCeiling_pos hs hl.1
    have hArg₀ : 0 ≤ l*d l x/scaleCeiling s l := div_nonneg (mul_nonneg hl.1.le (hdP l hl.1)) hCeil.le
    have hArg₁ : l*d l x/scaleCeiling s l ≤ 1/2 := by
      apply (div_le_iff₀ hCeil).2
      have hh := (le_div_iff₀ hl.1).mp hRaw
      have hb := mul_le_mul_of_nonneg_left hsm (by norm_num : 0 ≤ (3/2:ℝ))
      norm_num at hb
      change l*d l x ≤ _
      nlinarith only [hh,hb,hCeil.le]
    have hlin : m l = l*d l x := by
      dsimp only [m,saturatedScale]
      rw [ite_eq_left hlU,heatCutoff_eq_id hArg₀ hArg₁,mul_div_cancel₀ _ hCeil.ne']
    dsimp only [k]
    rw [timeKernel_eq_one hl.1 hl.2.le,hlin,one_mul,mul_div_cancel_left₀ _ hl.1.ne']
  have hK₂ (l : ℝ) (hl : l ∈ Ioi t) : k l = t^96*(m l/l^97) := by
    have hl₀ := ht.trans hl
    dsimp only [k]
    rw [timeKernel_eq_power ht.le hl₀ hl.le,div_pow,show l^97=l^96*l by ring]
    ring
  have hD : Disjoint (Ioc 0 t) (Ioi t) := Set.disjoint_left.mpr (fun _ h₁ h₂ => h₂.not_ge h₁.2)
  have hSplit : Ioc 0 t ∪ Ioi t = Ioi 0 := by
    ext l
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact ht.trans h
    · intro h
      rcases le_or_gt l t with hh | hh
      · exact Or.inl ⟨h,hh⟩
      · exact Or.inr hh
  have hHi₀ : 0 ≤ᵐ[volume.restrict J] fun l => H l x :=
    (ae_restrict_mem measurableSet_Ioo).mono fun l hl =>
      hdP l hl.1
  have hTi₀ : 0 ≤ᵐ[volume.restrict (Ioi t)] fun l => t^96*(m l/l^97) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun l hl => mul_nonneg (pow_nonneg ht.le _)
      (div_nonneg (hm₀ l (ht.trans hl)) (pow_nonneg (ht.trans hl).le _))
  have hT := (hMi t ht).const_mul (t^96)
  change (∫⁻ l in J, ENNReal.ofReal (g l)) = ∫⁻ l in Ioi 0, ENNReal.ofReal (k l) at hMel
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hg₀,← hSplit,lintegral_union measurableSet_Ioi hD,
    ← restrict_Ioo_eq_restrict_Ioc] at hMel
  have h₁ : (∫⁻ l in J, ENNReal.ofReal (k l)) = ENNReal.ofReal (∫ l in J, H l x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hHi hHi₀]
    apply lintegral_congr_ae
    exact (ae_restrict_mem measurableSet_Ioo).mono fun l hl => congrArg ENNReal.ofReal (hK₁ l hl)
  have h₂ : (∫⁻ l in Ioi t, ENNReal.ofReal (k l)) = ENNReal.ofReal (v t x/96) := by
    have he : (∫ l in Ioi t, t^96*(m l/l^97)) = v t x/96 := by
      rw [integral_const_mul]
      change _ = (96*t^96*∫ l in Ioi t, m l/l^97)/96
      ring
    rw [← he,ofReal_integral_eq_lintegral_ofReal hT hTi₀]
    apply lintegral_congr_ae
    exact (ae_restrict_mem measurableSet_Ioi).mono fun l hl => congrArg ENNReal.ofReal (hK₂ l hl)
  rw [h₁,h₂,← ENNReal.ofReal_add (integral_nonneg_of_ae hHi₀) (div_nonneg
    (Q.temporal hs hx ht htU).1.le (by norm_num))] at hMel
  exact ⟨hHi,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hg₀)
    (add_nonneg (integral_nonneg_of_ae hHi₀) (div_nonneg
      (Q.temporal hs hx ht htU).1.le (by norm_num)))).mp hMel⟩

end YauGap.Geometry
