module
public import Gap.Geometry.CommonHighReceivingGradient
public import Gap.Moving.HighReceivingMellin
public import Gap.Moving.ActualPrimitiveHighBounds

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric YauGap.Endpoint YauGap.Moving YauGap.Heat YauGap.Selection
open scoped ContDiff Topology ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1200000 in
theorem common_high_receiving_mellin (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {c₀ C₀ t : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t)
    (htU : 2*t ≤ Q.U) (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    (hCut : 2*cutoffTime t ≤ Q.U) (N : ℕ)
    (hN : (10^9 : ℝ)*((N:ℝ)+1) ≤ -Real.log t) (hLog : Real.log C₀ ≤ 3*(-Real.log t))
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {μ : Measure (Amb n)} :
    let v := Q.scale
    let σ := (Q.law).restrict (centralBand c₀ C₀ s v t)
    μ ≤ σ → (t^18)⁻¹ ≤ v t x/s →
    let K := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
    let B := 2*(24*C₀*Real.exp 1935000)*K
    let J := Ioo 0 (cutoffTime t)
    (∫⁻ l in J, ENNReal.ofReal (timeKernel t l*measureHeat μ l x)) ≤ ENNReal.ofReal ((96/95:ℝ)*K*s*t^N) ∧
    ENNReal.ofReal (Real.sqrt t)*(∫⁻ l in J, ENNReal.ofReal (timeKernel t l*‖gradS (measureHeat μ l) x‖)) ≤
      ENNReal.ofReal ((384/191:ℝ)*Real.sqrt B*s*Real.sqrt (t^N)) := by
  let v := Q.scale
  let σ := (Q.law).restrict (centralBand c₀ C₀ s v t)
  let K := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
  let B := 2*(24*C₀*Real.exp 1935000)*K
  let J := Ioo 0 (cutoffTime t)
  let P : ℝ → ℝ := fun l => timeKernel t l
  let C₀' := K*(s/t)*t^N
  let C₁' := Real.sqrt B*(s/t)*Real.sqrt (t^N)
  change μ ≤ σ → (t^18)⁻¹ ≤ v t x/s → _ ∧ _
  intro hμ hy
  have hC₀ := hc.trans_le hcc
  have hK : 0 ≤ K := by unfold K bandHeatConstant; positivity
  have hC₀' : 0 ≤ C₀' := by unfold C₀'; positivity
  have hC₁' : 0 ≤ C₁' := by unfold C₁'; positivity
  have hP (l : ℝ) (hl : 0 < l) : 0 ≤ P l := by unfold P timeKernel; positivity
  have hmP : Measurable P := by unfold P timeKernel; fun_prop
  have h₁ : (∫⁻ l in J, ENNReal.ofReal (P l*measureHeat μ l x)) ≤
      ∫⁻ l in J, ENNReal.ofReal C₀'*ENNReal.ofReal (P l) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo] with l hl
    have h := (common_high_receiving_simple Q hs
      hc hcc ht hl.1 htU hsmall hl.2.le hCut N hN hLog hx hμ hy).1
    rw [← ENNReal.ofReal_mul hC₀',mul_comm C₀' (P l)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h (hP l hl.1))
  have h₂ : (∫⁻ l in J, ENNReal.ofReal (P l*‖gradS (measureHeat μ l) x‖)) ≤
      ∫⁻ l in J, ENNReal.ofReal C₁'*ENNReal.ofReal (P l*l^(-(1/2:ℝ))) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo] with l hl
    have h := (common_high_receiving_simple Q hs
      hc hcc ht hl.1 htU hsmall hl.2.le hCut N hN hLog hx hμ hy).2
    rw [← ENNReal.ofReal_mul hC₁']
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left h (hP l hl.1)).trans_eq ?_
    change P l*(C₁'/Real.sqrt l) = C₁'*(P l*l^(-(1/2:ℝ)))
    rw [Real.rpow_neg hl.1.le,Real.sqrt_eq_rpow]
    ring
  have hsub : J ⊆ Ioi (0:ℝ) := Ioo_subset_Ioi_self
  have hM₀ : (∫⁻ l in Ioi (0:ℝ), ENNReal.ofReal (P l)) = ENNReal.ofReal ((96/95:ℝ)*t) := by
    have := timeKernel_full_mellin (a := 0) ht (by norm_num) (by norm_num)
    simp only [Real.rpow_zero,mul_one,zero_add,sub_zero,Real.rpow_one] at this
    exact this.trans (congrArg ENNReal.ofReal (by ring))
  have hM₁ : (∫⁻ l in Ioi (0:ℝ), ENNReal.ofReal (P l*l^(-(1/2:ℝ)))) =
      ENNReal.ofReal ((384/191:ℝ)*Real.sqrt t) := by
    rw [timeKernel_full_mellin ht (by norm_num) (by norm_num),Real.sqrt_eq_rpow]
    congr 1
    rw [show -(1/2:ℝ)+1 = 1/2 by norm_num]
    ring
  refine ⟨?_,?_⟩
  · refine h₁.trans ((lintegral_mono_set hsub).trans_eq ?_)
    have hm : Measurable (fun l => ENNReal.ofReal (P l)) := ENNReal.measurable_ofReal.comp hmP
    rw [lintegral_const_mul _ hm,hM₀,← ENNReal.ofReal_mul hC₀']
    congr 1
    unfold C₀'
    field_simp
    ring
  · refine (mul_le_mul_right (h₂.trans (lintegral_mono_set hsub)) _).trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hM₁,← ENNReal.ofReal_mul hC₁',
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg t)]
    congr 1
    change Real.sqrt t*(C₁'*(384/191*Real.sqrt t)) = (384/191:ℝ)*Real.sqrt B*s*Real.sqrt (t^N)
    have hE : Real.sqrt t*(C₁'*(384/191*Real.sqrt t)) = (Real.sqrt t)^2*C₁'*(384/191) := by ring
    rw [hE,Real.sq_sqrt ht.le]
    unfold C₁'
    field_simp

set_option maxHeartbeats 1200000 in
theorem common_primitive_high_bounds (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {c₀ C₀ t : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t)
    (htU : 2*t ≤ Q.U) (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    (hCut : 2*cutoffTime t ≤ Q.U) (N : ℕ)
    (hN : (10^9 : ℝ)*((N:ℝ)+1) ≤ -Real.log t) (hLog : Real.log C₀ ≤ 3*(-Real.log t))
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {f : Lp ℝ 2 (weighted ρ)}
    (hf : 0 ≤ᵐ[weighted ρ] (f : Amb n → ℝ)) :
    let τ := weighted ρ
    let v := Q.scale
    let σ := (Q.law).restrict (centralBand c₀ C₀ s v t)
    (τ.withDensity fun y => ENNReal.ofReal (f y)) ≤ σ → (t^18)⁻¹ ≤ v t x/s →
    let K := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
    let B := 2*(24*C₀*Real.exp 1935000)*K
    |stressHeatPrimitive τ f t (cutoffTime t) x| ≤ (96/95:ℝ)*K*s*t^N ∧
      Real.sqrt t*‖stressHeatPrimitiveGradient τ f t (cutoffTime t) x‖ ≤
        (384/191:ℝ)*Real.sqrt B*s*Real.sqrt (t^N) := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let v := Q.scale
  let σ := (Q.law).restrict (centralBand c₀ C₀ s v t)
  let μ := τ.withDensity fun y => ENNReal.ofReal (f y)
  let K := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
  let B := 2*(24*C₀*Real.exp 1935000)*K
  let L := Ioo 0 (cutoffTime t)
  let H := fun l => stressHeatApply τ (f : Amb n → ℝ) l
  let C := (96/95:ℝ)*K*s*t^N
  let D := (384/191:ℝ)*Real.sqrt B*s*Real.sqrt (t^N)
  change μ ≤ σ → (t^18)⁻¹ ≤ v t x/s →
    |(∫ l in L, timeKernel t l*H l x)| ≤ C ∧
      Real.sqrt t*‖(∫ l in L, timeKernel t l • gradS (H l) x)‖ ≤ D
  intro hμ hHigh
  have hK : 0 ≤ K := by have := hc.trans_le hcc; unfold K bandHeatConstant; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have he (l : ℝ) : measureHeat μ l = H l := funext fun y =>
    measureHeat_withDensity_real (Lp.aestronglyMeasurable f).aemeasurable hf l y
  have hA := common_high_receiving_mellin Q hs
    hc hcc ht htU hsmall hCut N hN hLog hx hμ hHigh
  simp_rw [he] at hA
  have hP (l : ℝ) (hl : l ∈ L) : 0 ≤ timeKernel t l := by
    have := hl.1
    unfold timeKernel
    positivity
  have hH (l : ℝ) (hl : l ∈ L) : 0 ≤ H l x :=
    stressHeatApply_nonneg hn hl.1 hx pair.2.2.1.2.1 hf
  have hEq₀ : (∫⁻ l in L, ENNReal.ofReal ‖timeKernel t l*H l x‖) =
      ∫⁻ l in L, ENNReal.ofReal (timeKernel t l*H l x) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := L) measurableSet_Ioo] with l hl
    rw [Real.norm_of_nonneg (mul_nonneg (hP l hl) (hH l hl))]
  have hEq₁ : (∫⁻ l in L, ENNReal.ofReal ‖timeKernel t l • gradS (H l) x‖) =
      ∫⁻ l in L, ENNReal.ofReal (timeKernel t l*‖gradS (H l) x‖) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := L) measurableSet_Ioo] with l hl
    rw [norm_smul,Real.norm_of_nonneg (hP l hl)]
  have hM₀ := norm_integral_le_lintegral_norm (μ := volume.restrict L) (fun l => timeKernel t l*H l x)
  have hM₁ := norm_integral_le_lintegral_norm (μ := volume.restrict L) (fun l => timeKernel t l • gradS (H l) x)
  rw [Real.norm_eq_abs,hEq₀] at hM₀
  rw [hEq₁] at hM₁
  refine ⟨hM₀.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hA.1).trans_eq
    (ENNReal.toReal_ofReal hC)),?_⟩
  have ha := mul_le_mul_of_nonneg_left hM₁ (Real.sqrt_nonneg t)
  refine ha.trans ?_
  have hEq : ENNReal.ofReal (Real.sqrt t)*(∫⁻ l in L, ENNReal.ofReal (timeKernel t l*‖gradS (H l) x‖)) ≤
      ENNReal.ofReal D := hA.2
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEq
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg t),ENNReal.toReal_ofReal hD] at hReal
  exact hReal

end YauGap.Geometry
