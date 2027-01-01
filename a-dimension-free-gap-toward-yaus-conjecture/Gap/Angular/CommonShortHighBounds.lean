module

public import Gap.Geometry.CommonPrimitiveHighBounds

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Moving YauGap.Heat YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem common_short_primitive_high_bounds (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {c₀ C₀ t L₀ : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t)
    (htU : 2*t ≤ Q.U) (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    (hL₀ : L₀ ≤ cutoffTime t) (hCut : 2*cutoffTime t ≤ Q.U) (N : ℕ)
    (hN : (10^9 : ℝ)*((N:ℝ)+1) ≤ -Real.log t) (hLog : Real.log C₀ ≤ 3*(-Real.log t))
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {f : Lp ℝ 2 (weighted ρ)}
    (hf : 0 ≤ᵐ[weighted ρ] (f : Amb n → ℝ)) :
    let τ := weighted ρ
    let v := Q.scale
    let σ := (Q.law).restrict (centralBand c₀ C₀ s v t)
    (τ.withDensity fun y => ENNReal.ofReal (f y)) ≤ σ → (t^18)⁻¹ ≤ v t x/s →
    let K := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
    let B := 2*(24*C₀*Real.exp 1935000)*K
    |stressHeatPrimitive τ f t L₀ x| ≤ (96/95:ℝ)*K*s*t^N ∧
      Real.sqrt t*‖stressHeatPrimitiveGradient τ f t L₀ x‖ ≤
        (384/191:ℝ)*Real.sqrt B*s*Real.sqrt (t^N) := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let v := Q.scale
  let σ := (Q.law).restrict (centralBand c₀ C₀ s v t)
  let μ := τ.withDensity fun y => ENNReal.ofReal (f y)
  let K := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
  let B := 2*(24*C₀*Real.exp 1935000)*K
  let L := Ioo 0 L₀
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
  refine ⟨hM₀.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((lintegral_mono_set (Ioo_subset_Ioo_right hL₀)).trans hA.1)).trans_eq
    (ENNReal.toReal_ofReal hC)),?_⟩
  have ha := mul_le_mul_of_nonneg_left hM₁ (Real.sqrt_nonneg t)
  refine ha.trans ?_
  have hEq : ENNReal.ofReal (Real.sqrt t)*(∫⁻ l in L, ENNReal.ofReal (timeKernel t l*‖gradS (H l) x‖)) ≤
      ENNReal.ofReal D := (mul_le_mul_right (lintegral_mono_set (Ioo_subset_Ioo_right hL₀)) _).trans hA.2
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEq
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg t),ENNReal.toReal_ofReal hD] at hReal
  exact hReal


end YauGap.Geometry
