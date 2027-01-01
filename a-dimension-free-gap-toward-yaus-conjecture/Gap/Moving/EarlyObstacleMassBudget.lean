module

public import Gap.Moving.PrimitiveMellin
public import Gap.Moving.ActualCentralLinear
public import Gap.Endpoint.ActualTemporalActivation
public import Gap.Moving.StressHeatPointBounds

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace YauGap.Moving

open YauGap.Endpoint

/-- The early original obstacle heat mass in the genuine moving
primitive is bounded by the original positive scale. -/
theorem actual_early_obstacle_mass_budget {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {t L C₀ : ℝ} (ht : 0 < t) (hC : 0 < C₀) (htL : t ≤ L) (hL : L ≤ 2*cutoffTime t)
    (htU : 2*t ≤ ε^2/32) (hCut : 4*cutoffTime t ≤ ε^2/32)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let W := obstacleWeight b (weightedH2Value p u)
    v t x ≤ C₀*s →
      (∫⁻ l in Ioo 0 L, ENNReal.ofReal (timeKernel t l*stressHeatApply (weighted ρ) W l x)) ≤
        ENNReal.ofReal (4*v t x) := by
  let U := ε^2/32
  let d := actualScaleInput hn p pair hε b u q
  let v := movingScale s U heatCutoff d
  let m := fun l => saturatedScale s U heatCutoff d l x
  let H := actualMovingDensity hn p pair hε b u q
  let g := fun l => v l x/l
  let J := Ioo 0 t
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value p u)
  let C := auxiliaryCorrectionCoeff ε
  let G := fun l => intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q| l
  let R := fun l => auxiliaryQuartic C l p (G l)
  change v t x ≤ C₀*s → _ ≤ ENNReal.ofReal (4*v t x)
  intro hv
  have hLin := actual_central_early_linear hn p pair hs hε hb hM u q hq hq₀ hu
    ht hC htU hCut htSmall hSmall hx hv
  have hTemp := actual_scale_primitive_active hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx
    (hLin t ⟨ht,htL.trans hL⟩).1
  have hLU : L ≤ U := by dsimp only [U]; linarith only [hL,hCut,htL,ht]
  have hdP (l : ℝ) (hl : 0 < l) : 0 ≤ d l x := by
    by_cases hi : l ∈ Ioc 0 U
    · change 0 ≤ actualScaleInput hn p pair hε b u q l x
      rw [actualScaleInput_eq hn p pair hε b u q hi]
      exact (actualMovingDensity_positive hn p pair (b := b) hs.le hε hM u q hq hq₀ hu hl hx).le
    · exact le_of_eq (ite_eq_right hi).symm
  have hc : ContinuousOn (fun l => H l x) (Ioc 0 U) := fun l hl =>
    (actual_moving_normal_score hn p pair hs.le hε hb hM u q hq hu hl.1 hl.2 hx).1.1.continuousAt.continuousWithinAt
  have hdM : Measurable (fun l => d l x) := hc.measurable_piecewise continuous_const.continuousOn measurableSet_Ioc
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
  have hInt : IntegrableOn g J := hTemp.2.1
  have hg₀ : 0 ≤ᵐ[volume.restrict J] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    have hlU : 2*l ≤ ε^2/32 := by linarith only [hl.2,htU]
    exact div_nonneg (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu hl.1 hlU hx).1.le hl.1.le
  change (∫⁻ l in Ioo 0 L, ENNReal.ofReal (timeKernel t l*stressHeatApply τ W l x)) ≤ _
  have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with y hy hz
    exact hy.trans ((le_abs_self _).trans hz)
  have hWi := obstacleWeight_integrable p pair u b M huM
  have hfM : ∀ᵐ y ∂τ, (|(weightedH2Value p q)| : Lp ℝ 2 τ) y ≤ M := by
    filter_upwards [Lp.coeFn_abs (weightedH2Value p q),hq] with y he hy
    exact he.trans_le hy
  have hC₀ : 0 ≤ C := by unfold C auxiliaryCorrectionCoeff; positivity
  have hMaj : (∫⁻ l in Ioo 0 L, ENNReal.ofReal (timeKernel t l*stressHeatApply τ W l x)) ≤
      ∫⁻ l in Ioo 0 L, ENNReal.ofReal (timeKernel t l*m l/l) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 L) measurableSet_Ioo] with l hl
    have hEq : m l = l*H l x := (hLin l ⟨hl.1,hl.2.le.trans hL⟩).2
    have hRi : Integrable (R l) τ := (obstacleWeight_integrable p pair (G l) 0 M
      (intrinsicAuxiliaryGraph_le_const hn p pair (pow_pos hε 2) l M hfM)).const_mul _
    have hH : stressHeatApply τ W l x ≤ H l x :=
      stressHeatApply_mono hn hl.1 hx pair.2.2.1.2.1 hWi (hWi.add hRi)
        (ae_of_all _ fun y => le_add_of_nonneg_right
          (mul_nonneg (mul_nonneg hC₀ (pow_nonneg hl.1.le _)) (obstacleWeight_nonneg _ _ _)))
    have hK : 0 ≤ timeKernel t l := by unfold timeKernel; positivity
    rw [hEq,show timeKernel t l*(l*H l x)/l = timeKernel t l*H l x by field_simp [hl.1.ne']]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hH hK)
  refine hMaj.trans ((lintegral_mono_set Ioo_subset_Ioi_self).trans ?_)
  rw [← hMel]
  change (∫⁻ r in J, ENNReal.ofReal (g r)) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hg₀]
  exact ENNReal.ofReal_le_ofReal hTemp.2.2.2

end YauGap.Moving
