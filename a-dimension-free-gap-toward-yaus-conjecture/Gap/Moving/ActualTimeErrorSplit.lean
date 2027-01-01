module

public import Gap.Moving.ActualTimeIdentity
public import Gap.Moving.ActualGradientTimeIntegral
public import Gap.Moving.ActualActiveGradient
public import Gap.Moving.EarlyTangentBudget
public import Gap.Moving.EarlyAuxiliaryGradient

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace TensorProduct
open scoped ContDiff TensorProduct

namespace YauGap.Moving

open YauGap.Heat Geometry

set_option maxHeartbeats 1000000 in
/-- The actual time-identity error is precisely the saturated tail,
the weak tangential heat source, and the auxiliary gradient. -/
theorem actual_moving_time_error_split {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {t L C₀ : ℝ} (ht : 0 < t) (hC : 0 < C₀) (htL : t ≤ L) (hL : L ≤ 2*cutoffTime t)
    (htU : 2*t ≤ ε^2/32) (hCut : 4*cutoffTime t ≤ ε^2/32)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (e : Amb n ⊗[ℝ] Amb n) :
    let U := ε^2/32
    let τ := weighted ρ
    let W := obstacleWeight b (weightedH2Value p u)
    let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
    let H := actualMovingDensity hn p pair hε b u q
    let m := activeSaturation s H
    let G := intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q|
    let R := fun l => auxiliaryQuartic (auxiliaryCorrectionCoeff ε) l p (G l)
    let P := (lineComplement e).comp (sphereBivectorCLM n x)
    let w := movingHeatTimeDensity t
    v t x ≤ C₀*s →
      movingBivectorError n τ A W v t L x e =
      P (∫ l in Ioc L U, w l • gradS (m l) x)+
      (∫ l in Ioc t L, (w l*l) • lineComplement e (weakQuarticTangentialVector p A u b l x))+
      P (∫ l in Ioc t L, (w l*l) • gradS (fun y => stressHeatApply τ (R l) l y) x) := by
  let U := ε^2/32
  let θ := ε^2
  let C := auxiliaryCorrectionCoeff ε
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let W := obstacleWeight b (weightedH2Value p u)
  let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
  let H := actualMovingDensity hn p pair hε b u q
  let m := activeSaturation s H
  let f := |weightedH2Value p q|
  let G := intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) f
  let R := fun l => auxiliaryQuartic C l p (G l)
  let P := (lineComplement e).comp (sphereBivectorCLM n x)
  let w := movingHeatTimeDensity t
  let S := fun l => w l • gradS (m l) x
  let T := fun l => (w l*l) • lineComplement e (weakQuarticTangentialVector p A u b l x)
  let B := fun l => (w l*l) • gradS (fun y => stressHeatApply τ (R l) l y) x
  let N := fun l => (w l*l) • lineComplement e (normalScoreVector n τ A W l x)
  let J := Ioc t L
  let J' := Ioc L U
  let J₀ := Icc t L
  change v t x ≤ C₀*s →
    P (gradS (v t) x)-(∫ l in J, N l) =
    P (∫ l in J', S l)+(∫ l in J, T l)+P (∫ l in J, B l)
  intro hv
  have hLU' : 2*L ≤ U := by dsimp only [U]; linarith only [hCut,hL]
  have hLU : L ≤ U := by linarith only [hLU',ht,htL]
  have hθL : 0 < θ-2*L := by
    change 0 < ε^2-2*L
    change 2*L ≤ ε^2/32 at hLU'
    linarith only [hLU',pow_pos hε 2]
  have hS := actual_gradient_time_integral hn p pair (b := b) hs hε hM u q hq hu ht (htL.trans hLU) x
  change IntervalIntegrable S volume t U ∧ gradS (v t) x = ∫ l in t..U, S l at hS
  have hSi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le (htL.trans hLU)).mp hS.1
  have hSi : IntegrableOn S J := hSi'.mono_set (fun _ hl => ⟨hl.1,hl.2.trans hLU⟩)
  have hSi₂ : IntegrableOn S J' := hSi'.mono_set (fun _ hl => ⟨htL.trans_lt hl.1,hl.2⟩)
  have hSsplit : gradS (v t) x = (∫ l in J, S l)+(∫ l in J', S l) := by
    rw [hS.2,← intervalIntegral.integral_of_le htL,← intervalIntegral.integral_of_le hLU]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le htL).mpr hSi)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hLU).mpr hSi₂)).symm
  have hlin := actual_central_early_linear hn p pair hs hε hb hM u q hq hq₀ hu ht hC
    htU hCut htSmall hSmall hx hv
  have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with y h₁ h₂
    exact h₁.trans ((le_abs_self _).trans h₂)
  have hW := obstacleWeight_memLp p pair u b M huM
  have hWi := hW.integrable (by norm_num)
  have hf : 0 ≤ f := abs_nonneg _
  have hfM : ∀ᵐ y ∂τ, f y ≤ M := by
    filter_upwards [Lp.coeFn_abs (weightedH2Value p q),hq] with y hfy hqy
    exact hfy.trans_le hqy
  have hR (l : ℝ) : Integrable (R l) τ := by
    have hQ := intrinsicAuxiliaryGraph_le_const hn p pair (pow_pos hε 2) l M hfM
    exact (obstacleWeight_integrable p pair (G l) 0 M hQ).const_mul _
  have hw : ContinuousOn w J₀ := continuousOn_const.div (continuous_id.pow 97).continuousOn
    (fun l hl => pow_ne_zero _ (ht.trans_le hl.1).ne')
  have hWL : ContinuousOn (fun l => w l*l) J₀ := hw.mul continuousOn_id
  have hTc : ContinuousOn T J₀ := hWL.smul ((lineComplement e).continuous.comp_continuousOn
    (weak_quartic_tangential_time_continuous hn p pair ht hx u b M huM e))
  have hBc : ContinuousOn B J₀ := hWL.smul
    (auxiliary_heat_gradient_time_continuous hn p pair (C := C) (pow_pos hε 2) hM hf hfM ht hθL x)
  have hNc : ContinuousOn N J₀ := hWL.smul ((lineComplement e).continuous.comp_continuousOn
    (weak_score_time_continuous hn pair ht hx hW e).2.2)
  have hTi : IntegrableOn T J := (hTc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hBi : IntegrableOn B J := (hBc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hNi : IntegrableOn N J := (hNc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hSplit (l : ℝ) (hl : l ∈ J) : P (S l) = T l+N l+P (B l) := by
    have hl₀ := ht.trans hl.1
    have hAct := (hlin l ⟨hl₀,hl.2.trans hL⟩).1
    have hGrad := actual_active_saturation_gradient hn p pair hs hε hb hM u q hq hq₀ hu hl₀
      (hl.2.trans hLU) hx hAct
    let H₁ := fun y => stressHeatApply τ W l y
    let H₂ := fun y => stressHeatApply τ (R l) l y
    have hSplit : H l = H₁+H₂ := by
      funext y
      exact stressHeatApply_add hn hl₀ pair.2.2.1.2.1 hWi (hR l)
    have hd₁ := stressHeatApply_hasFDerivAt hn pair hl₀ hWi x
    have hd₂ := stressHeatApply_hasFDerivAt hn pair hl₀ (hR l) x
    have hGradSplit : gradS (H l) x = gradS H₁ x+gradS H₂ x := by
      rw [hSplit]
      unfold gradS gradient
      rw [(hd₁.add hd₂).fderiv,hd₁.fderiv,hd₂.fderiv,map_add,map_add]
    have hBiv := stressHeatApply_quartic_bivector hn p pair hl₀ u b M huM x
    change sphereBivector n x (gradS H₁ x) =
      weakQuarticTangentialVector p A u b l x+normalScoreVector n τ A W l x at hBiv
    have hPE : P (gradS H₁ x) =
      lineComplement e (weakQuarticTangentialVector p A u b l x)+
        lineComplement e (normalScoreVector n τ A W l x) := by
      change lineComplement e (sphereBivector n x (gradS H₁ x)) = _
      rw [hBiv,map_add]
    change P (w l • gradS (m l) x) = _+_+P ((w l*l) • gradS H₂ x)
    change gradS (m l) x = l • gradS (H l) x at hGrad
    rw [hGrad,hGradSplit,smul_smul,map_smul,map_smul,map_add,hPE,smul_add,smul_add]
  have hE : P (∫ l in J, S l) = (∫ l in J, T l)+(∫ l in J, N l)+P (∫ l in J, B l) := by
    rw [← P.integral_comp_comm hSi,← P.integral_comp_comm hBi]
    have h := integral_congr_ae ((ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioc).mono hSplit)
    rw [h]
    have hTN : Integrable (fun l => T l+N l) (volume.restrict J) := hTi.add hNi
    rw [integral_add hTN (P.integrable_comp hBi),integral_add hTi hNi]
  rw [hSsplit,map_add,hE]
  abel

end YauGap.Moving
