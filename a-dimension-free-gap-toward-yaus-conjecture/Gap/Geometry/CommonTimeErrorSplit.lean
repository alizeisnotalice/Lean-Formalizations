module

public import Gap.Geometry.CommonPrimitiveErrorSplit
public import Gap.Geometry.CommonAuxiliaryGradientBudget
public import Gap.Geometry.CommonWeakTangential
public import Gap.Moving.ActualTimeErrorSplit

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace TensorProduct YauGap.Selection
  YauGap.Moving YauGap.Endpoint YauGap.Heat
open scoped ContDiff Topology TensorProduct

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1400000 in
/-- Exact decomposition of the original moving common normal time error. -/
theorem common_moving_time_error_split (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t L C₀ : ℝ} (ht : 0 < t) (hC : 0 < C₀) (htL : t ≤ L) (hL : L ≤ 2*cutoffTime t)
    (htU : 2*t ≤ Q.U) (hCut : 4*cutoffTime t ≤ Q.U)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (e : Amb n ⊗[ℝ] Amb n)
    (hv : Q.scale t x ≤ C₀*s) :
    let P := (lineComplement e).comp (sphereBivectorCLM n x)
    let m := activeSaturation s Q.raw
    let R := commonHeatedCorrection Q
    let w := movingHeatTimeDensity t
    movingBivectorError n (weighted ρ) A Q.weight Q.scale t L x e =
      P (∫ l in Ioc L Q.U,w l • gradS (m l) x)+
      (∫ l in Ioc t L,(w l*l) • lineComplement e (commonTangentialHeat Q l x))+
      P (∫ l in Ioc t L,(w l*l) • gradS (R l) x) := by
  intro P m HR w
  let τ := weighted ρ
  let W := Q.weight
  let U := Q.U
  let v := Q.scale
  let H := Q.raw
  let R := Q.correction
  let S := fun l => w l • gradS (m l) x
  let T := fun l => (w l*l) • lineComplement e (commonTangentialHeat Q l x)
  let B := fun l => (w l*l) • gradS (fun y => stressHeatApply τ (R l) l y) x
  let N := fun l => (w l*l) • lineComplement e (normalScoreVector n τ A W l x)
  let J := Ioc t L
  let J' := Ioc L U
  let J₀ := Icc t L
  change
    P (gradS (v t) x)-(∫ l in J, N l) =
    P (∫ l in J', S l)+(∫ l in J, T l)+P (∫ l in J, B l)
  have hLU' : 2*L ≤ U := by dsimp only [U]; linarith only [hCut,hL]
  have hLU : L ≤ U := by linarith only [hLU',ht,htL]
  have hS := common_gradient_time_integral Q hs ht (htL.trans hLU) x
  change IntervalIntegrable S volume t U ∧ gradS (v t) x = ∫ l in t..U, S l at hS
  have hSi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le (htL.trans hLU)).mp hS.1
  have hSi : IntegrableOn S J := hSi'.mono_set (fun _ hl => ⟨hl.1,hl.2.trans hLU⟩)
  have hSi₂ : IntegrableOn S J' := hSi'.mono_set (fun _ hl => ⟨htL.trans_lt hl.1,hl.2⟩)
  have hSsplit : gradS (v t) x = (∫ l in J, S l)+(∫ l in J', S l) := by
    rw [hS.2,← intervalIntegral.integral_of_le htL,← intervalIntegral.integral_of_le hLU]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le htL).mpr hSi)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hLU).mpr hSi₂)).symm
  have hlin := actual_common_central_early_linear Q hs ht hC htU hCut htSmall hSmall hx hv
  have hW : MemLp W 2 τ :=
    (actual_common_weight_HOne Q hs.le).1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hWi := commonWeight_integrable Q hs.le
  have hw : ContinuousOn w J₀ := continuousOn_const.div (continuous_id.pow 97).continuousOn
    (fun l hl => pow_ne_zero _ (ht.trans_le hl.1).ne')
  have hWL : ContinuousOn (fun l => w l*l) J₀ := hw.mul continuousOn_id
  have hTc : ContinuousOn T J₀ := hWL.smul ((lineComplement e).continuous.comp_continuousOn
    (common_tangential_heat_continuous Q hs ht hx))
  have hBc : ContinuousOn B J₀ := hWL.smul
    (common_auxiliary_gradient_time_continuous Q hs ht hLU x)
  have hNc : ContinuousOn N J₀ := hWL.smul ((lineComplement e).continuous.comp_continuousOn
    (weak_score_time_continuous hn pair (L := L) ht hx hW e).2.2)
  have hTi : IntegrableOn T J := (hTc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hBi : IntegrableOn B J := (hBc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hNi : IntegrableOn N J := (hNc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hSplit (l : ℝ) (hl : l ∈ J) : P (S l) = T l+N l+P (B l) := by
    have hl₀ := ht.trans hl.1
    have hAct := (hlin l ⟨hl₀,hl.2.trans hL⟩).1
    have hGrad := common_active_saturation_gradient Q hs hl₀
      (hl.2.trans hLU) hx hAct
    let H₁ := fun y => stressHeatApply τ W l y
    let H₂ := fun y => stressHeatApply τ (R l) l y
    have hlU : l ∈ Ioc 0 Q.U := ⟨hl₀,hl.2.trans hLU⟩
    have hRi := (Q.correction_integral_bound hlU).1
    have hSplit : H l = H₁+H₂ := by
      funext y
      change Q.raw l y = _
      rw [Q.raw_eq_density hlU,Q.density_eq_stressHeat hs.le hlU]
      exact stressHeatApply_add hn hl₀ pair.2.2.1.2.1 hWi hRi
    have hd₁ := stressHeatApply_hasFDerivAt hn pair hl₀ hWi x
    have hd₂ := stressHeatApply_hasFDerivAt hn pair hl₀ hRi x
    have hGradSplit : gradS (H l) x = gradS H₁ x+gradS H₂ x := by
      rw [hSplit]
      unfold gradS gradient
      rw [(hd₁.add hd₂).fderiv,hd₁.fderiv,hd₂.fderiv,map_add,map_add]
    have hBiv := common_tangential_heat_split Q hs hl₀ x
    change sphereBivector n x (gradS H₁ x) =
      commonTangentialHeat Q l x+normalScoreVector n τ A W l x at hBiv
    have hPE : P (gradS H₁ x) =
      lineComplement e (commonTangentialHeat Q l x)+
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

end YauGap.Geometry
