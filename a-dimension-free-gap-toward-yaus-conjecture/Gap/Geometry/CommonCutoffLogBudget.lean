module

public import Gap.Geometry.CommonCutoffEnergyBudget

/-! # Full W17 bound for the true common high-truncated weight -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Endpoint YauGap.Moving
  YauGap.Transport YauGap.Comparison
open scoped ContDiff Topology InnerProductSpace ENNReal NNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem commonCutoffErrorConstant_nonneg {C D : ℝ} (hC : 0 < C) (hD : 0 ≤ D) :
    0 ≤ commonCutoffErrorConstant C D := by
  have hLog := (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  unfold commonCutoffErrorConstant bandHeatConstant
  positivity

theorem logTime_cube_lintegral {T : ℝ} (hT : 0 < T) :
    (∫⁻ t,ENNReal.ofReal (t^3) ∂logTime T) = ENNReal.ofReal (T^3/3) := by
  rw [logTime_formula hT]
  have h := log_time_power_lintegral (a := 3) (by norm_num) hT
  rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast] at h
  simp_rw [Real.rpow_natCast] at h
  exact h

set_option maxHeartbeats 1300000 in
theorem actual_common_cutoff_energy_log_budget (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {c C T : ℝ} (hc : 0 < c) (hcc : c ≤ C) (hT : 0 < T) (hT₁ : T ≤ 1) (hTU : 2*T ≤ S.U)
    (hSmall : C*Real.exp 1920000*(2^52 : ℝ)*T^48 ≤ 1)
    (hCut : 2*cutoffTime T ≤ S.U) (hN : (10^9 : ℝ)*9 ≤ -Real.log T)
    (hLog : Real.log C ≤ 3*(-Real.log T)) {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition)
    (K : ι → ℝ) (hK : ∀ i ∈ S.indices, ‖weightedH2Value p (S.component i).q‖^2 ≤ K i)
    (hE : ∀ i ∈ S.indices, (∫ x,⟪A x (roundH2Gradient (S.component i).u x),
      roundH2Gradient (S.component i).u x⟫_ℝ ∂weighted ρ) ≤ 9*K i)
    {B : ℝ} (hB : 0 ≤ B) (f : ℝ → Lp ℝ 2 (weighted ρ))
    (hF : ∀ᵐ t ∂logTime T,
      (0 ≤ᵐ[weighted ρ] (f t : Amb n → ℝ)) ∧ (∀ᵐ x ∂weighted ρ, f t x ≤ B) ∧
      (weighted ρ).withDensity (fun y => ENNReal.ofReal (f t y)) ≤
        S.law.restrict (centralBand c C s S.scale t)) :
    (∫⁻ t,ENNReal.ofReal |actualCommonCutoffEnergy S (f t) t| ∂logTime T) ≤
      ENNReal.ofReal (commonPositivePrimitiveConstant c C*s*commonStressVariationBudget S K+
        commonCutoffErrorConstant C (D:ℝ)*s*commonWeightEnergyBudget S K/3) := by
  let τ := weighted ρ
  let M t := ∫ x,commonStressSource S x*((1-sharpHighMovingCutoff s t (S.scale t) x)*
    stressHeatPrimitive τ (f t) t (cutoffTime t) x) ∂τ
  let F := commonPositivePrimitiveConstant c C*s*commonStressVariationBudget S K
  let E := commonCutoffErrorConstant C (D:ℝ)*s*commonWeightEnergyBudget S K
  let ν := logTime T
  have hC := hc.trans_le hcc
  have hE₀ : 0 ≤ E := mul_nonneg (mul_nonneg (commonCutoffErrorConstant_nonneg hC D.coe_nonneg) hs.le)
    (commonWeightEnergyBudget_nonneg S K hK)
  have hM : (∫⁻ t,ENNReal.ofReal |M t| ∂ν) ≤ ENNReal.ofReal F :=
    actual_common_cutoff_main_budget S hs hc hcc hT hTU hSmall K hK hE f
      (hF.mono fun _ h => ⟨h.1,h.2.2⟩)
  have hF₀ : 0 ≤ F := by
    have hK₀ : ∀ i ∈ S.indices, 0 ≤ K i := fun i hi => (sq_nonneg _).trans (hK i hi)
    have hV : 0 ≤ commonStressVariationBudget S K := Finset.sum_nonneg fun i hi => by
      have hε := (S.component i).ε_pos.le
      have hKi := hK₀ i hi
      have hci := (S.positive i hi).le
      positivity
    have hO := commonGaussianOccupationConstant_nonneg hc hcc
    unfold F commonPositivePrimitiveConstant
    positivity
  have hPt : ∀ᵐ t ∂ν, ENNReal.ofReal |actualCommonCutoffEnergy S (f t) t| ≤
      ENNReal.ofReal |M t|+ENNReal.ofReal (E*t^3) := by
    filter_upwards [ae_time T,hF] with t ht hFt
    have hTU' : 2*t ≤ S.U := (mul_le_mul_of_nonneg_left ht.2 (by norm_num)).trans hTU
    have hS' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48)
      (show 0 ≤ C*Real.exp 1920000*(2^52:ℝ) by positivity)).trans hSmall
    have hCut' : 2*cutoffTime t ≤ S.U := (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht.1.le ht.2 (show (0:ℝ) ≤ 11/12 by norm_num)) (by norm_num)).trans hCut
    have hLog' := Real.log_le_log ht.1 ht.2
    have hN' : (10^9 : ℝ)*9 ≤ -Real.log t := by linarith only [hN,hLog']
    have hLog'' : Real.log C ≤ 3*(-Real.log t) := by linarith only [hLog,hLog']
    have hh : |actualCommonCutoffEnergy S (f t) t| ≤ |M t|+E*t^3 :=
      actual_common_cutoff_error_terms S hs hc hcc ht.1 (ht.2.trans hT₁) hTU' hS' hCut' hN' hLog''
        hD K hK hE hB hFt.1 hFt.2.1 hFt.2.2
    exact (ENNReal.ofReal_le_ofReal hh).trans ENNReal.ofReal_add_le
  refine (lintegral_mono_ae hPt).trans ?_
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal (E*t^3)) := by fun_prop
  rw [lintegral_add_right _ hm]
  have hQ : (∫⁻ t,ENNReal.ofReal (E*t^3) ∂ν) ≤ ENNReal.ofReal (E/3) := by
    simp_rw [ENNReal.ofReal_mul hE₀]
    have hm : Measurable (fun t : ℝ => ENNReal.ofReal (t^3)) := by fun_prop
    rw [lintegral_const_mul _ hm,logTime_cube_lintegral hT,← ENNReal.ofReal_mul hE₀]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_one₀ hT.le hT₁) (by norm_num : (0:ℝ) ≤ 3)) hE₀).trans_eq (by ring))
  exact (add_le_add hM hQ).trans_eq
    ((ENNReal.ofReal_add hF₀ (div_nonneg hE₀ (by norm_num))).symm)

end YauGap.Geometry
