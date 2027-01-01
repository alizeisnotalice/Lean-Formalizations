module

public import Gap.Geometry.CommonCutoffMainBudget
public import Gap.Geometry.CommonCutoffTransition
public import Gap.Moving.CompactHeatMoment

/-! # The actual common W17 estimate with one fixed logarithmic-time budget -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Endpoint YauGap.Moving
  YauGap.Transport YauGap.Comparison
open scoped ContDiff Topology InnerProductSpace ENNReal NNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def actualCommonCutoffEnergy (S : CommonPhysicalSources hn p pair s ι)
    (f : Lp ℝ 2 (weighted ρ)) (t : ℝ) : ℝ :=
  let χ := sharpHighMovingCutoff s t (S.scale t)
  let J := stressHeatPrimitiveGradient (weighted ρ) f t (cutoffTime t)
  ∫ x,⟪(1-χ x) • commonGradient S x+S.weight x • (-gradS χ x),A x (J x)⟫_ℝ ∂weighted ρ

def commonCutoffErrorConstant (C D : ℝ) : ℝ :=
  let K := 192*C*Real.exp 1935000+bandHeatConstant C
  let B := 2*(24*C*Real.exp 1935000)*K
  ((145/2:ℝ)*(96/95:ℝ)*K+(384/191:ℝ)*Real.sqrt B)*(68*D/Real.log 2)

set_option maxHeartbeats 1500000 in
theorem actual_common_cutoff_error_terms (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {c C t : ℝ} (hc : 0 < c) (hcc : c ≤ C) (ht : 0 < t) (ht₁ : t ≤ 1) (htU : 2*t ≤ S.U)
    (hSmall : C*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    (hCut : 2*cutoffTime t ≤ S.U) (hN : (10^9 : ℝ)*9 ≤ -Real.log t)
    (hLog : Real.log C ≤ 3*(-Real.log t)) {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition)
    (K : ι → ℝ) (hK : ∀ i ∈ S.indices, ‖weightedH2Value p (S.component i).q‖^2 ≤ K i)
    (hE : ∀ i ∈ S.indices, (∫ x,⟪A x (roundH2Gradient (S.component i).u x),
      roundH2Gradient (S.component i).u x⟫_ℝ ∂weighted ρ) ≤ 9*K i)
    {B : ℝ} (hB : 0 ≤ B) {f : Lp ℝ 2 (weighted ρ)}
    (hf₀ : 0 ≤ᵐ[weighted ρ] (f : Amb n → ℝ)) (hf₁ : ∀ᵐ x ∂weighted ρ, f x ≤ B)
    (hF : (weighted ρ).withDensity (fun y => ENNReal.ofReal (f y)) ≤
      S.law.restrict (centralBand c C s S.scale t)) :
    let χ := sharpHighMovingCutoff s t (S.scale t)
    |actualCommonCutoffEnergy S f t| ≤
      |∫ x,commonStressSource S x*((1-χ x)*stressHeatPrimitive (weighted ρ) f t (cutoffTime t) x) ∂weighted ρ|+
      commonCutoffErrorConstant C (D:ℝ)*s*commonWeightEnergyBudget S K*t^3 := by
  let τ := weighted ρ
  let v := S.scale t
  let χ := sharpHighMovingCutoff s t v
  let J := stressHeatPrimitive τ f t (cutoffTime t)
  let dJ := stressHeatPrimitiveGradient τ f t (cutoffTime t)
  let Q₁ := ∫ x,commonStressSource S x*((1-χ x)*J x) ∂τ
  let Q₂ := ∫ x,J x*⟪commonGradient S x,A x (-gradS χ x)⟫_ℝ ∂τ
  let Q₃ := ∫ x,S.weight x*⟪-gradS χ x,A x (dJ x)⟫_ℝ ∂τ
  let C₀' := (96/95:ℝ)*(192*C*Real.exp 1935000+bandHeatConstant C)
  let B₀ := (384/191:ℝ)*Real.sqrt (2*(24*C*Real.exp 1935000)*(192*C*Real.exp 1935000+bandHeatConstant C))
  let P₀ := 68*(D:ℝ)/Real.log 2
  let E := commonWeightEnergyBudget S K
  have hC := hc.trans_le hcc
  have hC₀' : 0 ≤ C₀' := by unfold C₀' bandHeatConstant; positivity
  have hB₀ : 0 ≤ B₀ := by unfold B₀; positivity
  have hP₀ : 0 ≤ P₀ := div_nonneg (by positivity) (Real.log_pos (by norm_num)).le
  have hE₀ : 0 ≤ E := commonWeightEnergyBudget_nonneg S K hK
  have hF₀ : 0 ≤ C₀'*s*t^8 := by positivity
  have hF₁ : 0 ≤ B₀*s*t^4/Real.sqrt t := by positivity
  have hHigh (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (hLv : (t^18)⁻¹ ≤ v x/s) :
      |J x| ≤ C₀'*s*t^8 ∧ ‖dJ x‖ ≤ B₀*s*t^4/Real.sqrt t := by
    have h := common_primitive_high_bounds S hs hc hcc ht htU hSmall hCut 8
      (by norm_num at hN ⊢; exact hN) hLog hx hf₀ hF hLv
    refine ⟨h.1,?_⟩
    apply (le_div_iff₀ (Real.sqrt_pos.2 ht)).mpr
    rw [mul_comm]
    have hS : Real.sqrt (t^8) = t^4 := by
      rw [show t^8=(t^4)^2 by ring,Real.sqrt_sq (pow_nonneg ht.le _)]
    have hh := h.2
    change Real.sqrt t*‖dJ x‖ ≤ B₀*s*Real.sqrt (t^8:ℝ) at hh
    rwa [hS] at hh
  have hTrans := common_cutoff_transition_bound S hs K hK hE ht htU hD hF₀ hF₁ hHigh
  have hp₂ : |Q₂| ≤ ((145/2:ℝ)*C₀'*P₀)*s*E*t^3 := by
    have hS : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
    have hS₁ : Real.sqrt t ≤ 1 := (Real.sqrt_le_one).mpr ht₁
    have hSt : t ≤ Real.sqrt t := by
      nlinarith only [Real.sq_sqrt ht.le,mul_le_of_le_one_right hS.le hS₁]
    have hRat : t^8/Real.sqrt t ≤ t^3 := by
      calc
        t^8/Real.sqrt t ≤ t^8/t := div_le_div_of_nonneg_left (pow_nonneg ht.le _) ht hSt
        _ = t^7 := by field_simp
        _ ≤ t^3 := by
          rw [show t^7=t^3*t^4 by ring]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.le ht₁)
    have hh := hTrans.1
    change |Q₂| ≤ (145/2:ℝ)*(C₀'*s*t^8)*(P₀/Real.sqrt t)*E at hh
    refine hh.trans ((show (145/2:ℝ)*(C₀'*s*t^8)*(P₀/Real.sqrt t)*E =
      ((145/2:ℝ)*C₀'*P₀)*s*E*(t^8/Real.sqrt t) by ring).trans_le
        (mul_le_mul_of_nonneg_left hRat (by positivity)))
  have hp₃ : |Q₃| ≤ (B₀*P₀)*s*E*t^3 := by
    have hh := hTrans.2
    change |Q₃| ≤ (B₀*s*t^4/Real.sqrt t)*(P₀/Real.sqrt t)*E at hh
    refine hh.trans_eq ?_
    rw [div_mul_div_comm,← pow_two,Real.sq_sqrt ht.le]
    field_simp
  have he : actualCommonCutoffEnergy S f t = Q₁-Q₂+Q₃ :=
    actual_common_cutoff_energy_identity S hs ht htU (Real.rpow_pos_of_pos ht _) hB hf₀ hf₁
  change |actualCommonCutoffEnergy S f t| ≤ |Q₁|+commonCutoffErrorConstant C (D:ℝ)*s*E*t^3
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub Q₁ Q₂) le_rfl).trans ?_)
  have hh : |Q₁|+|Q₂|+|Q₃| ≤ |Q₁|+((145/2:ℝ)*C₀'*P₀)*s*E*t^3+(B₀*P₀)*s*E*t^3 :=
    add_le_add (add_le_add le_rfl hp₂) hp₃
  exact hh.trans_eq (by unfold commonCutoffErrorConstant C₀' B₀ P₀; ring)

end YauGap.Geometry
