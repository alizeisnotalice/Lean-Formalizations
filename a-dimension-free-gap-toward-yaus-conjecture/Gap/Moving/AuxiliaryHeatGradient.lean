module

public import Gap.Moving.AuxiliaryOnlyScore
public import Gap.Moving.ActualMovingGradient

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

namespace YauGap.Moving

open YauGap.Geometry YauGap.Heat

set_option maxHeartbeats 800000 in
/-- The true auxiliary density's gradient has its own positive
derivative budget, independent of the obstacle source. -/
theorem auxiliary_heat_gradient_derivative {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {θ C M : ℝ} (hθ : 0 < θ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    {f : Lp ℝ 2 (weighted ρ)} (hf : 0 ≤ f) (hfM : ∀ᵐ y ∂weighted ρ, f y ≤ M)
    {l : ℝ} (hl : 0 < l) (hlθ : l ≤ θ/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let τ := weighted ρ
    let G := intrinsicAuxiliaryGraph hn p pair hθ f
    let R := fun r => auxiliaryQuartic C r p (G r)
    let H := fun r => stressHeatApply τ (R r) r
    ‖gradS (H l) x‖^2 ≤ 4*(H l x)*deriv (fun r => H r x) l := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let G := intrinsicAuxiliaryGraph hn p pair hθ f
  let R := fun r => auxiliaryQuartic C r p (G r)
  let H := fun r => stressHeatApply τ (R r) r
  let c := C*l^4
  let Q := obstacleWeight 0 (weightedH2Value p (G l))
  let E := obstacleRelativeEnergy 0 p A (G l)
  let U := stressHeatApply τ Q l x
  let V := stressHeatApply τ E l x
  let N := ∫ y, normalHeatScore A l x y*Q y ∂τ
  let hdot := deriv (fun r => H r x) l
  let g := gradS (fun y => stressHeatApply τ Q l y) x
  have hc : 0 ≤ c := mul_nonneg hC (pow_nonneg hl.le _)
  have hG := intrinsicAuxiliaryGraph_le_const hn p pair hθ l M hfM
  have hQi := obstacleWeight_integrable p pair (G l) 0 M hG
  have hQ₀ : 0 ≤ᵐ[τ] Q := ae_of_all _ fun _ => obstacleWeight_nonneg _ _ _
  have hU := stressHeatApply_nonneg hn hl hx pair.2.2.1.2.1 hQ₀
  have hV := stressHeatApply_nonneg hn hl hx pair.2.2.1.2.1 (obstacleRelativeEnergy_nonneg p pair (G l) 0)
  have hN : 0 ≤ N := by
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1,hQ₀] with y hy hA hQ
    exact mul_nonneg (div_nonneg (complement_pos hn hy hA _) (kernel_positive hn hl hx hy).le) hQ
  have hHe : H l = c • stressHeatApply τ Q l := by
    funext y
    change stressHeatApply τ (c • Q) l y = _
    rw [stressHeatApply_smul]
    rfl
  have hRt : 0 ≤ stressHeatApply τ (auxiliaryQuartic_dot C l p pair (G l)) l x := by
    apply stressHeatApply_nonneg hn hl hx pair.2.2.1.2.1
    filter_upwards [auxiliaryQuartic_dot_lower hn p pair hθ hf hC hl,hQ₀] with y hy hz
    have hp : 0 ≤ 4/l-8/θ := by
      exact sub_nonneg.mpr ((div_le_div_iff₀ hθ hl).mpr (by linarith only [hθ,hlθ]))
    exact (mul_nonneg hp (mul_nonneg hc hz)).trans hy
  have hScore := (auxiliary_only_heat_score_with_energy hn p pair hθ hC hM hf hfM hl hlθ hx).2.2.1
  let Rt := auxiliaryQuartic_dot C l p pair (G l)
  change (∫ y, normalHeatScore A l x y*R l y ∂τ)+(1/2)*stressHeatApply τ Rt l x+
    (3/2)*H l x/l+(3/4)*stressHeatApply τ (auxiliaryQuartic_E C l p A (G l)) l x ≤ hdot at hScore
  have hNQ : (∫ y, normalHeatScore A l x y*R l y ∂τ) = c*N := by
    change (∫ y, normalHeatScore A l x y*(c*Q y) ∂τ) = c*∫ y, normalHeatScore A l x y*Q y ∂τ
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by ring
  have hEQ : auxiliaryQuartic_E C l p A (G l) = c • E := rfl
  rw [hNQ,hEQ,stressHeatApply_smul,hHe] at hScore
  change c*N+(1/2)*stressHeatApply τ Rt l x+(3/2)*(c*U)/l+(3/4)*(c*V) ≤ hdot at hScore
  have hD₀ : 0 ≤ (3/2:ℝ)*(c*U)/l := by positivity
  have hBudget : c*(V+N) ≤ 2*hdot := by
    nlinarith only [hScore,hD₀,hRt,mul_nonneg hc hV,mul_nonneg hc hN]
  have hGradQ : ‖g‖^2 ≤ 2*U*(V+N) := by
    by_cases hg₀ : g = 0
    · rw [hg₀,norm_zero,zero_pow (by norm_num)]
      positivity
    · have hg : 0 < ‖g‖ := norm_pos_iff.mpr hg₀
      let e := ‖g‖⁻¹ • g
      have he : ‖e‖ = 1 := by
        rw [show e = ‖g‖⁻¹ • g from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hg.le),
          inv_mul_cancel₀ hg.ne']
      have hgT : ⟪x,g⟫ = 0 := (real_inner_comm _ _).trans (proj_tangent hn hx _)
      have heT : ⟪x,e⟫ = 0 := by rw [show e = ‖g‖⁻¹ • g from rfl,real_inner_smul_right,hgT,mul_zero]
      let a := (n:ℝ)⁻¹ • x
      obtain ⟨hK,hField⟩ := planeKilling_radius_direction hn hx he heT
      have hVd : fderiv ℝ (fun y => stressHeatApply τ Q l y) x (planeKilling a e x) = ‖g‖ := by
        change planeKilling a e x = e at hK
        rw [hK,← inner_gradS_tangent heT]
        change ⟪‖g‖⁻¹ • g,g⟫ = ‖g‖
        rw [real_inner_smul_left,real_inner_self_eq_norm_sq,pow_two,← mul_assoc,inv_mul_cancel₀ hg.ne',one_mul]
      have h := weak_quartic_directional_bound hn p pair (G l) 0 M hG hl hx a e hField
      change |fderiv ℝ (fun y => stressHeatApply τ Q l y) x (planeKilling a e x)| ≤
        Real.sqrt U*Real.sqrt V+Real.sqrt U*Real.sqrt N at h
      rw [hVd,abs_of_nonneg hg.le] at h
      have hSq := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [← mul_add,mul_pow,Real.sq_sqrt hU] at hSq
      apply hSq.trans
      have hh : (Real.sqrt V+Real.sqrt N)^2 ≤ 2*(V+N) := by
        nlinarith only [sq_nonneg (Real.sqrt V-Real.sqrt N),Real.sq_sqrt hV,Real.sq_sqrt hN]
      exact (mul_le_mul_of_nonneg_left hh hU).trans_eq (by ring)
  have hd := stressHeatApply_hasFDerivAt hn pair hl hQi x
  have hGrad : gradS (H l) x = c • g := by
    rw [hHe]
    change gradS (c • stressHeatApply τ Q l) x = c • gradS (stressHeatApply τ Q l) x
    change HasFDerivAt (stressHeatApply τ Q l) _ x at hd
    unfold gradS gradient
    rw [(hd.const_smul c).fderiv,hd.fderiv,map_smul,map_smul]
  change ‖gradS (H l) x‖^2 ≤ 4*(H l x)*hdot
  rw [hGrad,norm_smul,mul_pow,Real.norm_of_nonneg hc,hHe,Pi.smul_apply,smul_eq_mul]
  change c^2*‖g‖^2 ≤ 4*(c*U)*hdot
  calc
    _ ≤ c^2*(2*U*(V+N)) := mul_le_mul_of_nonneg_left hGradQ (sq_nonneg c)
    _ = (2*c*U)*(c*(V+N)) := by ring
    _ ≤ (2*c*U)*(2*hdot) := mul_le_mul_of_nonneg_left hBudget (by positivity)
    _ = _ := by ring

end YauGap.Moving
