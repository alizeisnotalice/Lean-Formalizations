module

public import Gap.Moving.ActualMovingLap
public import Gap.Moving.WeakQuarticHeatGrad

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff Topology

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

set_option maxHeartbeats 1000000 in
/-- The separate normal-score estimate for the positive auxiliary source.
In particular its heated derivative controls the time-motion source and
grows at least quadratically in physical heat time. -/
theorem auxiliary_only_heat_score_with_energy (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {θ C M : ℝ} (hθ : 0 < θ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    {f : Lp ℝ 2 (weighted ρ)} (hf : 0 ≤ f) (hfM : ∀ᵐ y ∂weighted ρ, f y ≤ M)
    {l : ℝ} (hl : 0 < l) (hlθ : l ≤ θ/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let τ := weighted ρ
    let G := intrinsicAuxiliaryGraph hn p pair hθ f
    let R := fun r => auxiliaryQuartic C r p (G r)
    let Rt := auxiliaryQuartic_dot C l p pair (G l)
    let Er := auxiliaryQuartic_E C l p A (G l)
    let F := fun r => stressHeatApply τ (R r) r x
    HasDerivAt F (stressHeatApply τ Rt l x+lapS (fun y => stressHeatApply τ (R l) l y) x) l ∧
      0 ≤ F l ∧
      (∫ y, normalHeatScore A l x y*R l y ∂τ)+(1/2)*stressHeatApply τ Rt l x+(3/2)*F l/l
        +(3/4)*stressHeatApply τ Er l x ≤ deriv F l ∧
      2*F l/l ≤ deriv F l := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let G := intrinsicAuxiliaryGraph hn p pair hθ f
  let R := fun r => auxiliaryQuartic C r p (G r)
  let Rt := auxiliaryQuartic_dot C l p pair (G l)
  let Lr := auxiliaryQuartic_L C l p pair (G l)
  let Er := auxiliaryQuartic_E C l p A (G l)
  let F := fun r => stressHeatApply τ (R r) r x
  let K := kernel n l x
  have hs := pair.2.2.1.2.1
  have hlθ' : 0 < θ-2*l := by linarith only [hθ,hlθ]
  have hG := intrinsicAuxiliaryGraph_le_const hn p pair hθ l M hfM
  have hRi : Integrable (R l) τ := (obstacleWeight_integrable p pair (G l) 0 M hG).const_mul (C*l^4)
  have hLi : Integrable Lr τ := (obstacleStressExpression_integrable p pair (G l) 0 M hG).const_mul (C*l^4)
  have hEi : Integrable Er τ := (obstacleRelativeEnergy_integrable p pair (G l) 0 M hG).const_mul (C*l^4)
  obtain ⟨a,_,ha⟩ := auxiliaryQuarticLp_hasDerivAt hn p pair hθ hM hf hfM C hl hlθ'
  have hRti : Integrable Rt τ := ((Lp.memLp a).integrable (by norm_num)).congr ha
  have hR₀ : 0 ≤ᵐ[τ] R l := ae_of_all _ (fun y => mul_nonneg (mul_nonneg hC (pow_nonneg hl.le _))
    (obstacleWeight_nonneg _ _ y))
  have hE₀ : 0 ≤ᵐ[τ] Er := (obstacleRelativeEnergy_nonneg p pair (G l) 0).mono
    fun y hy => mul_nonneg (mul_nonneg hC (pow_nonneg hl.le _)) hy
  have hMass : 0 ≤ F l := stressHeatApply_nonneg hn hl hx hs hR₀
  have hN₀ : 0 ≤ ∫ y, normalHeatScore A l x y*R l y ∂τ := by
    apply integral_nonneg_of_ae
    filter_upwards [hs,pair.2.2.1.2.2.2.1,hR₀] with y hy hA hR
    exact mul_nonneg (div_nonneg (complement_pos hn hy hA _) (kernel_positive hn hl hx hy).le) hR
  let E := (0 : Lp ℝ 2 τ)
  have hAE (r : ℝ) : (E+R r) =ᵐ[τ] R r := by
    filter_upwards [Lp.coeFn_zero ℝ 2 τ] with y hy
    change E y+R r y = R r y
    rw [show E y = 0 from hy,zero_add]
  have hFun : (fun r => stressHeatApply τ (E+R r) r x) = F := by
    funext r
    exact integral_congr_ae ((hAE r).mono fun y hy => congrArg (kernel n r x y * ·) hy)
  have hPair' := integral_congr_ae ((hAE l).mono fun y hy => congrArg (lapS K y * ·) hy)
  have hHd := moving_heat_density_hasDerivAt hn p pair hθ hM hf hfM E C hl hlθ' hx
  change HasDerivAt (fun r => stressHeatApply τ (E+R r) r x) (stressHeatApply τ Rt l x+
    ∫ y, lapS K y*(E+R l) y ∂τ) l at hHd
  rw [hFun,hPair',← stressHeatApply_lap hn pair hl hx hRi] at hHd
  have hStatic := integrated_normalHeatScore_le hn hl hx pair.2.2.1 pair.2.1.continuous hRi hR₀
  have hLap := stressHeatApply_lap hn pair hl hx hRi
  have hGr : (∫ y, Lop A K y*R l y ∂τ) = stressHeatApply τ Lr l x := by
    simpa only [stressHeatApply,mul_comm] using auxiliaryQuartic_weakGreen hn p pair C l (G l) M hG
      (kernel_slice hn hl x)
  have hDstat : deriv (fun r => stressHeatApply τ (R l) r x) l = ∫ y, lapS K y*R l y ∂τ :=
    (heat_integral_hasDerivAt hn hl hx hs hRi).deriv
  rw [hDstat,hGr,← hLap] at hStatic
  change (∫ y, normalHeatScore A l x y*R l y ∂τ) ≤
    lapS (fun y => stressHeatApply τ (R l) l y) x+stressHeatApply τ Lr l x+F l/(2*l) at hStatic
  have hSource : Lr = fun y => Rt y/2-(2/l)*R l y-(3/4)*Er y := by
    funext y
    have he := auxiliaryQuartic_identity p pair C l hl (G l) y
    change Rt y-Lr y = (1/2)*Rt y+2/l*R l y+(3/4)*Er y at he
    linarith only [he]
  have hSourceHeat : stressHeatApply τ Lr l x =
      (stressHeatApply τ Rt l x)/2-(2/l)*F l-(3/4)*stressHeatApply τ Er l x := by
    have hL : Lr = (1/2 : ℝ) • Rt+-((2/l) • R l)+-((3/4 : ℝ) • Er) := by
      rw [hSource]
      funext y
      simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [hL,stressHeatApply_add hn hl hs ((hRti.smul _).add (hRi.smul _).neg)
      (hEi.smul _).neg,stressHeatApply_add hn hl hs (hRti.smul _) (hRi.smul _).neg]
    rw [show -((2/l) • R l) = (-(2/l)) • R l from neg_smul _ _ |>.symm,
      show -((3/4:ℝ) • Er) = (-(3/4:ℝ)) • Er from neg_smul _ _ |>.symm]
    rw [stressHeatApply_smul,stressHeatApply_smul,stressHeatApply_smul]
    change (1/2)*stressHeatApply τ Rt l x+(-(2/l))*F l+(-(3/4))*stressHeatApply τ Er l x = _
    ring
  have hEh := stressHeatApply_nonneg hn hl hx hs hE₀
  have hQ : (∫ y, normalHeatScore A l x y*R l y ∂τ)+(1/2)*stressHeatApply τ Rt l x+(3/2)*F l/l
      +(3/4)*stressHeatApply τ Er l x ≤ deriv F l := by
    rw [hSourceHeat] at hStatic
    rw [hHd.deriv]
    rw [show F l/(2*l)=(1/2)*(F l/l) by ring] at hStatic
    rw [show (2/l)*F l=2*(F l/l) by ring] at hStatic
    rw [show (3/2)*F l/l=(3/2)*(F l/l) by ring]
    linarith only [hStatic,hEh]
  have hRt : (1/l)*F l ≤ stressHeatApply τ Rt l x := by
    have hL : 1/l ≤ 4/l-8/θ := by
      have h := (div_le_div_iff₀ hθ hl).mpr (show 8*l≤3*θ by linarith only [hlθ,hθ])
      rw [show (3:ℝ)/l=4/l-1/l by ring] at h
      linarith only [h]
    have hh := auxiliaryQuartic_dot_lower hn p pair hθ hf hC hl
    have hRi' : Integrable ((1/l : ℝ) • R l) τ := hRi.smul _
    have hMono := stressHeatApply_mono hn hl hx hs hRi' hRti (by
      filter_upwards [hh,hR₀] with y hy hRy
      exact (mul_le_mul_of_nonneg_right hL hRy).trans hy)
    rwa [stressHeatApply_smul] at hMono
  change _ ∧ 0 ≤ F l ∧ _ ∧ 2*F l/l ≤ deriv F l
  refine ⟨hHd,hMass,hQ,?_⟩
  rw [show (1/l)*F l=F l/l by ring] at hRt
  rw [show (3/2)*F l/l=(3/2)*(F l/l) by ring] at hQ
  rw [show 2*F l/l=2*(F l/l) by ring]
  linarith only [hQ,hRt,hN₀,hEh]

/-- The auxiliary source grows at least quadratically, with the exact
Euler correction retained in the formula for its derivative. -/
theorem auxiliary_only_heat_score (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {θ C M : ℝ} (hθ : 0 < θ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    {f : Lp ℝ 2 (weighted ρ)} (hf : 0 ≤ f) (hfM : ∀ᵐ y ∂weighted ρ, f y ≤ M)
    {l : ℝ} (hl : 0 < l) (hlθ : l ≤ θ/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let τ := weighted ρ
    let G := intrinsicAuxiliaryGraph hn p pair hθ f
    let R := fun r => auxiliaryQuartic C r p (G r)
    let Rt := auxiliaryQuartic_dot C l p pair (G l)
    let F := fun r => stressHeatApply τ (R r) r x
    HasDerivAt F (stressHeatApply τ Rt l x+lapS (fun y => stressHeatApply τ (R l) l y) x) l ∧
      0 ≤ F l ∧
      (∫ y, normalHeatScore A l x y*R l y ∂τ)+(1/2)*stressHeatApply τ Rt l x+(3/2)*F l/l
        ≤ deriv F l ∧
      2*F l/l ≤ deriv F l := by
  dsimp only
  have h := auxiliary_only_heat_score_with_energy hn p pair hθ hC hM hf hfM hl hlθ hx
  dsimp only at h
  have hEr : 0 ≤ stressHeatApply (weighted ρ)
      (auxiliaryQuartic_E C l p A (intrinsicAuxiliaryGraph hn p pair hθ f l)) l x := by
    apply stressHeatApply_nonneg hn hl hx pair.2.2.1.2.1
    filter_upwards [obstacleRelativeEnergy_nonneg p pair (intrinsicAuxiliaryGraph hn p pair hθ f l) 0]
      with y hy
    exact mul_nonneg (mul_nonneg hC (pow_nonneg hl.le _)) hy
  exact ⟨h.1,h.2.1,(le_add_of_nonneg_right (mul_nonneg (by norm_num) hEr)).trans h.2.2.1,h.2.2.2⟩

end YauGap.Moving
