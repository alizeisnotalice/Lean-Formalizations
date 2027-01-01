module

public import Gap.Moving.ActualCrossingUnique
public import Gap.Moving.ActualScaleJointDerivative
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace ContinuousLinearMap
open scoped ContDiff Topology

namespace YauGap.Moving

/-- The derivative of the actual crossing time at each central interior
point, along with the dimension-free gradient bound for its square root. -/
theorem actual_central_crossing_derivative {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {t α : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    v t x ≤ scaleCeiling s t/(2^52 : ℝ) → v t x = α*s →
    let d := deriv (fun l => v l x) t
    ∃ T : Amb n → ℝ, T x = t ∧ (∀ᶠ y in 𝓝 x, v (T y) y = α*s) ∧
      HasFDerivAt T (-(d⁻¹) • fderiv ℝ (v t) x) x ∧
      ‖gradS (Real.sqrt ∘ T) x‖ ≤ 136 := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let f := fun (r : Amb n × ℝ) => v r.2 r.1
  let d := deriv (fun l => v l x) t
  change v t x ≤ scaleCeiling s t/(2^52:ℝ) → v t x = α*s →
    ∃ T : Amb n → ℝ, T x = t ∧ (∀ᶠ y in 𝓝 x, v (T y) y = α*s) ∧
      HasFDerivAt T (-(d⁻¹) • fderiv ℝ (v t) x) x ∧ ‖gradS (Real.sqrt ∘ T) x‖ ≤ 136
  intro hAct hα
  have htU' : t < ε^2/32 := by linarith only [ht,htU]
  have hV := actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx
  have hv : 0 < v t x := hV.1
  have hTime : HasDerivAt (fun l => v l x) d t :=
    (actual_moving_scale_hasDerivAt hn p pair hs hε hb hM u q hq hu ht htU' hx).differentiableAt.hasDerivAt
  have hLog := (hV.2.2 hAct).1
  change (1/4:ℝ) ≤ t*deriv (fun l => Real.log (v l x)) t at hLog
  rw [(hTime.log hv.ne').deriv,← mul_div_assoc] at hLog
  have hdLower := (le_div_iff₀ hv).mp hLog
  have hd : 0 < d := by
    have hPos : 0 < t*d := (mul_pos (by norm_num : (0:ℝ)<1/4) hv).trans_le hdLower
    exact pos_of_mul_pos_right hPos ht.le
  let D := fderiv ℝ f (x,t)
  let A₁ := D.comp (inl ℝ (Amb n) ℝ)
  let A₂ := D.comp (inr ℝ (Amb n) ℝ)
  have hD : HasStrictFDerivAt f D (x,t) :=
    actual_moving_scale_strict_joint_derivative hn p pair hs hε hM u q hq hu ht htU' x
  have hI₂ : HasFDerivAt (fun l : ℝ => (x,l)) (inr ℝ (Amb n) ℝ) t := by
    change HasFDerivAt (fun l : ℝ => (x,l))
      ((0 : ℝ →L[ℝ] Amb n).prod (ContinuousLinearMap.id ℝ ℝ)) t
    exact (hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)
  have hI₁ : HasFDerivAt (fun y : Amb n => (y,t)) (inl ℝ (Amb n) ℝ) x := by
    change HasFDerivAt (fun y : Amb n => (y,t))
      ((ContinuousLinearMap.id ℝ (Amb n)).prod (0 : Amb n →L[ℝ] ℝ)) x
    exact (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have h₂ : A₂ = d • ContinuousLinearMap.id ℝ ℝ := by
    have he := hD.hasFDerivAt.comp t hI₂
    change HasFDerivAt (fun l => v l x) A₂ t at he
    rw [← he.fderiv,hTime.hasFDerivAt.fderiv]
    apply ContinuousLinearMap.ext
    intro l
    change l*d = d*l
    exact mul_comm _ _
  have h₁ : A₁ = fderiv ℝ (v t) x := (hD.hasFDerivAt.comp x hI₁).fderiv.symm
  let inv := d⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hFwd : A₂.comp inv = ContinuousLinearMap.id ℝ ℝ := by
    rw [h₂]
    apply ContinuousLinearMap.ext
    intro l
    change d*(d⁻¹*l) = l
    rw [← mul_assoc,mul_inv_cancel₀ hd.ne',one_mul]
  have hBwd : inv.comp A₂ = ContinuousLinearMap.id ℝ ℝ := by
    rw [h₂]
    apply ContinuousLinearMap.ext
    intro l
    change d⁻¹*(d*l) = l
    rw [← mul_assoc,inv_mul_cancel₀ hd.ne',one_mul]
  have hInv : A₂.IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse hFwd hBwd
  let T := hD.implicitFunctionOfProdDomain hInv
  have hTset : ∀ᶠ y in 𝓝 x, v (T y) y = α*s := (hD.eventually_apply_implicitFunctionOfProdDomain hInv).mono
    (fun y hy => hy.trans hα)
  have hTx : T x = t :=
    ((hD.eventually_apply_eq_iff_implicitFunctionOfProdDomain hInv).self_of_nhds).mp rfl
  have hTd := (hD.hasStrictFDerivAt_implicitFunctionOfProdDomain hInv).hasFDerivAt
  change HasFDerivAt T ((-A₂.inverse).comp A₁) x at hTd
  rw [ContinuousLinearMap.inverse_eq hFwd hBwd,h₁] at hTd
  have hE : (-inv).comp (fderiv ℝ (v t) x) = -(d⁻¹) • fderiv ℝ (v t) x := by
    ext l
    simp [inv]
  rw [hE] at hTd
  refine ⟨T,hTx,hTset,hTd,?_⟩
  have hR := (Real.hasDerivAt_sqrt (show T x ≠ 0 by rw [hTx]; exact ht.ne')).comp_hasFDerivAt x hTd
  rw [hTx] at hR
  have hGr : gradS (Real.sqrt ∘ T) x =
      (-(1/(2*Real.sqrt t)*d⁻¹)) • gradS (v t) x := by
    unfold gradS gradient
    rw [hR.fderiv,smul_smul,map_smul,map_smul,mul_neg]
  have hSat := (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht htU'.le hx).1
  change t*‖gradS (v t) x‖^2 ≤ 4608*(v t x)^2 at hSat
  have ht' := Real.sqrt_pos.mpr ht
  have hGrad : Real.sqrt t*‖gradS (v t) x‖ ≤ 68*v t x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt ht.le]
    nlinarith only [hSat,sq_nonneg (v t x)]
  rw [hGr,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity)]
  have hL : ‖gradS (v t) x‖ ≤ 136*(2*Real.sqrt t*d) := by
    apply (mul_le_mul_iff_right₀ ht').mp
    change Real.sqrt t*‖gradS (v t) x‖ ≤ Real.sqrt t*((136:ℝ)*(2*Real.sqrt t*d))
    have hRight : Real.sqrt t*((136:ℝ)*(2*Real.sqrt t*d)) = 272*(t*d) := by
      calc
        _ = 272*(Real.sqrt t)^2*d := by ring
        _ = _ := by rw [Real.sq_sqrt ht.le,mul_assoc]
    rw [hRight]
    linarith only [hGrad,hdLower]
  have he : (1/(2*Real.sqrt t)*d⁻¹)*‖gradS (v t) x‖ =
      ‖gradS (v t) x‖/(2*Real.sqrt t*d) := by
    field_simp [ht'.ne',hd.ne']
  rw [he]
  exact (div_le_iff₀ (by positivity)).mpr hL

end YauGap.Moving
