module

public import Gap.Recovery.RadialDetector
public import Gap.Recovery.AnnulusNormalSource
public import Gap.Recovery.PositiveTraceVector

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry
open scoped ContDiff InnerProductSpace

variable {n : ℕ}

theorem radialDetector_commutes_proj {a : ℝ} (ha : 0 < a) {x w : Amb n}
    (hw : ⟪w,x⟫_ℝ = 0) (u : Amb n) :
    proj x (fderiv ℝ (radialDetector a) w u) =
      fderiv ℝ (radialDetector a) w (proj x u) := by
  by_cases hw₀ : w = 0
  · subst w
    rw [radialDetector_derivative_at_zero ha]
    simp
  rw [radialDetector_fderiv_nonzero a hw₀]
  let v : Amb n := ‖w‖⁻¹ • w
  have hTan : ⟪v, x⟫_ℝ = 0 := by rw [real_inner_smul_left, hw, mul_zero]
  have hv : proj x v = v := proj_eq_self_of_tangent hTan
  have hInner : ⟪v, proj x u⟫_ℝ = ⟪v,u⟫_ℝ := by rw [← proj_inner_swap, hv]
  let α := stoppedLength a ‖w‖ / ‖w‖
  let β := stopDerivative a ‖w‖ - α
  change proj x ((α • ContinuousLinearMap.id ℝ (Amb n) + β • InnerProductSpace.rankOne ℝ v v) u) =
    (α • ContinuousLinearMap.id ℝ (Amb n) + β • InnerProductSpace.rankOne ℝ v v) (proj x u)
  have hApply (z : Amb n) :
      (α • ContinuousLinearMap.id ℝ (Amb n) + β • InnerProductSpace.rankOne ℝ v v) z =
        α • z + β • (⟪v,z⟫_ℝ • v) := by simp
  simp only [hApply,map_add,map_smul,hv,hInner]

theorem covD_radialDetector {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    {a : ℝ} (ha : 0 < a) {x : Amb n} (hYx : ⟪Y x,x⟫_ℝ = 0) :
    covD (radialDetector a ∘ Y) x =
      (fderiv ℝ (radialDetector a) (Y x)).comp (covD Y x) := by
  have hD := ((radialDetector_contDiff ha).differentiable (by simp) (Y x)).hasFDerivAt
  have hF := (hY.differentiable (by simp) x).hasFDerivAt
  unfold covD
  rw [(hD.comp x hF).fderiv]
  apply ContinuousLinearMap.ext
  intro u
  exact radialDetector_commutes_proj ha hYx (fderiv ℝ Y x (proj x u))

theorem integral_divS_radialDetector_le (hn : 0 < n) {a s : ℝ} (ha : 0 < a)
    (hs : 0 ≤ s) {ψ : Amb n → ℝ} {Y : Amb n → Amb n}
    (hψ : ContDiff ℝ ∞ ψ) (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Y x,x⟫_ℝ = 0) :
    |∫ x, s*ψ x*divS (radialDetector a ∘ Y) x ∂round n| ≤
      2*s*a*(∫ x, ‖gradS ψ x‖ ∂round n) := by
  let V := radialDetector a ∘ Y
  have hV : ContDiff ℝ ∞ V := (radialDetector_contDiff ha).comp hY
  have hVT (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) : ⟪V x,x⟫_ℝ = 0 := by
    change ⟪(stoppedLength a ‖Y x‖/‖Y x‖) • Y x,x⟫_ℝ = 0
    rw [real_inner_smul_left,hTan x hx,mul_zero]
  have hProd (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) : ⟪ψ x • V x,x⟫_ℝ = 0 := by
    rw [real_inner_smul_left,hVT x hx,mul_zero]
  have hZ := integral_divS_eq_zero hn (hψ.smul hV) hProd
  have hEq : (∫ x, divS (fun z => ψ z • V z) x ∂round n) =
      ∫ x, ψ x * divS V x + ⟪gradS ψ x, V x⟫_ℝ ∂round n :=
    integral_congr_ae ((round_support n).mono fun x hx => divS_scalar_mul_tangent hψ hV (hVT x hx))
  have hInt₁ : Integrable (fun x => ψ x*divS V x) (round n) :=
    round_integrable_of_continuous (hψ.continuous.mul (contDiff_divS hV).continuous)
  have hInt₂ : Integrable (fun x => ⟪gradS ψ x, V x⟫_ℝ) (round n) :=
    round_integrable_of_continuous ((contDiff_gradS hψ).continuous.inner hV.continuous)
  change (∫ x, divS (fun z => ψ z • V z) x ∂round n) = 0 at hZ
  rw [hEq,integral_add hInt₁ hInt₂] at hZ
  have hZ' : (∫ x, ψ x*divS V x ∂round n) = -(∫ x, ⟪gradS ψ x, V x⟫_ℝ ∂round n) :=
    eq_neg_of_add_eq_zero_left hZ
  have hInt₃ : Integrable (fun x => 2*a*‖gradS ψ x‖) (round n) :=
    (round_integrable_of_continuous (contDiff_gradS hψ).continuous.norm).const_mul (2*a)
  have hBound : (∫ x, ‖⟪gradS ψ x,V x⟫_ℝ‖ ∂round n) ≤
      2*a*(∫ x, ‖gradS ψ x‖ ∂round n) := by
    rw [← integral_const_mul]
    apply integral_mono hInt₂.norm hInt₃
    intro x
    change ‖⟪gradS ψ x,V x⟫_ℝ‖ ≤ 2*a*‖gradS ψ x‖
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by
      rw [mul_comm ‖gradS ψ x‖]
      exact mul_le_mul_of_nonneg_right (radialDetector_norm_le ha _) (norm_nonneg _))
  simp_rw [mul_assoc s]
  rw [integral_const_mul,hZ',abs_mul,abs_of_nonneg hs,abs_neg]
  calc
    _ ≤ s*(2*a*(∫ x, ‖gradS ψ x‖ ∂round n)) :=
      mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hBound) hs
    _ = _ := by ring

/-- The actual spherical integration by parts for the saturated trace test
in the final step of Proposition 9.1. The errors are tested against the
rank-one part alone, so their contribution has no dimension factor. -/
theorem round_saturated_trace_detection (hn : 0 < n) {a s : ℝ} (ha : 0 < a)
    (hs : 0 ≤ s) {ψ : Amb n → ℝ} {Y : Amb n → Amb n}
    {Z₁ Z₂ T : Amb n → End n} (hψ : ContDiff ℝ ∞ ψ)
    (hψ₀ : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → 0 ≤ ψ x)
    (hY : ContDiff ℝ ∞ Y) (hZ₁ : Continuous Z₁) (hZ₂ : Continuous Z₂) (hT : Continuous T)
    (hTan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Y x,x⟫_ℝ = 0)
    (hSplit : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ψ x ≠ 0 →
      s • covD Y x = Z₁ x-Z₂ x-T x)
    (hTrace₁ : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ψ x ≠ 0 →
      LinearMap.trace ℝ (Amb n) (Z₁ x).toLinearMap = 0)
    (hTrace₂ : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ψ x ≠ 0 →
      LinearMap.trace ℝ (Amb n) (Z₂ x).toLinearMap = 0) :
    (∫ x, ψ x * LinearMap.trace ℝ (Amb n)
      ((fderiv ℝ (radialDetector a) (Y x)).comp (T x)).toLinearMap ∂round n) ≤
      2*s*a*(∫ x, ‖gradS ψ x‖ ∂round n) +
        ∫ x, ψ x*(‖Z₁ x‖+‖Z₂ x‖) ∂round n := by
  let D := fderiv ℝ (radialDetector a) ∘ Y
  let V := radialDetector a ∘ Y
  let tr := fun S : End n => LinearMap.trace ℝ (Amb n) S.toLinearMap
  have hV := (radialDetector_contDiff ha).comp hY
  have hD : Continuous D :=
    ((radialDetector_contDiff ha).continuous_fderiv (by simp)).comp hY.continuous
  have hTraceCont : Continuous tr := by
    let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    have he : tr = fun S => ∑ i, ⟪b i, S (b i)⟫_ℝ :=
      funext fun S => trace_in_orthonormal_basis b S
    rw [he]
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.inner (continuous_id.clm_apply continuous_const)
  have hSignal : Continuous (fun x => ψ x*tr ((D x).comp (T x))) :=
    hψ.continuous.mul (hTraceCont.comp (hD.clm_comp hT))
  have hGrad : Continuous (fun x => -(s*ψ x*divS V x)) :=
    ((hψ.continuous.const_mul s).mul (contDiff_divS hV).continuous).neg
  have hErr : Continuous (fun x => ψ x*(‖Z₁ x‖+‖Z₂ x‖)) :=
    hψ.continuous.mul (hZ₁.norm.add hZ₂.norm)
  have hI := integral_mono_ae (round_integrable_of_continuous hSignal)
    ((round_integrable_of_continuous hGrad).add (round_integrable_of_continuous hErr)) <|
    (round_support n).mono fun x hx => by
      change ψ x*tr ((D x).comp (T x)) ≤ -(s*ψ x*divS V x) + ψ x*(‖Z₁ x‖+‖Z₂ x‖)
      by_cases hψx : ψ x = 0
      · rw [hψx]; ring_nf; rfl
      have he : T x = Z₁ x-Z₂ x-s • covD Y x := by
        rw [hSplit x hx hψx]
        abel
      have htr : tr ((D x).comp (T x)) =
          tr ((D x).comp (Z₁ x)) - tr ((D x).comp (Z₂ x)) - s*divS V x := by
        have hCov := covD_radialDetector hY ha (hTan x hx)
        unfold divS
        rw [hCov,he,ContinuousLinearMap.comp_sub,ContinuousLinearMap.comp_sub,
          ContinuousLinearMap.comp_smul]
        simp only [tr, ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul,
          map_sub, map_smul, smul_eq_mul]
        rfl
      rw [htr]
      have h₁ := radialDetector_trace_free_bound ha (Y x) (Z₁ x) (hTrace₁ x hx hψx)
      have h₂ := radialDetector_trace_free_bound ha (Y x) (Z₂ x) (hTrace₂ x hx hψx)
      have h₁' := (le_abs_self _).trans h₁
      have h₂' := (neg_le_abs _).trans h₂
      change tr ((D x).comp (Z₁ x)) ≤ ‖Z₁ x‖ at h₁'
      change -tr ((D x).comp (Z₂ x)) ≤ ‖Z₂ x‖ at h₂'
      have hb := mul_le_mul_of_nonneg_left (add_le_add h₁' h₂') (hψ₀ x hx)
      linarith only [hb]
  change (∫ x, ψ x*tr ((D x).comp (T x)) ∂round n) ≤ _
  change _ ≤ ∫ x, -(s*ψ x*divS V x) + ψ x*(‖Z₁ x‖+‖Z₂ x‖) ∂round n at hI
  rw [integral_add (round_integrable_of_continuous hGrad) (round_integrable_of_continuous hErr),
    integral_neg] at hI
  exact hI.trans (add_le_add_left ((neg_le_abs _).trans
    (integral_divS_radialDetector_le hn ha hs hψ hY hTan)) _)

end YauGap.Recovery
