module

public import Gap.Recovery.WeakRadialDivergence

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Moving InnerProductSpace
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n : ℕ}

/-- The rank-one error estimate of the actual trace detector holds
for the closed physical covariant jet and a weak volume H¹ cutoff. -/
theorem round_saturated_trace_detection_closed (hn : 0 < n) {a s : ℝ}
    (ha : 0 < a) (hs : 0 ≤ s) {ψ : Amb n → ℝ} {dψ Y : Amb n → Amb n}
    {Z₁ Z₂ T dY : Amb n → End n} (hψ : VolumeHOne ψ dψ)
    (hψ₀ : 0 ≤ᵐ[round n] ψ)
    (hY : VolumeTangentVectorHOne Y (fun x => Geometry.tensorCoordinates (dY x)))
    (hZ₁ : MemLp Z₁ 2 (round n)) (hZ₂ : MemLp Z₂ 2 (round n)) (hT : MemLp T 2 (round n))
    (hdY : MemLp dY 2 (round n))
    (hSplit : ∀ᵐ x ∂round n, ψ x ≠ 0 → s • dY x = Z₁ x-Z₂ x-T x)
    (hTrace₁ : ∀ᵐ x ∂round n, ψ x ≠ 0 → LinearMap.trace ℝ (Amb n) (Z₁ x).toLinearMap = 0)
    (hTrace₂ : ∀ᵐ x ∂round n, ψ x ≠ 0 → LinearMap.trace ℝ (Amb n) (Z₂ x).toLinearMap = 0) :
    (∫ x,ψ x*LinearMap.trace ℝ (Amb n)
      ((fderiv ℝ (radialDetector a) (Y x)).comp (T x)).toLinearMap ∂round n) ≤
      2*s*a*(∫ x,‖dψ x‖ ∂round n)+(∫ x,ψ x*(‖Z₁ x‖+‖Z₂ x‖) ∂round n) := by
  let μ := round n
  let D := fderiv ℝ (radialDetector a) ∘ Y
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  let tr := fun S : End n => LinearMap.trace ℝ (Amb n) S.toLinearMap
  let V := radialDetector a ∘ Y
  let K := ‖J (ContinuousLinearMap.id ℝ (Amb n))‖+1
  have hD : AEStronglyMeasurable D μ :=
    ((radialDetector_contDiff ha).continuous_fderiv (by simp)).comp_aestronglyMeasurable hY.1.aestronglyMeasurable
  have hJV : AEStronglyMeasurable V μ :=
    (radialDetector_contDiff ha).continuous.comp_aestronglyMeasurable hY.1.aestronglyMeasurable
  have hK : 0 ≤ K := by unfold K; positivity
  have hL (S : Amb n → End n) (hS : MemLp S 2 μ) :
      Integrable (fun x => ψ x*tr ((D x).comp (S x))) μ := by
    have hC : MemLp (fun x => J (S x)) 2 μ := J.comp_memLp' hS
    have hI := hψ.1.norm.integrable_mul hC.norm
    have hP : Integrable (fun x => K*(‖ψ x‖*‖J (S x)‖)) μ := hI.const_mul K
    have hM : AEStronglyMeasurable (fun x => ψ x*tr ((D x).comp (S x))) μ := by
      have hE : (fun x => ψ x*tr ((D x).comp (S x))) = fun x => ψ x*⟪J (S x),J (D x)⟫_ℝ :=
        funext fun x => congrArg (ψ x * ·) (radialDetector_trace_pair ha (Y x) (S x)).symm
      rw [hE]
      exact hψ.1.aestronglyMeasurable.mul (hC.aestronglyMeasurable.inner
        (J.continuous.comp_aestronglyMeasurable hD))
    apply hP.mono' hM
    exact ae_of_all _ fun x => by
      rw [norm_mul]
      change ‖ψ x‖*‖LinearMap.trace ℝ (Amb n) ((fderiv ℝ (radialDetector a) (Y x)).comp (S x)).toLinearMap‖ ≤ _
      rw [← radialDetector_trace_pair ha (Y x) (S x),Real.norm_eq_abs]
      have he := (abs_real_inner_le_norm (J (S x)) (J (D x))).trans
        (mul_le_mul_of_nonneg_left (radialDetector_fderiv_hilbert_bound ha (Y x)) (norm_nonneg _))
      change |ψ x| * ‖⟪J (S x),J (D x)⟫_ℝ‖ ≤ K * (|ψ x| * ‖J (S x)‖)
      rw [Real.norm_eq_abs]
      calc
        _ ≤ |ψ x| * (‖J (S x)‖*K) := mul_le_mul_of_nonneg_left he (abs_nonneg _)
        _ = _ := by ring
  have hIntT := hL T hT
  have hIntD := hL dY hdY
  have hInt₁ := hψ.1.integrable_mul hZ₁.norm
  have hInt₂ := hψ.1.integrable_mul hZ₂.norm
  have hErr : Integrable (fun x => ψ x*(‖Z₁ x‖+‖Z₂ x‖)) μ := by
    have h := hInt₁.add hInt₂
    change Integrable (fun x => ψ x*‖Z₁ x‖+ψ x*‖Z₂ x‖) μ at h
    simpa only [mul_add] using h
  have hDInt : Integrable (fun x => -(s*(ψ x*tr ((D x).comp (dY x))))) μ := (hIntD.const_mul s).neg
  have hPoint : ∀ᵐ x ∂μ, ψ x*tr ((D x).comp (T x)) ≤
      -(s*(ψ x*tr ((D x).comp (dY x))))+ψ x*(‖Z₁ x‖+‖Z₂ x‖) := by
    filter_upwards [hψ₀,hSplit,hTrace₁,hTrace₂] with x hp hS hT₁ hT₂
    by_cases hψx : ψ x = 0
    · rw [hψx]; ring_nf; rfl
    have hE : T x = Z₁ x-Z₂ x-s • dY x := by
      rw [hS hψx]
      abel
    rw [hE,ContinuousLinearMap.comp_sub,ContinuousLinearMap.comp_sub,ContinuousLinearMap.comp_smul]
    simp only [tr,ContinuousLinearMap.toLinearMap_sub,ContinuousLinearMap.toLinearMap_smul,map_sub,map_smul,smul_eq_mul]
    have h₁ := (le_abs_self _).trans (radialDetector_trace_free_bound ha (Y x) (Z₁ x) (hT₁ hψx))
    have h₂ := (neg_le_abs _).trans (radialDetector_trace_free_bound ha (Y x) (Z₂ x) (hT₂ hψx))
    have hb := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hp
    change ψ x*(tr ((D x).comp (Z₁ x)) + -tr ((D x).comp (Z₂ x))) ≤ ψ x*(‖Z₁ x‖ + ‖Z₂ x‖) at hb
    linarith only [hb]
  have hi := integral_mono_ae hIntT (hDInt.add hErr) hPoint
  simp only [Pi.add_apply] at hi
  rw [integral_add hDInt hErr] at hi
  have hNeg : (∫ x,-(s*(ψ x*tr ((D x).comp (dY x)))) ∂μ) =
      -(s*(∫ x,ψ x*tr ((D x).comp (dY x)) ∂μ)) := by
    rw [show (∫ x,-(s*(ψ x*tr ((D x).comp (dY x)))) ∂μ) =
      -(∫ x,s*(ψ x*tr ((D x).comp (dY x))) ∂μ) from integral_neg _,integral_const_mul]
  rw [hNeg] at hi
  have hStokes := round_weak_radial_divergence_pair hn ha hψ hY
  simp_rw [radialDetector_trace_pair ha] at hStokes
  have hCoef : -(s*(∫ x,ψ x*tr ((D x).comp (dY x)) ∂μ)) = s*(∫ x,⟪dψ x,V x⟫_ℝ ∂μ) := by
    change -(s*(∫ x,ψ x*LinearMap.trace ℝ (Amb n) ((fderiv ℝ (radialDetector a) (Y x)).comp (dY x)).toLinearMap ∂μ)) = _
    rw [hStokes,mul_neg,neg_neg]
    rfl
  rw [hCoef] at hi
  have hV₂ : MemLp V 2 μ := MemLp.of_bound hJV (2*a) (ae_of_all _ fun x => radialDetector_norm_le ha (Y x))
  have hInner : Integrable (fun x => ⟪dψ x,V x⟫_ℝ) μ := by
    apply (L2.integrable_inner (hψ.2.1.toLp dψ) (hV₂.toLp V)).congr
    filter_upwards [hψ.2.1.coeFn_toLp,hV₂.coeFn_toLp] with x hx hy
    rw [hx,hy]
  have hBound : (∫ x,⟪dψ x,V x⟫_ℝ ∂μ) ≤ 2*a*(∫ x,‖dψ x‖ ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono hInner ((hψ.2.1.integrable (by norm_num)).norm.const_mul (2*a))
    intro x
    change ⟪dψ x,V x⟫_ℝ ≤ 2*a*‖dψ x‖
    rw [mul_comm (2*a)]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (radialDetector_norm_le ha (Y x)) (norm_nonneg _))
  refine hi.trans (add_le_add_left ?_ _)
  rw [show 2*s*a=s*(2*a) by ring,mul_assoc]
  exact mul_le_mul_of_nonneg_left hBound hs

end YauGap.Recovery
