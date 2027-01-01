module

public import Gap.Endpoint.TransferScoreSplit

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory InnerProductSpace TensorProduct Geometry Heat Transfer
open scoped InnerProductSpace TensorProduct ContDiff

variable {n : ℕ} {A : Amb n → End n} {ρ : Amb n → ℝ}

/-- The double normal-line angle at two physical round points, represented
in the fixed ambient bivector Hilbert space. -/
def roundNormalTraceAngle (n : ℕ) (A : Amb n → End n) (x y : Amb n) : ℝ :=
  1 - ⟪bivectorTensor (Heat.basis n) ((Real.sqrt (n : ℝ))⁻¹ • x) (complement A x),
    bivectorTensor (Heat.basis n) ((Real.sqrt (n : ℝ))⁻¹ • y) (complement A y)⟫_ℝ

/-- The actual normal score in (M:19) after tracing over the target
normal-line law, as needed for the intrinsic part of (M:23). -/
theorem actual_normal_trace_score_sq (hn : 0 < n) (h : SmoothPair ρ A)
    {t : ℝ} (ht : 0 < t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {g : Amb n → ℝ} (hg : Continuous g) :
    roundBivectorStressQuad n A x (normalScoreVector n (weighted ρ) A g t x) ≤
      (∫ y, kernel n t x y * g y^2 * roundNormalTraceAngle n A x y ∂weighted ρ) *
        (deriv (heatMass n (weighted ρ) x) t + heatMass n (weighted ρ) x t / (2*t)) := by
  obtain ⟨p,ν,_,hN⟩ := smoothPair_normal_sampling hn h
  let ξ : {x : Amb n // ‖x‖ = Real.sqrt n} := ⟨x,hx⟩
  obtain ⟨hP,hMass,hν,hB⟩ := hN ξ
  let e (i : Fin (n+2)) := sphereBivector n x (ν ξ i)
  let S := normalScoreVector n (weighted ρ) A g t x
  let τ := weighted ρ
  let Θ := deriv (heatMass n τ x) t + heatMass n τ x t / (2*t)
  let J (i : Fin (n+2)) := angularError n τ A g (e i) t x
  let K := fun y => kernel n t x y * g y^2
  have hSum : (∑ i, p ξ i * J i) =
      ∫ y, K y * roundNormalTraceAngle n A x y ∂τ := by
    have hi (i : Fin (n+2)) :
        Integrable (fun y => p ξ i * (K y * projectedLineGap n A (e i) y)) τ :=
      (h.2.2.1.integrable (((kernel_slice hn ht x).continuous.mul (hg.pow 2)).mul
        (continuous_projectedLineGap h.2.1.continuous (e i)))).const_mul _
    simp only [J,angularError,← integral_const_mul]
    rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    change (∑ i, p ξ i * (K y * projectedLineGap n A (e i) y)) =
      K y*roundNormalTraceAngle n A x y
    have hf :
        (∑ i, p ξ i * (K y * projectedLineGap n A (e i) y)) =
          K y * ∑ i, p ξ i * projectedLineGap n A (e i) y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hf]
    congr 1
    rw [roundNormalTraceAngle,bivectorTensor_of_normalLaw _ _ _ (p ξ) (ν ξ) hB]
    simp only [projectedLineGap, lineMoment, mul_sub, mul_one, Finset.sum_sub_distrib,hMass]
    congr 1
    let U := bivectorTensor (Heat.basis n) ((Real.sqrt (n : ℝ))⁻¹ • y) (complement A y)
    change (∑ i, p ξ i * ⟪lineTensor (e i),U⟫_ℝ) = ⟪∑ i, p ξ i • lineTensor (e i),U⟫_ℝ
    rw [sum_inner (𝕜 := ℝ) Finset.univ (fun i => p ξ i • lineTensor (e i)) U]
    apply Finset.sum_congr rfl
    intro i hi
    exact (real_inner_smul_left (lineTensor (e i))
      (bivectorTensor (Heat.basis n) ((Real.sqrt (n : ℝ))⁻¹ • y) (complement A y)) (p ξ i)).symm
  change roundBivectorStressQuad n A x S ≤
    (∫ y, K y*roundNormalTraceAngle n A x y ∂τ)*Θ
  rw [roundBivectorStressQuad_eq_normal_sum hn hx (p ξ) (ν ξ) hν hMass hB,← hSum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  change p ξ i * ‖lineComplement (e i) S‖^2 ≤ (p ξ i*J i)*Θ
  exact (mul_le_mul_of_nonneg_left
    (Heat.projected_normalScore hn h ht hx hg (norm_sphereBivector hn hx (hν i).1 (hν i).2))
    (hP i)).trans_eq (by change p ξ i * (J i*Θ) = _; ring)

end YauGap.Endpoint
