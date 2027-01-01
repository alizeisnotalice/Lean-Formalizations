module

public import Gap.Recovery.DisplacementMoment

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint Moving
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ} {μ : Measure (Amb n)} [IsFiniteMeasure μ]
variable {ι : Type*} [Fintype ι]

/-- The Hilbert sum of the tangent gradient energies in orthonormal
Euclidean coordinates. All target coordinates contribute by square-sum. -/
def roundEuclideanEnergy (F : Amb n → EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, ∫ x, ‖gradS (fun y => F y i) x‖ ^ 2 ∂round n

theorem sum_supported_heat_pair (hn : 0 < n)
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt (n : ℝ)) {t : ℝ} (ht : 0 < t)
    {g : ι → Amb n → Amb n → ℝ}
    (hg : ∀ i, Continuous (Function.uncurry (g i))) :
    (∫ y, ∫ x, kernel n t y x * (∑ i, g i y x) ∂round n ∂μ) =
      ∑ i, ∫ y, ∫ x, kernel n t y x * g i y x ∂round n ∂μ := by
  have hOuter (i : ι) : Integrable (fun y => ∫ x, kernel n t y x * g i y x ∂round n) μ :=
    (supported_heat_prod_integrable hμ
      (((actual_heat_kernel hn).1 t ht).continuous.mul (hg i))).integral_prod_left
  rw [← integral_finsetSum _ (fun i _ => hOuter i)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    simp only [Finset.mul_sum]
    exact integral_finsetSum _ fun i _ =>
      round_integrable_of_continuous ((kernel_slice hn ht y).continuous.mul
        ((hg i).comp (continuous_const.prodMk continuous_id)))

/-- The full Euclidean-vector form of (M.31), with a constant independent
of the target dimension. -/
theorem round_heat_euclidean_displacement_trace (hn : 0 < n)
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ))
    {F : Amb n → EuclideanSpace ℝ ι} (hF : ContDiff ℝ ∞ F)
    {D β T t : ℝ} (hD : 0 ≤ D) (hβ : β < 1) (ht : 0 < t) (htT : t ≤ T)
    (hDensity : ∀ r > 0, r ≤ T → ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      (∫ y, kernel n r y x ∂μ) ≤ D*r^(-β)) :
    (∫ y, ∫ x, kernel n t y x * ‖F x-F y‖^2 ∂round n ∂μ) ≤
      (2 + 2/(1 - (2 : ℝ)^(-((1-β)/2)))^2) * D * t^(1-β) * roundEuclideanEnergy F := by
  let f := fun (i : ι) (x : Amb n) => F x i
  have hf (i : ι) : ContDiff ℝ ∞ (f i) := by
    let e : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
    exact e.contDiff.comp hF
  let g := fun (i : ι) (y x : Amb n) => (f i x - f i y)^2
  have hg (i : ι) : Continuous (Function.uncurry (g i)) :=
    (((hf i).continuous.comp continuous_snd).sub ((hf i).continuous.comp continuous_fst)).pow 2
  have he (x y : Amb n) : ‖F x-F y‖^2 = ∑ i, g i y x := EuclideanSpace.real_norm_sq_eq _
  simp_rw [he]
  rw [sum_supported_heat_pair hn hμ ht hg, roundEuclideanEnergy, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    round_heat_displacement_trace hn hμ (hf i) hD hβ ht htT hDensity

/-- The full Euclidean-vector form of (M.32) on the actual round pair law. -/
theorem round_heat_euclidean_displacement_moment (hn : 0 < n)
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ))
    {F : Amb n → EuclideanSpace ℝ ι} (hF : ContDiff ℝ ∞ F)
    {D β T r q : ℝ} (hD : 0 ≤ D) (hβ₀ : 0 ≤ β) (hβ : β < 1)
    (hr : 0 < r) (hrT : r ≤ T) (hq : 0 < q) (hqT : q ≤ T)
    (hDensity : ∀ l > 0, l ≤ T → ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      (∫ y, kernel n l y x ∂μ) ≤ D*l^(-β)) :
    (∫ y, ∫ x, kernel n r y x * ‖F x‖^2 ∂round n ∂μ) ≤
      (2 + 12/(1 - (2 : ℝ)^(-((1-β)/2)))^2) * D * q^(1-β) * roundEuclideanEnergy F +
      4*D*q^(-β)*(∫ x, ‖F x‖^2 ∂round n) := by
  let f := fun (i : ι) (x : Amb n) => F x i
  have hf (i : ι) : ContDiff ℝ ∞ (f i) := by
    let e : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
    exact e.contDiff.comp hF
  let g := fun (i : ι) (_ x : Amb n) => (f i x)^2
  have hg (i : ι) : Continuous (Function.uncurry (g i)) :=
    ((hf i).continuous.comp continuous_snd).pow 2
  have he (x : Amb n) : ‖F x‖^2 = ∑ i, (f i x)^2 := EuclideanSpace.real_norm_sq_eq _
  simp_rw [he]
  change (∫ y, ∫ x, kernel n r y x * (∑ i, g i y x) ∂round n ∂μ) ≤ _
  have hSum : (∫ x, (∑ i, f i x^2) ∂round n) =
      ∑ i, ∫ x, f i x^2 ∂round n :=
    integral_finsetSum Finset.univ
      (fun i _ => (round_integrable_of_continuous ((hf i).continuous.pow 2) :
        Integrable (fun x => f i x^2) (round n)))
  rw [sum_supported_heat_pair hn hμ hr hg, roundEuclideanEnergy,
    hSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := round_heat_displacement_moment hn hμ (hf i) hD hβ₀ hβ hr hrT hq hqT hDensity
  simp only [heatApply, ite_eq_right hr.ne'] at hi
  exact hi

end YauGap.Recovery
