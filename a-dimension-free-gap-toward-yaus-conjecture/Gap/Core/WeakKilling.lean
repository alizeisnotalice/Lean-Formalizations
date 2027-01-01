module
public import Gap.Angular.ActualProjectedScore
public import Gap.Core.JetTransfer

/-! # Heat acting on the distributional first derivative in Killing components -/

@[expose] public noncomputable section
open MeasureTheory InnerProductSpace Filter
open scoped ContDiff Topology RealInnerProductSpace TensorProduct
namespace YauGap.Heat
open YauGap.Geometry
variable {n : ℕ} {ρ F : Amb n → ℝ} {A : Amb n → End n} {t : ℝ}

/-- Action of the distributional derivative on the kernel. A symmetric
stationary stress annihilates the contraction with the skew Killing
derivative, so only the derivative of the scalar test appears. -/
def weakTangentHeat (n : ℕ) (τ : Measure (Amb n)) (A : Amb n → End n)
    (F : Amb n → ℝ) (t : ℝ) (x : Amb n) : Amb n ⊗[ℝ] Amb n :=
  -∫ y, F y • sphereBivector n y (A y (gradS (kernel n t x) y)) ∂τ

theorem heat_bivector_derivative (hn : 0 < n) {τ : Measure (Amb n)}
    (h : IsStress τ A) (ht : 0 < t) (hF : Continuous F) (x : Amb n) :
    sphereBivector n x (gradS (stressedHeat n τ F t) x) =
      -∫ y, F y • sphereBivector n y (gradS (kernel n t x) y) ∂τ := by
  let K := kernel n t x
  have hK := kernel_slice hn ht x
  have hi : Integrable (fun y => F y • sphereBivector n y (gradS K y)) τ :=
    h.integrable (hF.smul (sphereBivector_continuous continuous_id (contDiff_gradS hK).continuous))
  apply tensor_eq_of_pairings
  intro u v
  let W := planeKilling u v
  let ev := ContinuousLinearMap.apply ℝ ℝ (W x)
  let L := innerSL ℝ (u ⊗ₜ[ℝ] v)
  have hi' (g : Amb n → Amb n ⊗[ℝ] Amb n) (hg : Integrable g τ) :
      ⟪∫ y, g y ∂τ, u ⊗ₜ[ℝ] v⟫ = ∫ y, ⟪g y,u ⊗ₜ[ℝ] v⟫ ∂τ := by
    simp_rw [real_inner_comm (u ⊗ₜ[ℝ] v) _]
    exact (L.integral_comp_comm hg).symm
  rw [sphereBivector_pairing,inner_gradS_planeKilling,
    (hasFDerivAt_stressedHeat hn h ht hF x).fderiv,inner_neg_left,hi' _ hi]
  change _ * ev (∫ y, F y • fderiv ℝ (fun a => kernel n t a y) x ∂τ) = _
  rw [← ev.integral_comp_comm (kernel_partial_first_integrable hn h ht hF x),
    ← integral_const_mul,← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  rw [map_smul, real_inner_smul_left _ (u ⊗ₜ[ℝ] v) (F y),sphereBivector_pairing,
    inner_gradS_planeKilling]
  change _ * (F y * fderiv ℝ (fun a => kernel n t a y) x (planeKilling u v x)) = _
  rw [kernel_partial_Killing hn ht x y u v]
  unfold K
  ring

theorem weak_decomposition (hn : 0 < n) (h : SmoothPair ρ A) (ht : 0 < t)
    (hF : Continuous F) (x : Amb n) :
    sphereBivector n x (gradS (stressedHeat n (weighted ρ) F t) x) =
      weakTangentHeat n (weighted ρ) A F t x + normalScoreVector n (weighted ρ) A F t x := by
  have hs := h.2.2.1
  have hg := (contDiff_gradS (kernel_slice hn ht x)).continuous
  have hi (T : Amb n → End n) (hc : Continuous T) :
      Integrable (fun y => F y • sphereBivector n y (T y (gradS (kernel n t x) y))) (weighted ρ) :=
    hs.integrable (hF.smul (sphereBivector_continuous continuous_id (hc.clm_apply hg)))
  rw [heat_bivector_derivative hn hs ht hF,weakTangentHeat,normalScoreVector,
    ← neg_add,← integral_add (hi A h.2.1.continuous)
      (hi _ (continuous_complement h.2.1.continuous))]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [hs.2.1] with y hy
  let w := gradS (kernel n t x) y
  let L := bivectorLinear ((Real.sqrt (n:ℝ))⁻¹ • y)
  change F y • L w = F y • L (A y w) + F y • L (proj y w - A y w)
  rw [← smul_add,← map_add,add_sub_cancel,proj_apply]
  have hw : ⟪y,w⟫ = 0 := by
    unfold w gradS
    rw [← proj_inner_swap,proj_apply_radial_zero hn hy,inner_zero_left]
  rw [hw,zero_smul,smul_zero,sub_zero]

end YauGap.Heat
