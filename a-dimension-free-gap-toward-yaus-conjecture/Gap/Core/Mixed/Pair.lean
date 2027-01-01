module
public import Gap.Core.Mixed.Defect
public import Gap.Core.Quadratic

/-! # Local and global one-form pairings for the actual stress -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Mixed
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint
variable {n : ℕ} {A : Amb n → End n} {ρ a b f g u w z : Amb n → ℝ}
  {α η : Amb n → Amb n} {s : ℝ}

def intrinsic (ρ : Amb n → ℝ) (A : Amb n → End n) (α : Amb n → Amb n) :=
  ∫ x, ⟪A x (α x),α x⟫_ℝ ∂weighted ρ

theorem intrinsic_nonneg (h : SmoothPair ρ A) (α : Amb n → Amb n) :
    0 ≤ intrinsic ρ A α :=
  integral_nonneg_of_ae (h.2.2.1.2.2.2.1.mono fun x hx => hx.2.2.1 (α x))

theorem intrinsic_grad (h : SmoothPair ρ A) (f g : Amb n → ℝ) :
    mixedStressPair (weighted ρ) A f (gradS g) = mixedEnergy (weighted ρ) A f g := by
  apply integral_congr_ae
  filter_upwards [h.2.2.1.2.2.2.1] with x hx
  have h1 : A x (proj x (gradient f x)) = A x (gradient f x) :=
    DFunLike.congr_fun (comp_proj_of_annihilates hx.1) (gradient f x)
  have h2 : proj x (A x (gradient f x)) = A x (gradient f x) :=
    DFunLike.congr_fun (proj_comp_of_admissible hx) (gradient f x)
  rw [gradS,gradS,h1,← proj_inner_swap,h2]

theorem pair_integrable (h : SmoothPair ρ A) (hf : ContDiff ℝ ∞ f) (hα : Continuous α) :
    Integrable (fun x => ⟪A x (gradS f x),α x⟫_ℝ) (weighted ρ) :=
  h.2.2.1.integrable ((h.2.1.continuous.clm_apply (contDiff_gradS hf).continuous).inner hα)

theorem stress_cs (h : SmoothPair ρ A) (hf : ContDiff ℝ ∞ f) (hα : Continuous α) :
    |mixedStressPair (weighted ρ) A f α| ≤
      Real.sqrt (energy (weighted ρ) A f) * Real.sqrt (intrinsic ρ A α) := by
  let μ := weighted ρ
  let X := fun x => ⟪A x (gradS f x),gradS f x⟫_ℝ
  let Y := fun x => ⟪A x (gradS f x),α x⟫_ℝ
  let W := fun x => ⟪A x (α x),α x⟫_ℝ
  have hx : Integrable X μ := pair_integrable h hf (contDiff_gradS hf).continuous
  have hy : Integrable Y μ := pair_integrable h hf hα
  have hw : Integrable W μ := h.2.2.1.integrable ((h.2.1.continuous.clm_apply hα).inner hα)
  have he : (∫ x, X x ∂μ) = energy μ A f := intrinsic_grad h f f
  have hp (r : ℝ) : 0 ≤ energy μ A f*(r*r) + (2*mixedStressPair μ A f α)*r +
      intrinsic ρ A α := by
    have hi : 0 ≤ ∫ x, X x*(r*r) + 2*Y x*r + W x ∂μ := by
      apply integral_nonneg_of_ae
      filter_upwards [h.2.2.1.2.2.2.1] with x hx
      have hj := hx.2.2.1 (r • gradS f x + α x)
      have hk : ⟪A x (α x),gradS f x⟫_ℝ = ⟪A x (gradS f x),α x⟫_ℝ := by
        rw [hx.2.1,real_inner_comm]
      simp only [map_add,map_smul,inner_add_left,inner_add_right,
        real_inner_smul_left,real_inner_smul_right,hk] at hj
      change (0:ℝ) ≤ _
      unfold X Y W
      linarith only [hj]
    have hi1 : Integrable (fun x => X x*(r*r) + 2*Y x*r) μ :=
      (hx.mul_const _).add ((hy.const_mul _).mul_const _)
    rw [integral_add hi1 hw,integral_add (hx.mul_const _) ((hy.const_mul _).mul_const _),
      integral_mul_const,integral_mul_const,integral_const_mul,he] at hi
    exact hi
  have hd := discrim_le_zero hp
  unfold discrim at hd
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (h.2.2.1.energy_nonneg _),Real.sq_sqrt (intrinsic_nonneg h α)]
  unfold μ at hd
  nlinarith only [hd]

theorem paired_sum (h : SmoothPair ρ A) (hf : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u)
    (hη : CoClosed η) (he : α = gradS u + η) :
    mixedStressPair (weighted ρ) A f α = mixedEnergy (weighted ρ) A f u +
      mixedStressPair (weighted ρ) A f η := by
  rw [he,← intrinsic_grad h f u]
  unfold mixedStressPair
  simp only [Pi.add_apply,inner_add_right]
  exact integral_add (pair_integrable h hf (contDiff_gradS hu).continuous)
    (pair_integrable h hf hη.smooth.continuous)

theorem pair_sub (h : SmoothPair ρ A) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hα : Continuous α) :
    mixedStressPair (weighted ρ) A a α - mixedStressPair (weighted ρ) A b α =
      mixedStressPair (weighted ρ) A (a-b) α := by
  unfold mixedStressPair
  rw [← integral_sub (pair_integrable h ha hα) (pair_integrable h hb hα)]
  apply integral_congr_ae
  filter_upwards with x
  change _ = ⟪A x (proj x (gradient (a-b) x)),α x⟫_ℝ
  rw [grad_sub_apply ha hb,map_sub,map_sub,inner_sub_left]
  rfl

end YauGap.Mixed
