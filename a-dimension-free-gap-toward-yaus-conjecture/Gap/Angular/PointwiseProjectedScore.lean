module

public import Gap.Angular.KillingBivectorIdentity
public import Gap.Angular.ProjectedScore
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open InnerProductSpace TensorProduct
open scoped RealInnerProductSpace TensorProduct

@[expose] public section

namespace YauGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem finite_normal_score_CS {I : Type*} [Fintype I] (p s : I → ℝ) (v : I → H)
    (hp : ∀ i, 0 ≤ p i) :
    ‖∑ i, (p i * s i) • v i‖ ^ 2 ≤ (∑ i, p i * ‖v i‖^2) * ∑ i, p i * s i^2 := by
  have ht := norm_sum_le Finset.univ (fun i ↦ (p i * s i) • v i)
  have hp' (i : I) : ‖(p i * s i) • v i‖ ^ 2 =
      (p i * ‖v i‖^2) * (p i * s i^2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun i _ ↦ mul_nonneg (hp i) (sq_nonneg _)) (fun i _ ↦ mul_nonneg (hp i) (sq_nonneg _))
      (fun i _ ↦ (hp' i).le))

theorem weighted_lineGap_eq {I : Type*} [Fintype I] (p : I → ℝ) (v : I → H)
    (e : H) (hp : (∑ i, p i) = 1) :
    (∑ i, p i * lineGap e (v i)) = 1 - ⟪lineTensor e, lineMoment p v⟫ := by
  simp only [lineGap, lineMoment,inner_sum,lineTensor,mul_sub,mul_one,Finset.sum_sub_distrib,hp]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_right (e ⊗ₜ[ℝ] e) (v i ⊗ₜ[ℝ] v i) (p i), TensorProduct.inner_tmul, pow_two]

theorem bivectorTensor_expansion {I : Type*} [Fintype I] (b : OrthonormalBasis I ℝ H)
    (x : H) (B : H →L[ℝ] H) :
    bivectorTensor b x B = ∑ i, (bivector x (b i)) ⊗ₜ[ℝ] (bivector x (B (b i))) := by
  simp only [bivectorTensor,tensorCoordinates,map_sum,TensorProduct.map_tmul,bivectorLinear_apply]

theorem continuous_bivectorTensor {I U : Type*} [Fintype I] [TopologicalSpace U]
    (b : OrthonormalBasis I ℝ H) {r : U → H} {B : U → H →L[ℝ] H}
    (hr : Continuous r) (hB : Continuous B) :
    Continuous (fun x ↦ bivectorTensor b (r x) (B x)) := by
  simp only [bivectorTensor_expansion]
  apply continuous_finsetSum _ (fun i _ ↦ ?_)
  have hi := continuous_bivector hr (continuous_const (y := b i))
  have hBi := continuous_bivector hr (hB.clm_apply (continuous_const (y := b i)))
  exact ((TensorProduct.mkL ℝ _ _).continuous.comp hi).clm_apply hBi

namespace Heat

variable {n : ℕ}

noncomputable def projectedLineGap (n : ℕ) (A : Amb n → End n) (e : Amb n ⊗[ℝ] Amb n)
    (y : Amb n) : ℝ :=
  1 - ⟪lineTensor e, bivectorTensor (basis n) ((Real.sqrt (n : ℝ))⁻¹ • y) (complement A y)⟫

theorem continuous_projectedLineGap {A : Amb n → End n}
    (hA : Continuous A) (e : Amb n ⊗[ℝ] Amb n) : Continuous (projectedLineGap n A e) := by
  have he : Continuous (fun _x : Amb n ↦ lineTensor e) := continuous_const
  have hs : Continuous (fun y : Amb n ↦ (Real.sqrt (n : ℝ))⁻¹ • y) :=
    continuous_id.const_smul ((Real.sqrt (n : ℝ))⁻¹ : ℝ)
  exact continuous_const.sub (he.inner (𝕜 := ℝ)
    (continuous_bivectorTensor (basis n) hs (continuous_complement hA)))

theorem norm_sphereBivector (hn : 0 < n) {y w : Amb n}
    (hy : ‖y‖ = Real.sqrt n) (hw : ‖w‖ = 1) (hperp : ⟪y,w⟫ = 0) :
    ‖sphereBivector n y w‖ = 1 := by
  have hr : ‖(Real.sqrt (n : ℝ))⁻¹ • y‖ = 1 := by
    rw [norm_smul,hy,Real.norm_eq_abs,abs_of_nonneg (by positivity), inv_mul_cancel₀]
    exact (Real.sqrt_pos_of_pos (by exact_mod_cast hn)).ne'
  have hp : ⟪(Real.sqrt (n : ℝ))⁻¹ • y,w⟫ = 0 := by
    rw [real_inner_smul_left y w (Real.sqrt (n : ℝ))⁻¹,hperp,mul_zero]
  exact norm_bivector_of_unit_orthogonal hr hw hp

theorem projectedLineGap_and_normal_CS (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) {y : Amb n} (hy : ‖y‖ = Real.sqrt n)
    {e : Amb n ⊗[ℝ] Amb n} (he : ‖e‖ = 1) (w : Amb n) :
    0 ≤ projectedLineGap n A e y ∧ projectedLineGap n A e y ≤ 1 ∧
    ‖lineComplement e (sphereBivector n y (complement A y w))‖ ^ 2 ≤
      projectedLineGap n A e y * ⟪complement A y w,w⟫ := by
  obtain ⟨p,ν,_, hN⟩ := smoothPair_normal_sampling hn h
  let η : {y : Amb n // ‖y‖ = Real.sqrt n} := ⟨y,hy⟩
  obtain ⟨hp,hS,hν,hB⟩ := hN η
  let z := fun i ↦ sphereBivector n y (ν η i)
  have hz (i : Fin (n+2)) : ‖z i‖ = 1 := norm_sphereBivector hn hy (hν i).1 (hν i).2
  have hAng : projectedLineGap n A e y = ∑ i, p η i * lineGap e (z i) := by
    rw [projectedLineGap,bivectorTensor_of_normalLaw _ _ _ (p η) (ν η) hB]
    exact (weighted_lineGap_eq (p η) z e hS).symm
  refine ⟨hAng ▸ Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hp i) (lineGap_nonneg he (hz i))), ?_, ?_⟩
  · rw [hAng,← hS]
    apply Finset.sum_le_sum
    intro i _
    exact (mul_le_of_le_one_right (hp i) (sub_le_self _ (sq_nonneg _)))
  · have h1 : sphereBivector n y (complement A y w) =
        ∑ i, (p η i * ⟪ν η i,w⟫) • z i := by
      unfold sphereBivector
      rw [← bivectorLinear_apply,← hB, _root_.sum_apply, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      change bivectorLinear ((Real.sqrt (n : ℝ))⁻¹ • y)
        (p η i • (rankOne ℝ (ν η i) (ν η i)) w) = _
      rw [rankOne_apply,map_smul,map_smul,smul_smul,bivectorLinear_apply]
      rfl
    have h2 : ⟪complement A y w,w⟫ = ∑ i, p η i * ⟪ν η i,w⟫^2 := by
      rw [← hB, _root_.sum_apply, sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      change ⟪p η i • (rankOne ℝ (ν η i) (ν η i)) w,w⟫ = _
      rw [rankOne_apply,real_inner_smul_left (⟪ν η i,w⟫ • ν η i) w (p η i),
        real_inner_smul_left (ν η i) w ⟪ν η i,w⟫,pow_two]
    have hc := finite_normal_score_CS (p η) (fun i ↦ ⟪ν η i,w⟫) (fun i ↦ lineComplement e (z i)) hp
    simp only [norm_lineComplement_sq he (hz _)] at hc
    rw [h1,map_sum]
    simp only [map_smul,hAng,h2]
    exact hc

end Heat
end YauGap
