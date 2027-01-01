module
public import Gap.Core.WeakKilling

/-! # Identification of the distributional tangential term for every C¹ input -/

@[expose] public noncomputable section
open MeasureTheory InnerProductSpace Filter Metric
open scoped ContDiff Topology RealInnerProductSpace TensorProduct
namespace YauGap.Heat
open YauGap.Geometry YauGap.Approximation
variable {n : ℕ} {ρ F : Amb n → ℝ} {A : Amb n → End n} {t : ℝ}

theorem tangent_heat_classical (hn : 0 < n) (h : SmoothPair ρ A) (ht : 0 < t)
    (hF : ContDiff ℝ 1 F) (x : Amb n) :
    weakTangentHeat n (weighted ρ) A F t x =
      ∫ y, kernel n t x y • sphereBivector n y (A y (gradS F y)) ∂weighted ρ := by
  let K := kernel n t x
  let τ := weighted ρ
  let V := fun y z => sphereBivector n y (A y z)
  let H : Amb n × ℝ × (Amb n →L[ℝ] ℝ) → Amb n ⊗[ℝ] Amb n := fun q =>
    q.2.1 • V q.1 (gradS K q.1) +
    K q.1 • V q.1 (proj q.1 ((toDual ℝ (Amb n)).symm q.2.2))
  have hs := h.2.2.1
  have : IsProbabilityMeasure τ := hs.1
  have hk := kernel_slice hn ht x
  have hV {E : Type} [TopologicalSpace E] {a b : E → Amb n} (ha : Continuous a)
      (hb : Continuous b) : Continuous (fun z => V (a z) (b z)) :=
    sphereBivector_continuous ha ((h.2.1.continuous.comp ha).clm_apply hb)
  have hc : Continuous H :=
    ((continuous_fst.comp continuous_snd).smul
      (hV continuous_fst ((contDiff_gradS hk).continuous.comp continuous_fst))).add
    ((hk.continuous.comp continuous_fst).smul
      (hV continuous_fst ((contDiff_proj.continuous.comp continuous_fst).clm_apply
        ((toDual ℝ (Amb n)).symm.continuous.comp (continuous_snd.comp continuous_snd)))))
  have hi (f : Amb n → ℝ) (hf : ContDiff ℝ 1 f) :
      (∫ y, H (jet f y) ∂τ) = 0 ↔
      weakTangentHeat n τ A f t x = ∫ y, K y • V y (gradS f y) ∂τ := by
    have dg : Continuous (gradS f) :=
      contDiff_proj.continuous.clm_apply ((toDual ℝ (Amb n)).symm.continuous.comp
        (hf.continuous_fderiv (by simp)))
    have h1 := hs.integrable (hf.continuous.smul (hV continuous_id (contDiff_gradS hk).continuous))
    have h2 := hs.integrable (hk.continuous.smul (hV continuous_id dg))
    change (∫ y, f y • V y (gradS K y) + K y • V y (gradS f y) ∂τ) = 0 ↔
      -(∫ y, f y • V y (gradS K y) ∂τ) = ∫ y, K y • V y (gradS f y) ∂τ
    erw [integral_add h1 h2,neg_eq_iff_add_eq_zero]
    rfl
  apply (hi F hF).mp
  refine integral_jet_zero (isCompact_sphere (0:Amb n) (Real.sqrt n))
    (hs.2.1.mono fun _ hy => mem_sphere_zero_iff_norm.mpr hy) H hc ?_ hF
  intro g hg
  apply (hi g (hg.of_le (by simp))).mpr
  exact add_right_cancel ((weak_decomposition hn h ht hg.continuous x).symm.trans
    (stressedHeat_bivector hn h ht hg x))

end YauGap.Heat
