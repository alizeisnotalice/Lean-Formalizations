module

public import Gap.Angular.ActualKillingDecomposition

open MeasureTheory InnerProductSpace TensorProduct
open scoped RealInnerProductSpace ContDiff TensorProduct

@[expose] public section

namespace YauGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem inner_bivector_tmul (x w u v : H) :
    ⟪bivector x w, u ⊗ₜ[ℝ] v⟫ = (Real.sqrt 2)⁻¹ * ⟪planeKilling u v x,w⟫ := by
  rw [bivector, real_inner_smul_left ((x ⊗ₜ[ℝ] w) - (w ⊗ₜ[ℝ] x)) (u ⊗ₜ[ℝ] v) (Real.sqrt 2)⁻¹,
    inner_sub_left,TensorProduct.inner_tmul,TensorProduct.inner_tmul,planeKilling_apply,
    inner_sub_left,real_inner_smul_left,real_inner_smul_left]
  rw [real_inner_comm x u,real_inner_comm x v,real_inner_comm w u,real_inner_comm w v]
  ring

theorem continuous_bivector {U : Type*} [TopologicalSpace U] {f g : U → H}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ bivector (f x) (g x)) := by
  have h1 : Continuous (fun x ↦ f x ⊗ₜ[ℝ] g x) :=
    ((TensorProduct.mkL ℝ H H).continuous.comp hf).clm_apply hg
  have h2 : Continuous (fun x ↦ g x ⊗ₜ[ℝ] f x) :=
    ((TensorProduct.mkL ℝ H H).continuous.comp hg).clm_apply hf
  exact (h1.sub h2).const_smul ((Real.sqrt 2)⁻¹ : ℝ)

theorem bivector_smul_left (a : ℝ) (x w : H) : bivector (a • x) w = a • bivector x w := by
  simp only [bivector, smul_tmul, tmul_smul, ← smul_sub, smul_smul, mul_comm a]

theorem tensor_eq_of_pairings {a b : H ⊗[ℝ] H}
    (h : ∀ (u v : H), ⟪a, u ⊗ₜ[ℝ] v⟫ = ⟪b, u ⊗ₜ[ℝ] v⟫) : a = b := by
  apply ext_inner_right ℝ
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul u v => exact h u v
  | add q r hq hr => simp only [inner_add_right,hq,hr]

namespace Heat

open YauGap.Geometry

variable {n : ℕ} {t : ℝ}

noncomputable def sphereBivector (n : ℕ) (x z : Amb n) : Amb n ⊗[ℝ] Amb n :=
  bivector ((Real.sqrt (n : ℝ))⁻¹ • x) z

theorem sphereBivector_pairing (x z u v : Amb n) :
    ⟪sphereBivector n x z, u ⊗ₜ[ℝ] v⟫ =
      ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt 2)⁻¹) * ⟪planeKilling u v x,z⟫ := by
  rw [sphereBivector,bivector_smul_left,real_inner_smul_left (bivector x z) (u ⊗ₜ[ℝ] v)
    (Real.sqrt (n : ℝ))⁻¹,inner_bivector_tmul, mul_assoc]

theorem sphereBivector_continuous {U : Type*} [TopologicalSpace U] {f g : U → Amb n}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun z ↦ sphereBivector n (f z) (g z)) :=
  continuous_bivector (hf.const_smul ((Real.sqrt (n : ℝ))⁻¹ : ℝ)) hg

noncomputable def normalScoreVector (n : ℕ) (τ : Measure (Amb n)) (A : Amb n → End n)
    (F : Amb n → ℝ) (t : ℝ) (x : Amb n) : Amb n ⊗[ℝ] Amb n :=
  -∫ y, F y • sphereBivector n y (complement A y (gradS (kernel n t x) y)) ∂τ

theorem inner_gradS_tangent {x w : Amb n} {f : Amb n → ℝ} (hw : ⟪x,w⟫ = 0) :
    ⟪w,gradS f x⟫ = fderiv ℝ f x w := by
  rw [gradS, ← proj_inner_swap, proj_apply,hw,zero_smul,smul_zero,sub_zero,
    ← real_inner_comm w (gradient f x),inner_gradient_left]

theorem inner_gradS_planeKilling (f : Amb n → ℝ) (x u v : Amb n) :
    ⟪planeKilling u v x,gradS f x⟫ = fderiv ℝ f x (planeKilling u v x) := by
  apply inner_gradS_tangent
  rw [real_inner_comm]
  exact planeKilling_tangent u v x

theorem stressedHeat_bivector (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (ht : 0 < t) {F : Amb n → ℝ} (hF : ContDiff ℝ ∞ F) (x : Amb n) :
    sphereBivector n x (gradS (stressedHeat n (weighted ρ) F t) x) =
      (∫ y, kernel n t x y • sphereBivector n y (A y (gradS F y)) ∂weighted ρ) +
        normalScoreVector n (weighted ρ) A F t x := by
  let K := kernel n t x
  let τ := weighted ρ
  have hs : IsStress τ A := h.2.2.1
  have hK := kernel_slice hn ht x
  have hP : Integrable (fun y ↦ K y • sphereBivector n y (A y (gradS F y))) τ :=
    hs.integrable (hK.continuous.smul (sphereBivector_continuous continuous_id
      (h.2.1.continuous.clm_apply (contDiff_gradS hF).continuous)))
  have hN : Integrable (fun y ↦ F y • sphereBivector n y (complement A y (gradS K y))) τ :=
    hs.integrable (hF.continuous.smul (sphereBivector_continuous continuous_id
      ((continuous_complement h.2.1.continuous).clm_apply (contDiff_gradS hK).continuous)))
  apply tensor_eq_of_pairings
  intro u v
  let L := innerSL ℝ (u ⊗ₜ[ℝ] v)
  have he : ⟪sphereBivector n x (gradS (stressedHeat n τ F t) x), u ⊗ₜ[ℝ] v⟫ =
      ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt 2)⁻¹) *
        fderiv ℝ (stressedHeat n τ F t) x (planeKilling u v x) := by
    rw [sphereBivector_pairing,inner_gradS_planeKilling]
  rw [he, stressedHeat_Killing hn h ht hF x u v, normalScoreVector, inner_add_left, inner_neg_left]
  have hi (g : Amb n → Amb n ⊗[ℝ] Amb n) (hg : Integrable g τ) :
      ⟪∫ y, g y ∂τ, u ⊗ₜ[ℝ] v⟫ = ∫ y, ⟪g y,u ⊗ₜ[ℝ] v⟫ ∂τ := by
    simp_rw [real_inner_comm (u ⊗ₜ[ℝ] v) _]
    exact (L.integral_comp_comm hg).symm
  rw [hi _ hP,hi _ hN,← sub_eq_add_neg,mul_sub, ← integral_const_mul, ← integral_const_mul]
  congr 1
  · apply integral_congr_ae
    filter_upwards [hs.2.2.2.1] with y hy
    change _ = ⟪K y • sphereBivector n y (A y (gradS F y)), u ⊗ₜ[ℝ] v⟫
    rw [real_inner_smul_left _ (u ⊗ₜ[ℝ] v) (K y),sphereBivector_pairing,← hy.2.1]
    have ht' : ⟪y,A y (planeKilling u v y)⟫ = 0 := by rw [← hy.2.1,hy.1,inner_zero_left]
    rw [inner_gradS_tangent ht']
    ring
  · apply integral_congr_ae
    filter_upwards [hs.2.1,hs.2.2.2.1] with y hy hyA
    change _ = ⟪F y • sphereBivector n y (complement A y (gradS K y)), u ⊗ₜ[ℝ] v⟫
    rw [real_inner_smul_left _ (u ⊗ₜ[ℝ] v) (F y),sphereBivector_pairing,← complement_symmetric hyA]
    have ht' : ⟪y,complement A y (planeKilling u v y)⟫ = 0 := by
      rw [← complement_symmetric hyA]
      have he' : complement A y y = 0 := by
        change proj y y - A y y = 0
        rw [proj_apply_radial_zero hn hy, hyA.1, sub_zero]
      rw [he',inner_zero_left]
    rw [inner_gradS_tangent ht']
    ring

end Heat
end YauGap
