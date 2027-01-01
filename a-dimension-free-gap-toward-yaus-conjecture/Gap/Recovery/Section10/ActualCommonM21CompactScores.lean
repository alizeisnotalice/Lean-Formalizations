module

public import Gap.Moving.ActualTimeEnergyMeasurable
public import Gap.Recovery.AnnulusDerivativeSlice

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric TensorProduct InnerProductSpace
open scoped TensorProduct InnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Recovery

set_option maxHeartbeats 2400000 in
/-- For one fixed smooth pair, the actual weak angular and normal scores
are uniformly bounded over any fixed positive heat interval. -/
theorem weak_scores_uniform_bound_common {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (pair : SmoothPair ρ A) {a T P : ℝ} (ha : 0 < a)
    (hP : 0 ≤ P) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {W : Amb n → ℝ} (hW : AEMeasurable W (weighted ρ))
    (hBound : ∀ᵐ y ∂weighted ρ, ‖W y‖ ≤ P), ∀ l ∈ Icc a T, ∀ x, ‖x‖ = Real.sqrt n →
      (∀ e : Amb n ⊗[ℝ] Amb n, ‖e‖ = 1 →
        ‖weakMovingHeatedAngle n (weighted ρ) A W l x e‖ ≤ K) ∧
      ‖normalScoreVector n (weighted ρ) A W l x‖ ≤ K := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let S := sphere (0 : Amb n) (Real.sqrt n)
  let J := Icc a T ×ˢ (S ×ˢ S)
  let K := fun z : ℝ × (Amb n × Amb n) => kernel n z.1 z.2.1 z.2.2
  let N := fun z : ℝ × (Amb n × Amb n) =>
    sphereBivector n z.2.2 (complement A z.2.2 (roundGradKernel (kernel n z.1) (z.2.2,z.2.1)))
  have hS : IsCompact S := isCompact_sphere _ _
  have hJ : IsCompact J := isCompact_Icc.prod (hS.prod hS)
  have hK : ContinuousOn K J := by
    let F := fun z : ℝ × (Amb n × Amb n) => (z.1,coord z.2.1 z.2.2)
    have hF : Continuous F := continuous_fst.prodMk ((coord_pair_smooth n).continuous.comp continuous_snd)
    exact (series_joint_smooth hn 0 0).continuousOn.comp hF.continuousOn
      (fun _ hz => ⟨ha.trans_le hz.1.1,mem_univ _⟩)
  have hN : ContinuousOn N J := by
    let q := fun z : ℝ × (Amb n × Amb n) => (z.2.2,z.1,z.2.1)
    have hq : Continuous q := continuous_snd.snd.prodMk (continuous_fst.prodMk continuous_snd.fst)
    have hD : ContinuousOn (fun z : ℝ × (Amb n × Amb n) =>
        roundGradKernel (kernel n z.1) (z.2.2,z.2.1)) J := by
      change ContinuousOn ((fun (r : Amb n × (ℝ × Amb n)) =>
        roundGradKernel (kernel n r.2.1) (r.1,r.2.2)) ∘ q) J
      exact (kernel_spatial_grad_smooth hn).continuousOn.comp hq.continuousOn
        (fun _ hz => ⟨mem_univ _,ha.trans_le hz.1.1,mem_univ _⟩)
    let C := fun z : ℝ × (Amb n × Amb n) => complement A z.2.2
    have hC : Continuous C := (continuous_complement pair.2.1.continuous).comp continuous_snd.snd
    have hVec : ContinuousOn (fun z => C z (roundGradKernel (kernel n z.1) (z.2.2,z.2.1))) J :=
      hC.continuousOn.clm_apply hD
    let B := fun z : Amb n × Amb n => sphereBivector n z.1 z.2
    have hB : Continuous B := sphereBivector_continuous continuous_fst continuous_snd
    let v := fun z : ℝ × (Amb n × Amb n) => (z.2.2,C z (roundGradKernel (kernel n z.1) (z.2.2,z.2.1)))
    have hv : ContinuousOn v J := continuous_snd.snd.continuousOn.prodMk hVec
    change ContinuousOn (B ∘ v) J
    exact hB.comp_continuousOn hv
  obtain ⟨K₀,hK₀⟩ := hJ.exists_bound_of_continuousOn hK
  obtain ⟨N₀,hN₀⟩ := hJ.exists_bound_of_continuousOn hN
  let D := max 0 (max K₀ N₀)
  have hD : 0 ≤ D := le_max_left _ _
  refine ⟨P*D,mul_nonneg hP hD,?_⟩
  intro W hW hBound l hl x hx
  have hx₀ : x ∈ S := by simpa only [S,mem_sphere,dist_zero_right] using hx
  have hy' : ∀ᵐ y ∂τ, y ∈ S := pair.2.2.1.2.1.mono fun y hy => by
    simpa only [S,mem_sphere,dist_zero_right] using hy
  have hNy : Continuous (fun y => sphereBivector n y (complement A y (gradS (kernel n l x) y))) :=
    sphereBivector_continuous continuous_id ((continuous_complement pair.2.1.continuous).clm_apply
      (contDiff_roundGrad (kernel_slice hn (ha.trans_le hl.1) x)).continuous)
  have hnEq (y : Amb n) : N (l,x,y) =
      sphereBivector n y (complement A y (gradS (kernel n l x) y)) := by
    have hSym : (fun z => kernel n l z x) = kernel n l x :=
      funext (fun z => kernel_symm l z x)
    unfold N roundGradKernel
    rw [hSym]
  constructor
  · intro e he
    let F := fun y => kernel n l x y*W y*projectedLineGap n A e y
    have hA : AEStronglyMeasurable F τ :=
      ((kernel_slice hn (ha.trans_le hl.1) x).continuous.aestronglyMeasurable.mul hW.aestronglyMeasurable).mul
        (continuous_projectedLineGap pair.2.1.continuous e).aestronglyMeasurable
    have hF : ∀ᵐ y ∂τ, ‖F y‖ ≤ P*D := by
      filter_upwards [hBound,pair.2.2.1.2.1,hy'] with y hyn hy hy₀
      have h₀ := projectedLineGap_and_normal_CS hn pair hy he 0
      have hz : (l,x,y) ∈ J := ⟨hl,hx₀,hy₀⟩
      have hK₁ := hK₀ (l,x,y) hz
      have hD₁ : K₀ ≤ D := (le_max_left K₀ N₀).trans (le_max_right 0 _)
      change ‖kernel n l x y‖ ≤ K₀ at hK₁
      have hB : ‖kernel n l x y‖ ≤ D := hK₁.trans hD₁
      rw [show F y = kernel n l x y*W y*projectedLineGap n A e y from rfl,norm_mul,norm_mul,
        Real.norm_of_nonneg h₀.1]
      exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h₀.2.1).trans
        ((mul_le_mul hB hyn (norm_nonneg _) hD).trans_eq (mul_comm _ _))
    have hFin : Integrable F τ := Integrable.of_bound hA (P*D) hF
    change ‖∫ y, F y ∂τ‖ ≤ P*D
    exact (norm_integral_le_integral_norm F).trans ((integral_mono_ae hFin.norm (integrable_const _)
      hF).trans_eq (by simp))
  · let F := fun y => W y • sphereBivector n y (complement A y (gradS (kernel n l x) y))
    have hA : AEStronglyMeasurable F τ := hW.aestronglyMeasurable.smul hNy.aestronglyMeasurable
    have hF : ∀ᵐ y ∂τ, ‖F y‖ ≤ P*D := by
      filter_upwards [hBound,hy'] with y hyn hy
      have hz : (l,x,y) ∈ J := ⟨hl,hx₀,hy⟩
      have hN₁ := hN₀ (l,x,y) hz
      have hD₁ : N₀ ≤ D := (le_max_right K₀ N₀).trans (le_max_right 0 _)
      have hB : ‖N (l,x,y)‖ ≤ D := hN₁.trans hD₁
      rw [show F y = W y • sphereBivector n y (complement A y (gradS (kernel n l x) y)) from rfl,
        norm_smul,← hnEq y]
      exact mul_le_mul hyn hB (norm_nonneg _) hP
    have hFin : Integrable F τ := Integrable.of_bound hA (P*D) hF
    unfold normalScoreVector
    rw [norm_neg]
    exact (norm_integral_le_integral_norm F).trans ((integral_mono_ae hFin.norm (integrable_const _)
      hF).trans_eq (by simp))

end YauGap.Moving
