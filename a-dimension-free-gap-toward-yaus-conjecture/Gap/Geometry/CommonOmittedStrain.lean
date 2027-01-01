module

public import Gap.Geometry.CommonOmittedJet
public import Gap.Geometry.CommonFisherBaseBudget
public import Gap.Geometry.CommonCutoffEnergyIdentity

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Endpoint YauGap.Transport
open scoped ContDiff Topology InnerProductSpace ENNReal NNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- The genuine high strain has a finite original mass-based cost. -/
theorem common_omitted_strain_budget (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ Q.U)
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition) :
    let S := commonOmittedStrain Q t
    let G := commonOmittedGradient Q t
    let P := (68*(D:ℝ)/Real.log 2)/Real.sqrt t
    Integrable S (weighted ρ) ∧ (∀ᵐ x ∂weighted ρ, 0 ≤ S x) ∧
      (∀ x, Q.weight x*S x = ⟪A x (G x),G x⟫_ℝ) ∧
      (∫ x,S x ∂weighted ρ) ≤ 2*(∫ x,commonFisherBase Q x ∂weighted ρ) +
        2*P^2*(∫ x,Q.weight x ∂weighted ρ) := by
  intro S G P
  let τ := weighted ρ
  let χ := sharpHighMovingCutoff s t (Q.scale t)
  let E x := commonFisherBase Q x - Q.weight x
  have hG₂ : MemLp G 2 τ :=
    (common_omitted_jet Q hs ht htU).1.2.1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hWi := commonWeight_integrable Q hs.le
  have hW₀ := (Q.weight_bounded hs.le).1
  have hSm : AEStronglyMeasurable S τ := by
    have hA : Continuous (fun z : End n × Amb n => z.1 z.2) := continuous_fst.clm_apply continuous_snd
    have hAG := hA.comp_aestronglyMeasurable
      (pair.2.1.continuous.aestronglyMeasurable.prodMk hG₂.aestronglyMeasurable)
    exact ((hAG.inner hG₂.aestronglyMeasurable).aemeasurable.div hWi.aemeasurable).aestronglyMeasurable
  have hEi : Integrable E τ := (common_fisher_base_budget Q hs).1.sub hWi
  have hEg : ∀ᵐ x ∂τ, 0 ≤ S x ∧ S x ≤ 2*E x+2*P^2*Q.weight x := by
    filter_upwards [pair.2.2.1.2.1] with x hx
    have hA := (pair.2.2.2 x hx).2.1
    have hχn := actual_common_high_cutoff_gradient Q hs ht htU hD hx
    change ‖gradS χ x‖ ≤ P at hχn
    have hk : ⟪A x (gradS χ x),gradS χ x⟫_ℝ ≤ P^2 :=
      (hA.2.2.2.1 _).trans (pow_le_pow_left₀ (norm_nonneg _) hχn 2)
    have hWE : E x = ⟪A x (commonGradient Q x),commonGradient Q x⟫_ℝ/Q.weight x := by
      unfold E commonFisherBase
      ring
    have hC := hA.2.2.1
    refine ⟨div_nonneg (hC _) (hW₀ x),?_⟩
    rcases (hW₀ x).eq_or_lt with hw|hw
    · have hw₀ : Q.weight x = 0 := hw.symm
      rw [hWE]
      change ⟪A x (G x),G x⟫_ℝ/Q.weight x ≤ _
      simp [hw₀]
    · have hχ : χ x ∈ Icc (0:ℝ) 1 := sharpHighScalarCutoff_mem_Icc _ _
      have hSq : χ x^2 ≤ 1 := (pow_le_pow_left₀ hχ.1 hχ.2 2).trans_eq (one_pow _)
      change ⟪A x (G x),G x⟫_ℝ/Q.weight x ≤ _
      rw [hWE]
      apply (div_le_iff₀ hw).2
      have h := stress_energy_two_term hC (commonGradient Q x) (gradS χ x) (χ x) (Q.weight x)
      change ⟪A x (G x),G x⟫_ℝ ≤ _ at h
      have hχr := mul_le_mul_of_nonneg_right hSq (hC (commonGradient Q x))
      have hPr := mul_le_mul_of_nonneg_left hk (sq_nonneg (Q.weight x))
      have he : (2*(⟪A x (commonGradient Q x),commonGradient Q x⟫_ℝ/Q.weight x)+
          2*P^2*Q.weight x)*Q.weight x =
          2*⟪A x (commonGradient Q x),commonGradient Q x⟫_ℝ+2*P^2*(Q.weight x)^2 := by
        field_simp [hw.ne']
      rw [he]
      linarith only [h,hχr,hPr]
  have hSi : Integrable S τ := ((hEi.const_mul 2).add (hWi.const_mul (2*P^2))).mono' hSm
      (hEg.mono fun x hx => by simpa only [Real.norm_of_nonneg hx.1,Pi.add_apply] using hx.2)
  refine ⟨hSi,hEg.mono fun _ h => h.1,?_,?_⟩
  · intro x
    change Q.weight x*(⟪A x (G x),G x⟫_ℝ/Q.weight x) = _
    by_cases hw : Q.weight x = 0
    · have hg : G x = 0 := by
        change χ x • commonGradient Q x+Q.weight x • gradS χ x = 0
        rw [hw,commonGradient_zero Q hw]
        simp
      simp [hw,hg]
    · field_simp [hw]
  · have hDom := integral_mono_ae hSi ((hEi.const_mul 2).add (hWi.const_mul (2*P^2)))
      (hEg.mono fun _ h => h.2)
    change (∫ x,S x ∂τ) ≤ ∫ x,2*E x+2*P^2*Q.weight x ∂τ at hDom
    rw [integral_add (hEi.const_mul 2) (hWi.const_mul (2*P^2)),integral_const_mul,integral_const_mul] at hDom
    have he : (∫ x,E x ∂τ) ≤ ∫ x,commonFisherBase Q x ∂τ := by
      dsimp only [E]
      rw [integral_sub (common_fisher_base_budget Q hs).1 hWi]
      exact sub_le_self _ (integral_nonneg hW₀)
    exact hDom.trans (add_le_add (mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 2 by norm_num)) le_rfl)

end YauGap.Geometry
