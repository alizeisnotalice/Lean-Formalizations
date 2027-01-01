module

public import Gap.Angular.ActualSampledWedgePair

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- A derivative falling on a cutoff in a weak current has the exact
stress-energy Cauchy--Schwarz budget against the same positive law. -/
theorem actual_central_cutoff_vector_cost (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {W H : Amb n → ℝ} {dH : Amb n → Amb n}
    (hH : VolumeHOne H dH) {C : ℝ} (hC : 0 ≤ C)
    (hW : AEStronglyMeasurable W (weighted ρ)) (hWB : ∀ᵐ x ∂weighted ρ, 0 ≤ W x ∧ W x ≤ C)
    {Y : Amb n → Amb n} (hY : Continuous Y) (S : Set (Amb n)) :
    let τ := (weighted ρ).restrict S
    let E x := W x*⟪A x (dH x),dH x⟫_ℝ
    Integrable E τ ∧
    |∫ x,W x*⟪A x (dH x),Y x⟫_ℝ ∂τ| ≤
      Real.sqrt (∫ x,E x ∂τ)*Real.sqrt (∫ x,W x*‖Y x‖^2 ∂τ) := by
  let μ := round n
  let ν := weighted ρ
  let τ := ν.restrict S
  let E x := W x*⟪A x (dH x),dH x⟫_ℝ
  let B x := W x*‖Y x‖^2
  let F x := W x*⟪A x (dH x),Y x⟫_ℝ
  let UE x := Real.sqrt (E x)
  let UB x := Real.sqrt (B x)
  have hτR := ae_restrict_of_ae (s := S) h.2.2.1.2.1
  have hWBτ := ae_restrict_of_ae (s := S) hWB
  have hdH : MemLp dH 2 τ := ((hH.2.1.smul_measure (c := ENNReal.ofReal p.upper)
    ENNReal.ofReal_lt_top.ne).mono_measure p.weighted_le).mono_measure Measure.restrict_le_self
  have hWm : AEStronglyMeasurable W τ := hW.mono_measure Measure.restrict_le_self
  have hE0 : ∀ᵐ x ∂τ, 0 ≤ E x := by
    filter_upwards [hτR,hWBτ] with x hx hW
    exact mul_nonneg hW.1 ((h.2.2.2 x hx).2.1.2.2.1 _)
  have hApply : Continuous (fun p : End n × Amb n ↦ p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have hAd : AEStronglyMeasurable (fun x ↦ A x (dH x)) τ :=
    hApply.comp_aestronglyMeasurable (h.2.1.continuous.aestronglyMeasurable.prodMk hdH.aestronglyMeasurable)
  have hE_m : AEStronglyMeasurable E τ := hWm.mul (hAd.inner hdH.aestronglyMeasurable)
  have hEI : Integrable E τ := by
    refine ((hdH.integrable_norm_pow (by norm_num)).const_mul C).mono' hE_m ?_
    filter_upwards [hτR,hWBτ,hE0] with x hx hW he
    rw [Real.norm_of_nonneg he]
    exact mul_le_mul hW.2 ((h.2.2.2 x hx).2.1.2.2.2.1 _) ((h.2.2.2 x hx).2.1.2.2.1 _) hC
  have hB0 : ∀ᵐ x ∂τ, 0 ≤ B x := hWBτ.mono fun _ hx ↦ mul_nonneg hx.1 (sq_nonneg _)
  have hBI : Integrable B τ := by
    have hYI := (h.2.2.1.integrable (hY.norm.pow 2)).restrict (s := S)
    exact hYI.bdd_mul hWm (hWBτ.mono fun x hx ↦ by rw [Real.norm_of_nonneg hx.1]; exact hx.2)
  have hUE : MemLp UE 2 τ :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hE_m)).mpr
      (hEI.congr (hE0.mono fun x hx ↦ (Real.sq_sqrt hx).symm))
  have hUB : MemLp UB 2 τ :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hBI.aestronglyMeasurable)).mpr
      (hBI.congr (hB0.mono fun x hx ↦ (Real.sq_sqrt hx).symm))
  have hPoint : ∀ᵐ x ∂τ, |F x| ≤ UE x*UB x := by
    filter_upwards [hτR,hWBτ] with x hx hw
    have hA := (h.2.2.2 x hx).2.1
    have hCS := positiveSymmetric_abs_inner_le (A x) hA.2.1 hA.2.2.1 (dH x) (Y x)
    have hYnorm : Real.sqrt ⟪A x (Y x),Y x⟫_ℝ ≤ ‖Y x‖ := by
      have hp := Real.sqrt_le_sqrt (hA.2.2.2.1 (Y x))
      rw [Real.sqrt_sq (norm_nonneg _)] at hp
      exact hp
    dsimp only [F,UE,UB,E,B]
    rw [abs_mul,abs_of_nonneg hw.1,Real.sqrt_mul hw.1,Real.sqrt_mul hw.1,Real.sqrt_sq (norm_nonneg _)]
    calc
      _ ≤ W x*(Real.sqrt ⟪A x (dH x),dH x⟫_ℝ*Real.sqrt ⟪A x (Y x),Y x⟫_ℝ) :=
        mul_le_mul_of_nonneg_left hCS hw.1
      _ ≤ W x*(Real.sqrt ⟪A x (dH x),dH x⟫_ℝ*‖Y x‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYnorm (Real.sqrt_nonneg _)) hw.1
      _ = _ := by
        have he := Real.sq_sqrt hw.1
        nlinarith only [congrArg (fun z ↦ z*Real.sqrt ⟪A x (dH x),dH x⟫_ℝ*‖Y x‖) he]
  have hF_m : AEStronglyMeasurable F τ := hWm.mul (hAd.inner hY.aestronglyMeasurable)
  have hI : Integrable (fun x ↦ UE x*UB x) τ := hUE.integrable_mul hUB
  have hFI := hI.mono' hF_m (by simpa only [Real.norm_eq_abs] using hPoint)
  refine ⟨hEI,abs_integral_le_integral_abs.trans ((integral_mono_ae hFI.abs hI hPoint).trans ?_)⟩
  have hCS := integral_abs_mul_le_sqrt_mul_sqrt hUE hUB
  have hL : (∫ x,|UE x| * |UB x| ∂τ) = ∫ x,UE x*UB x ∂τ :=
    integral_congr_ae (ae_of_all τ (fun x ↦ by dsimp only [UE,UB]; rw [abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _)]))
  rw [hL,integral_congr_ae (hE0.mono fun x hx ↦ Real.sq_sqrt hx),
    integral_congr_ae (hB0.mono fun x hx ↦ Real.sq_sqrt hx)] at hCS
  exact hCS

end YauGap.Geometry
