module

public import Gap.Angular.CentralDerivativeSource
public import Gap.Angular.CentralDerivativeVector

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The two single-weight source commutators on a transition band. The
multiplication by the dyadic localization is kept in the positive weight,
and the cost retains the mass of the exact transition intersected with the
control band. -/
theorem cutoff_transition_source_cost (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {W H : Amb n → ℝ} {dH : Amb n → Amb n} (hH : VolumeHOne H dH)
    {M g t : ℝ} (hM : 0 ≤ M) (hg : 0 ≤ g) (ht : 0 < t)
    (hWm : AEStronglyMeasurable W (weighted ρ)) (hWB : ∀ᵐ x ∂weighted ρ, 0 ≤ W x ∧ W x ≤ M)
    {χ : Amb n → ℝ} (hχm : AEStronglyMeasurable χ (weighted ρ))
    (hχB : ∀ᵐ x ∂weighted ρ, χ x ∈ Icc 0 1)
    {S T : Set (Amb n)} (hT : MeasurableSet T)
    (hG : ∀ᵐ x ∂weighted ρ, ‖dH x‖ ≤ g/Real.sqrt t)
    (hSupp : ∀ᵐ x ∂weighted ρ, x ∉ T → dH x = 0)
    {Y : Amb n → RankThree n} {U : Amb n → Amb n} (hY : Continuous Y) (hU : Continuous U) :
    let τ := weighted ρ
    let B := (g^2/t)*(∫ x in S∩T,W x ∂τ)
    (|∫ x in S,(W x*χ x)*⟪wedgeRankThree (dH x) (complement A x),Y x⟫_ℝ ∂τ| ≤
      2*Real.sqrt B*Real.sqrt (∫ x in S, W x*‖Y x‖^2 ∂τ)) ∧
    (|∫ x in S,(W x*χ x)*⟪A x (dH x),U x⟫_ℝ ∂τ| ≤
      Real.sqrt B*Real.sqrt (∫ x in S,W x*‖U x‖^2 ∂τ)) := by
  let τ := weighted ρ
  let ν := τ.restrict S
  let Wχ x := W x*χ x
  let E x := Wχ x*⟪A x (dH x),dH x⟫_ℝ
  let B := (g^2/t)*(∫ x in S∩T,W x ∂τ)
  letI : IsProbabilityMeasure τ := h.2.2.1.1
  letI : IsFiniteMeasure ν := inferInstance
  have hWχ := hWm.mul hχm
  have hWBχ : ∀ᵐ x ∂τ, 0 ≤ Wχ x ∧ Wχ x ≤ M := by
    filter_upwards [hWB,hχB] with x hx hy
    exact ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩
  have hWInt : Integrable W ν := memLp_one_iff_integrable.mp (MemLp.of_bound
    (hWm.mono_measure Measure.restrict_le_self) M
    (ae_restrict_of_ae (hWB.mono fun x hx ↦ by rw [Real.norm_of_nonneg hx.1]; exact hx.2)))
  obtain ⟨hEI,hYcost⟩ := actual_central_cutoff_wedge_cost hn p h hH hM hWχ hWBχ hY S
  obtain ⟨_,hUcost⟩ := actual_central_cutoff_vector_cost p h hH hM hWχ hWBχ hU S
  have hEB : (∫ x,E x ∂ν) ≤ B := by
    change _ ≤ (g^2/t)*(∫ x in S∩T,W x ∂τ)
    rw [Set.inter_comm,← Measure.restrict_restrict hT,← integral_indicator hT,← integral_const_mul]
    apply integral_mono_ae hEI ((hWInt.indicator hT).const_mul _)
    filter_upwards [ae_restrict_of_ae (s := S) h.2.2.1.2.1,ae_restrict_of_ae (s := S) hWB,
      ae_restrict_of_ae (s := S) hχB,ae_restrict_of_ae (s := S) hG,ae_restrict_of_ae (s := S) hSupp] with x hx hxW hxχ hxG hxT
    by_cases hxT' : x ∈ T
    · rw [Set.indicator_of_mem hxT']
      have hA := (h.2.2.2 x hx).2.1.2.2
      have hd : ‖dH x‖^2 ≤ g^2/t := by
        rw [← Real.sq_sqrt ht.le,← div_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hxG 2
      exact mul_le_mul (mul_le_of_le_one_right hxW.1 hxχ.2) ((hA.2.1 _).trans hd)
        (hA.1 _) hxW.1 |>.trans_eq (mul_comm _ _)
    · rw [Set.indicator_of_notMem hxT',mul_zero]
      change Wχ x*⟪A x (dH x),dH x⟫_ℝ ≤ 0
      rw [hxT hxT',inner_zero_right,mul_zero]
  have hB (F : Amb n → ℝ) (hF : Continuous F) (hf₀ : ∀ x, 0 ≤ F x) :
      (∫ x,(Wχ x)*F x ∂ν) ≤ ∫ x,W x*F x ∂ν := by
    have hFI := (h.2.2.1.integrable hF).restrict (s := S)
    apply integral_mono_ae (hFI.bdd_mul (hWχ.mono_measure Measure.restrict_le_self)
      (ae_restrict_of_ae (hWBχ.mono fun x hx ↦ by change ‖Wχ x‖ ≤ M; rw [Real.norm_of_nonneg hx.1]; exact hx.2)))
      (hFI.bdd_mul (hWm.mono_measure Measure.restrict_le_self)
      (ae_restrict_of_ae (hWB.mono fun x hx ↦ by rw [Real.norm_of_nonneg hx.1]; exact hx.2)))
    filter_upwards [ae_restrict_of_ae (s := S) hWB,ae_restrict_of_ae (s := S) hχB] with x hxW hxχ
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hxW.1 hxχ.2) (hf₀ x)
  have hYB := Real.sqrt_le_sqrt (hB _ (hY.norm.pow 2) (fun _ ↦ sq_nonneg _))
  have hUB := Real.sqrt_le_sqrt (hB _ (hU.norm.pow 2) (fun _ ↦ sq_nonneg _))
  have hER := Real.sqrt_le_sqrt hEB
  exact ⟨hYcost.trans (mul_le_mul (mul_le_mul_of_nonneg_left hER (by norm_num)) hYB
    (Real.sqrt_nonneg _) (by positivity)),hUcost.trans (mul_le_mul hER hUB (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))⟩

end YauGap.Geometry
