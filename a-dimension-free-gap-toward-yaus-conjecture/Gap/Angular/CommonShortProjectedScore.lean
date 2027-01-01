module

public import Gap.Angular.CommonShortScoreBudget
public import Gap.Moving.ActualScoreAngleBudget
public import Gap.Moving.EarlyTangentBudget

open MeasureTheory Filter Set InnerProductSpace TensorProduct
open scoped ContDiff Topology InnerProductSpace TensorProduct

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery YauGap.Heat

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1800000 in
/-- The normal and tangential parts on one dyadic short interval at the
same sampled complement line. The normal bound uses the original
bivector angular kernel before integrating the first endpoint. -/
theorem common_short_projected_score (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {C t η : ℝ} (hC : 0 < C) (ht : 0 < t) (hη : η ∈ Ioc 0 1) (htU : 2*t ≤ Q.U)
    (hSmall : C*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hv : Q.scale t x ≤ C*s)
    {e : Amb n ⊗[ℝ] Amb n} (he : ‖e‖ = 1) :
    let J := Ioc (η*t/2) (η*t)
    let τ := weighted ρ
    let G l := weakMovingHeatedAngle n τ A Q.weight l x e
    let F l := stressHeatApply τ (commonRelativeStrain Q) l x
    ‖∫ l in J,lineComplement e (normalScoreVector n τ A Q.weight l x)‖^2 ≤
      (3*C*s*η^(199/400:ℝ)/(η*t))*(∫ l in J,G l) ∧
    ‖∫ l in J,lineComplement e (commonTangentialHeat Q l x)‖^2 ≤
      ((3/2)*C*s*η^(199/400:ℝ))*(∫ l in J,F l) := by
  intro J τ G F
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let l₀ := η*t/2
  let u := η*t
  let T l := lineComplement e (commonTangentialHeat Q l x)
  let N l := lineComplement e (normalScoreVector n τ A Q.weight l x)
  let H l := stressHeatApply τ Q.weight l x
  let S l := ∫ y,normalHeatScore A l x y*Q.weight y ∂τ
  have hl₀ : 0 < l₀ := half_pos (mul_pos hη.1 ht)
  have hU : 0 < u := mul_pos hη.1 ht
  have hl : ∀ l ∈ J, 0 < l := fun _ hz ↦ hl₀.trans hz.1
  let B := ∑ i ∈ Q.indices,Q.c i*(Q.component i).M^4
  have hW : MemLp Q.weight 2 τ := MemLp.of_bound (Q.weight_bounded hs.le).2.1 B
    ((Q.weight_bounded hs.le).2.2.mono fun y hy ↦ by
      rwa [Real.norm_of_nonneg ((Q.weight_bounded hs.le).1 y)])
  have hWi := commonWeight_integrable Q hs.le
  have hW₀ : 0 ≤ᵐ[τ] Q.weight := ae_of_all _ (Q.weight_bounded hs.le).1
  obtain ⟨hSi,hS₀,_⟩ := common_relative_strain Q hs
  have hCon (f : Amb n → ℝ) (hf : Integrable f τ) :
      ContinuousOn (fun l ↦ stressHeatApply τ f l x) (Icc l₀ u) :=
    fun l hl ↦ (heat_integral_hasDerivAt hn (hl₀.trans_le hl.1) hx
      pair.2.2.1.2.1 hf).continuousAt.continuousWithinAt
  obtain ⟨hGc,hSc,hNc⟩ := weak_score_time_continuous hn pair (L := u) hl₀ hx hW e
  have hTc : ContinuousOn T (Icc l₀ u) := (lineComplement e).continuous.comp_continuousOn
    (common_tangential_heat_continuous Q hs (L := u) hl₀ hx)
  have hGi : IntegrableOn G J := (hGc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hNi : IntegrableOn N J := (((lineComplement e).continuous.comp_continuousOn hNc).integrableOn_compact
    isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hTi : IntegrableOn T J := (hTc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hHi : IntegrableOn H J := ((hCon Q.weight hWi).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hFi : IntegrableOn F J := ((hCon (commonRelativeStrain Q) hSi).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hSSi : IntegrableOn S J := (hSc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have aeJ : ∀ᵐ l ∂volume.restrict J, l ∈ J := ae_restrict_mem measurableSet_Ioc
  have hG₀ : 0 ≤ᵐ[volume.restrict J] G := by
    filter_upwards [aeJ] with l hL
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1] with y hy
    exact mul_nonneg (mul_nonneg (kernel_positive hn (hl l hL) hx hy).le ((Q.weight_bounded hs.le).1 y))
      (projectedLineGap_and_normal_CS hn pair hy he (gradS (kernel n l x) y)).1
  have hSS₀ : 0 ≤ᵐ[volume.restrict J] S := by
    filter_upwards [aeJ] with l hL
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1] with y hy hA
    exact mul_nonneg (div_nonneg (complement_pos hn hy hA _) (kernel_positive hn (hl l hL) hx hy).le)
      ((Q.weight_bounded hs.le).1 y)
  have hF₀ : 0 ≤ᵐ[volume.restrict J] F := aeJ.mono fun l hl' ↦
    stressHeatApply_nonneg hn (hl l hl') hx pair.2.2.1.2.1 hS₀
  have hH₀ : 0 ≤ᵐ[volume.restrict J] H := aeJ.mono fun l hl' ↦
    stressHeatApply_nonneg hn (hl l hl') hx pair.2.2.1.2.1 hW₀
  have hNormal : ∀ᵐ l ∂volume.restrict J, ‖N l‖^2 ≤ G l*S l := aeJ.mono fun l hL ↦
    weak_projected_normal_score hn pair (hl l hL) hx hWi hW₀ he
  have hTangent : ∀ᵐ l ∂volume.restrict J, ‖T l‖^2 ≤ H l*F l := by
    filter_upwards [aeJ] with l hl'
    refine (show ‖T l‖^2 ≤ ‖commonTangentialHeat Q l x‖^2 by
      unfold T
      rw [norm_lineComplement_arbitrary_sq he]
      exact sub_le_self _ (sq_nonneg _)).trans (common_tangential_heat_sq Q hs (hl l hl') hx)
  obtain ⟨hMass,hScore⟩ := common_short_score_time_budget Q hs hC ht hη htU hSmall hx hv
  refine ⟨?_,?_⟩
  · have hN := integral_norm_sq_le_score_product hNi hGi hSSi hG₀ hSS₀ hNormal
    exact hN.trans ((mul_le_mul_of_nonneg_left hScore (integral_nonneg_of_ae hG₀)).trans_eq (mul_comm _ _))
  · have hT := integral_norm_sq_le_score_product hTi hHi hFi hH₀ hF₀ hTangent
    exact hT.trans (mul_le_mul_of_nonneg_right hMass (integral_nonneg_of_ae hF₀))

end YauGap.Geometry
