module

public import Gap.Geometry.WeakVolumeKilling
public import Gap.Geometry.CommonFisherBaseBudget
public import Gap.Geometry.CommonCutoffEnergyIdentity
public import Gap.Moving.GeneralTangentialScore
public import Gap.Moving.WeakScoreContinuity
public import Gap.Moving.MovingHeatJets

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace TensorProduct YauGap.Selection YauGap.Moving
  YauGap.Endpoint YauGap.Heat YauGap.Transport
open scoped ContDiff Topology InnerProductSpace ENNReal TensorProduct

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonRelativeStrain (Q : CommonPhysicalSources hn p pair s ι) (x : Amb n) :=
  ⟪A x (commonGradient Q x),commonGradient Q x⟫_ℝ/Q.weight x

def commonTangentialHeat (Q : CommonPhysicalSources hn p pair s ι) (l : ℝ) (x : Amb n) :
    Amb n ⊗[ℝ] Amb n :=
  ∫ y,kernel n l x y • sphereBivector n y (A y (commonGradient Q y)) ∂weighted ρ

theorem common_relative_strain (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s) :
    Integrable (commonRelativeStrain Q) (weighted ρ) ∧
      (∀ᵐ x ∂weighted ρ, 0 ≤ commonRelativeStrain Q x) ∧
      (∀ x, Q.weight x*commonRelativeStrain Q x = ⟪A x (commonGradient Q x),commonGradient Q x⟫_ℝ) := by
  have he : commonRelativeStrain Q = commonFisherBase Q-Q.weight := by
    funext x
    unfold commonRelativeStrain commonFisherBase
    simp only [Pi.sub_apply,add_sub_cancel_left]
  refine ⟨he.symm ▸ (common_fisher_base_budget Q hs).1.sub (commonWeight_integrable Q hs.le),?_,?_⟩
  · filter_upwards [pair.2.2.1.2.2.2.1] with x hx
    exact div_nonneg (hx.2.2.1 _) ((Q.weight_bounded hs.le).1 x)
  · intro x
    by_cases h : Q.weight x = 0
    · simp [commonRelativeStrain,h,commonGradient_zero Q h]
    · unfold commonRelativeStrain
      field_simp [h]

theorem common_tangential_heat_split (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {l : ℝ} (hl : 0 < l) (x : Amb n) :
    sphereBivector n x (gradS (stressHeatApply (weighted ρ) Q.weight l) x) =
      commonTangentialHeat Q l x+normalScoreVector n (weighted ρ) A Q.weight l x :=
  stressHeatApply_weak_bivector hn pair (commonWeight_integrable Q hs.le)
    (commonGradient_integrable Q hs.le) hl x (fun a d _ hk =>
      weak_volume_Killing_IBP pair (actual_common_weight_HOne Q hs.le) a d hk)

theorem common_tangential_heat_sq (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {l : ℝ} (hl : 0 < l) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ‖commonTangentialHeat Q l x‖^2 ≤ stressHeatApply (weighted ρ) Q.weight l x *
      stressHeatApply (weighted ρ) (commonRelativeStrain Q) l x := by
  obtain ⟨hi,h₀,hE⟩ := common_relative_strain Q hs
  exact weak_tangential_score_with_mass hn pair hl hx (commonWeight_integrable Q hs.le)
    hi (commonGradient_integrable Q hs.le) (ae_of_all _ (Q.weight_bounded hs.le).1) h₀ (ae_of_all _ hE)

theorem common_tangential_heat_continuous (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t L : ℝ} (ht : 0 < t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ContinuousOn (fun l => commonTangentialHeat Q l x) (Icc t L) := by
  let τ := weighted ρ
  let W := Q.weight
  have hW₂ : MemLp W 2 τ :=
    (actual_common_weight_HOne Q hs.le).1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  let f := hW₂.toLp W
  have hEq (l : ℝ) : stressHeatApply τ (f : Amb n → ℝ) l = stressHeatApply τ W l := by
    funext x
    apply integral_congr_ae
    exact hW₂.coeFn_toLp.mono fun y hy => congrArg (kernel n l x y * ·) hy
  have hh := (moving_heat_spatial_jets hn pair (U := L) ht
    (continuous_const.continuousOn (f := fun _ => f))).2.1
  change ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (stressHeatApply τ (f : Amb n → ℝ) z.2) z.1)
    (univ ×ˢ Icc t L) at hh
  simp_rw [hEq] at hh
  let G := (proj x).comp (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hMap : MapsTo (fun l : ℝ => (x,l)) (Icc t L) (univ ×ˢ Icc t L) :=
    fun l hl => ⟨mem_univ x,hl⟩
  have hG : ContinuousOn (fun l => gradS (stressHeatApply τ W l) x) (Icc t L) :=
    G.continuous.comp_continuousOn (hh.comp (continuous_const.prodMk continuous_id).continuousOn hMap)
  have h₁ := (sphereBivectorCLM n x).continuous.comp_continuousOn hG
  have h₂ := (weak_score_time_continuous hn pair (L := L) ht hx hW₂ (0:Amb n ⊗[ℝ] Amb n)).2.2
  apply (h₁.sub h₂).congr
  intro l hl
  change commonTangentialHeat Q l x = sphereBivector n x (gradS (stressHeatApply τ W l) x) -
    normalScoreVector n τ A W l x
  rw [common_tangential_heat_split Q hs (ht.trans_le hl.1) x,add_sub_cancel_right]

end YauGap.Geometry
