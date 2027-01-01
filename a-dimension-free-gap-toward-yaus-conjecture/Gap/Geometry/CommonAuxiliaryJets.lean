module

public import Gap.Geometry.CommonRawGradientCap
public import Gap.Moving.MovingHeatJets
public import Gap.Angular.ActualCommonWeightHOne

@[expose] public noncomputable section

open Filter MeasureTheory Set YauGap.Selection YauGap.Moving YauGap.Endpoint YauGap.Heat
open scoped Topology ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- Joint value and differential for the actual positive correction. -/
theorem common_auxiliary_jets (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {a : ℝ} (ha : 0 < a) :
    let I := (univ : Set (Amb n)) ×ˢ Icc a Q.U
    ContinuousOn (fun z : Amb n × ℝ => commonHeatedCorrection Q z.2 z.1) I ∧
    ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (commonHeatedCorrection Q z.2) z.1) I := by
  intro I
  let τ := weighted ρ
  let W := Q.weight
  let F r := stressHeatApply τ W r
  have hW := commonWeight_integrable Q hs.le
  have hW₂ : MemLp W 2 τ :=
    (actual_common_weight_HOne Q hs.le).1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hEq (r : ℝ) (hr : r ∈ Icc a Q.U) : Q.raw r = F r+commonHeatedCorrection Q r := by
    have hr₀ := ha.trans_le hr.1
    rw [Q.raw_eq_density ⟨hr₀,hr.2⟩]
    funext x
    rw [Q.density_eq_stressHeat hs.le ⟨hr₀,hr.2⟩ x]
    exact stressHeatApply_add hn hr₀ pair.2.2.1.2.1 hW
      (Q.correction_integral_bound ⟨hr₀,hr.2⟩).1
  have hVal (q : Amb n × ℝ) (hq : q ∈ I) :
      Q.raw q.2 q.1-F q.2 q.1 = commonHeatedCorrection Q q.2 q.1 := by
    rw [hEq q.2 hq.2]
    exact add_sub_cancel_left _ _
  have hDer (q : Amb n × ℝ) (hq : q ∈ I) :
      fderiv ℝ (Q.raw q.2) q.1-fderiv ℝ (F q.2) q.1 =
        fderiv ℝ (commonHeatedCorrection Q q.2) q.1 := by
    have hq₀ := ha.trans_le hq.2.1
    rw [hEq q.2 hq.2]
    have h₁ := stressHeatApply_hasFDerivAt hn pair hq₀ hW q.1
    have h₂ := stressHeatApply_hasFDerivAt hn pair hq₀
      (Q.correction_integral_bound ⟨hq₀,hq.2.2⟩).1 q.1
    change fderiv ℝ ((stressHeatApply τ W q.2)+(stressHeatApply τ (Q.correction q.2) q.2)) q.1-
      fderiv ℝ (stressHeatApply τ W q.2) q.1 = fderiv ℝ (stressHeatApply τ (Q.correction q.2) q.2) q.1
    rw [(h₁.add h₂).fderiv,h₁.fderiv,h₂.fderiv]
    exact add_sub_cancel_left _ _
  let f := hW₂.toLp W
  have hEh (l : ℝ) : stressHeatApply τ (f : Amb n → ℝ) l = F l := by
    funext x
    apply integral_congr_ae
    exact hW₂.coeFn_toLp.mono fun y hy => congrArg (kernel n l x y * ·) hy
  have hh := moving_heat_spatial_jets hn pair (U := Q.U) ha
    (continuous_const.continuousOn (f := fun _ : ℝ => f))
  change ContinuousOn (fun z : Amb n × ℝ => stressHeatApply τ (f : Amb n → ℝ) z.2 z.1) I ∧
    ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (stressHeatApply τ (f : Amb n → ℝ) z.2) z.1) I ∧ _ at hh
  simp_rw [hEh] at hh
  have hJ := Q.raw_jets hs.le ha
  exact ⟨(hJ.2.1.sub hh.1).congr (fun q hq => (hVal q hq).symm),
    (hJ.2.2.1.sub hh.2.1).congr (fun q hq => (hDer q hq).symm)⟩

end YauGap.Geometry
