module

public import Gap.Geometry.CommonWeakStressGreen
public import Gap.Moving.CutoffTransitionBound

/-! # Physical common mass and absolute stress-gradient budgets -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Endpoint YauGap.Moving YauGap.Transport YauGap.Recovery
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonWeightEnergyBudget (S : CommonPhysicalSources hn p pair s ι) (K : ι → ℝ) : ℝ :=
  ∑ i ∈ S.indices,S.c i*((S.component i).M^2*K i)

theorem commonWeightEnergyBudget_nonneg (S : CommonPhysicalSources hn p pair s ι) (K : ι → ℝ)
    (hK : ∀ i ∈ S.indices, ‖weightedH2Value p (S.component i).q‖^2 ≤ K i) :
    0 ≤ commonWeightEnergyBudget S K := Finset.sum_nonneg fun i hi =>
  mul_nonneg (S.positive i hi).le (mul_nonneg (sq_nonneg _) ((sq_nonneg _).trans (hK i hi)))

theorem common_weight_gradient_budget (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    (K : ι → ℝ) (hK : ∀ i ∈ S.indices, ‖weightedH2Value p (S.component i).q‖^2 ≤ K i)
    (hE : ∀ i ∈ S.indices, (∫ x,⟪A x (roundH2Gradient (S.component i).u x),
      roundH2Gradient (S.component i).u x⟫_ℝ ∂weighted ρ) ≤ 9*K i) :
    Integrable (fun x => ‖A x (commonGradient S x)‖) (weighted ρ) ∧
      (∫ x,‖A x (commonGradient S x)‖ ∂weighted ρ) ≤ (145/2:ℝ)*commonWeightEnergyBudget S K ∧
      (∫ x,S.weight x ∂weighted ρ) ≤ commonWeightEnergyBudget S K := by
  let τ := weighted ρ
  let U i := obstacleWeightedGrad (S.component i).b p (S.component i).u
  let F i x := S.c i*‖A x (U i x)‖
  have hFi (i : ι) : Integrable (F i) τ :=
    (obstacleAbsoluteGradient_integrable_budget p pair (S.component i).u (S.component i).b
      (S.component i).M (commonComponent_value_bound S hs.le i)).1.const_mul _
  have hTi (i : ι) (hi : i ∈ S.indices) :
      (∫ x,F i x ∂τ) ≤ S.c i*((145/2:ℝ)*(S.component i).M^2*K i) := by
    let O := S.component i
    have hh := (obstacleAbsoluteGradient_integrable_budget p pair O.u O.b O.M
      (commonComponent_value_bound S hs.le i)).2
    have hB := actual_obstacle_mass_budget hn p pair hs O.ε_pos O.b_nonneg O.M_nonneg O.u O.q
      O.source_bound (hK i hi) O.obstacle_eq (hE i hi)
    have h' : (∫ x,‖A x (U i x)‖ ∂τ) ≤ (145/2:ℝ)*O.M^2*K i := by
      change (∫ x,‖A x (U i x)‖ ∂τ) ≤ _ at hh
      linarith only [hh,hB.2.1,hB.2.2.1]
    change (∫ x,S.c i*‖A x (U i x)‖ ∂τ) ≤ _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h' (S.positive i hi).le
  have hG x : ‖A x (commonGradient S x)‖ ≤ ∑ i ∈ S.indices,F i x := by
    unfold commonGradient
    rw [map_sum]
    simp only [map_smul]
    refine (norm_sum_le _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i hi
    rw [norm_smul,Real.norm_of_nonneg (S.positive i hi).le]
  have hFin : Integrable (fun x => ∑ i ∈ S.indices,F i x) τ :=
    integrable_finsetSum S.indices fun i _ => hFi i
  have hAC : τ ≪ round n := Measure.absolutelyContinuous_of_le_smul p.weighted_le
  have hGrad := (actual_common_weight_HOne S hs.le).2.1.aestronglyMeasurable.mono_ac hAC
  have hDm : AEStronglyMeasurable (fun x => ‖A x (commonGradient S x)‖) τ :=
    ((show Continuous (fun q : End n × Amb n => q.1 q.2) from continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (pair.2.1.continuous.aestronglyMeasurable.prodMk hGrad)).norm
  have hI : Integrable (fun x => ‖A x (commonGradient S x)‖) τ :=
    hFin.mono' hDm (ae_of_all _ fun x => by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hG x)
  refine ⟨hI,?_,?_⟩
  · refine (integral_mono_ae hI hFin (ae_of_all _ hG)).trans ?_
    rw [integral_finsetSum _ (fun i _ => hFi i)]
    refine (Finset.sum_le_sum hTi).trans_eq ?_
    unfold commonWeightEnergyBudget
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by ring
  · have hiW (i : ι) : Integrable ((S.component i).weight) τ :=
      obstacleWeight_integrable p pair (S.component i).u (S.component i).b
        (S.component i).M (commonComponent_value_bound S hs.le i)
    change (∫ x,∑ i ∈ S.indices,S.c i*(S.component i).weight x ∂τ) ≤ _
    unfold commonWeightEnergyBudget
    rw [integral_finsetSum _ (fun i _ => (hiW i).const_mul (S.c i))]
    apply Finset.sum_le_sum
    intro i hi
    rw [integral_const_mul]
    let O := S.component i
    exact mul_le_mul_of_nonneg_left (actual_obstacle_mass_budget hn p pair hs O.ε_pos O.b_nonneg O.M_nonneg
        O.u O.q O.source_bound (hK i hi) O.obstacle_eq (hE i hi)).2.1 (S.positive i hi).le

end YauGap.Geometry
