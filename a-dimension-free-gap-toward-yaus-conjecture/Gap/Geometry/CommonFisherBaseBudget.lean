module

public import Gap.Geometry.StressFisherSum
public import Gap.Moving.ActualMovingScore

/-! # The fixed common Fisher budget from the original obstacle weights -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Recovery YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def componentFisherBase (O : CommonObstacle hn p pair s) (x : Amb n) : ℝ :=
  O.weight x+obstacleRelativeEnergy O.b p A O.u x

set_option maxHeartbeats 950000 in
theorem common_fisher_base_budget (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s) :
    Integrable (commonFisherBase S) (weighted ρ) ∧
    (∫ x, commonFisherBase S x ∂weighted ρ) ≤
      ∑ i ∈ S.indices, S.c i * ∫ x, componentFisherBase (S.component i) x ∂weighted ρ := by
  let τ := weighted ρ
  let W i := (S.component i).weight
  let D i := obstacleWeightedGrad (S.component i).b p (S.component i).u
  let E i := componentFisherBase (S.component i)
  let F x := ∑ i ∈ S.indices, S.c i * E i x
  have hI (i : ι) (hi : i ∈ S.indices) : Integrable (E i) τ := by
    let O := S.component i
    have hU : ∀ᵐ x ∂τ, weightedH2Value p O.u x ≤ O.M := by
      filter_upwards [obstacle_solution_below hn p pair hs.le O.ε_pos.le O.obstacle_eq,O.source_bound] with x hx hy
      exact hx.trans ((le_abs_self _).trans hy)
    exact (obstacleWeight_integrable p pair O.u O.b O.M hU).add
      (obstacleRelativeEnergy_integrable p pair O.u O.b O.M hU)
  have hFI : Integrable F τ := integrable_finsetSum _ fun i hi => (hI i hi).const_mul _
  have hB : ∀ᵐ x ∂τ, 0 ≤ commonFisherBase S x ∧ commonFisherBase S x ≤ F x := by
    filter_upwards [pair.2.2.1.2.1] with x hx
    have hA := (pair.2.2.2 x hx).2.1
    refine ⟨add_nonneg ((S.weight_bounded hs.le).1 x)
      (div_nonneg (hA.2.2.1 _) ((S.weight_bounded hs.le).1 x)),?_⟩
    have h0 (i : ι) (hi : i ∈ S.indices) (hz : W i x = 0) : D i x = 0 := by
      change (max (weightedH2Value p (S.component i).u x-(S.component i).b) 0)^4 = 0 at hz
      have he := (pow_eq_zero_iff (by decide : (4 : ℕ) ≠ 0)).mp hz
      simp [D,obstacleWeightedGrad,he]
    have hF := stress_fisher_sum (A x) hA.2.1 hA.2.2.1 S.indices S.c (fun i => W i x) (fun i => D i x)
      (fun i hi => (S.positive i hi).le) (fun _ _ => obstacleWeight_nonneg _ _ _) h0
    have hW : S.weight x = ∑ i ∈ S.indices,S.c i*W i x := rfl
    change ⟪A x (Transport.commonGradient S x),Transport.commonGradient S x⟫_ℝ / S.weight x ≤ _ at hF
    unfold commonFisherBase
    refine (add_le_add_right hF (S.weight x)).trans_eq ?_
    rw [hW,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    change S.c i*W i x+S.c i*obstacleRelativeEnergy (S.component i).b p A (S.component i).u x = _
    unfold E componentFisherBase
    ring
  have hBase := hFI.mono' (commonFisherBase_aemeasurable S hs).aestronglyMeasurable
    (hB.mono fun _ hx => (Real.norm_of_nonneg hx.1).trans_le hx.2)
  refine ⟨hBase,(integral_mono_ae hBase hFI (hB.mono fun _ hx => hx.2)).trans_eq ?_⟩
  unfold F
  rw [integral_finsetSum _ (fun i hi => (hI i hi).const_mul _)]
  simp_rw [integral_const_mul,E]
  rfl

end YauGap.Geometry
