module
public import Gap.Recovery.ActualPhaseP31BorelFisher

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n : ℕ}

/-- The time-integrated weak Fisher law for the fixed-marker proof of
M22. The current is integrated over exactly the same time as the
actual projected tensors; the Fisher scalar is a nonnegative cost,
rather than a new independently chosen divergence. -/
theorem actual_weak_fisher_time_integrate {ι : Type*} [MeasurableSpace ι]
    {ν : Measure ι} [SFinite ν]
    (P : ι→Amb n→End n) (D : ι→Amb n→Amb n) (J : ι→Amb n→ℝ)
    (hF : ∀ᵐ x∂round n,∀ᵐ t∂ν,
      (∀ v,0≤⟪P t x v,v⟫_ℝ)∧0≤J t x∧(∀ v,⟪D t x,v⟫_ℝ^2≤⟪P t x v,v⟫_ℝ*J t x))
    (hP : ∀ᵐ x∂round n,Integrable (fun t=>P t x) ν)
    (hD : ∀ᵐ x∂round n,Integrable (fun t=>D t x) ν)
    (hJ : ∀ᵐ x∂round n,Integrable (fun t=>J t x) ν) :
    ActualWeakFisher (fun x=>∫ t,P t x∂ν) (fun x=>∫ t,D t x∂ν) (fun x=>∫ t,J t x∂ν) := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hF,hP] with x hFx hPx
    intro v
    let A:=(innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ (Amb n) v)
    rw [real_inner_comm]
    change 0≤A (∫ t,P t x∂ν)
    rw [←A.integral_comp_comm hPx]
    apply integral_nonneg_of_ae
    filter_upwards [hFx] with t ht
    change 0≤⟪v,P t x v⟫_ℝ
    rw [real_inner_comm]
    exact ht.1 _
  · exact hF.mono fun x hx=>integral_nonneg_of_ae (hx.mono fun _ ht=>ht.2.1)
  · filter_upwards [hF,hP,hD,hJ] with x hFx hPx hDx hJx
    intro v
    rw [show ⟪(∫ t,D t x∂ν),v⟫_ℝ=⟪v,(∫ t,D t x∂ν)⟫_ℝ from real_inner_comm _ _,
      show ⟪(∫ t,P t x∂ν) v,v⟫_ℝ=⟪v,(∫ t,P t x∂ν) v⟫_ℝ from real_inner_comm _ _]
    let A:=(innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ (Amb n) v)
    change (innerSL ℝ v (∫ t,D t x∂ν))^2≤ A (∫ t,P t x∂ν)*(∫ t,J t x∂ν)
    rw [←(innerSL ℝ v).integral_comp_comm hDx,←A.integral_comp_comm hPx]
    apply average_cs (A.integrable_comp hPx) hJx ((innerSL ℝ v).integrable_comp hDx)
    filter_upwards [hFx] with t ht
    change 0≤⟪v,P t x v⟫_ℝ ∧ 0≤J t x ∧ ⟪v,D t x⟫_ℝ^2≤⟪v,P t x v⟫_ℝ*J t x
    rw [show ⟪v,P t x v⟫_ℝ=⟪P t x v,v⟫_ℝ from real_inner_comm _ _,
      show ⟪v,D t x⟫_ℝ=⟪D t x,v⟫_ℝ from real_inner_comm _ _]
    exact ⟨ht.1 _,ht.2.1,ht.2.2 _⟩

end YauGap.Recovery
