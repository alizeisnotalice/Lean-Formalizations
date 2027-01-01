module

public import Gap.Geometry.CommonRawScore

/-! # Add the original normal-score budget on the common physical sources -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Moving YauGap.Endpoint YauGap.Heat
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1400000 in
theorem actual_common_weight_normal_score (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {l : ℝ} (hl : 0 < l) (hlU : l < S.U) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let w r := r*S.density r x
    let N := fun y => normalHeatScore A l x y*(S.weight y+S.correction l y)
    DifferentiableAt ℝ w l ∧ Integrable N (weighted ρ) ∧ 0 ≤ᵐ[weighted ρ] N ∧
      l^2*(∫ y,N y ∂weighted ρ) ≤ l*deriv w l-(199/400 : ℝ)*w l := by
  intro w N
  let τ := weighted ρ
  let O i := S.component i
  let R i := auxiliaryQuartic (commonAuxiliaryCorrectionCoeff (O i).ε) l p ((O i).auxiliary l)
  let Nᵢ i y := normalHeatScore A l x y*((O i).weight y+R i y)
  let H r := ∑ i ∈ S.indices,S.c i*(O i).density r x
  have hComp (i : ι) (hi : i ∈ S.indices) :=
    common_component_raw_physical_score (O i) hs.le hl (hlU.le.trans (S.within_times i hi)) hx
  have hD (i : ι) (hi : i ∈ S.indices) :=
    (common_component_moving_normal_score hn p pair hs.le (O i).ε_pos (O i).b_nonneg (O i).M_nonneg
      (O i).u (O i).q (O i).source_bound (O i).obstacle_eq hl (hlU.le.trans (S.within_times i hi)) hx).1.1
  have hH : HasDerivAt H (∑ i ∈ S.indices,S.c i*deriv (fun r => (O i).density r x) l) l :=
    HasDerivAt.fun_sum fun i hi => (hD i hi).hasDerivAt.const_mul _
  have hNear : (fun r => S.density r x) =ᶠ[𝓝 l] H := by
    filter_upwards [lt_mem_nhds hl,gt_mem_nhds hlU] with r hr hU
    exact ite_eq_left (show r ∈ Ioc 0 S.U from ⟨hr,hU.le⟩)
  have hD' := hH.congr_of_eventuallyEq hNear
  have hw := (hasDerivAt_id l).mul hD'
  change HasDerivAt w (1*S.density l x+l*(∑ i ∈ S.indices,S.c i*deriv (fun r => (O i).density r x) l)) l at hw
  have hAt : S.density l x = H l := hNear.eq_of_nhds
  have hEq : N = fun y => ∑ i ∈ S.indices,S.c i*Nᵢ i y := by
    funext y
    change normalHeatScore A l x y*((∑ i ∈ S.indices,S.c i*(O i).weight y)+
      (∑ i ∈ S.indices,S.c i*R i y)) = _
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by unfold Nᵢ; ring
  have hNI : Integrable N τ := by
    rw [hEq]
    exact integrable_finsetSum _ fun i hi => (hComp i hi).1.const_mul _
  have hAll : ∀ᵐ y ∂τ, ∀ i ∈ S.indices, 0 ≤ Nᵢ i y :=
    (Filter.eventually_all_finset S.indices).mpr fun i hi => (hComp i hi).2.1
  have hN₀ : 0 ≤ᵐ[τ] N := hAll.mono fun y hy => by
    rw [hEq]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (S.positive i hi).le (hy i hi)
  have hBound : (∫ y,N y ∂τ) ≤ deriv (fun r => S.density r x) l+(201/400)*(S.density l x)/l := by
    rw [hEq,integral_finsetSum _ (fun i hi => (hComp i hi).1.const_mul _),hD'.deriv,hAt]
    simp_rw [integral_const_mul]
    calc
      _ ≤ ∑ i ∈ S.indices,S.c i*(deriv (fun r => (O i).density r x) l+
          (201/400)*(O i).density l x/l) := Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (hComp i hi).2.2 (S.positive i hi).le
      _ = _ := by
        simp_rw [mul_add,Finset.sum_add_distrib]
        congr 1
        unfold H
        rw [Finset.mul_sum,Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨hw.differentiableAt,hNI,hN₀,?_⟩
  have h1 := mul_le_mul_of_nonneg_left hBound (sq_nonneg l)
  have h2 : l^2*((201/400 : ℝ)*S.density l x/l) = (201/400)*l*(S.density l x) := by field_simp [hl.ne']
  rw [mul_add,h2,hD'.deriv] at h1
  rw [hw.deriv]
  change _ ≤ l*(1*S.density l x+l*(∑ i ∈ S.indices,S.c i*deriv (fun r => (O i).density r x) l))-
    (199/400 : ℝ)*(l*S.density l x)
  nlinarith only [h1]

end YauGap.Geometry
