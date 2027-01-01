module

public import Gap.Angular.ActualCommonPrimitiveHOne
public import Gap.Angular.WeakFirstJetLinear
public import Gap.Core.Transport.ZeroSet

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal BigOperators

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Limit YauGap.Selection YauGap.Transport YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The literal finite common Bellman sum and its derivative lie in the
actual round first-order graph. -/
theorem actual_common_weight_HOne (Q : CommonPhysicalSources hn p h s ι) (hs : 0 ≤ s) :
    VolumeHOne Q.weight (commonGradient Q) := by
  have hJet (i : ι) (hi : i ∈ Q.indices) : VolumeHOne
      (Q.c i • (Q.component i).weight) (Q.c i • obstacleWeightedGrad (Q.component i).b p (Q.component i).u) := by
    let O := Q.component i
    have huM : ∀ᵐ x ∂weighted ρ, weightedH2Value p O.u x ≤ O.M := by
      filter_upwards [obstacle_solution_below hn p h hs O.ε_pos.le O.obstacle_eq,O.source_bound] with x hx hy
      exact hx.trans ((le_abs_self _).trans hy)
    exact volumeHOne_smul (Q.c i) (obstacle_volumeHOne_actual p O.u O.b O.M huM)
  have hS := volumeHOne_finsetSum Q.indices hJet
  refine volumeHOne_congr_ae hS ?_ ?_
  · exact ae_of_all _ fun x ↦ by
      simp only [CommonPhysicalSources.weight,commonWeight,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul]
      rfl
  · exact ae_of_all _ fun x ↦ by simp only [commonGradient,Finset.sum_apply,Pi.smul_apply]

/-- The common physical central weight with cutoff (f(V_t/s)) has its
literal first jet, with the same common potential used in both factors. -/
theorem actual_common_central_weight_HOne (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ Q.U) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f) :
    let V x := scalePrimitive Q.scale t x/s
    let H x := f (V x)
    let dH x := deriv f (V x) • (s⁻¹ • scalePrimitiveGradient Q.scale t x)
    VolumeHOne H dH ∧ VolumeHOne (Q.weight*H) (fun x ↦ H x • commonGradient Q x+Q.weight x • dH x) := by
  let μ := round n
  let τ := weighted ρ
  have hV := actual_common_normalized_primitive_HOne Q hs ht htU
  have hH := volumeHOne_comp_smooth_compact hV hf hfC
  have hW := actual_common_weight_HOne Q hs.le
  obtain ⟨hW₀,_,hWB⟩ := Q.weight_bounded hs.le
  let C := ∑ i ∈ Q.indices,Q.c i*(Q.component i).M^4
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i hi ↦ mul_nonneg (Q.positive i hi).le (pow_nonneg (Q.component i).M_nonneg _))
  have hAB : μ ≪ τ := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hWB' : ∀ᵐ x ∂μ, Q.weight x ≤ C := hAB hWB
  have hWB'' : ∀ᵐ x ∂μ, |Q.weight x| ≤ C := hWB'.mono fun x hx ↦ by rwa [abs_of_nonneg (hW₀ x)]
  obtain ⟨B,hB,hBound⟩ := exists_abs_bound_of_compact_support hf.continuous hfC
  exact ⟨hH,volumeHOne_mul_bounded hW hH hC hB hWB'' (ae_of_all μ fun _ ↦ hBound _)⟩

end YauGap.Geometry
