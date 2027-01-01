module

public import Gap.Moving.MovingPrimitiveGradientBorel
public import Gap.Moving.ActualCutoffAngleSource

@[expose] public noncomputable section

open MeasureTheory Set Filter Function

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Selection YauGap.Comparison

set_option maxHeartbeats 1500000 in
/-- The actual retained obstacle primitive in W18a has a jointly Borel
gradient, with the exact same cutoff and no density assumptions. -/
theorem actual_retained_primitive_borel {n : ℕ} {ρ W : Amb n → ℝ}
    {A : Amb n → End n} {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M c C T) (hW : Charge W)
    (hWL : W =ᵐ[weighted ρ] obstacleWeight b (weightedH2Value B.p B.u)) :
    let W₀ := obstacleWeight b (weightedH2Value B.p B.u)
    let H := fun t => W₀-sharpHighObstacleWeight s t b B.p B.u (B.scale t)
    ∃ G : ℝ × Amb n → Amb n, Measurable G ∧
      ∀ t ∈ Ioc 0 T, ∀ x,
        G (t,x) = stressHeatPrimitiveGradient (weighted ρ) (H t) t (cutoffTime t) x := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let W₀ := obstacleWeight b (weightedH2Value B.p B.u)
  let H := fun t => W₀-sharpHighObstacleWeight s t b B.p B.u (B.scale t)
  obtain ⟨U,dU,hU,_,hU₀⟩ :=
    actual_high_cutoff_borel hn B.p pair B.hs B.hε B.hb B.hM B.u B.q B.hq B.hq₀ B.hu
  let F := fun t x => U t x*W x
  have hF : Measurable (Function.uncurry F) := hU.mul (hW.meas.comp measurable_snd)
  have hEq (t : ℝ) (ht : t ∈ Ioc 0 T) :
      F t =ᵐ[τ] H t := by
    have htU : t < ε^2/32 := by linarith only [(B.small ht).1,ht.1]
    filter_upwards [hWL,pair.2.2.1.2.1] with y hW' hy
    have hh : U t y = 1-sharpHighMovingCutoff s t (B.scale t) y :=
      (hU₀ t ⟨ht.1,htU⟩ y hy).1
    change U t y*W y = W₀ y-sharpHighMovingCutoff s t (B.scale t) y*W₀ y
    have hW₁ : W y = W₀ y := hW'
    rw [hh,hW₁]
    ring
  obtain ⟨P,hP⟩ := hW.bdd
  have hInt (t : ℝ) (ht : t ∈ Ioc 0 T) : Integrable (F t) τ := by
    have htU : t < ε^2/32 := by linarith only [(B.small ht).1,ht.1]
    have hF₁ : Measurable ((Function.uncurry F) ∘ (fun x : Amb n => (t,x))) :=
      hF.comp (measurable_const.prodMk measurable_id)
    exact Integrable.of_bound hF₁.aestronglyMeasurable P (pair.2.2.1.2.1.mono fun x hx => by
      have hχ : sharpHighMovingCutoff s t (B.scale t) x ∈ Icc (0:ℝ) 1 := sharpHighScalarCutoff_mem_Icc _ _
      have hw := hP x hx
      change ‖U t x*W x‖ ≤ P
      have hU₁ : U t x = 1-sharpHighMovingCutoff s t (B.scale t) x :=
        (hU₀ t ⟨ht.1,htU⟩ x hx).1
      rw [hU₁,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr hχ.2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hχ.1)).trans hw)
  obtain ⟨G,hG,hG₀⟩ := moving_stress_primitive_gradient_borel hn pair hF hInt
  refine ⟨G,hG,fun t ht x => (hG₀ t ht x).trans ?_⟩
  exact stressHeatPrimitiveGradient_congr (hEq t ht) _ _ _

end YauGap.Moving
