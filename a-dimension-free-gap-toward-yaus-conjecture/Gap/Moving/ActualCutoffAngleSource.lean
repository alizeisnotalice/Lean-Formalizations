module

public import Gap.Moving.ActualAngularHighBudget
public import Gap.Moving.SharpOmittedSource
public import Gap.Moving.ObstacleComparison

@[expose] public noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal InnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Selection YauGap.Geometry YauGap.Comparison

set_option maxHeartbeats 1200000 in
/-- The cutoff gives genuine Borel charges for both the retained and
omitted portions of the same weak obstacle, with the exact high support
and the absolute original mass bound. -/
theorem actual_cutoff_angle_source {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M c C T) {K t : ℝ} (ht : t ∈ Ioc 0 T)
    (hW : Charge W) (hWL : W =ᵐ[weighted ρ] obstacleWeight b (weightedH2Value B.p B.u))
    (hqK : ‖weightedH2Value B.p B.q‖^2 ≤ K)
    (hE : (∫ y, ⟪A y (roundH2Gradient B.u y),roundH2Gradient B.u y⟫_ℝ ∂weighted ρ) ≤ 9*K) :
    let χ := sharpHighMovingCutoff s t (B.scale t)
    let F := fun y => χ y*W y
    let G := fun y => (1-χ y)*W y
    let P := raw (ρ*F)
    Charge F ∧ Charge G ∧
      (∀ y, ‖y‖ = Real.sqrt n → 0 ≤ G y ∧ G y ≤ W y) ∧
      (∀ y, F y+G y = W y) ∧
      P = (weighted ρ).withDensity
        (fun y => ENNReal.ofReal (sharpHighObstacleWeight s t b B.p B.u (B.scale t) y)) ∧
      (P univ).toReal ≤ M^2*K ∧
      (∀ᵐ y ∂P, (t^18)⁻¹ ≤ B.scale t y/s) := by
  let χ := sharpHighMovingCutoff s t (B.scale t)
  let F := fun y => χ y*W y
  let G := fun y => (1-χ y)*W y
  let P := raw (ρ*F)
  have hU := (B.small ht).1
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
  have hv := (actual_spatial_moving_scale hn B.p pair B.hs B.hε B.hb B.hM B.u B.q B.hq B.hq₀ B.hu
    ht.1 (by linarith only [ht.1,hU]) (mem_sphere_zero_iff_norm.mp hx)).2.2.1
  have hχc : Continuous χ := ((sharpHighScalarCutoff_smooth (div_pos B.hs (pow_pos ht.1 18))).continuous).comp
    hv.continuous
  have hχ (y : Amb n) : χ y ∈ Icc (0:ℝ) 1 := sharpHighScalarCutoff_mem_Icc _ _
  have hχF : Charge χ := ⟨hχc.measurable,⟨1,fun y _ =>
    (abs_of_nonneg (hχ y).1).le.trans (hχ y).2⟩,fun y _ => (hχ y).1⟩
  have hχG : Charge (fun y => 1-χ y) :=
    ⟨measurable_const.sub hχc.measurable,⟨1,fun y _ => by
        rw [abs_of_nonneg (sub_nonneg.mpr (hχ y).2)]
        exact sub_le_self _ (hχ y).1⟩,fun y _ => sub_nonneg.mpr (hχ y).2⟩
  have hF : Charge F := hχF.mul hW
  have hG : Charge G := hχG.mul hW
  have hPG : P = (weighted ρ).withDensity
      (fun y => ENNReal.ofReal (sharpHighObstacleWeight s t b B.p B.u (B.scale t) y)) := by
    unfold P
    rw [raw_mul (rho_charge B.p pair) hF.meas]
    apply withDensity_congr_ae
    exact hWL.mono fun y hy => by
      change ENNReal.ofReal (χ y*W y) =
        ENNReal.ofReal (χ y*obstacleWeight b (weightedH2Value B.p B.u) y)
      rw [hy]
  obtain ⟨Z,hZ⟩ := smoothTransition_lipschitz
  have hHH := actual_sharp_high_obstacle_source hn B.p pair B.hs B.hε B.hb B.hM B.u B.q B.hq B.hq₀
    B.hu hqK hE ht.1 hU hZ
  obtain ⟨_,_,_,_,hMass,hHigh⟩ := hHH
  refine ⟨hF,hG,fun y hy => ⟨hG.pos _ hy,?_⟩,fun y => ?_,hPG,?_,?_⟩
  · exact mul_le_of_le_one_left (hW.pos _ hy) (sub_le_self _ (hχ y).1)
  · dsimp only [F,G]
    ring
  · change (P univ).toReal ≤ M^2*K
    rw [hPG]
    have hK := (sq_nonneg _).trans hqK
    have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass
    rwa [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg M) hK)] at hm
  · change ∀ᵐ y ∂P, _
    rw [hPG]
    exact hHigh.mono fun _ hy => hy.2

end YauGap.Moving
