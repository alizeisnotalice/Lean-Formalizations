module

public import Gap.Geometry.PhysicalAngularBoundary
public import Gap.Moving.ActualProfileMask
public import Gap.Moving.ActualCutoffAngleSource
public import Gap.Angular.ActualPrimitiveHOne
public import Gap.Angular.ActualHighCutoffJet
public import Gap.Angular.ObstacleWeakHOne
public import Gap.Angular.WeakSobolevProduct
public import Gap.Angular.WeakSmoothComposition

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Comparison YauGap.Selection

/-- Compact support of the genuine bump used in the single moving weight. -/
theorem actualCentralProfile_compact {c C : ℝ} (hc : 0 < c) (hcc : c ≤ C) :
    HasCompactSupport (actualCentralProfile c C) := by
  have ha : c/192 < c/96 := by linarith only [hc]
  have hb : 4*C < 8*C := by linarith only [hc.trans_le hcc]
  apply HasCompactSupport.intro (isCompact_Icc (a := c/192) (b := 8*C))
  intro z hz
  by_cases h₁ : z ≤ c/192
  · exact movingCentralProfile_zero ha hb (Or.inl h₁)
  · exact movingCentralProfile_zero ha hb (Or.inr (le_of_not_ge fun h₂ =>
      hz ⟨(lt_of_not_ge h₁).le,h₂⟩))

set_option maxHeartbeats 2300000 in
/-- The integrated weak angular identity (W:20), at the actual moving
charges and with their full true first jets, including both cutoffs. -/
theorem actual_moving_angular_ftc {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M (c/768) (768*C) T) (hc : 0 < c) (hcc : c ≤ C)
    {K : ℝ} {F : ℝ → Amb n → ℝ} (m : MovingMask B 1 F)
    (hProfile : ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n →
      F t x = actualCentralProfile c C (scalePrimitive B.scale t x/s))
    (hW : Charge W) (hWL : W =ᵐ[weighted ρ] obstacleWeight b (weightedH2Value B.p B.u))
    (hqK : ‖weightedH2Value B.p B.q‖^2 ≤ K)
    (hE : (∫ y, ⟪A y (roundH2Gradient B.u y),roundH2Gradient B.u y⟫_ℝ ∂weighted ρ) ≤ 9*K)
    {t l : ℝ} (ht : t ∈ Ioc 0 T) (hl : 0 ≤ l) :
    let χ := sharpHighMovingCutoff s t (B.scale t)
    let G := W*F t
    let H := fun x => (1-χ x)*W x
    let dW := obstacleWeightedGrad b B.p B.u
    let dG := fun x => F t x • dW x + W x •
      (deriv (actualCentralProfile c C) (scalePrimitive B.scale t x/s) •
        (s⁻¹ • scalePrimitiveGradient B.scale t x))
    let dH := fun x => (1-χ x) • dW x+W x • (-gradS χ x)
    RoundNormal.angularI n hn ρ A l (G ∘ radial n) (H ∘ radial n) -
      RoundNormal.angularI n hn ρ A 0 (G ∘ radial n) (H ∘ radial n) =
      physicalAngularTimeForm hn ρ A 0 l G H dG dH := by
  let χ := sharpHighMovingCutoff s t (B.scale t)
  let G := W*F t
  let H := fun x => (1-χ x)*W x
  let dW := obstacleWeightedGrad b B.p B.u
  let V := fun x => scalePrimitive B.scale t x/s
  let h := actualCentralProfile c C
  let D := fun x => deriv h (V x) • (s⁻¹ • scalePrimitiveGradient B.scale t x)
  let dG := fun x => F t x • dW x+W x • D x
  let dH := fun x => (1-χ x) • dW x+W x • (-gradS χ x)
  let U := fun x => 1-χ x
  have hU := (B.small ht).1
  have huq := obstacle_solution_below hn B.p pair B.hs.le B.hε.le B.hu
  have huM : ∀ᵐ x ∂weighted ρ, weightedH2Value B.p B.u x ≤ M := by
    filter_upwards [huq,B.hq] with x hx hq
    exact hx.trans ((le_abs_self _).trans hq)
  have hW₁ : VolumeHOne W dW := by
    have hW₀ := obstacle_volumeHOne_actual B.p B.u b M huM
    have he : W =ᵐ[round n] obstacleWeight b (weightedH2Value B.p B.u) :=
      (Measure.absolutelyContinuous_of_le_smul B.p.le_weighted) hWL
    exact volumeHOne_congr_ae hW₀ he.symm (EventuallyEq.refl _ _)
  have hV : VolumeHOne V (fun x => s⁻¹ • scalePrimitiveGradient B.scale t x) :=
    actual_normalized_primitive_HOne hn B.p pair B.hs B.hε B.hb B.hM B.u B.q B.hq B.hq₀ B.hu ht.1 hU
  have hh : ContDiff ℝ ∞ h := movingCentralProfile_smooth _ _ _ _
  have hF : VolumeHOne (F t) D :=
    volumeHOne_congr_ae (volumeHOne_comp_smooth_compact hV hh (actualCentralProfile_compact hc hcc))
      ((round_support n).mono (fun x hx => (hProfile t ht x hx).symm)) (EventuallyEq.refl _ _)
  obtain ⟨J,hJ⟩ := smoothTransition_lipschitz
  have hH₁ : VolumeHOne U (fun x => -gradS χ x) :=
    (actual_single_high_cutoff_jet hn B.p pair B.hs B.hε B.hb B.hM B.u B.q B.hq B.hq₀ B.hu ht.1 hU hJ).1
  have hX (x : Amb n) : χ x ∈ Icc (0:ℝ) 1 := sharpHighScalarCutoff_mem_Icc _ _
  have hUB : ∀ᵐ x ∂round n, |U x| ≤ 1 := ae_of_all _ fun x => by
    unfold U
    rw [abs_of_nonneg (sub_nonneg.mpr (hX x).2)]
    exact sub_le_self _ (hX x).1
  have hFB : ∀ᵐ x ∂round n, |F t x| ≤ 1 := (round_support n).mono fun x hx => by
    rw [abs_of_nonneg ((m.bd _ ht).pos _ hx)]
    exact (m.bd _ ht).sup _ hx
  obtain ⟨P,hP⟩ := hW.bdd
  obtain ⟨x₀,hx₀⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
  have hP₀ := (abs_nonneg _).trans (hP x₀ (mem_sphere_zero_iff_norm.mp hx₀))
  have hPB : ∀ᵐ x ∂round n, |W x| ≤ P := (round_support n).mono hP
  have hG₁ : VolumeHOne G dG := volumeHOne_mul_bounded hW₁ hF hP₀ zero_le_one hPB hFB
  have hH' : VolumeHOne (W*U) dH := volumeHOne_mul_bounded hW₁ hH₁ hP₀ zero_le_one hPB hUB
  have hH₂ : VolumeHOne H dH := volumeHOne_congr_ae hH' (ae_of_all _ fun x => mul_comm _ _) (EventuallyEq.refl _ _)
  have hG : Charge G := hW.mul (m.bd _ ht).charge
  have hH : Charge H := (actual_cutoff_angle_source B ht hW hWL hqK hE).2.1
  have hE₀ := physical_angular_heat_time_identity hn pair hG₁ hH₂ hl
  rwa [physicalAngularBoundary_eq_angularI hn B.p pair l hG hH,
    physicalAngularBoundary_eq_angularI hn B.p pair 0 hG hH] at hE₀

end YauGap.Moving
