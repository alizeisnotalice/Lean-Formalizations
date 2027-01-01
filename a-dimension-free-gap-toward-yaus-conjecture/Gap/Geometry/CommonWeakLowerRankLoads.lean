module

public import Gap.Geometry.CommonWeakCurrentLoad
public import Gap.Geometry.CommonWeakCurvatureLoad

/-! # Actual weak lower-rank moving sources and their Borel pairings -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.RankOne
  YauGap.Recovery YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T h : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

set_option maxHeartbeats 1500000 in
/-- On the physical logarithmic-time interval the actual weak current
determines every fixed smooth test pairing. -/
theorem common_current_load_trajectory (B : Transport.Range S c C T) (hh : h ∈ Ioc 0 1)
    {d : ℝ → Amb n → Amb n} (hd : Measurable (Function.uncurry d))
    (hSupp : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → d t x = 0)
    (hZero : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, S.weight x = 0 → d t x = 0)
    (hB : ∀ t ∈ Ioc 0 T, Integrable (currentFisher A (d t) S.weight) (weighted ρ)) :
    ∃ R : (r : ℝ) → rankThreeSobolevSpace n (h*Real.exp r),
      (∀ r, IsWeakVector hn (R r)) ∧
      (∀ r, Real.exp r ≤ T →
        WeakVectorSupported (R r) {x | ‖x‖ = Real.sqrt n ∧
          |(commonMovingHeatLevel S B.hs).level (Real.exp r) x| ≤ Components.radius c C}) ∧
      (∀ W : SmoothTangent n,
        Measurable (fun r => ⟪R r,rankThreeSobolevJet n (h*Real.exp r) (smoothEmbed n W)⟫_ℝ)) ∧
      (∀ r, Real.exp r ≤ T → ∀ W : SmoothTangent n,
        ⟪R r,rankThreeSobolevJet n (h*Real.exp r) (smoothEmbed n W)⟫_ℝ =
          ∫ x, ⟪A x (d (Real.exp r) x),W.val x⟫_ℝ ∂weighted ρ) ∧
      ∀ r, Real.exp r ≤ T →
        ‖R r‖ ≤ Real.sqrt (Components.traceConstant C*s*h^(49/100 : ℝ)*
          (∫ x, currentFisher A (d (Real.exp r)) S.weight x ∂weighted ρ))*Real.sqrt 2 := by
  let f (r : ℝ) (hr : Real.exp r ≤ T) := common_weak_current_load B ⟨Real.exp_pos _,hr⟩ hh
    (hd.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (hSupp (Real.exp r) ⟨Real.exp_pos _,hr⟩) (hZero (Real.exp r) ⟨Real.exp_pos _,hr⟩)
    (hB (Real.exp r) ⟨Real.exp_pos _,hr⟩)
  let R (r : ℝ) : rankThreeSobolevSpace n (h*Real.exp r) :=
    if hr : Real.exp r ≤ T then (f r hr).choose else 0
  have hR (r : ℝ) (hr : Real.exp r ≤ T) : R r = (f r hr).choose := by
    simp only [R,dite_eq_left hr]
  refine ⟨R,?_,?_,?_,?_,?_⟩
  · intro r
    by_cases hr : Real.exp r ≤ T
    · rw [hR r hr]
      exact (f r hr).choose_spec.2.1
    · have hR₀ : R r = 0 := by simp only [R,dite_eq_right hr]
      intro W
      rw [hR₀,inner_zero_left,inner_zero_left]
  · intro r hr
    rw [hR r hr]
    exact (f r hr).choose_spec.2.2.1
  · intro W
    let F (t : ℝ) := ∫ x, ⟪A x (d t x),W.val x⟫_ℝ ∂weighted ρ
    have hF : Measurable F := weakCurrent_pair_measurable hd pair (smoothTangent W).1.continuous
    have hP (r : ℝ) : ⟪R r,rankThreeSobolevJet n (h*Real.exp r) (smoothEmbed n W)⟫_ℝ =
        if Real.exp r ≤ T then F (Real.exp r) else 0 := by
      by_cases hr : Real.exp r ≤ T
      · rw [hR r hr,ite_eq_left hr]
        exact (f r hr).choose_spec.2.2.2 W
      · simp only [R,dite_eq_right hr,inner_zero_left,ite_eq_right hr]
    simp_rw [hP]
    exact (hF.comp Real.measurable_exp).ite (measurableSet_le Real.measurable_exp measurable_const) measurable_const
  · intro r hr W
    rw [hR r hr]
    exact (f r hr).choose_spec.2.2.2 W
  · intro r hr
    rw [hR r hr]
    exact (f r hr).choose_spec.1

set_option maxHeartbeats 1250000 in
theorem common_curvature_load_trajectory (B : Transport.Range S c C T) (hn₂ : 2 ≤ n) (hh : h ∈ Ioc 0 1)
    {g : ℝ → Amb n → ℝ} (hg : Measurable (Function.uncurry g))
    (hSupp : ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n → x ∉ centralBand c C s S.scale t → g t x = 0)
    (hZero : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, S.weight x = 0 → g t x = 0)
    (hB : ∀ t ∈ Ioc 0 T, Integrable (fun x => g t x^2/S.weight x) (weighted ρ)) :
    ∃ K : (r : ℝ) → tensorSobolevSpace n (h*Real.exp r),
      (∀ r, Real.exp r ≤ T →
        TensorDistributionSupported (K r) {x | ‖x‖ = Real.sqrt n ∧
          |(commonMovingHeatLevel S B.hs).level (Real.exp r) x| ≤ Components.radius c C}) ∧
      (∀ W : SmoothTensorFields n, Measurable (fun r => ⟪K r,tensorSobolevJet n (h*Real.exp r) W⟫_ℝ)) ∧
      (∀ r, Real.exp r ≤ T → TensorDistributionLoad (K r)
        (tensorCurvatureSource (normalChargeTensor ρ A (g (Real.exp r))))) ∧
      ∀ r, Real.exp r ≤ T →
        ‖K r‖ ≤ 3*Real.sqrt (Components.traceConstant C*s*h^(49/100 : ℝ)*Components.cost S (g (Real.exp r))) := by
  let f (r : ℝ) (hr : Real.exp r ≤ T) := common_weak_curvature_load B hn₂ ⟨Real.exp_pos _,hr⟩ hh
    (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (hSupp (Real.exp r) ⟨Real.exp_pos _,hr⟩) (hZero (Real.exp r) ⟨Real.exp_pos _,hr⟩)
    (hB (Real.exp r) ⟨Real.exp_pos _,hr⟩)
  let K (r : ℝ) : tensorSobolevSpace n (h*Real.exp r) :=
    if hr : Real.exp r ≤ T then (f r hr).choose else 0
  have hK (r : ℝ) (hr : Real.exp r ≤ T) : K r = (f r hr).choose := by
    simp only [K,dite_eq_left hr]
  refine ⟨K,?_,?_,?_,?_⟩
  · intro r hr
    rw [hK r hr]
    exact (f r hr).choose_spec.2.1
  · intro W
    let F (t : ℝ) := ∫ x, g t x*curvatureLine A W.val x ∂weighted ρ
    have hF : Measurable F := weakCurvature_pair_measurable hg pair (smoothTensor W).continuous
    have hP (r : ℝ) : ⟪K r,tensorSobolevJet n (h*Real.exp r) W⟫_ℝ =
        if Real.exp r ≤ T then F (Real.exp r) else 0 := by
      by_cases hr : Real.exp r ≤ T
      · rw [hK r hr,ite_eq_left hr]
        exact ((f r hr).choose_spec.2.2 W).trans (curvatureLine_roundPair hn pair _ _)
      · simp only [K,dite_eq_right hr,inner_zero_left,ite_eq_right hr]
    simp_rw [hP]
    exact (hF.comp Real.measurable_exp).ite (measurableSet_le Real.measurable_exp measurable_const) measurable_const
  · intro r hr
    rw [hK r hr]
    exact (f r hr).choose_spec.2.2
  · intro r hr
    rw [hK r hr]
    exact (f r hr).choose_spec.1

end YauGap.Geometry
