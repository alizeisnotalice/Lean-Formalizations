module

public import Gap.Recovery.AnnulusDerivativeSlice

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint Moving InnerProductSpace TensorProduct
open scoped ContDiff Topology InnerProductSpace Interval TensorProduct

variable {n : ℕ}

private theorem interval_integral_of_linear_split
    {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] (J : U →L[ℝ] W)
    {a b : ℝ} {F : ℝ → U} {G H : ℝ → W}
    (hF : IntervalIntegrable F volume a b) (hG : IntervalIntegrable G volume a b)
    (hH : IntervalIntegrable H volume a b)
    (he : ∀ t ∈ Icc a b,J (F t) = G t+H t) (hab : a ≤ b) :
    J (∫ t in a..b,F t) = (∫ t in a..b,G t)+(∫ t in a..b,H t) := by
  rw [← J.intervalIntegral_comp_comm hF,← intervalIntegral.integral_add hG hH]
  exact intervalIntegral.integral_congr (fun t ht => he t (by rwa [uIcc_of_le hab] at ht))

private theorem continuousOn_time_row {U W : Type*} [TopologicalSpace U] [TopologicalSpace W]
    {F : U × ℝ → W} {a b : ℝ} (hF : ContinuousOn F (univ ×ˢ Icc a b)) (x : U) :
    ContinuousOn (fun t => F (x,t)) (Icc a b) := by
  let j := fun t : ℝ => (x,t)
  have hj : Continuous j := continuous_const.prodMk continuous_id
  exact hF.comp hj.continuousOn (fun t ht => ⟨mem_univ _,ht⟩)

set_option maxHeartbeats 1300000 in
/-- Literal two-source Killing decomposition after integrating the annulus.
All three fields are evaluated at the same physical point and time. -/
theorem actual_annulus_Killing_split (hn : 0 < n) {ρ p : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (hp : ContDiff ℝ ∞ p) {l : ℝ} (hl : 0 < l) (x : Amb n) :
    sphereBivector n x (gradS (chargeAnnulusPrimitive n l ρ p) x) =
      (∫ t in l/2..l, fixedSpaceHeat n t (killingCurrent (chargeCurrent ρ A p)) x) +
        (∫ t in l/2..l, normalScoreVector n (weighted ρ) A p t x) ∧
      IntervalIntegrable (fun t => normalScoreVector n (weighted ρ) A p t x) volume (l/2) l := by
  let a := l/2
  let f := ρ*p
  let Z := chargeAnnulusPrimitive n l ρ p
  let R := chargeCurrent ρ A p
  let T := fun t => fixedSpaceHeat n t (killingCurrent R) x
  let S := fun t => normalScoreVector n (weighted ρ) A p t x
  let G := fun t => gradS (heatApply (Heat.kernel n) t f) x
  let J : Amb n →L[ℝ] AnnulusBivector n := bivectorBilinear n ((Real.sqrt (n:ℝ))⁻¹ • x)
  have ha : 0 < a := half_pos hl
  have hab : a ≤ l := by dsimp [a]; linarith
  have hf : ContDiff ℝ ∞ f := h.1.mul hp
  have hR : ContDiff ℝ ∞ R := chargeCurrent_smooth h hp
  have hGjoint : ContinuousOn (fun p : Amb n × ℝ => gradS (heatApply (Heat.kernel n) p.2 f) p.1)
      (univ ×ˢ Icc a l) := round_annular_heat_gradient_continuous hn ha hf.continuous
  have hGc : ContinuousOn G (Icc a l) := continuousOn_time_row hGjoint x
  have hTjoint : ContinuousOn (fun p : Amb n × ℝ => fixedSpaceHeat n p.2 (killingCurrent R) p.1)
      (univ ×ˢ Icc a l) := fixedSpaceHeat_continuousOn_annulus hn (killingCurrent_smooth hR).continuous ha hab
  have hT : ContinuousOn T (Icc a l) := continuousOn_time_row hTjoint x
  have hEq (t : ℝ) (ht : t ∈ Icc a l) : J (G t) = T t+S t :=
    actual_annulus_Killing_slice hn h hp (ha.trans_le ht.1) x
  have hDiff : ContinuousOn (fun t => J (G t)-T t) (Icc a l) :=
    (J.continuous.comp_continuousOn hGc).sub hT
  have hS : ContinuousOn S (Icc a l) := hDiff.congr (fun t ht => by
    change S t = J (G t)-T t
    exact (eq_sub_iff_add_eq).mpr ((add_comm _ _).trans (hEq t ht).symm))
  have hG' : gradS Z x = ∫ t in a..l,G t := by
    unfold Z chargeAnnulusPrimitive
    change gradS (weightedAnnulusHeat n a l (fun _ => (1:ℝ)) f) x = ∫ t in a..l, G t
    simpa only [one_smul] using weightedAnnulusHeat_grad hn ha hab
      (θ := fun _ => (1:ℝ)) continuous_const hf x
  have hSc := hS.intervalIntegrable_of_Icc (μ := volume) hab
  refine ⟨?_,hSc⟩
  change J (gradS Z x) = (∫ t in a..l,T t)+(∫ t in a..l,S t)
  have hGi := hGc.intervalIntegrable_of_Icc (μ := volume) hab
  have hTi := hT.intervalIntegrable_of_Icc (μ := volume) hab
  rw [hG']
  exact interval_integral_of_linear_split J hGi hTi hSc (fun t ht => hEq t ht) hab

end YauGap.Recovery
