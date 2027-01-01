module

public import Gap.Geometry.CommonTimeSquareFullTime
public import Gap.Geometry.CommonPhysicalTimeScore
public import Gap.Moving.MovingTimeContinuity
public import Gap.Moving.ActualBandHeatMoments

/-! # Actual full-time common W18–W19 at a fixed sampled line -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Moving YauGap.Endpoint YauGap.Heat
open scoped ContDiff Topology TensorProduct InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

def commonPositiveTimeScore (S : CommonPhysicalSources hn p pair s ι)
    (t : ℝ) (x : Amb n) (e : Amb n ⊗[ℝ] Amb n) : ℝ :=
  (∫ l in Ioc t (cutoffTime t),movingHeatTimeDensity t l*
    weakMovingHeatedAngle n (weighted ρ) A S.weight l x e)+
  (200/49 : ℝ)*‖movingBivectorError n (weighted ρ) A S.weight S.scale t (cutoffTime t) x e‖^2/S.scale t x

set_option maxHeartbeats 1600000 in
theorem actual_common_projected_time_absorption (B : Transport.Range S c C T)
    (hT₁ : T ≤ 1) (hCut : 4*cutoffTime T ≤ S.U)
    (hSmall₁ : C*(2^52 : ℝ)*T^48 ≤ 1) (hSmall₂ : C*(2^196 : ℝ)*T^36 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {e : Amb n ⊗[ℝ] Amb n} (he : ‖e‖ = 1)
    {a b : ℝ} (ha : 0 < a) (hb : 96*b ≤ C)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfPos : ∀ u, 0 ≤ f u)
    (hSupp : ∀ u ∉ Icc a b, f u = 0) :
    let L := (lineComplement e).comp (sphereBivectorCLM n x)
    let v r := S.scale (Real.exp r) x
    let V r := scalePrimitive S.scale (Real.exp r) x
    let M r := L (scalePrimitiveGradient S.scale (Real.exp r) x)
    let H r := f (V r/s)
    let I r := commonPositiveTimeScore S (Real.exp r) x e
    let E r := H r*(I r+‖M r‖^2/v r)
    let F r := H r*I r+(deriv f (V r/s)/s)*‖M r‖^2
    IntegrableOn E (Iic (Real.log T)) ∧ IntegrableOn F (Iic (Real.log T)) ∧
      (1/1600 : ℝ)*(∫ r in Iic (Real.log T),E r) ≤ ∫ r in Iic (Real.log T),F r := by
  intro L v V M H I E F
  have hC : 0 < C := B.hc.trans_le B.hcc
  have hTU := (B.time (show T ∈ Ioc 0 T from ⟨B.hT,le_rfl⟩)).1
  obtain ⟨δ,hδ,hZero⟩ := actual_common_primitive_cutoff_initial_zero S B.hs ha f
    (fun r hr => hSupp r fun h => hr.not_ge h.1)
  let t₀ := min δ T
  have ht₀ : 0 < t₀ := lt_min hδ B.hT
  let r₀ := Real.log t₀
  let R := Real.log T
  have ht₀T : t₀ ≤ T := min_le_right _ _
  have hr₀ := Real.log_le_log ht₀ ht₀T
  have hH₀ (r : ℝ) (hr : r ≤ r₀) : H r = 0 := by
    have h := (Real.le_log_iff_exp_le ht₀).mp hr
    exact hZero (Real.exp r) ⟨Real.exp_pos r,h.trans (min_le_left _ _)⟩ x hx
  let W := ∑ i ∈ S.indices,S.c i*(S.component i).M^4
  have : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  have hW : MemLp S.weight 2 (weighted ρ) := MemLp.of_bound (S.weight_bounded B.hs.le).2.1 W
    ((S.weight_bounded B.hs.le).2.2.mono fun y hy => by
      rw [Real.norm_of_nonneg ((S.weight_bounded B.hs.le).1 y)]
      exact hy)
  have hJ := weakMovingHeatedAngle_moving_continuousOn hn pair ht₀ ht₀T hT₁ hW hx e
  have hN := averagedWeakNormal_moving_continuousOn hn pair ht₀ ht₀T hT₁ hW hx e
  have hTime (t : ℝ) (ht : t ∈ Icc t₀ T) : 0 < t ∧ 2*t ≤ S.U ∧ t < S.U := by
    have h₀ := ht₀.trans_le ht.1
    have hU := (mul_le_mul_of_nonneg_left ht.2 (by norm_num : (0:ℝ) ≤ 2)).trans hTU
    exact ⟨h₀,hU,by linarith only [h₀,hU]⟩
  have hvC : ContinuousOn (fun t => S.scale t x) (Icc t₀ T) := fun t ht =>
    (S.scale_hasDerivAt B.hs hx (hTime t ht).1 (hTime t ht).2.2).continuousAt.continuousWithinAt
  have hdC : ContinuousOn (fun t => gradS (S.scale t) x) (Icc t₀ T) := fun t ht =>
    (actual_common_scale_gradient_continuousAt S B.hs (hTime t ht).1 (hTime t ht).2.2 x).continuousWithinAt
  have hErr : ContinuousOn (fun t => movingBivectorError n (weighted ρ) A S.weight S.scale t (cutoffTime t) x e)
      (Icc t₀ T) := (L.continuous.comp_continuousOn hdC).sub hN
  have hIC : ContinuousOn (fun t => commonPositiveTimeScore S t x e) (Icc t₀ T) :=
    hJ.add (((hErr.norm.pow 2).const_mul _).div hvC (fun t ht =>
      (S.temporal B.hs hx (hTime t ht).1 (hTime t ht).2.1).1.ne'))
  have hm : MapsTo Real.exp (Icc r₀ R) (Icc t₀ T) := fun r hr =>
    ⟨(Real.exp_log ht₀).symm.le.trans (Real.exp_monotone hr.1),(Real.le_log_iff_exp_le B.hT).1 hr.2⟩
  have hIC' : ContinuousOn I (Icc r₀ R) := hIC.comp Real.continuous_exp.continuousOn hm
  have hHC : ContinuousOn H (Icc r₀ R) := by
    apply hf.continuous.comp_continuousOn
    apply ContinuousOn.div_const
    intro r hr
    have hh := (actual_common_primitive_log_derivatives S B.hs (Real.exp_pos r) (hTime _ (hm hr)).2.1 hx e).2.1
    simpa only [Real.log_exp] using hh.continuousAt.continuousWithinAt
  have hICut : IntervalIntegrable (fun r => H r*I r) volume r₀ R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr₀]
    exact hHC.mul hIC'
  have hI : IntegrableOn (fun r => H r*I r) (Iic R) :=
    (integral_Iic_of_zero_before hr₀ (fun r hr => by simp only [hH₀ r hr,zero_mul]) hICut).1
  refine actual_common_time_square_log_time B hx e ha hb hf hfPos hSupp I ?_ hI
  intro r hr hActive
  let t := Real.exp r
  have ht : 0 < t := Real.exp_pos r
  have htT : t ≤ T := (Real.le_log_iff_exp_le B.hT).1 hr
  have htU := (B.time (show t ∈ Ioc 0 T from ⟨ht,htT⟩)).1
  have htL := cutoffTime_ge ht (htT.trans hT₁)
  have hCut' : 4*cutoffTime t ≤ S.U := (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow ht.le htT (by norm_num : (0:ℝ) ≤ 11/12)) (by norm_num)).trans hCut
  have hL : cutoffTime t ≤ 2*cutoffTime t :=
    le_mul_of_one_le_left (Real.rpow_nonneg ht.le _) (by norm_num)
  have hS₁ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htT 48)
    (show 0 ≤ C*(2^52:ℝ) by positivity)).trans hSmall₁
  have hS₂ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htT 36)
    (show 0 ≤ C*(2^196:ℝ) by positivity)).trans hSmall₂
  have hV := (actual_common_primitive_bounds S B.hs ht htU hx).2.1
  have hF' : V r/s ∈ Icc a b := by by_contra hnz; exact hActive (hSupp _ hnz)
  have hVb := (div_le_iff₀ B.hs).1 hF'.2
  have hvb : v r ≤ (96*b)*s := by
    change v r/96 ≤ V r at hV
    nlinarith only [hV,hVb]
  exact (actual_common_projected_time_score S B.hs ht hC htL hL htU hCut' hS₁ hS₂ hx he
    (hvb.trans (mul_le_mul_of_nonneg_right hb B.hs.le))).2.2

end YauGap.Geometry
