module

public import Gap.Moving.ActualRawGradientBound
public import Gap.Moving.ActualPrimitiveTime
public import Gap.Moving.ActualActiveGradient
public import Gap.Moving.PrimitiveGradientODE

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace Function
open scoped ContDiff Topology

namespace YauGap.Moving

open YauGap.Geometry YauGap.Endpoint

set_option maxHeartbeats 1300000 in
/-- The exact first-order version of the central potential split. The
initial boundary is the vanishing physical gradient of the moving scale. -/
theorem actual_central_primitive_gradient_split {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {t C₀ : ℝ} (ht : 0 < t) (hC : 0 < C₀) (htCut : t ≤ 2*cutoffTime t)
    (htU : 2*t ≤ ε^2/32) (hCut : 4*cutoffTime t ≤ ε^2/32)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let H := actualMovingDensity hn p pair hε b u q
    v t x ≤ C₀*s →
      IntegrableOn (fun l => gradS (H l) x) (Ioo 0 t) ∧
      scalePrimitiveGradient v t x =
        (∫ l in Ioo 0 t, gradS (H l) x)+(1/96:ℝ) • gradS (v t) x := by
  let U := ε^2/32
  let D := actualScaleInput hn p pair hε b u q
  let v := movingScale s U heatCutoff D
  let H := actualMovingDensity hn p pair hε b u q
  let m := activeSaturation s H
  let E := fun l : ℝ => gradS (H l) x
  let J := Ioo 0 t
  change v t x ≤ C₀*s → IntegrableOn E J ∧
    scalePrimitiveGradient v t x = (∫ l in J, E l)+(1/96:ℝ) • gradS (v t) x
  intro hv
  have htLt : t < U := by dsimp only [U]; linarith only [ht,htU]
  have hAct := actual_central_early_linear hn p pair hs hε hb hM u q hq hq₀ hu
    ht hC htU hCut htSmall hSmall hx hv
  have hEarly (l : ℝ) (hl : l ∈ J) : gradS (m l) x = l • E l :=
    actual_active_saturation_gradient hn p pair hs hε hb hM u q hq hq₀ hu hl.1
      (hl.2.trans htLt).le hx (hAct l ⟨hl.1,hl.2.le.trans htCut⟩).1
  have hEL (a : ℝ) (ha : a ∈ J) : ContinuousOn E (Icc a t) := by
    have hJ := (actual_moving_heat_jets hn p pair (b := b) hs.le hε hM u q hq hu ha.1).2.1
    let K := fun z : Amb n × ℝ => fderiv ℝ (H z.2) z.1
    have hF : ContinuousOn K (univ ×ˢ Icc a U) := hJ
    let j := fun l : ℝ => (x,l)
    have hj : Continuous j := continuous_const.prodMk continuous_id
    have hjS : MapsTo j (Icc a t) (univ ×ˢ Icc a U) := fun l hl => ⟨mem_univ _,hl.1,hl.2.trans htLt.le⟩
    let L := (proj x).comp ((toDual ℝ (Amb n)).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    change ContinuousOn (L ∘ (K ∘ j)) (Icc a t)
    exact L.continuous.comp_continuousOn (hF.comp hj.continuousOn hjS)
  have hEc : ContinuousOn E J := by
    intro l hl
    have hJ₀ := hEL (l/2) ⟨half_pos hl.1,(half_lt_self hl.1).trans hl.2⟩
    exact ((hJ₀ l ⟨(half_lt_self hl.1).le,hl.2.le⟩).continuousAt
      (Icc_mem_nhds (half_lt_self hl.1) hl.2)).continuousWithinAt
  let C := (1+auxiliaryCorrectionCoeff ε*U^4)*M^4*p.upper
  have hDom : IntegrableOn (fun l => C*l^(-(1/2:ℝ))) J :=
    (((intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr (by norm_num)).const_mul C)
  have hEi : IntegrableOn E J := by
    refine hDom.mono' (hEc.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    have h := (actual_raw_gradient_bound hn p pair hs hε hb hM u q hq hu hl.1 (hl.2.trans htLt).le hx).1
    change ‖E l‖ ≤ C/Real.sqrt l at h
    rw [Real.rpow_neg hl.1.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv]
    exact h
  have hB := (actual_primitive_gradient_hasDerivAt hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx).1
  have hFder (l : ℝ) (hl : l ∈ J) :
      HasDerivAt (fun r => gradS (v r) x) ((96/l:ℝ) • (gradS (v l) x-l • E l)) l := by
    have h := actual_moving_gradient_hasDerivAt hn p pair (b := b) hs hε hM u q hq hu
      hl.1 (hl.2.trans htLt) x
    change HasDerivAt (fun r => gradS (v r) x) ((96/l:ℝ) • (gradS (v l) x-gradS (m l) x)) l at h
    rwa [hEarly l hl] at h
  obtain ⟨M₀,hM₀,hRaw⟩ := actual_raw_activation_density_bounded hn p pair hs hε hb hM u q hq hu
  let K := (96/95:ℝ)*max (2*M₀) (s/U^49)
  have hK : 0 ≤ K := by unfold K; exact mul_nonneg (by norm_num) ((mul_nonneg (by norm_num) hM₀).trans (le_max_left _ _))
  have hDP (l : ℝ) (hl : 0 < l) : 0 ≤ D l x := by
    by_cases hlU : l ≤ U
    · rw [show D l x = H l x from actualScaleInput_eq hn p pair hε b u q ⟨hl,hlU⟩]
      exact (actualMovingDensity_positive hn p pair (b := b) hs.le hε hM u q hq hq₀ hu hl hx).le
    · exact le_of_eq (ite_eq_right (fun h => hlU h.2)).symm
  have hDM : Measurable (fun l => D l x) := by
    have hh : ContinuousOn (fun l => H l x) (Ioc 0 U) := fun l hl =>
      (actual_moving_normal_score hn p pair hs.le hε hb hM u q hq hu hl.1 hl.2 hx).1.1.continuousAt.continuousWithinAt
    exact hh.measurable_piecewise continuous_const.continuousOn measurableSet_Ioc
  have hFbound (l : ℝ) (hl : l ∈ Ioc 0 t) : ‖gradS (v l) x‖ ≤ (68*K)*Real.sqrt l := by
    have hV : v l x ≤ K*l := movingScale_linear_bound_of_bounded_density hs
      (ht.trans htLt) hM₀ hl.1 hDM hDP (fun r hr => hRaw r hr x hx)
    have hVP := (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu hl.1
      (by linarith only [hl.2,htU]) hx).1
    have hG := (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu hl.1
      (hl.2.trans htLt.le) hx).1
    change l*‖gradS (v l) x‖^2 ≤ 4608*(v l x)^2 at hG
    have hSq : (‖gradS (v l) x‖*Real.sqrt l)^2 ≤ (68*v l x)^2 := by
      rw [mul_pow,Real.sq_sqrt hl.1.le,mul_comm (‖gradS (v l) x‖^2)]
      nlinarith only [hG,sq_nonneg (v l x)]
    have hGrad := (sq_le_sq₀ (by positivity) (by positivity : 0 ≤ 68*v l x)).mp hSq
    apply (le_of_mul_le_mul_right _ (Real.sqrt_pos.2 hl.1))
    exact hGrad.trans ((mul_le_mul_of_nonneg_left hV (by norm_num)).trans_eq (by
      rw [mul_assoc (68*K),← pow_two,Real.sq_sqrt hl.1.le]
      ring))
  have hEnd := (actual_moving_gradient_hasDerivAt hn p pair (b := b) hs hε hM u q hq hu ht htLt x).continuousAt
  exact ⟨hEi,primitive_gradient_ode ht hB hEi hFder hFbound hEnd.continuousWithinAt⟩

end YauGap.Moving
