module

public import Gap.Geometry.CommonMovingGradientDeriv
public import Gap.Geometry.CommonRawGradientCap
public import Gap.Geometry.CommonPrimitiveTimeDerivative
public import Gap.Moving.PrimitiveGradientODE

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- The true initial boundary of the spatial derivative of the common
primitive is zero at every receiving point on its central band. -/
theorem common_central_primitive_gradient_split (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t C₀ : ℝ} (ht : 0 < t) (hC : 0 < C₀) (htCut : t ≤ 2*cutoffTime t)
    (htU : 2*t ≤ Q.U) (hCut : 4*cutoffTime t ≤ Q.U)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hv : Q.scale t x ≤ C₀*s) :
    IntegrableOn (fun l => gradS (Q.raw l) x) (Ioo 0 t) ∧
      scalePrimitiveGradient Q.scale t x =
        (∫ l in Ioo 0 t, gradS (Q.raw l) x)+(1/96:ℝ) • gradS (Q.scale t) x := by
  let U := Q.U
  let v := Q.scale
  let H := Q.raw
  let m := activeSaturation s H
  let E := fun l : ℝ => gradS (H l) x
  let J := Ioo 0 t
  change IntegrableOn E J ∧
    scalePrimitiveGradient v t x = (∫ l in J,E l)+(1/96:ℝ) • gradS (v t) x
  have htLt : t < U := by dsimp only [U]; linarith only [ht,htU]
  have hAct := actual_common_central_early_linear Q hs ht hC htU hCut htSmall hSmall hx hv
  have hEarly (l : ℝ) (hl : l ∈ J) : gradS (m l) x = l • E l :=
    common_active_saturation_gradient Q hs hl.1 (hl.2.trans htLt).le hx
      (hAct l ⟨hl.1,hl.2.le.trans htCut⟩).1
  have hEL (a : ℝ) (ha : a ∈ J) : ContinuousOn E (Icc a t) := by
    have hJ := (Q.raw_jets hs.le ha.1).2.2.1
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
  let C := (commonWeightCap Q+commonCorrectionCap Q*Q.U^4)*p.upper
  have hDom : IntegrableOn (fun l => C*l^(-(1/2:ℝ))) J :=
    (((intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr (by norm_num)).const_mul C)
  have hEi : IntegrableOn E J := by
    refine hDom.mono' (hEc.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    have h := (common_raw_gradient_cap Q hs ⟨hl.1,hl.2.trans htLt |>.le⟩ hx).1
    change ‖E l‖ ≤ C/Real.sqrt l at h
    rw [Real.rpow_neg hl.1.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv]
    exact h
  obtain ⟨L,_,hPrim⟩ := actual_common_primitive_gradient_initial_bound Q hs ht htU
  have hB := (hPrim t ⟨ht,le_rfl⟩ x hx).1
  have hFder (l : ℝ) (hl : l ∈ J) :
      HasDerivAt (fun r => gradS (v r) x) ((96/l:ℝ) • (gradS (v l) x-l • E l)) l := by
    have h := common_moving_gradient_hasDerivAt Q hs hl.1 (hl.2.trans htLt) x
    change HasDerivAt (fun r => gradS (v r) x) ((96/l:ℝ) • (gradS (v l) x-gradS (m l) x)) l at h
    rwa [hEarly l hl] at h
  obtain ⟨K,hK,hVal⟩ := actual_common_scale_initial_linear Q hs
  have hFbound (l : ℝ) (hl : l ∈ Ioc 0 t) : ‖gradS (v l) x‖ ≤ (68*K)*Real.sqrt l := by
    have hV : v l x ≤ K*l := hVal l hl.1 x hx
    have hVP := (Q.temporal hs hx hl.1 (by linarith only [hl.2,htU])).1
    have hG := (Q.spatial hs hl.1 (hl.2.trans htLt.le) hx).1
    change l*‖gradS (v l) x‖^2 ≤ 4608*(v l x)^2 at hG
    have hSq : (‖gradS (v l) x‖*Real.sqrt l)^2 ≤ (68*v l x)^2 := by
      rw [mul_pow,Real.sq_sqrt hl.1.le,mul_comm (‖gradS (v l) x‖^2)]
      nlinarith only [hG,sq_nonneg (v l x)]
    have hGrad := (sq_le_sq₀ (by positivity) (by positivity : 0 ≤ 68*v l x)).mp hSq
    apply (le_of_mul_le_mul_right _ (Real.sqrt_pos.2 hl.1))
    exact hGrad.trans ((mul_le_mul_of_nonneg_left hV (by norm_num)).trans_eq (by
      rw [mul_assoc (68*K),← pow_two,Real.sq_sqrt hl.1.le]
      ring))
  have hEnd := (common_moving_gradient_hasDerivAt Q hs ht htLt x).continuousAt
  exact ⟨hEi,primitive_gradient_ode ht hB hEi hFder hFbound hEnd.continuousWithinAt⟩

end YauGap.Geometry
