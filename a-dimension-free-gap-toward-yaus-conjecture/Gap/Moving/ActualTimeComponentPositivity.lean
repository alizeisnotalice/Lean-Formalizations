module

public import Gap.Moving.TimeComponentValues
public import Gap.Moving.ActualCentralProfileBand

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace TensorProduct ENNReal

namespace YauGap.Moving

open YauGap.Heat YauGap.Comparison YauGap.Geometry

set_option maxHeartbeats 2300000 in
/-- The positive error in (W19) is confined to the widened band and
is at most the true sampled square multiplied by its lower-scale loss. -/
theorem actual_time_components_pos {n : ℕ} {ι : Type*} [Fintype ι]
    {ρ : Amb n → ℝ} {A : Amb n → End n} {hn : 0 < n} {pair : SmoothPair ρ A}
    {s ε b M c C T : ℝ} (B : Band hn pair s ε b M (c/768) (768*C) T) (hc : 0 < c) (hcc : c ≤ C)
    (r : PhysicalSphere n → ι → ℝ) (ν : PhysicalSphere n → ι → Amb n)
    (hr : ∀ x, (∀ i, 0 ≤ r x i) ∧ ∑ i,r x i = 1)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val,ν x i⟫_ℝ = 0)
    (hB : ∀ x, ∑ i,r x i • rankOne ℝ (ν x i) (ν x i) = complement A x.val)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : PhysicalSphere n) :
    let τ := weighted ρ
    let W := obstacleWeight b (weightedH2Value B.p B.u)
    let H := timeComponentValues τ A W B.scale (actualCentralProfile c C) s r ν t x
    let J := H.2.2.1
    let U := H.2.2.2.1
    let D := H.2.2.2.2
    let R := H.1-J-U
    0 ≤ J ∧ 0 ≤ U ∧ 0 ≤ R ∧ H.2.1 = J+R+D ∧
      ENNReal.ofReal R ≤ ENNReal.ofReal (8/((c/768)*s))*
        (B.central t).indicator
          (averageTimeIdentityError τ A W B.scale r ν t (cutoffTime t)) x.val := by
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value B.p B.u)
  let h := actualCentralProfile c C
  let H := timeComponentValues τ A W B.scale h s r ν t x
  let J := H.2.2.1
  let U := H.2.2.2.1
  let D := H.2.2.2.2
  let R := H.1-J-U
  let f := h (scalePrimitive B.scale t x.val/s)
  let v := B.scale t x.val
  let e i := sphereBivector n x.val (ν x i)
  let S := ∑ i,r x i*‖movingBivectorError n τ A W B.scale t (cutoffTime t) x.val (e i)‖^2
  have hSplit := actual_time_energy_split B ht x.2 h r ν (hr x).2 (hν x) (hB x)
  have he : H.1 = J+(8*f/v)*S+U := hSplit.1
  have ht₂ : H.2.1 = J+(8*f/v)*S+D := hSplit.2
  have hR : R = (8*f/v)*S := by unfold R; rw [he]; ring
  have hv : 0 < v := (actual_temporal_moving_scale hn B.p pair B.hs B.hε B.hb B.hM B.u B.q
    B.hq B.hq₀ B.hu ht.1 (B.small ht).1 x.2).1
  have hf : f ∈ Icc (0:ℝ) 1 := movingCentralProfile_bounds _ _ _ _ _
  have hU : 0 ≤ U := by
    change 0 ≤ f*movingPrimitiveEnergy A B.scale t x.val/v
    exact div_nonneg (mul_nonneg hf.1 ((pair.2.2.2 _ x.2).2.1.2.2.1 _)) hv.le
  have hJ : 0 ≤ J := by
    change 0 ≤ f*(∑ i,r x i*(∫ l in Ioc t (cutoffTime t),movingHeatTimeDensity t l*
      weakMovingHeatedAngle n τ A W l x.val (e i)))
    apply mul_nonneg hf.1
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg ((hr x).1 i)
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl
    have hl₀ : 0 < l := ht.1.trans hl.1
    change 0 ≤ movingHeatTimeDensity t l*weakMovingHeatedAngle n τ A W l x.val (e i)
    apply mul_nonneg (by unfold movingHeatTimeDensity; have := ht.1; positivity)
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1] with y hy
    exact mul_nonneg (mul_nonneg (kernel_positive hn hl₀ x.2 hy).le (obstacleWeight_nonneg _ _ _))
      (projectedLineGap_and_normal_CS hn pair hy
        (norm_sphereBivector hn x.2 (hν x i).1 (hν x i).2) 0).1
  have hS : 0 ≤ S :=
    Finset.sum_nonneg fun i _ => mul_nonneg ((hr x).1 i) (sq_nonneg _)
  have hS' : ENNReal.ofReal S =
      averageTimeIdentityError τ A W B.scale r ν t (cutoffTime t) x.val := by
    have hx : ‖x.val‖ = Real.sqrt n := x.2
    unfold averageTimeIdentityError S
    rw [dite_eq_left hx,ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg ((hr x).1 i) (sq_nonneg _))]
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul ((hr x).1 i)
  change 0 ≤ J ∧ 0 ≤ U ∧ 0 ≤ R ∧ H.2.1 = J+R+D ∧ _
  refine ⟨hJ,hU,(by rw [hR]; exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hf.1) hv.le) hS),?_,?_⟩
  · rw [hR,ht₂]
  change ENNReal.ofReal R ≤ ENNReal.ofReal (8/((c/768)*s))*_
  rw [hR]
  by_cases hz : f = 0
  · rw [hz,mul_zero,zero_div,zero_mul,ENNReal.ofReal_zero]
    exact bot_le
  · have hCC := hc.trans_le hcc
    have hsmall : (768*C)*(2^52:ℝ)*t^48 ≤ 1 := by
      calc
        _ ≤ Real.exp 1920000*((768*C)*(2^52:ℝ)*t^48) :=
          le_mul_of_one_le_left (by have := ht.1; positivity) (Real.one_le_exp (by norm_num))
        _ = _ := by ring
        _ ≤ _ := (B.small ht).2
    have hxB : x.val ∈ B.central t := (actual_central_profile_band hn B.p pair B.hs B.hε B.hb B.hM B.u
      B.q B.hq B.hq₀ B.hu ht.1 (B.small ht).1 hc hcc hsmall x.2).2
        (lt_of_le_of_ne hf.1 (Ne.symm hz))
    have hL : 0 < (c/768)*s := mul_pos (by positivity) B.hs
    rw [indicator_of_mem hxB,← hS',← ENNReal.ofReal_mul (by positivity : 0 ≤ 8/((c/768)*s))]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ hS
    have h₁ : 8*f/v ≤ 8/v := div_le_div_of_nonneg_right (by linarith only [hf.2]) hv.le
    exact h₁.trans (div_le_div_of_nonneg_left (by norm_num) hL hxB.1)

end YauGap.Moving
