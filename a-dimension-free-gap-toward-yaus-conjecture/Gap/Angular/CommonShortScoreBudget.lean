module

public import Gap.Geometry.CommonPrimitiveNormalBudget
public import Gap.Endpoint.CommonScaleVolumeDensity
public import Gap.Angular.ActualCommonCentralMultiplier
public import Gap.Geometry.CommonPhysicalEarlyLinear
public import Gap.Geometry.CommonWeakTangential
public import Gap.Moving.WeakProjectedMovingScore

open MeasureTheory Filter Set InnerProductSpace TensorProduct
open scoped ContDiff Topology InnerProductSpace TensorProduct ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery YauGap.Heat

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1600000 in
/-- On a short dyadic heat interval the actual mass and the squared
normal score use the same growing physical density. -/
theorem common_short_score_time_budget (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {C t η : ℝ} (hC : 0 < C) (ht : 0 < t) (hη : η ∈ Ioc 0 1) (htU : 2*t ≤ Q.U)
    (hSmall : C*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hv : Q.scale t x ≤ C*s) :
    let J := Ioc (η*t/2) (η*t)
    let M l := stressHeatApply (weighted ρ) Q.weight l x
    let N l := ∫ y,normalHeatScore A l x y*Q.weight y ∂weighted ρ
    (∫ l in J,M l) ≤ (3/2)*C*s*η^(199/400:ℝ) ∧
    (∫ l in J,N l) ≤ 3*C*s*η^(199/400:ℝ)/(η*t) := by
  intro J M N
  let τ := weighted ρ
  let w l := l*Q.density l x
  let u := η*t
  let B := (3/2:ℝ)*C*s*η^(199/400:ℝ)
  have hu : 0 < u := mul_pos hη.1 ht
  have hut : u ≤ t := mul_le_of_le_one_left ht.le hη.2
  have htu : t < Q.U := by linarith only [ht,htU]
  obtain ⟨hm,hPos,_,_⟩ := Q.density_measurable_bounded hs hx
  have hMonoOn (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ Q.U) : w a ≤ w b :=
    (le_mul_of_one_le_left (mul_nonneg ha.le (hPos a ha))
      (Real.one_le_rpow ((one_le_div ha).2 hab) (by norm_num : (0:ℝ) ≤ 199/400))).trans
        (Q.density_growth hs.le hx ha hab hb)
  have hCeil : Q.scale t x ≤ scaleCeiling s t/(2^52:ℝ) :=
    hv.trans (common_central_ceiling hs ht hC.le hSmall)
  have hWt : w t ≤ (3/2)*Q.scale t x :=
    movingScale_raw_le_of_small_ceiling hs hPos hm ht htu.le
      (fun a ha ↦ hMonoOn t a ht ha.1 ha.2) hCeil
  have hWu : w u ≤ B := by
    have hA := Q.density_growth hs.le hx hu hut htu.le
    have hE : (t/u)^(199/400:ℝ)*η^(199/400:ℝ) = 1 := by
      rw [← Real.mul_rpow (div_nonneg ht.le hu.le) hη.1.le]
      rw [show t/u*η = 1 by dsimp only [u]; field_simp [hη.1.ne',ht.ne'],Real.one_rpow]
    have hB := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hη.1.le (199/400:ℝ))
    change (t/u)^(199/400:ℝ)*w u*η^(199/400:ℝ) ≤ w t*η^(199/400:ℝ) at hB
    rw [mul_right_comm,hE,one_mul] at hB
    have hh := mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 3/2)
    rw [← mul_assoc] at hh
    exact hB.trans (mul_le_mul_of_nonneg_right (hWt.trans hh) (Real.rpow_nonneg hη.1.le _))
  have hM (l : ℝ) (hl : l ∈ J) : M l ≤ 2*B/u := by
    have hl₀ : 0 < l := (half_pos hu).trans hl.1
    have hlU : l ∈ Ioc 0 Q.U := ⟨hl₀,(hl.2.trans hut).trans htu.le⟩
    obtain ⟨hRi,hR₀,_⟩ := Q.correction_integral_bound hlU
    have hW := commonWeight_integrable Q hs.le
    have hD : M l ≤ Q.density l x := by
      change stressHeatApply τ Q.weight l x ≤ _
      rw [Q.density_eq_stressHeat hs.le hlU]
      exact stressHeatApply_mono hn hl₀ hx pair.2.2.1.2.1 hW (hW.add hRi)
        (hR₀.mono fun y hy ↦ le_add_of_nonneg_right hy)
    have hLe := (hMonoOn l u hl₀ hl.2 (hut.trans htu.le)).trans hWu
    have hB₀ : 0 ≤ B := by unfold B; have := hη.1; positivity
    calc
      _ ≤ Q.density l x := hD
      _ ≤ B/l := (le_div_iff₀ hl₀).2 (by simpa only [w,mul_comm] using hLe)
      _ ≤ B/(u/2) := div_le_div_of_nonneg_left hB₀ (half_pos hu) hl.1.le
      _ = _ := by field_simp
  have hDer (l : ℝ) (hl : l ∈ Icc (u/2) u) :
      DifferentiableAt ℝ w l ∧ 0 ≤ deriv w l ∧ N l ≤ (2/u)*deriv w l := by
    have hl₀ := (half_pos hu).trans_le hl.1
    have hlU := (hl.2.trans hut).trans_lt htu
    obtain ⟨hd,hNi,hN₀,hN⟩ := actual_common_weight_normal_score Q hs hl₀ hlU hx
    have hNS : ∀ᵐ y ∂τ, 0 ≤ normalHeatScore A l x y := by
      filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1] with y hy hy'
      exact div_nonneg (complement_pos hn hy hy' _) (kernel_positive hn hl₀ hx hy).le
    have hNL : N l ≤ ∫ y,normalHeatScore A l x y*(Q.weight y+Q.correction l y) ∂τ := by
      apply integral_mono_ae
        (normalHeatScore_integrable_mul hn pair hl₀ hx (commonWeight_integrable Q hs.le)) hNi
      filter_upwards [hNS,(Q.correction_integral_bound ⟨hl₀,hlU.le⟩).2.1] with y hN hR
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hR) hN
    have hNd : l*N l ≤ deriv w l := by
      apply le_of_mul_le_mul_left _ hl₀
      calc
        _ = l^2*N l := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hNL (sq_nonneg _)).trans hN
        _ ≤ _ := sub_le_self _ (mul_nonneg (by norm_num) (mul_nonneg hl₀.le (hPos l hl₀)))
    have hNnon : 0 ≤ N l := integral_nonneg_of_ae
      (hNS.mono fun y hy ↦ mul_nonneg hy ((Q.weight_bounded hs.le).1 y))
    refine ⟨hd,(mul_nonneg hl₀.le hNnon).trans hNd,?_⟩
    have he : (2/u)*deriv w l = deriv w l/(u/2) := by field_simp
    rw [he]
    apply (le_div_iff₀ (half_pos hu)).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hl.1 hNnon).trans hNd
  have hMo : MonotoneOn w (Icc (u/2) u) :=
    fun a ha b hb hab ↦ hMonoOn a b ((half_pos hu).trans_le ha.1) hab ((hb.2.trans hut).trans htu.le)
  have hMo' : MonotoneOn w (uIcc (u/2) u) := by
    rw [uIcc_of_le (by linarith only [hu])]
    exact hMo
  have hDI := hMo'.intervalIntegrable_deriv
  have hFt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by linarith only [hu] : u/2 ≤ u)
    (fun l hl ↦ (hDer l hl).1.continuousAt.continuousWithinAt)
    (fun l hl ↦ (hDer l ⟨hl.1.le,hl.2.le⟩).1.hasDerivAt) hDI
  rw [intervalIntegral.integral_of_le (by linarith only [hu] : u/2 ≤ u)] at hFt
  have hDI' := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith only [hu] : u/2 ≤ u)).mp hDI
  let M₀ := 2*B/u
  have hM₀ : 0 ≤ M₀ := by unfold M₀ B; have := hη.1; positivity
  have hB₁ : 0 ≤ 3*C*s*η^(199/400:ℝ)/(η*t) := by have := hη.1; positivity
  refine ⟨?_,?_⟩
  · by_cases hI : IntegrableOn M J
    · calc
        _ ≤ ∫ _ in J,M₀ := setIntegral_mono_on hI (integrable_const M₀) measurableSet_Ioc hM
        _ = B := by
          change ∫ _ in Ioc (u/2) u,M₀ = B
          rw [setIntegral_const,Measure.real_def,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith only [hu]),smul_eq_mul]
          unfold M₀
          field_simp
          ring
        _ = _ := rfl
    · rw [integral_undef hI]
      change 0 ≤ B
      unfold B
      have := hη.1
      positivity
  · by_cases hI : IntegrableOn N J
    · calc
        _ ≤ ∫ l in J,(2/u)*deriv w l :=
          setIntegral_mono_on hI (hDI'.const_mul _) measurableSet_Ioc
            (fun l hl ↦ (hDer l ⟨hl.1.le,hl.2⟩).2.2)
        _ = (2/u)*(w u-w (u/2)) := by rw [integral_const_mul,hFt]
        _ ≤ (2/u)*B := mul_le_mul_of_nonneg_left
          ((sub_le_self _ (mul_nonneg (half_pos hu).le (hPos _ (half_pos hu)))).trans hWu) (by positivity)
        _ = _ := by unfold B u; ring
    · rw [integral_undef hI]
      exact hB₁

end YauGap.Geometry
