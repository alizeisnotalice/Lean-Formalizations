module

public import Gap.Geometry.CommonTimeComponentBorel
public import Gap.Geometry.CommonTimeEnergySupport
public import Gap.Moving.ActualTimeComponentPositivity

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace TensorProduct YauGap.Moving YauGap.Endpoint
  YauGap.Heat YauGap.Comparison
open scoped ContDiff Topology TensorProduct InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {κ : Type*} [Fintype κ]

set_option maxHeartbeats 1800000 in
theorem common_time_energy_split (Q : CommonPhysicalSources hn p pair s ι)
    {t : ℝ} {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (h : ℝ → ℝ)
    (r : PhysicalSphere n → κ → ℝ) (ν : PhysicalSphere n → κ → Amb n)
    (hr : ∑ i,r ⟨x,hx⟩ i = 1)
    (hν : ∀ i, ‖ν ⟨x,hx⟩ i‖ = 1 ∧ ⟪x,ν ⟨x,hx⟩ i⟫_ℝ = 0)
    (hB : ∑ i,r ⟨x,hx⟩ i • rankOne ℝ (ν ⟨x,hx⟩ i) (ν ⟨x,hx⟩ i) = complement A x) :
    let τ := weighted ρ
    let W := Q.weight
    let V := scalePrimitive Q.scale t x/s
    let H := h V
    let e i := sphereBivector n x (ν ⟨x,hx⟩ i)
    let L := cutoffTime t
    let J := ∑ i,r ⟨x,hx⟩ i*(∫ l in Ioc t L,movingHeatTimeDensity t l*weakMovingHeatedAngle n τ A W l x (e i))
    let R := ∑ i,r ⟨x,hx⟩ i*‖movingBivectorError n τ A W Q.scale t L x (e i)‖^2
    let E := movingPrimitiveEnergy A Q.scale t x
    (∑ i, r ⟨x,hx⟩ i*(commonMovingTimeEnergyValue Q h t x (e i)).1) =
        H*J+((200/49:ℝ)*H/Q.scale t x)*R+H*E/Q.scale t x ∧
    (∑ i, r ⟨x,hx⟩ i*(commonMovingTimeEnergyValue Q h t x (e i)).2) =
        H*J+((200/49:ℝ)*H/Q.scale t x)*R+(deriv h V/s)*E := by
  let τ := weighted ρ
  let W := Q.weight
  let V := scalePrimitive Q.scale t x/s
  let H := h V
  let e i := sphereBivector n x (ν ⟨x,hx⟩ i)
  let L := cutoffTime t
  let J i := ∫ l in Ioc t L,movingHeatTimeDensity t l*weakMovingHeatedAngle n τ A W l x (e i)
  let R i := ‖movingBivectorError n τ A W Q.scale t L x (e i)‖^2
  let P i := ‖lineComplement (e i) (sphereBivector n x (scalePrimitiveGradient Q.scale t x))‖^2
  let v := Q.scale t x
  let E := movingPrimitiveEnergy A Q.scale t x
  have hV : ⟪scalePrimitiveGradient Q.scale t x,x⟫_ℝ = 0 :=
    scalePrimitiveGradient_tangent hn Q.scale t hx
  have hP : ∑ i,r ⟨x,hx⟩ i*P i = E :=
    sampled_stress_energy hn hx hV (r ⟨x,hx⟩) (ν ⟨x,hx⟩) hν hr hB
  have hOne (i : κ) :
      (commonMovingTimeEnergyValue Q h t x (e i)).1 =
        H*J i+((200/49:ℝ)*H/v)*R i+(H/v)*P i := by
    change H*(J i+(200/49:ℝ)*R i/v+P i/v) = _
    ring
  have hTwo (i : κ) :
      (commonMovingTimeEnergyValue Q h t x (e i)).2 =
        H*J i+((200/49:ℝ)*H/v)*R i+(deriv h V/s)*P i := by
    change H*(J i+(200/49:ℝ)*R i/v)+(deriv h V/s)*P i = _
    ring
  have hSum (k : ℝ) :
      (∑ i,r ⟨x,hx⟩ i*(H*J i+((200/49:ℝ)*H/v)*R i+k*P i)) =
        H*(∑ i,r ⟨x,hx⟩ i*J i)+((200/49:ℝ)*H/v)*(∑ i,r ⟨x,hx⟩ i*R i)+k*E := by
    simp_rw [mul_add,mul_left_comm (r _ _),Finset.sum_add_distrib,← Finset.mul_sum,hP]
  change (∑ i, r ⟨x,hx⟩ i*(commonMovingTimeEnergyValue Q h t x (e i)).1) =
      H*(∑ i,r ⟨x,hx⟩ i*J i)+((200/49:ℝ)*H/v)*(∑ i,r ⟨x,hx⟩ i*R i)+H*E/v ∧
    (∑ i, r ⟨x,hx⟩ i*(commonMovingTimeEnergyValue Q h t x (e i)).2) =
      H*(∑ i,r ⟨x,hx⟩ i*J i)+((200/49:ℝ)*H/v)*(∑ i,r ⟨x,hx⟩ i*R i)+(deriv h V/s)*E
  constructor
  · simp_rw [hOne]
    rw [hSum]
    congr 1
    ring
  · simp_rw [hTwo]
    exact hSum _


set_option maxHeartbeats 1700000 in
theorem common_time_components_pos (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {a b t : ℝ} (ha : 0 < a) (ht : 0 < t) (htU : 2*t ≤ Q.U)
    (hSmall : (96*b)*(2^52:ℝ)*t^48 ≤ 1)
    (h : ℝ → ℝ) (hRange : ∀ z,h z ∈ Icc (0:ℝ) 1) (hSupp : ∀ z ∉ Icc a b,h z = 0)
    (r : PhysicalSphere n → κ → ℝ) (ν : PhysicalSphere n → κ → Amb n)
    (hr : ∀ x, (∀ i, 0 ≤ r x i) ∧ ∑ i,r x i = 1)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val,ν x i⟫_ℝ = 0)
    (hB : ∀ x, ∑ i,r x i • rankOne ℝ (ν x i) (ν x i) = complement A x.val)
    (x : PhysicalSphere n) :
    let τ := weighted ρ
    let W := Q.weight
    let H := commonTimeComponentValues Q h r ν t x
    let J := H.2.2.1
    let U := H.2.2.2.1
    let D := H.2.2.2.2
    let R := H.1-J-U
    0 ≤ J ∧ 0 ≤ U ∧ 0 ≤ R ∧ H.2.1 = J+R+D ∧
      ENNReal.ofReal R ≤ ENNReal.ofReal ((200/49)/((a/4)*s))*
        (centralBand (a/4) (96*b) s Q.scale t).indicator
          (averageTimeIdentityError τ A W Q.scale r ν t (cutoffTime t)) x.val := by
  let τ := weighted ρ
  let W := Q.weight
  let H := commonTimeComponentValues Q h r ν t x
  let J := H.2.2.1
  let U := H.2.2.2.1
  let D := H.2.2.2.2
  let R := H.1-J-U
  let f := h (scalePrimitive Q.scale t x.val/s)
  let v := Q.scale t x.val
  let e i := sphereBivector n x.val (ν x i)
  let S := ∑ i,r x i*‖movingBivectorError n τ A W Q.scale t (cutoffTime t) x.val (e i)‖^2
  have hSplit := common_time_energy_split Q (t := t) x.2 h r ν (hr x).2 (hν x) (hB x)
  have he : H.1 = J+((200/49)*f/v)*S+U := hSplit.1
  have ht₂ : H.2.1 = J+((200/49)*f/v)*S+D := hSplit.2
  have hR : R = ((200/49)*f/v)*S := by unfold R; rw [he]; ring
  have hv : 0 < v := (Q.temporal hs x.2 ht htU).1
  have hf : f ∈ Icc (0:ℝ) 1 := hRange _
  have hU : 0 ≤ U := by
    change 0 ≤ f*movingPrimitiveEnergy A Q.scale t x.val/v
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
    have hl₀ : 0 < l := ht.trans hl.1
    change 0 ≤ movingHeatTimeDensity t l*weakMovingHeatedAngle n τ A W l x.val (e i)
    apply mul_nonneg (by unfold movingHeatTimeDensity; have := ht; positivity)
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1] with y hy
    exact mul_nonneg (mul_nonneg (kernel_positive hn hl₀ x.2 hy).le ((Q.weight_bounded hs.le).1 y))
      (projectedLineGap_and_normal_CS hn pair hy
        (norm_sphereBivector hn x.2 (hν x i).1 (hν x i).2) 0).1
  have hS : 0 ≤ S :=
    Finset.sum_nonneg fun i _ => mul_nonneg ((hr x).1 i) (sq_nonneg _)
  have hS' : ENNReal.ofReal S =
      averageTimeIdentityError τ A W Q.scale r ν t (cutoffTime t) x.val := by
    have hx : ‖x.val‖ = Real.sqrt n := x.2
    unfold averageTimeIdentityError S
    rw [dite_eq_left hx,ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg ((hr x).1 i) (sq_nonneg _))]
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul ((hr x).1 i)
  change 0 ≤ J ∧ 0 ≤ U ∧ 0 ≤ R ∧ H.2.1 = J+R+D ∧ _
  refine ⟨hJ,hU,(by rw [hR]; exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hf.1) hv.le) hS),?_,?_⟩
  · rw [hR,ht₂]
  change ENNReal.ofReal R ≤ ENNReal.ofReal ((200/49)/((a/4)*s))*_
  rw [hR]
  by_cases hz : f = 0
  · rw [hz,mul_zero,zero_div,zero_mul,ENNReal.ofReal_zero]
    exact bot_le
  · have hxB : x.val ∈ centralBand (a/4) (96*b) s Q.scale t :=
      common_time_active_band Q hs ht htU hSmall x.2 (by by_contra h; exact hz (hSupp _ h))
    have hL : 0 < (a/4)*s := mul_pos (by positivity) hs
    rw [indicator_of_mem hxB,← hS',← ENNReal.ofReal_mul (by positivity : 0 ≤ (200/49)/((a/4)*s))]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ hS
    have h₁ : (200/49)*f/v ≤ (200/49)/v := div_le_div_of_nonneg_right (by linarith only [hf.2]) hv.le
    exact h₁.trans (div_le_div_of_nonneg_left (by norm_num) hL hxB.1)

end YauGap.Geometry
