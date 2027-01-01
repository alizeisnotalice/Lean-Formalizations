module
public import Gap.Recovery.ActualPhaseP22Tail
public import Gap.Geometry.RoundFinitePrimitiveGreen
public import Gap.Geometry.LocalSourceMeasurability
public import Gap.Endpoint.RoundHeatSmoothingBudget

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n : ℕ}

/-- The real measurable exceptional center set at a single time. -/
def exceptionalSection (D : Set (ℝ×Amb n)) (t : ℝ) : Set (Amb n) := {x | (t,x)∈D}
theorem exceptionalSection_measurable {D : Set (ℝ×Amb n)} (hD : MeasurableSet D) (t : ℝ) :
    MeasurableSet (exceptionalSection D t) := hD.preimage (measurable_const.prodMk measurable_id)

/-- Actual heat P_{εt}1_D. Only positive times are used; zero extension
permits a genuine globally Borel family with smooth spatial slices. -/
def exceptionalHeat (ε : ℝ) (D : Set (ℝ×Amb n)) (t : ℝ) (x : Amb n) : ℝ :=
  if 0<t then heatApply (Heat.kernel n) (ε*t) ((exceptionalSection D t).indicator (fun _=>1)) x else 0

theorem exceptionalHeat_smooth (hn : 0<n) {ε : ℝ} (hε : 0<ε)
    {D : Set (ℝ×Amb n)} (hD : MeasurableSet D) (t : ℝ) :
    ContDiff ℝ ∞ (exceptionalHeat ε D t) := by
  by_cases ht : 0<t
  · let f : RoundL2 n := indicatorConstLp 2 (exceptionalSection_measurable hD t).nullMeasurableSet
      (measure_ne_top (round n) (exceptionalSection D t)) (1:ℝ)
    have hp := roundHeatL2_smooth (Heat.actual_heat_kernel hn) (mul_pos hε ht) f
    have he : heatApply (Heat.kernel n) (ε*t) f =
        heatApply (Heat.kernel n) (ε*t) ((exceptionalSection D t).indicator (fun _=>1)) :=
      heatApply_congr_ae_of_ne_zero (Heat.kernel n) (mul_pos hε ht).ne' indicatorConstLp_coeFn
    rw [he] at hp
    rw [show exceptionalHeat ε D t=heatApply (Heat.kernel n) (ε*t) ((exceptionalSection D t).indicator (fun _=>1)) by funext x; simp [exceptionalHeat,ht]]
    exact hp
  · rw [show exceptionalHeat ε D t=(fun _=>0) by funext x; simp [exceptionalHeat,ht]]
    exact contDiff_const

theorem exceptionalHeat_measurable {ε : ℝ} {D : Set (ℝ×Amb n)} (hD : MeasurableSet D) :
    Measurable (Function.uncurry (exceptionalHeat ε D)) := by
  have hI : Measurable (Function.uncurry (fun t=>(exceptionalSection D t).indicator (fun _=>(1:ℝ)))) := by
    have he : Function.uncurry (fun t=>(exceptionalSection D t).indicator (fun _=>(1:ℝ)))=
        D.indicator (fun _=>1) := by
      funext q
      rcases q with ⟨t,x⟩
      by_cases h : (t,x)∈D <;> simp [Function.uncurry,exceptionalSection,h]
    rw [he]
    exact measurable_const.indicator hD
  have hP := round_heat_borel_trajectory hI (measurable_id.const_mul ε)
  exact hP.ite (measurableSet_lt measurable_const measurable_fst) measurable_const

theorem exceptionalHeat_gradient_measurable (hn : 0<n) {ε : ℝ} (hε : 0<ε)
    {D : Set (ℝ×Amb n)} (hD : MeasurableSet D) :
    Measurable (fun q : ℝ×Amb n=>gradS (exceptionalHeat ε D q.1) q.2) :=
  gradS_parameter_measurable (exceptionalHeat_measurable hD) (exceptionalHeat_smooth hn hε hD)

set_option maxHeartbeats 3000000 in
theorem exceptionalHeat_bound (hn : 0<n) {ε : ℝ} (hε : 0<ε)
    {D : Set (ℝ×Amb n)} (hD : MeasurableSet D) (t : ℝ)
    {x : Amb n} (hx : ‖x‖=Real.sqrt n) : exceptionalHeat ε D t x∈Icc 0 1 := by
  by_cases ht : 0<t
  · let S := exceptionalSection D t
    let f : RoundL2 n := indicatorConstLp 2 (exceptionalSection_measurable hD t).nullMeasurableSet
      (measure_ne_top (round n) S) (1:ℝ)
    have hεt := mul_pos hε ht
    have hEq : heatApply (Heat.kernel n) (ε*t) f = exceptionalHeat ε D t := by
      rw [show exceptionalHeat ε D t=heatApply (Heat.kernel n) (ε*t) (S.indicator (fun _=>1)) by funext x; simp [exceptionalHeat,ht,S]]
      exact heatApply_congr_ae_of_ne_zero (Heat.kernel n) hεt.ne' indicatorConstLp_coeFn
    have hi := (Lp.memLp f).integrable (by norm_num)
    have hf : ∀ᵐ x ∂round n,f x∈Icc 0 1 := by
      have he : f=ᵐ[round n] S.indicator (fun _=>(1:ℝ)) := indicatorConstLp_coeFn
      filter_upwards [he] with x hx
      rw [hx]
      by_cases hxS : x∈S <;> simp [hxS]
    rw [← hEq]
    exact ⟨round_heat_apply_nonnegative_ae hn hεt hx (hf.mono fun _ h=>h.1),
      (round_heat_apply_mono_ae hn hεt hx hi (integrable_const _) (hf.mono fun _ h=>h.2)).trans_eq
        (round_heat_apply_const hn hεt.le hx 1)⟩
  · simp [exceptionalHeat,ht]

def roundScalarHeatCost (t : ℝ) (g : Amb n→ℝ) : ℝ :=
  t⁻¹*(∫ x,(g x)^2 ∂round n)+∫ x,‖gradS g x‖^2 ∂round n

theorem exceptionalHeat_scaled_budget (hn : 0<n) {ε : ℝ} (hε : 0<ε)
    {D : Set (ℝ×Amb n)} (hD : MeasurableSet D) {t s : ℝ} (ht : 0<t) (hs : 0≤s) :
    (s/t)*roundScalarHeatCost t (exceptionalHeat ε D t)+
      s*roundFieldCost n t (gradS (exceptionalHeat ε D t))≤
      (1+2/ε+4/ε^2)*((s/t^2)*(round n).real (exceptionalSection D t)) := by
  have h := actual_exceptional_center_heat_budget hn (exceptionalSection D t)
    (exceptionalSection_measurable hD t) ht hs hε
  have he : exceptionalHeat ε D t=
      heatApply (Heat.kernel n) (ε*t) ((exceptionalSection D t).indicator (fun _=>1)) := by
    funext x
    simp [exceptionalHeat,ht]
  have hp := exceptionalHeat_smooth hn hε hD t
  let g := exceptionalHeat ε D t
  rw [← he] at h
  unfold roundScalarHeatCost roundFieldCost
  change (s/t)*(t⁻¹*(∫ x,(g x)^2 ∂round n)+∫ x,‖gradS g x‖^2 ∂round n)+
    s*(∫ x,t⁻¹*‖gradS g x‖^2+hsSq (hessS g x) ∂round n)≤_
  have hCov := (contDiff_covD (contDiff_gradS hp)).continuous
  have hT : Continuous (Geometry.tensorCoordinates : End n→TensorCoordinates n) :=
    LinearMap.continuous_of_finiteDimensional _
  have hpI : Integrable (fun x=>‖gradS g x‖^2) (round n) :=
    (isotropic_round_stress hn).integrable ((contDiff_gradS hp).continuous.norm.pow 2)
  have hDI : Integrable (fun x=>hsSq (hessS g x)) (round n) :=
    (isotropic_round_stress hn).integrable ((hT.comp hCov).norm.pow 2)
  rw [integral_add (hpI.const_mul t⁻¹) hDI,integral_const_mul]
  exact h

end YauGap.Recovery
