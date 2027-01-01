module

public import Gap.Geometry.RoundScalarHessianBound
public import Gap.Recovery.DisplacementHeatChain
public import Gap.Geometry.HeatDensityComparison
public import Gap.Recovery.RoundTwoStress

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Moving Selection Endpoint Heat InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

private theorem roundHeatApply_mono (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f g : Amb n → ℝ} (hf : Continuous f) (hg : Continuous g)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (he : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → f y ≤ g y) :
    heatApply (Heat.kernel n) t f x ≤ heatApply (Heat.kernel n) t g x := by
  let i : Amb n → Amb n × Amb n := fun y => (x,y)
  let k : Amb n × Amb n → ℝ := fun p => Heat.kernel n t p.1 p.2
  have hi : Continuous i := continuous_const.prodMk continuous_id
  have hk' : Continuous k := ((Heat.actual_heat_kernel hn).1 t ht).continuous
  have hk : Continuous (Heat.kernel n t x) := Continuous.comp (g := k) (f := i) hk' hi
  simp only [heatApply,ite_eq_right ht.ne']
  exact integral_mono_ae (round_integrable_of_continuous (hk.mul hf))
    (round_integrable_of_continuous (hk.mul hg))
    ((round_support n).mono fun y hy => mul_le_mul_of_nonneg_left (he y hy)
      (Heat.kernel_positive hn ht hx hy).le)

private theorem roundHeatApply_const (hn : 0 < n) {t : ℝ} (ht : 0 < t) (c : ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    heatApply (Heat.kernel n) t (fun _ => c) x = c := by
  simp only [heatApply,ite_eq_right ht.ne',integral_mul_const,Heat.kernel_mass hn ht hx,one_mul]

theorem round_heat_smooth_cutoff_input (hn : 0 < n) {u : Amb n → ℝ}
    (hu : ContDiff ℝ ∞ u) {D : ℝ}
    (hBox : ∀ x,‖x‖ = Real.sqrt n → 0 ≤ u x ∧ u x ≤ 1)
    (hLap : ∀ x,‖x‖ = Real.sqrt n → |lapS u x| ≤ D)
    {r : ℝ} (hr : 0 < r) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let P := heatApply (kernel n) r u
    (0 ≤ P x ∧ P x ≤ 1) ∧ |P x-u x| ≤ r*D ∧
      |lapS P x| ≤ D ∧ ‖Geometry.tensorCoordinates (hessS P x)‖ ≤ 2/r ∧
      ‖gradS P x‖ ≤ 1/Real.sqrt (2*r) := by
  let f := fun t => heatApply (kernel n) t u x
  let P := heatApply (kernel n) r u
  have hS := heat_solves hn hu
  have hC : ContinuousOn f (Icc 0 r) := by
    have hE : ContinuousOn (fun t : ℝ => (t,x)) (Icc 0 r) := (continuous_id.prodMk continuous_const).continuousOn
    exact hS.1.comp hE (fun t ht => ⟨ht.1,hx⟩)
  have hPL (t : ℝ) (ht : 0 < t) : |heatApply (kernel n) t (lapS u) x| ≤ D := by
    have he := Geometry.contDiff_lapS hu
    have h₁ := roundHeatApply_mono hn ht continuous_const he.continuous hx
      (fun y hy => (abs_le.mp (hLap y hy)).1)
    have h₂ := roundHeatApply_mono hn ht he.continuous continuous_const hx
      (fun y hy => (abs_le.mp (hLap y hy)).2)
    rw [roundHeatApply_const hn ht (-D) hx] at h₁
    rw [roundHeatApply_const hn ht D hx] at h₂
    exact abs_le.mpr ⟨h₁,h₂⟩
  obtain ⟨z,hz,hSlope⟩ := exists_hasDerivAt_eq_slope f
    (fun t => heatApply (kernel n) t (lapS u) x) hr hC
    (fun t ht => roundHeat_derivative_source hn ht.1 hx hu)
  have he := hPL z hz.1
  have hZ : heatApply (kernel n) z (lapS u) x = (P x-u x)/r := by
    simpa only [f,P,hS.2.2.1 x hx,sub_zero] using hSlope
  rw [hZ,abs_div,abs_of_pos hr,div_le_iff₀ hr,mul_comm D r] at he
  have h₀ := roundHeatApply_mono hn hr continuous_const hu.continuous hx (fun y hy => (hBox y hy).1)
  have h₁ := roundHeatApply_mono hn hr hu.continuous continuous_const hx (fun y hy => (hBox y hy).2)
  rw [roundHeatApply_const hn hr 0 hx] at h₀
  rw [roundHeatApply_const hn hr 1 hx] at h₁
  have hAbs (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : |u y| ≤ 1 := by
    rw [abs_of_nonneg (hBox y hy).1]
    exact (hBox y hy).2
  have hComm := (hS.2.2.2 r hr x hx).unique (roundHeat_derivative_source hn hr hx hu)
  exact ⟨⟨h₀,h₁⟩,he,hComm.symm ▸ hPL r hr,
    (by simpa only [mul_one] using round_heat_pointwise_hessian_sup hn hr (by norm_num : (0:ℝ) ≤ 1) hu hx hAbs),
    round_heat_pointwise_gradient_sup hn hr (by norm_num) hu hx hAbs⟩

set_option maxHeartbeats 1000000 in
/-- The trace-one complementary stress has Hilbert--Schmidt norm at
most one, giving a dimension-free Hessian contraction. -/
theorem abs_trace_complement_comp_le (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {A : Amb n → End n} (hA : Admissible x (A x)) (H : End n) :
    |LinearMap.trace ℝ (Amb n) ((complement A x).comp H).toLinearMap| ≤ ‖Geometry.tensorCoordinates H‖ := by
  let B : End n := complement A x
  have hBs : ∀ u v, ⟪B u,v⟫_ℝ = ⟪u,B v⟫_ℝ := complement_symmetric hA
  have hB₂ : ‖Geometry.tensorCoordinates B‖^2 ≤ (1:ℝ)^2 := by
    rw [one_pow]
    exact complement_hsSq_le_one hn hx hA
  have hBn : ‖Geometry.tensorCoordinates B‖ ≤ 1 := le_of_sq_le_sq hB₂ zero_le_one
  exact (congrArg abs (tensor_inner_eq_trace H B hBs)).symm.le.trans
    ((abs_real_inner_le_norm (Geometry.tensorCoordinates H) (Geometry.tensorCoordinates B)).trans
      (mul_le_of_le_one_right (norm_nonneg _) hBn))

theorem abs_Lop_le_lap_hess (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {A : Amb n → End n} (hA : Admissible x (A x)) (u : Amb n → ℝ) :
    |Lop A u x| ≤ |lapS u x|+‖Geometry.tensorCoordinates (hessS u x)‖ := by
  have hT : LinearMap.trace ℝ (Amb n) (((proj x-A x).comp (hessS u x))).toLinearMap =
      lapS u x+Lop A u x := by
    have hp : (proj x).comp (hessS u x) = hessS u x := by
      ext1 z
      exact proj_idempotent hn hx _
    rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.toLinearMap_sub,map_sub,hp]
    rfl
  have hB := abs_trace_complement_comp_le hn hx hA (hessS u x)
  let T := LinearMap.trace ℝ (Amb n) (((proj x-A x).comp (hessS u x))).toLinearMap
  have he : Lop A u x = T-lapS u x := by dsimp only [T]; linarith only [hT]
  rw [he,add_comm]
  exact (abs_sub T (lapS u x)).trans (add_le_add_left hB _)

end YauGap.Recovery
