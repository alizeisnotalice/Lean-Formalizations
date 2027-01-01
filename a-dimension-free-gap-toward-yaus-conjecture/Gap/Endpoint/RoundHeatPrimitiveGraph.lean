module

public import Gap.Endpoint.ActualRoundHeat
public import Gap.Recovery.RoundHeatGenerator
public import Gap.Selection.WeightedGraphEnergy

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Set Geometry Moving Selection Recovery YauGap.Limit
open scoped ContDiff InnerProductSpace

variable {n : ℕ}

abbrev RoundL2 (n : ℕ) := Lp ℝ 2 (round n)

abbrev roundHeatL2At (hn : 0 < n) (t : ℝ) : RoundL2 n →L[ℝ] RoundL2 n :=
  roundHeatOperator (Heat.actual_heat_kernel hn) t

theorem intervalIntegrable_roundHeatL2At (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    (u : RoundL2 n) : IntervalIntegrable (fun r => roundHeatL2At hn r u) volume 0 t := by
  have hc : ContinuousOn (fun r => roundHeatL2At hn r u) (Ici 0) :=
    roundHeatOperator_continuousOn hn (Heat.actual_heat_kernel hn) u
  exact (hc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht

/-- The actual finite-time heat primitive on the physical volume L². -/
def roundHeatL2Primitive (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    RoundL2 n →L[ℝ] RoundL2 n :=
  LinearMap.mkContinuous
    { toFun := fun u => ∫ r in 0..t, roundHeatL2At hn r u
      map_add' := by
        intro u v
        simp_rw [map_add]
        exact intervalIntegral.integral_add (intervalIntegrable_roundHeatL2At hn ht u)
          (intervalIntegrable_roundHeatL2At hn ht v)
      map_smul' := by
        intro c u
        change (∫ r in 0..t, roundHeatL2At hn r (c • u)) =
          c • (∫ r in 0..t, roundHeatL2At hn r u)
        simp only [map_smul, intervalIntegral.integral_smul] }
    t (by
      intro u
      change ‖∫ r in 0..t, roundHeatL2At hn r u‖ ≤ t * ‖u‖
      simpa [abs_of_nonneg ht, mul_comm t] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (fun r _ => roundHeatOperator_norm_apply_le (Heat.actual_heat_kernel hn) r u))

theorem inner_roundHeatL2Primitive (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (u v : RoundL2 n) :
    ⟪u, roundHeatL2Primitive hn ht v⟫_ℝ = ∫ r in 0..t, ⟪u, roundHeatL2At hn r v⟫_ℝ :=
  ((innerSL ℝ u).intervalIntegral_comp_comm (intervalIntegrable_roundHeatL2At hn ht v)).symm

theorem roundHeatL2Primitive_symmetric (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (u v : RoundL2 n) :
    ⟪roundHeatL2Primitive hn ht u, v⟫_ℝ = ⟪u, roundHeatL2Primitive hn ht v⟫_ℝ := by
  calc
    _ = ⟪v, roundHeatL2Primitive hn ht u⟫_ℝ := real_inner_comm _ _
    _ = ∫ r in 0..t, ⟪v, roundHeatL2At hn r u⟫_ℝ := inner_roundHeatL2Primitive hn ht v u
    _ = ∫ r in 0..t, ⟪u, roundHeatL2At hn r v⟫_ℝ := ?_
    _ = _ := (inner_roundHeatL2Primitive hn ht u v).symm
  apply intervalIntegral.integral_congr
  intro r _
  change ⟪v, roundHeatL2At hn r u⟫_ℝ = ⟪u, roundHeatL2At hn r v⟫_ℝ
  calc
    _ = ⟪roundHeatL2At hn r v, u⟫_ℝ :=
      (roundHeatOperator_symmetric (Heat.actual_heat_kernel hn) r v u).symm
    _ = _ := real_inner_comm _ _

theorem denseRange_roundH2Value (hn : 0 < n) :
    DenseRange (roundH2Value : RoundDomain n → RoundL2 n) := by
  simpa [shiftedRoundLoad] using
    denseRange_shiftedRoundLoad (n := n) hn (a := 1) (b := 0) zero_lt_one le_rfl

set_option maxHeartbeats 500000 in
/-- The identity (J_t D u=u-P_tu) holds throughout the physical H² graph,
where (D=-Delta). It applies to weak obstacle tests in that domain. -/
theorem roundHeatL2Primitive_D (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    (u : RoundDomain n) :
    roundHeatL2Primitive hn ht (roundH2D n u) =
      roundH2Value u - roundHeatL2At hn t (roundH2Value u) := by
  let J := roundHeatL2Primitive hn ht
  let P := roundHeatL2At hn
  let V := (roundH2Value : RoundDomain n →L[ℝ] RoundL2 n)
  let D := roundH2D n
  let EqGraph : Set (RoundDomain n) := {w | J (D w) = V w - P t (V w)}
  have hclosed : IsClosed EqGraph :=
    isClosed_eq (J.continuous.comp D.continuous)
      (V.continuous.sub ((P t).continuous.comp V.continuous))
  change u ∈ EqGraph
  apply closure_minimal _ hclosed (smoothRoundH2_denseRange (round_support n) u)
  rintro _ ⟨φ, rfl⟩
  let w := smoothRoundH2 (round n) (round_support n) φ.val (SmoothSphereTests.smooth φ)
  let H : Set (RoundL2 n) := {v | ⟪J (D w), v⟫_ℝ = ⟪V w - P t (V w), v⟫_ℝ}
  have hHClosed : IsClosed H :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  have hDense := (denseRange_roundH2Value hn).comp
    (smoothRoundH2_denseRange (round_support n)) V.continuous
  have hAll (v : RoundL2 n) : v ∈ H := by
    apply closure_minimal _ hHClosed (hDense v)
    rintro _ ⟨ψ, rfl⟩
    let z := smoothRoundH2 (round n) (round_support n) ψ.val (SmoothSphereTests.smooth ψ)
    change ⟪J (D w), V z⟫_ℝ = ⟪V w - P t (V w), V z⟫_ℝ
    have hcont : ContinuousOn (fun r => ⟪V w, P r (V z)⟫_ℝ) (Icc 0 t) :=
      continuousOn_const.inner ((roundHeatOperator_continuousOn hn (Heat.actual_heat_kernel hn)
        (V z)).mono fun _ hr => hr.1)
    have hderiv (r : ℝ) (hr : r ∈ Ioo 0 t) :
        HasDerivAt (fun r => ⟪V w, P r (V z)⟫_ℝ) (-⟪D w, P r (V z)⟫_ℝ) r :=
      roundHeatOperator_weakDerivative hn (Heat.actual_heat_kernel hn) (Heat.joint_laplacian hn)
        ψ φ hr.1
    have hcont' : ContinuousOn (fun r => ⟪D w, P r (V z)⟫_ℝ) (Icc 0 t) :=
      continuousOn_const.inner ((roundHeatOperator_continuousOn hn (Heat.actual_heat_kernel hn)
        (V z)).mono fun _ hr => hr.1)
    have hInt := (hcont'.intervalIntegrable_of_Icc (μ := volume) ht).neg
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hderiv hInt
    rw [intervalIntegral.integral_neg, ← inner_roundHeatL2Primitive hn ht] at hh
    rw [roundHeatL2Primitive_symmetric hn ht, inner_sub_left,
      roundHeatOperator_symmetric (Heat.actual_heat_kernel hn) t]
    change ⟪D w, J (V z)⟫_ℝ = ⟪V w, V z⟫_ℝ - ⟪V w, P t (V z)⟫_ℝ
    have hZero : P 0 (V z) = V z := by simp [P, roundHeatOperator]
    rw [hZero] at hh
    linarith only [hh]
  have hZero : ⟪J (D w) - (V w - P t (V w)), J (D w) - (V w - P t (V w))⟫_ℝ = 0 := by
    rw [inner_sub_left, sub_eq_zero]
    exact hAll _
  change J (D w) = V w - P t (V w)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hZero)

/-- The heat primitive of an arbitrary round L² datum has an actual
second-order spherical jet. Its negative Laplacian is the displaced datum. -/
theorem exists_roundHeatL2Primitive_graph (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    (f : RoundL2 n) :
    ∃ u : RoundDomain n, roundH2Value u = roundHeatL2Primitive hn ht f ∧
      roundH2D n u = f - roundHeatL2At hn t f := by
  let V := (roundH2Value : RoundDomain n →L[ℝ] RoundL2 n)
  let D := roundH2D n
  let J := roundHeatL2Primitive hn ht
  let P := roundHeatL2At hn t
  let T := shiftedRoundLoad (n := n) 1 1
  obtain ⟨u, hu⟩ := (bijective_shiftedRoundLoad hn zero_lt_one zero_lt_one).2
    (J f + (f - P f))
  have hT (v : RoundDomain n) : T v = V v + D v := by simp [T, V, D, shiftedRoundLoad]
  change T u = _ at hu
  have hsym (v : RoundDomain n) : ⟪V u, T v⟫_ℝ = ⟪T u, V v⟫_ℝ := by
    rw [hT v, hT u, inner_add_right, inner_add_left]
    congr 1
    calc
      ⟪V u, D v⟫_ℝ = ⟪roundH2Gradient u, roundH2Gradient v⟫_ℝ := round_graph_green hn u v
      _ = ⟪roundH2Gradient v, roundH2Gradient u⟫_ℝ := real_inner_comm _ _
      _ = ⟪V v, D u⟫_ℝ := (round_graph_green hn v u).symm
      _ = ⟪D u, V v⟫_ℝ := real_inner_comm _ _
  have hpair (v : RoundDomain n) : ⟪V u - J f, T v⟫_ℝ = 0 := by
    rw [inner_sub_left, hsym, hu, hT, inner_add_left, inner_add_right,
      roundHeatL2Primitive_symmetric hn ht f (D v), roundHeatL2Primitive_D hn ht,
      inner_sub_left, inner_sub_right, roundHeatOperator_symmetric (Heat.actual_heat_kernel hn) t]
    ring
  obtain ⟨v, hv⟩ := (bijective_shiftedRoundLoad hn zero_lt_one zero_lt_one).2 (V u - J f)
  change T v = _ at hv
  have hZero := hpair v
  rw [hv] at hZero
  have hVu : V u = J f := sub_eq_zero.mp (inner_self_eq_zero.mp hZero)
  refine ⟨u, hVu, ?_⟩
  rw [hT, hVu] at hu
  exact add_left_cancel hu

end YauGap.Endpoint
