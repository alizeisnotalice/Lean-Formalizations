module

public import Gap.Recovery.TracePrimitive
public import Gap.Recovery.RoundHeatHOneSmoothing
public import Gap.Recovery.RoundPerturbationGraph

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

theorem round_primitive_bounded_rep (hn : 0 < n) {l M : ℝ} (hl : 0 ≤ l) (hM : 0 ≤ M)
    {f : Amb n → ℝ} (hf : MemLp f 2 (round n)) (hb : ∀ᵐ x ∂round n, |f x| ≤ M) :
    roundHeatPrimitive (actual_heat_kernel hn) l (hf.toLp f) =ᵐ[round n]
      Endpoint.roundHeatPrimitive n l f := by
  let F := hf.toLp f
  have hF : ∀ᵐ x ∂round n, |F x| ≤ M := by
    filter_upwards [hf.coeFn_toLp,hb] with x hx hxx
    change ((hf.toLp f) x) = f x at hx
    change |((hf.toLp f) x)| ≤ M
    rwa [hx]
  refine (roundHeatOperator_intervalIntegrable_ae hn (actual_heat_kernel hn)
    (actual_roundHeat_jointContinuous hn) F hM hF (a := 0) (b := l) le_rfl hl).trans ?_
  apply ae_of_all
  intro x
  change (∫ t in 0..l, heatApply (kernel n) t F x) = ∫ t in 0..l, heatApply (kernel n) t f x
  simp only [intervalIntegral.integral_of_le hl]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc 0 l))]
    with t ht
  exact congrFun (heatApply_congr_ae_of_ne_zero (kernel n) ht.1.ne' hf.coeFn_toLp) x

theorem round_primitive_bound_on_sphere_of_ae (hn : 0 < n) {l B : ℝ} (hl : 0 ≤ l)
    {f : Amb n → ℝ} (hf : Continuous f)
    (hb : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l f x ≤ B)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    Endpoint.roundHeatPrimitive n l f x ≤ B := by
  let z := roundHeatPrimitiveMap hn hl (restrictRound f hf)
  let Z := roundExtension z
  have hZ (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : Z y = Endpoint.roundHeatPrimitive n l f y :=
    (roundExtension_on_sphere z hy).trans (roundHeatPrimitiveMap_apply_restrict hn hl hf ⟨y,hy⟩)
  have hEq : (fun y => max (Z y) B) =ᵐ[round n] fun _ => B := by
    filter_upwards [hb,round_support n] with y hy hy'
    rw [max_eq_right ((hZ y hy').le.trans hy)]
  have hy := round_eq_on_sphere_of_ae hn
    ((roundExtension z).continuous.max continuous_const) continuous_const hEq hx
  change max (Z x) B = B at hy
  exact (hZ x hx).ge.trans (max_eq_right_iff.mp hy)

/-- Heating a bounded rough input preserves its actual primitive upper
bound, at every point of the physical sphere after regularization. -/
theorem round_primitive_bound_after_smoothing (hn : 0 < n) {l t M B : ℝ}
    (hl : 0 ≤ l) (ht : 0 < t) (hM : 0 ≤ M) {f : Amb n → ℝ}
    (hf : MemLp f 2 (round n)) (hb : ∀ᵐ x ∂round n, |f x| ≤ M)
    (hB : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l f x ≤ B)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    Endpoint.roundHeatPrimitive n l (heatApply (kernel n) t f) x ≤ B := by
  let μ := round n
  let K := kernel n
  let hK := actual_heat_kernel hn
  let F := hf.toLp f
  let g := heatApply K t f
  have hG : Continuous g := (round_heatApply_smooth_integrable hn ht (hf.integrable (by norm_num))).continuous
  have hLp : MemLp g 2 μ := memLp_roundSupport (round_support n) hG
  have hEq : roundHeatOperator hK t F = hLp.toLp g := by
    apply Lp.ext
    have he : heatApply K t F = g := heatApply_congr_ae_of_ne_zero K ht.ne' hf.coeFn_toLp
    rw [roundHeatOperator, dite_eq_left ht]
    exact (roundHeatL2_ae hK ht F).trans (he.symm ▸ hLp.coeFn_toLp.symm)
  have hSource : ∀ᵐ y ∂μ, roundHeatPrimitive hK l F y ≤ B := by
    filter_upwards [round_primitive_bounded_rep hn hl hM hf hb,hB] with y hy hby
    exact hy.trans_le hby
  have hOut := roundHeatPrimitive_after_heat_le hn hK (joint_laplacian hn) F hl ht.le hSource
  rw [hEq] at hOut
  have hRep : roundHeatPrimitive hK l (hLp.toLp g) =ᵐ[μ] Endpoint.roundHeatPrimitive n l g :=
    roundHeatL2Primitive_continuous_rep hn hl hG
  apply round_primitive_bound_on_sphere_of_ae hn hl hG _ hx
  filter_upwards [hRep,hOut] with y hy hy'
  exact hy.ge.trans hy'

end YauGap.Recovery
