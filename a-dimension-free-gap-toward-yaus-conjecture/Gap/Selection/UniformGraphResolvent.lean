module

public import Gap.Selection.UniformPotentialResolvent
public import Gap.Moving.RoundPotential

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Hodge YauGap.Moving YauGap.Limit

variable {n : ℕ}

/-- Invert the same constant shift on the true graph over round volume. -/
def uniformConstantGraphShift (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RoundDomain n ≃L[ℝ] Lp ℝ 2 (round n) := by
  let T := shiftedRoundLoad (n := n) a b
  let hT := bijective_shiftedRoundLoad hn ha hb
  exact ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hT.1)
    (LinearMap.range_eq_top.mpr hT.2)

theorem uniformConstantGraphShift_apply (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (u : RoundDomain n) :
    uniformConstantGraphShift hn ha hb u = shiftedRoundLoad a b u := rfl

/-- The constant resolvent computed in the uniform norm gives exactly the
value of the actual round Sobolev graph resolvent. -/
theorem uniformRoundResolvent_value (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (g : UnitValues n) :
    roundH2Value ((uniformConstantGraphShift hn ha hb).symm (continuousRoundValue hn g)) =
      continuousRoundValue hn (uniformRoundResolvent n a (b / (n : ℝ)) g) := by
  let T := uniformConstantGraphShift hn ha hb
  let J := continuousRoundValue hn
  let K := uniformRoundResolvent n a (b / (n : ℝ))
  have hb₀ := div_nonneg hb.le (Nat.cast_nonneg n)
  have hDense := denseRange_shiftedUnitLoad (n := n) ha hb₀
  have hClosed : IsClosed {g | roundH2Value (T.symm (J g)) = J (K g)} :=
    isClosed_eq (roundH2Value.continuous.comp (T.symm.continuous.comp J.continuous))
      (J.continuous.comp K.continuous)
  exact hDense.induction_on g hClosed (fun f => by
    change roundH2Value (T.symm (J (shiftedUnitLoad a (b / (n : ℝ)) f))) =
      J (K (shiftedUnitLoad a (b / (n : ℝ)) f))
    rw [show K (shiftedUnitLoad a (b / (n : ℝ)) f) = smoothUnitRestrict n f from
      uniformRoundResolvent_load ha hb₀ f]
    rw [continuousRoundValue_shifted_load, ← uniformConstantGraphShift_apply hn ha hb,
      ContinuousLinearEquiv.symm_apply_apply, continuousRoundValue_smoothRestrict])

/-- Relate any physical continuous scalar coefficient to its unit pullback. -/
def unitPhysicalCoefficient (n : ℕ) (ρ : Amb n → ℝ) (hρ : Continuous ρ) : UnitValues n :=
  ⟨fun x => ρ (Real.sqrt n • x.val), hρ.comp
    ((Real.sqrt n • ContinuousLinearMap.id ℝ (Amb n)).continuous.comp continuous_subtypeVal)⟩

theorem continuousRoundValue_mul (hn : 0 < n) {ρ : Amb n → ℝ} (hρ : Continuous ρ)
    (v : UnitValues n) :
    continuousRoundValue hn (unitPhysicalCoefficient n ρ hρ * v) =
      roundMul (round_support n) ρ hρ (continuousRoundValue hn v) := by
  apply Lp.ext
  let U := continuousRoundValue hn v
  let σ := unitPhysicalCoefficient n ρ hρ
  filter_upwards [continuousRoundValue_ae hn (σ * v), continuousRoundValue_ae hn v,
    roundMul_ae (round_support n) hρ U, round_support n] with x hx hv hmul hs
  rw [show continuousRoundValue hn (σ * v) x = (σ * v) (roundUnitPoint hn x) from hx,
    show roundMul (round_support n) ρ hρ U x = ρ x * U x from hmul,
    show U x = v (roundUnitPoint hn x) from hv]
  change ρ (Real.sqrt n • (roundUnitPoint hn x).val) * v (roundUnitPoint hn x) =
    ρ x * v (roundUnitPoint hn x)
  rw [roundUnitPoint_on_sphere hn hs, smul_inv_smul₀ ((Real.sqrt_pos.2 (by exact_mod_cast hn)).ne')]

theorem roundPotentialLoad_eq_sub_shift (a b : ℝ) {ρ : Amb n → ℝ} (hρ : Continuous ρ)
    (v : RoundDomain n) :
    roundPotentialLoad b ρ hρ v = shiftedRoundLoad a b v -
      roundMul (round_support n) (fun x => a - ρ x) (continuous_const.sub hρ) (roundH2Value v) := by
  let V := roundH2Value v
  let D := roundH2D n v
  let M := roundMul (round_support n) ρ hρ V
  let N := roundMul (round_support n) (fun x => a - ρ x) (continuous_const.sub hρ) V
  change M + b • D = (a • V + b • D) - N
  have h : M + N = a • V := by
    apply Lp.ext
    filter_upwards [roundMul_ae (round_support n) hρ V,
      roundMul_ae (round_support n) (continuous_const.sub hρ) V, Lp.coeFn_add M N,
      Lp.coeFn_smul a V] with x hm hn hx hy
    rw [hx, hy]
    change M x + N x = a * V x
    rw [show M x = ρ x * V x from hm, show N x = (a - ρ x) * V x from hn]
    ring
  rw [← h]
  abel

/-- The positive-potential resolvent in the uniform norm also gives the
value component of an actual graph solution. -/
theorem uniformPotentialResolvent_graph (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ρ : Amb n → ℝ} (hρ : Continuous ρ)
    (hpos : ∀ x, ‖x‖ = Real.sqrt n → 0 < ρ x ∧ ρ x ≤ a) (g : UnitValues n) :
    ∃ v : RoundDomain n, roundPotentialLoad b ρ hρ v = continuousRoundValue hn g ∧
      roundH2Value v = continuousRoundValue hn
        (uniformPotentialResolvent a (b / (n : ℝ)) (unitPhysicalCoefficient n ρ hρ) g) := by
  let J := continuousRoundValue hn
  let σ := unitPhysicalCoefficient n ρ hρ
  let β := b / (n : ℝ)
  have hβ : 0 ≤ β := div_nonneg hb.le (Nat.cast_nonneg _)
  have hσ (q : RoundSphere n) : 0 < σ q ∧ σ q ≤ a := by
    apply hpos
    simp only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), show ‖q.val‖ = 1 by simp, mul_one]
  let u := uniformPotentialResolvent a β σ g
  let V := g + (a • 1 - σ) * u
  let v := (uniformConstantGraphShift hn ha hb).symm (J V)
  have hv : roundH2Value v = J u := by
    change roundH2Value v = _
    rw [show v = _ from rfl, uniformRoundResolvent_value hn ha hb, ← uniformPotentialResolvent_fixed ha hβ σ hσ g]
  have hV : shiftedRoundLoad a b v = J V :=
    (uniformConstantGraphShift_apply hn ha hb v).symm.trans
      ((uniformConstantGraphShift hn ha hb).apply_symm_apply (J V))
  have he : (a • 1 - σ : UnitValues n) =
      unitPhysicalCoefficient n (fun x => a - ρ x) (continuous_const.sub hρ) := by
    ext x
    change a * 1 - ρ (Real.sqrt n • x.val) = a - ρ (Real.sqrt n • x.val)
    rw [mul_one]
  refine ⟨v, ?_, hv⟩
  rw [roundPotentialLoad_eq_sub_shift a b hρ, hV, hv]
  change J V - roundMul (round_support n) (fun x => a - ρ x) _ (J u) = J g
  have hM : J (unitPhysicalCoefficient n (fun x => a - ρ x) (continuous_const.sub hρ) * u) =
      roundMul (round_support n) (fun x => a - ρ x) (continuous_const.sub hρ) (J u) :=
    continuousRoundValue_mul hn (ρ := fun x => a - ρ x) (continuous_const.sub hρ) u
  rw [show V = g + (a • 1 - σ) * u from rfl, map_add, he, hM, add_sub_cancel_right]

end YauGap.Selection
