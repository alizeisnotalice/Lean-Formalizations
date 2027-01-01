module

public import Gap.Endpoint.ActualResidualDualBudget
public import Gap.Geometry.CommonCurlProductM10

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ} {ρ u v : Amb n → ℝ} {A : Amb n → End n}

private theorem charge_sq_sum (a b : ℝ) : (a+b)^2 ≤ 2*(a^2+b^2) := by
  nlinarith only [sq_nonneg (a-b)]

/-- The actual normal defect is subadditive up to the usual quadratic
factor for adding two real sources. -/
theorem normalDefect_add_le (hn : 0 < n) (h : SmoothPair ρ A)
    (hu : MemLp (ρ*u) 2 (round n)) (hv : MemLp (ρ*v) 2 (round n)) :
    normalDefect ρ A (u+v) ≤ 2*(normalDefect ρ A u+normalDefect ρ A v) := by
  let μ := round n
  let D x := 1-hsSq (complement A x)
  let U x := (ρ x*u x)^2*D x
  let V x := (ρ x*v x)^2*D x
  let W x := (ρ x*(u x+v x))^2*D x
  have hD : Continuous D :=
    continuous_const.sub (((tensorCoordinatesCLM n).continuous.comp
      (continuous_proj.sub h.2.1.continuous)).norm.pow 2)
  have hDb : ∀ᵐ x ∂μ, D x ∈ Icc 0 1 :=
    (round_support n).mono fun x hx => ⟨sub_nonneg.mpr
      (complement_hsSq_le_one hn hx (h.2.2.2 x hx).2.1),sub_le_self _ (sq_nonneg _)⟩
  have hDNorm : ∀ᵐ x ∂μ, ‖D x‖ ≤ 1 := hDb.mono fun x hx => by
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2
  have hU : Integrable U μ := hu.integrable_sq.mul_bdd hD.aestronglyMeasurable hDNorm
  have hV : Integrable V μ := hv.integrable_sq.mul_bdd hD.aestronglyMeasurable hDNorm
  have hW : Integrable W μ := by
    refine ((hu.add hv).integrable_sq.mul_bdd hD.aestronglyMeasurable hDNorm).congr ?_
    exact Eventually.of_forall fun x => by simp only [Pi.add_apply,Pi.mul_apply,W,mul_add]
  have hPt : ∀ᵐ x ∂μ, W x ≤ 2*(U x+V x) := hDb.mono fun x hx => by
    unfold W U V
    rw [mul_add]
    exact (mul_le_mul_of_nonneg_right (charge_sq_sum _ _) hx.1).trans_eq (by ring)
  have hh := integral_mono_ae hW ((hU.add hV).const_mul 2) hPt
  change (∫ x,W x ∂μ) ≤ ∫ x,2*(U x+V x) ∂μ at hh
  rw [integral_const_mul,integral_add hU hV] at hh
  exact hh

theorem weakCurrentPair_add (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {du dv : Amb n → Amb n} (hu : MemLp du 2 (round n)) (hv : MemLp dv 2 (round n))
    {Y : Amb n → Amb n} (hY : Continuous Y) :
    roundVectorPair n (weakChargeCurrent ρ A (du+dv)) Y =
      roundVectorPair n (weakChargeCurrent ρ A du) Y+
        roundVectorPair n (weakChargeCurrent ρ A dv) Y := by
  let μ := round n
  have hI {X : Amb n → Amb n} (hX : MemLp X 2 μ) : Integrable (fun x => ⟪X x,Y x⟫_ℝ) μ := by
    have hT := memLp_roundSupport (round_support n) hY
    refine (L2.integrable_inner (𝕜 := ℝ) (hX.toLp _) (hT.toLp _)).congr ?_
    filter_upwards [hX.coeFn_toLp,hT.coeFn_toLp] with x hx hy
    rw [hx,hy]
  unfold roundVectorPair
  rw [← integral_add (hI (weak_current_memLp h p hu)) (hI (weak_current_memLp h p hv))]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change ⟪ρ x • A x (du x+dv x),Y x⟫_ℝ =
      ⟪ρ x • A x (du x),Y x⟫_ℝ+⟪ρ x • A x (dv x),Y x⟫_ℝ
    rw [map_add,smul_add,inner_add_left]

private theorem weakCurlPair_add (h : SmoothPair ρ A)
    {du dv : Amb n → Amb n} (hu : VolumeHOne u du) (hv : VolumeHOne v dv)
    (Y : SmoothRankThreeFields n) :
    (∫ x,normalTensorSobolevPair ρ (u+v) A (du+dv) Y.val x ∂round n) =
      (∫ x,normalTensorSobolevPair ρ u A du Y.val x ∂round n) +
        ∫ x,normalTensorSobolevPair ρ v A dv Y.val x ∂round n := by
  rw [← integral_add (normalTensorSobolevPair_integrable h hu Y)
    (normalTensorSobolevPair_integrable h hv Y)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    unfold normalTensorSobolevPair
    simp only [Pi.add_apply,smul_add,add_smul,inner_add_left]
    ring

/-- The weak current, curl and normal defect estimates are compatible
with the sum of the leading source and the true residual increment. -/
theorem weak_charge_sum_budgets (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {du dv : Amb n → Amb n} (hu : VolumeHOne u du) (hv : VolumeHOne v dv)
    (huρ : MemLp (ρ*u) 2 (round n)) (hvρ : MemLp (ρ*v) 2 (round n))
    {t Nu Nv Ku Kv : ℝ}
    (hU : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (roundVectorPair n (weakChargeCurrent ρ A du) Y)^2 ≤ Nu*roundFieldCost n t Y)
    (hV : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (roundVectorPair n (weakChargeCurrent ρ A dv) Y)^2 ≤ Nv*roundFieldCost n t Y)
    (hCU : let K := weakAnnulusNormalCurl hn h (hu.1.toLp u) (hu.2.1.toLp du)
      ∀ Y : Amb n → RankThree n, ContDiff ℝ ∞ Y → TangentRankThree Y →
        (roundRankThreePair n K Y)^2 ≤ Ku*(∫ x,t⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n))
    (hCV : let K := weakAnnulusNormalCurl hn h (hv.1.toLp v) (hv.2.1.toLp dv)
      ∀ Y : Amb n → RankThree n, ContDiff ℝ ∞ Y → TangentRankThree Y →
        (roundRankThreePair n K Y)^2 ≤ Kv*(∫ x,t⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n)) :
    normalDefect ρ A (u+v) ≤ 2*(normalDefect ρ A u+normalDefect ρ A v) ∧
    (∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (roundVectorPair n (weakChargeCurrent ρ A (du+dv)) Y)^2 ≤ 2*(Nu+Nv)*roundFieldCost n t Y) ∧
    ∃ hSum : VolumeHOne (u+v) (du+dv),
      let K := weakAnnulusNormalCurl hn h (hSum.1.toLp (u+v)) (hSum.2.1.toLp (du+dv))
      ∀ Y : Amb n → RankThree n, ContDiff ℝ ∞ Y → TangentRankThree Y →
        (roundRankThreePair n K Y)^2 ≤ 2*(Ku+Kv)*(∫ x,t⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n) := by
  let hSum := volumeHOne_add hu hv
  refine ⟨normalDefect_add_le hn h huρ hvρ,?_,hSum,?_⟩
  · intro Y hY hTan
    rw [weakCurrentPair_add p h hu.2.1 hv.2.1 hY.continuous]
    refine (charge_sq_sum _ _).trans ((mul_le_mul_of_nonneg_left
      (add_le_add (hU Y hY hTan) (hV Y hY hTan)) (by norm_num)).trans_eq (by ring))
  · intro K Y hY hTan
    change (roundRankThreePair n
      (weakAnnulusNormalCurl hn h (hSum.1.toLp (u+v)) (hSum.2.1.toLp (du+dv))) Y)^2 ≤ _
    rw [weakAnnulusNormalCurl_pair hn h hSum Y,weakCurlPair_add h hu hv ⟨Y,hY⟩,
      ← weakAnnulusNormalCurl_pair hn h hu Y,← weakAnnulusNormalCurl_pair hn h hv Y]
    refine (charge_sq_sum _ _).trans ((mul_le_mul_of_nonneg_left
      (add_le_add (hCU Y hY hTan) (hCV Y hY hTan)) (by norm_num)).trans_eq (by ring))

end YauGap.Endpoint
