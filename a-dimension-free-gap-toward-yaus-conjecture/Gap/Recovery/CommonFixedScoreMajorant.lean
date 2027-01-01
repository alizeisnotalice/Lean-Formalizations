module

public import Gap.Geometry.CommonWeakStressGreen

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Moving Heat Endpoint
open scoped InnerProductSpace ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonObstacleForcing (O : CommonObstacle hn p pair s) : Lp ℝ 2 (weighted ρ) :=
  weightedH2Value p (intrinsicHeatAverageGraph hn p pair (O.ε^2) O.q)

def commonObstacleFixedMajorant (O : CommonObstacle hn p pair s) (x : Amb n) :=
  4*1600^3*(|commonObstacleForcing O x|/O.ε)^4

/-- A fixed nonnegative source dominates the scalar part of the stress
differential at every heat time, with the original negative Fisher term. -/
theorem commonObstacle_fixed_score_upper (O : CommonObstacle hn p pair s)
    {l : ℝ} (hl : 0 < l) :
    ∀ᵐ x ∂weighted ρ, obstacleStressExpression O.b p pair O.u x ≤
      O.weight x/(400*l)+l^3*commonObstacleFixedMajorant O x-
        (3/4)*(⟪A x (obstacleWeightedGrad O.b p O.u x),obstacleWeightedGrad O.b p O.u x⟫_ℝ/O.weight x) := by
  let U := weightedH2Value p O.u
  let L := weightedH2L p A pair.2.1.continuous O.u
  let F := commonObstacleForcing O
  have hBellman : ∀ᵐ x ∂weighted ρ, U x+O.ε*L x ≤ F x := by
    filter_upwards [O.obstacle_eq,Lp.coeFn_add U (O.ε • L),Lp.coeFn_smul O.ε L] with x hx ha hs
    have he : obstacleY p pair O.ε O.u x = U x+O.ε*L x := by
      change (U+O.ε • L) x = _
      rw [ha,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul]
    have hl := (le_max_left _ _).trans_eq hx
    change obstacleY p pair O.ε O.u x-F x ≤ 0 at hl
    rw [he] at hl
    linarith only [hl]
  filter_upwards [hBellman] with x hx
  unfold CommonObstacle.weight
  rw [obstacleWeightedGrad_score]
  let z := max (U x-O.b) 0
  let v := roundH2Gradient O.u x
  change 4*z^3*L x-12*z^2*⟪A x v,v⟫_ℝ ≤
    z^4/(400*l)+l^3*(4*1600^3*(|F x|/O.ε)^4)-(3/4)*(16*z^2*⟪A x v,v⟫_ℝ)
  have h₀ : 4*z^3*L x ≤ z^4/(400*l)+l^3*(4*1600^3*(|F x|/O.ε)^4) := by
    by_cases hb : O.b < U x
    · have hL : L x ≤ |F x|/O.ε := by
        rw [le_div_iff₀ O.ε_pos]
        linarith only [hx,le_abs_self (F x),hb,O.b_nonneg]
      have hc := common_quartic_heat_absorption (le_max_right (U x-O.b) 0)
        (div_nonneg (abs_nonneg (F x)) O.ε_pos.le) hl (show (0:ℝ) ≤ 1 by norm_num)
      simp only [one_mul,one_pow,mul_one] at hc
      exact (mul_le_mul_of_nonneg_left hL (show 0 ≤ 4*z^3 by unfold z; positivity)).trans
        (by dsimp only [z]; convert hc using 1 <;> ring)
    · have hz : z = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt hb))
      rw [hz]
      simp only [zero_pow (by decide : (3:ℕ) ≠ 0),zero_pow (by decide : (4:ℕ) ≠ 0),mul_zero,zero_mul,zero_div,zero_add]
      positivity
  linarith only [h₀]

theorem commonObstacle_forcing_le_auxiliary (O : CommonObstacle hn p pair s)
    {l : ℝ} (hl : 0 ≤ l) (hU : l ≤ O.ε^2/32) :
    ∀ᵐ x ∂weighted ρ, |commonObstacleForcing O x| ≤
      Real.exp 2 * weightedH2Value p (O.auxiliary l) x := by
  let F := commonObstacleForcing O
  let G := weightedH2Value p (O.auxiliary l)
  have hFG : |F| ≤ Real.exp 2 • G := by
    unfold F commonObstacleForcing G CommonObstacle.auxiliary
    rw [value_intrinsicHeatAverageGraph]
    exact obstacleForcing_le_auxiliary hn p pair (pow_pos O.ε_pos 2) (weightedH2Value p O.q) hl hU
  filter_upwards [(Lp.coeFn_le _ _).mpr hFG,Lp.coeFn_abs F,Lp.coeFn_smul (Real.exp 2) G] with x hx ha hg
  simpa only [ha,hg,Pi.smul_apply,smul_eq_mul] using hx

/-- The fixed quartic source is bounded by the actual moving correction
after multiplication by the fourth power of the positive heat time. -/
theorem commonObstacle_fixed_majorant_le_correction (O : CommonObstacle hn p pair s)
    {l : ℝ} (hl : 0 < l) (hU : l ≤ O.ε^2/32) :
    ∀ᵐ x ∂weighted ρ, l^4*commonObstacleFixedMajorant O x ≤
      auxiliaryQuartic (commonAuxiliaryCorrectionCoeff O.ε) l p (O.auxiliary l) x := by
  filter_upwards [commonObstacle_forcing_le_auxiliary O hl.le hU] with x hx
  let G := weightedH2Value p (O.auxiliary l) x
  have hL : |commonObstacleForcing O x|/O.ε ≤ (Real.exp 2/O.ε)*max G 0 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hx.trans (mul_le_mul_of_nonneg_left (le_max_left G 0)
      (Real.exp_pos _).le)) O.ε_pos.le
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (abs_nonneg _) O.ε_pos.le) hL 4)
    (show 0 ≤ l^4*(4*1600^3) by positivity)
  unfold commonObstacleFixedMajorant auxiliaryQuartic commonAuxiliaryCorrectionCoeff obstacleWeight
  rw [sub_zero]
  change _ ≤ (4*1600^3*(Real.exp 2/O.ε)^4)*l^4*(max G 0)^4
  rw [mul_pow] at h
  nlinarith only [h]

def commonFixedScoreMajorant (S : CommonPhysicalSources hn p pair s ι) (x : Amb n) :=
  ∑ i ∈ S.indices,S.c i*commonObstacleFixedMajorant (S.component i) x

theorem commonFixedScoreMajorant_nonneg (S : CommonPhysicalSources hn p pair s ι) (x : Amb n) :
    0 ≤ commonFixedScoreMajorant S x := Finset.sum_nonneg fun i hi =>
  mul_nonneg (S.positive i hi).le (by unfold commonObstacleFixedMajorant; positivity)

theorem commonFixedScoreMajorant_le_correction (S : CommonPhysicalSources hn p pair s ι)
    {l : ℝ} (hl : 0 < l) (hU : l ≤ S.U) :
    ∀ᵐ x ∂weighted ρ,l^4*commonFixedScoreMajorant S x ≤ S.correction l x := by
  filter_upwards [(Filter.eventually_all_finset S.indices).2 fun i hi =>
    commonObstacle_fixed_majorant_le_correction (S.component i) hl (hU.trans (S.within_times i hi))] with x hx
  unfold commonFixedScoreMajorant CommonPhysicalSources.correction
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hx i hi) (S.positive i hi).le

end YauGap.Recovery
