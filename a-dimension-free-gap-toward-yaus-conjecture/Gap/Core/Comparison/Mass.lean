module
public import Gap.Core.Comparison.MovingError

/-! # Obstacle mass controlled solely by the initial L² budget -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal
variable {hn : 0 < n} {h : SmoothPair ρ A} {ε b c C T : ℝ}
  (B : Band hn h s ε b M c C T)

theorem Band.mass (hq : ‖weightedH2Value B.p B.q‖^2 ≤ K) :
    B.law univ ≤ ENNReal.ofReal (M^2*K) := by
  let V := weightedH2Value B.p
  let W := obstacleWeight b (V B.u)
  have hle := obstacle_solution_below hn B.p h B.hs.le B.hε.le B.hu
  have hi : Integrable W (weighted ρ) := obstacleWeight_integrable B.p h B.u b M
    (hle.and B.hq |>.mono fun _ hx => hx.1.trans ((le_abs_self _).trans hx.2))
  have hq2 := L2.integrable_inner (𝕜 := ℝ) (V B.q) (V B.q)
  change ((weighted ρ).withDensity (fun x => ENNReal.ofReal (W x))) univ ≤ _
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (obstacleWeight_nonneg _ _))]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (sq_nonneg M))
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_const_mul]
  apply integral_mono_ae hi (hq2.const_mul _)
  filter_upwards [hle,B.hq] with x hx hqx
  have hu : max (V B.u x - b) 0 ≤ |V B.q x| :=
    max_le ((sub_le_self _ B.hb).trans (hx.trans (le_abs_self _))) (abs_nonneg _)
  have h0 : (0:ℝ) ≤ max (V B.u x - b) 0 := le_max_right _ _
  change (max (V B.u x - b) 0)^4 ≤ M^2*⟪V B.q x,V B.q x⟫_ℝ
  rw [Real.inner_apply,← sq,← sq_abs (V B.q x),show (4:ℕ) = 2+2 by rfl,pow_add]
  exact mul_le_mul (pow_le_pow_left₀ h0 (hu.trans hqx) _) (pow_le_pow_left₀ h0 hu _)
    (sq_nonneg _) (sq_nonneg _)

end YauGap.Comparison
