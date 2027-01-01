module
public import Gap.Core.RankOne.Jet
public import Gap.Core.RankOne.Columns

/-! # Dimension-independent control of a covariant derivative by the Lie jet -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.RankOne
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

theorem jet_continuous {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) :
    Continuous (jet Y) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : RotationPlanes n => Amb n)).symm.continuous.comp
  apply continuous_pi
  intro p
  exact (vectorLieDerivative_contDiff (coordinateKilling p) hY).continuous.const_smul
    (Real.sqrt (1/(2*(n:ℝ))))

theorem jet_sq (Y : Amb n → Amb n) (x : Amb n) :
    ‖jet Y x‖^2 = (1/(2*(n:ℝ))) *
      ∑ p : RotationPlanes n, ‖vectorLieDerivative (coordinateKilling p) Y x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ‖Real.sqrt (1/(2*(n:ℝ))) • vectorLieDerivative (coordinateKilling i) Y x‖^2 = _
  rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (by positivity)]

theorem covD_le_jet (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {Y : Amb n → Amb n} (hy : ⟪Y x,x⟫_ℝ = 0) :
    hsSq (covD Y x) ≤ 2*‖jet Y x‖^2 := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  rw [hsSq_eq_sum_columns,jet_sq,Fintype.sum_prod_type,Finset.sum_comm (f := fun i j =>
    ‖vectorLieDerivative (coordinateKilling (i,j)) Y x‖^2)]
  have hn0 : 0 < (n:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hn0
  rw [← mul_assoc,← mul_assoc,show (n:ℝ)*2*(1/(2*(n:ℝ))) = 1 by field_simp,one_mul,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => column_sq hn hx hy (e i)

theorem tangent_jet_le (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) :
    ‖jet (tangent Y) x‖^2 ≤ ‖jet Y x‖^2 := by
  rw [jet_sq,jet_sq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro p _
  unfold coordinateKilling
  rw [lie_tangent _ _ _ hY]
  exact pow_le_pow_left₀ (norm_nonneg _) (project_le hn hx _) 2

end YauGap.RankOne
