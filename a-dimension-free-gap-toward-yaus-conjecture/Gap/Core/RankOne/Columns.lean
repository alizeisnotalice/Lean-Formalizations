module
public import Gap.Core.RankOne.Tangent
public import Gap.Recovery.PositiveTraceVector

/-! # Estimating each tangent column by the vector Lie derivatives -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.RankOne
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

def generator (b : Amb n) : Amb n →ₗ[ℝ] End n where
  toFun a := planeKilling a b
  map_add' := by
    intro u v
    ext1 x
    change planeKilling (u+v) b x = planeKilling u b x + planeKilling v b x
    simp only [planeKilling_apply,inner_add_left,add_smul,smul_add]
    abel
  map_smul' := by intro c u; exact planeKilling_smul_first _ _ _

def lieLinear (Y : Amb n → Amb n) (x : Amb n) : End n →ₗ[ℝ] Amb n where
  toFun K := vectorLieDerivative K Y x
  map_add' := by
    intro K J
    change fderiv ℝ Y x (K x+J x) - (K (Y x)+J (Y x)) = _
    simp only [vectorLieDerivative,map_add]
    abel
  map_smul' := by
    intro r K
    change fderiv ℝ Y x (r • K x) - (r • K (Y x)) = _
    simp only [vectorLieDerivative,map_smul,smul_sub,
      RingHom.id_apply]

theorem column_sq (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {Y : Amb n → Amb n} (hy : ⟪Y x,x⟫_ℝ = 0) (b : Amb n) :
    (n:ℝ)*‖covD Y x b‖^2 ≤
      ∑ i, ‖vectorLieDerivative (planeKilling (EuclideanSpace.basisFun (Fin (n+2)) ℝ i) b) Y x‖^2 := by
  let T : End n := ((lieLinear Y x).comp (generator b)).toContinuousLinearMap
  have hr : ‖(n:ℝ) • covD Y x b‖ ≤ ‖T x‖ := by
    rw [← horizontal hn hx hy b]
    exact project_le hn hx _
  have hh := pow_le_pow_left₀ (norm_nonneg _) (hr.trans (T.le_opNorm x)) 2
  rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg n),mul_pow,mul_pow,hx,
    Real.sq_sqrt (Nat.cast_nonneg n)] at hh
  change (n:ℝ)*‖covD Y x b‖^2 ≤ ∑ i, ‖T (EuclideanSpace.basisFun (Fin (n+2)) ℝ i)‖^2
  rw [← hsSq_eq_sum_columns]
  apply le_trans _ (Recovery.round_opNorm_sq_le_hsSq T)
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ) by positivity)
  linarith only [hh]

end YauGap.RankOne
