module
public import Gap.Core.Transfer.LineMoment

/-! # Averaging the single-line error over the target normal law -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open Heat InnerProductSpace
variable {l Q d : ℝ} {x a : Amb n} {I : Type*} [Fintype I]

def normalCost (n : ℕ) (l : ℝ) (ρ : Amb n → ℝ) (A : Amb n → End n)
    (w : Amb n → ℝ) (x : Amb n) :=
  ∫ y, kernel n l x y * w y * roundNormalTraceAngle n A x y ∂weighted ρ

theorem normal_cost_average (hn : 0 < n) (hl : 0 < l) (h : SmoothPair ρ A)
    (hw : Continuous w) (p : I → ℝ) (ν : I → Amb n) (hp : ∑ i, p i = 1)
    (hB : ∑ i, p i • rankOne ℝ (ν i) (ν i) = complement A x) :
    (∑ i, p i * lineCost n l ρ A w x (ν i)) = normalCost n l ρ A w x := by
  let D (i : I) := projectedLineGap n A (sphereBivector n x (ν i))
  let k := fun y => kernel n l x y * w y
  have hi (i : I) : Integrable (fun y => p i*(k y*D i y)) (weighted ρ) :=
    (h.2.2.1.integrable (((kernel_slice hn hl x).continuous.mul hw).mul
      (continuous_projectedLineGap h.2.1.continuous (sphereBivector n x (ν i))))).const_mul _
  change (∑ i, p i * ∫ y, k y*D i y ∂weighted ρ) = _
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  change (∑ i, p i*(k y*D i y)) = k y * roundNormalTraceAngle n A x y
  simp_rw [mul_left_comm _ (k y),← Finset.mul_sum]
  congr 1
  rw [roundNormalTraceAngle,bivectorTensor_of_normalLaw _ _ _ p ν hB]
  simp only [D,projectedLineGap,lineMoment,mul_sub,mul_one,Finset.sum_sub_distrib,hp]
  congr 1
  let T := bivectorTensor (Heat.basis n) ((Real.sqrt (n:ℝ))⁻¹ • y) (complement A y)
  let e (i) := sphereBivector n x (ν i)
  change (∑ i, p i * ⟪lineTensor (e i),T⟫_ℝ) = ⟪∑ i, p i • lineTensor (e i),T⟫_ℝ
  rw [sum_inner (𝕜 := ℝ) Finset.univ (fun i => p i • lineTensor (e i)) T]
  exact Finset.sum_congr rfl fun i _ => (real_inner_smul_left (lineTensor (e i)) T (p i)).symm

theorem rotated_cost_average (hn : 0 < n) (l : ℝ) (h : SmoothPair ρ A)
    (hw : ContDiff ℝ ∞ w) (hx : ‖x‖ = Real.sqrt n)
    (p : I → ℝ) (ν : I → Amb n) (hp : ∑ i, p i = 1)
    (hν : ∀ i, ‖ν i‖ = 1 ∧ ⟪x,ν i⟫_ℝ = 0)
    (hB : ∑ i, p i • rankOne ℝ (ν i) (ν i) = complement A x) :
    (∑ i, p i * directionCost hn l ρ A w x (ν i)) = heatAngle hn l ρ A w x := by
  let r := scalarRotationHeat hn l.toNNReal (ρ*w)
  let T := tensorRotationHeat hn l.toNNReal (roundChargeTensor ρ A w)
  have hT := (heat_symmetric hn l.toNNReal (normal_symmetric hn h hw)).symmetric x hx
  have he (i : I) : directionCost hn l ρ A w x (ν i) =
      r x - ⟪Geometry.tensorCoordinates (rankOne ℝ (ν i) (ν i)), Geometry.tensorCoordinates (T x)⟫_ℝ := by
    rw [directionCost,← projected_eq_heat hn _ h hw]
    change ⟪r x • proj x (ν i) - T x (ν i),ν i⟫_ℝ =
      r x - ⟪Geometry.tensorCoordinates ((innerSL ℝ (ν i)).smulRight (ν i)),
        Geometry.tensorCoordinates (T x)⟫_ℝ
    rw [inner_sub_left,real_inner_smul_left,proj_eq_self_of_tangent
      ((real_inner_comm _ _).trans (hν i).2),real_inner_self_eq_norm_sq,(hν i).1,one_pow,
      mul_one,pair_round_rankOne _ _ _ hT,real_inner_comm]
  simp_rw [he,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp,one_mul]
  change _ = r x - ⟪Geometry.tensorCoordinates (complement A x),Geometry.tensorCoordinates (T x)⟫_ℝ
  rw [← hB,map_sum,sum_inner]
  simp only [map_smul,real_inner_smul_left]

theorem normal_bound (hn : 0 < n) (hl : 0 < l) (h : SmoothPair ρ A)
    (hx : ‖x‖ = Real.sqrt n) (hw : ContDiff ℝ ∞ w) (hc : LocalDensity ρ w l Q d x) :
    normalCost n l ρ A w x ≤ 2*heatAngle hn l ρ A w x + 1536*l*Q*d := by
  obtain ⟨p,ν,_,hN⟩ := smoothPair_normal_sampling hn h
  let z : {u : Amb n // ‖u‖ = Real.sqrt n} := ⟨x,hx⟩
  obtain ⟨h0,hp,hν,hB⟩ := hN z
  rw [← normal_cost_average hn hl h hc.cont _ _ hp hB,
    ← rotated_cost_average hn l h hw hx _ _ hp hν hB]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left
    (line_bound hn hl h hx (hν i).1 (hν i).2 hc) (h0 i))).trans
  simp only [mul_add,mul_left_comm _ (2:ℝ),Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,hp,one_mul,le_refl]

end YauGap.Transfer
