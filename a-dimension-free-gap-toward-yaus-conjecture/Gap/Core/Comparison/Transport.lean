module
public import Gap.Core.Comparison.Eta

/-! # Transport of the line at the unrestricted endpoint -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open InnerProductSpace
variable {η : ℝ} {x a : Amb n}
theorem line_change_eta (hη : 0 < η) (hn : 0 < n) (h : SmoothPair ρ A) (hx : ‖x‖ = Real.sqrt n)
    (ha : ‖a‖ = 1) (hxa : ⟪x,a⟫_ℝ = 0) (g : TensorRotationGroup n) :
    projectedLineGap n A (sphereBivector n x a) ((g : End n) x) ≤
      (1+η)*⟪A ((g : End n) x) ((g : End n) a),(g : End n) a⟫_ℝ +
        4*(1+η⁻¹)*(moveSq (unitPoint x) g+moveSq a g) := by
  let R := Unitary.linearIsometryEquiv g
  let y := R x
  have hy : ‖y‖ = Real.sqrt n := (R.norm_map x).trans hx
  obtain ⟨p,ν,_,hN⟩ := smoothPair_normal_sampling hn h
  let z : {u : Amb n // ‖u‖ = Real.sqrt n} := ⟨y,hy⟩
  obtain ⟨h0,hp,hν,hB⟩ := hN z
  have he : R (unitPoint x) = unitPoint y := map_smul R _ _
  change projectedLineGap n A (sphereBivector n x a) y ≤
    (1+η)*⟪A y (R a),R a⟫_ℝ + _
  rw [projectedLineGap,bivectorTensor_of_normalLaw _ _ _ _ _ hB,
    ← weighted_lineGap_eq _ _ _ hp,← tangent_line_avg hn hy ((R.norm_map a).trans ha)
      (rotation_perp g hxa) _ _ hp hν hB]
  have hM (c : ℝ) : c = ∑ i, p z i*c := by rw [← Finset.sum_mul,hp,one_mul]
  rw [hM (4*(1+η⁻¹)*_),Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm (1+η),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (h0 i)
  have hp' : ⟪R (unitPoint x),ν z i⟫_ℝ = 0 := he.symm ▸ unitPoint_perp (hν i).2
  have hh := line_gap_transport hη R (unitPoint_norm hn hx) ha (hν i).1
    (unitPoint_perp hxa) hp'
  nth_rw 1 [he] at hh
  exact hh

end YauGap.Comparison
