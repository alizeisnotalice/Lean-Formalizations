module

public import Gap.Endpoint.TransferScoreSplit
public import Gap.Moving.MovingBivector

@[expose] public noncomputable section

open MeasureTheory InnerProductSpace TensorProduct
open scoped InnerProductSpace TensorProduct

namespace YauGap.Moving

open YauGap.Endpoint YauGap.Heat

/-- A single sample law represents the projected energy of every
tangent vector, so the same law can be used for both moving gradients. -/
theorem sampled_stress_energy {n : ℕ} {A : Amb n → End n} {ι : Type*} [Fintype ι]
    (hn : 0 < n) {x u : Amb n} (hx : ‖x‖ = Real.sqrt n) (hu : ⟪u,x⟫_ℝ = 0)
    (r : ι → ℝ) (ν : ι → Amb n) (hν : ∀ i, ‖ν i‖ = 1 ∧ ⟪x,ν i⟫_ℝ = 0)
    (hr : ∑ i, r i = 1) (hB : ∑ i, r i • rankOne ℝ (ν i) (ν i) = complement A x) :
    (∑ i, r i*‖lineComplement (sphereBivector n x (ν i)) (sphereBivector n x u)‖^2) =
      ⟪A x u,u⟫_ℝ := by
  have hTan (i : ι) : ⟪ν i,x⟫_ℝ = 0 := (real_inner_comm _ _).trans (hν i).2
  have hUnit (i : ι) : ‖sphereBivector n x (ν i)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [sphereBivector_norm_sq_tangent hn hx (hTan i),(hν i).1]
  have hEq (i : ι) : ‖lineComplement (sphereBivector n x (ν i)) (sphereBivector n x u)‖^2 =
      ‖bivector (sphereBivector n x u) (sphereBivector n x (ν i))‖^2 := by
    rw [norm_lineComplement_arbitrary_sq (hUnit i),bivector_norm_sq_gram,hUnit i,one_pow,mul_one,
      real_inner_comm (sphereBivector n x u) _]
  simp_rw [hEq]
  have hh := sphere_normal_wedge_sum_eq_projection hn hx hu r ν (fun i => ⟨(hν i).1,hTan i⟩)
  change (∑ i, r i*‖bivector (sphereBivector n x u) (sphereBivector n x (ν i))‖^2) =
    ⟪((∑ i, r i) • proj x-(∑ i, r i • rankOne ℝ (ν i) (ν i))) u,u⟫_ℝ at hh
  rw [hh,hr,hB,one_smul]
  change ⟪(proj x-(proj x-A x)) u,u⟫_ℝ = _
  rw [sub_sub_cancel]

end YauGap.Moving
