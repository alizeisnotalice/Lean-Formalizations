module
public import Gap.Core.Transfer.Second

/-! # Change of representation for any one target line -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open Heat InnerProductSpace
variable {x a : Amb n}

def unitPoint (x : Amb n) := (Real.sqrt (n:ℝ))⁻¹ • x

theorem unitPoint_norm (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) : ‖unitPoint x‖ = 1 := by
  rw [unitPoint,norm_smul,hx,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀]
  exact (Real.sqrt_pos_of_pos (by exact_mod_cast hn)).ne'

theorem unitPoint_perp (ha : ⟪x,a⟫_ℝ = 0) : ⟪unitPoint x,a⟫_ℝ = 0 := by
  rw [unitPoint,real_inner_smul_left,ha,mul_zero]

theorem rotation_perp (g : TensorRotationGroup n) (ha : ⟪x,a⟫_ℝ = 0) :
    ⟪(g : End n) x,(g : End n) a⟫_ℝ = 0 :=
  ((Unitary.linearIsometryEquiv g).inner_map_map x a).trans ha

theorem tangent_line_avg (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n)
    (ha : ‖a‖ = 1) (hxa : ⟪x,a⟫_ℝ = 0) {I : Type*} [Fintype I] (p : I → ℝ) (ν : I → Amb n)
    (hp : ∑ i, p i = 1) (hν : ∀ i, ‖ν i‖ = 1 ∧ ⟪x,ν i⟫_ℝ = 0)
    (hB : ∑ i, p i • rankOne ℝ (ν i) (ν i) = complement A x) :
    (∑ i, p i * lineGap a (ν i)) = ⟪A x a,a⟫_ℝ := by
  have h1 : ⟪a,x⟫_ℝ = 0 := (real_inner_comm _ _).trans hxa
  have h2 (i) : ⟪ν i,x⟫_ℝ = 0 := (real_inner_comm _ _).trans (hν i).2
  have h3 := sphere_normal_wedge_sum_eq_projection hn hx h1 p ν (fun i => ⟨(hν i).1,h2 i⟩)
  dsimp only at h3
  rw [hp,hB,one_smul,complement,sub_sub_cancel] at h3
  rw [← h3]
  apply Finset.sum_congr rfl
  intro i _
  rw [sphereBivector_wedge_norm_sq hn hx h1 (h2 i),bivector_norm_sq_gram,ha,(hν i).1]
  simp [lineGap]

theorem line_change (hn : 0 < n) (h : SmoothPair ρ A) (hx : ‖x‖ = Real.sqrt n)
    (ha : ‖a‖ = 1) (hxa : ⟪x,a⟫_ℝ = 0) (g : TensorRotationGroup n) :
    projectedLineGap n A (sphereBivector n x a) ((g : End n) x) ≤
      2*⟪A ((g : End n) x) ((g : End n) a),(g : End n) a⟫_ℝ +
        8*(moveSq (unitPoint x) g+moveSq a g) := by
  let R := Unitary.linearIsometryEquiv g
  let y := R x
  have hy : ‖y‖ = Real.sqrt n := (R.norm_map x).trans hx
  obtain ⟨p,ν,_,hN⟩ := smoothPair_normal_sampling hn h
  let z : {u : Amb n // ‖u‖ = Real.sqrt n} := ⟨y,hy⟩
  obtain ⟨h0,hp,hν,hB⟩ := hN z
  have he : R (unitPoint x) = unitPoint y := map_smul R _ _
  change projectedLineGap n A (sphereBivector n x a) y ≤
    2*⟪A y (R a),R a⟫_ℝ + _
  rw [projectedLineGap,bivectorTensor_of_normalLaw _ _ _ _ _ hB,
    ← weighted_lineGap_eq _ _ _ hp,← tangent_line_avg hn hy ((R.norm_map a).trans ha)
      (rotation_perp g hxa) _ _ hp hν hB]
  have hM (c : ℝ) : c = ∑ i, p z i*c := by rw [← Finset.sum_mul,hp,one_mul]
  rw [hM (8*_),Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm (2:ℝ),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (h0 i)
  have hp' : ⟪R (unitPoint x),ν z i⟫_ℝ = 0 := he.symm ▸ unitPoint_perp (hν i).2
  have hh := bivector_lineGap_rotation_le R (unitPoint_norm hn hx) ha (hν i).1
    (unitPoint_perp hxa) hp'
  have hs' := hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 8)))
  rw [norm_sub_rev (unitPoint x) (R (unitPoint x)),norm_sub_rev a (R a)] at hs'
  nth_rw 1 [he] at hs'
  exact hs'

end YauGap.Transfer
