module

public import Gap.Core.Smoothing.Transfer
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The pointwise cone of mass and stress under rotation and integration -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace YauGap.Smoothing

variable {n : ℕ} {x y : Amb n} {T S : End n} {r q : ℝ}

theorem op_inv_apply (U : Orth n) (x : Amb n) :
    op U⁻¹ (op U x) = x := by
  change op (U⁻¹ * U) x = _
  rw [inv_mul_cancel, op_one]
  rfl

theorem op_apply_inv (U : Orth n) (x : Amb n) :
    op U (op U⁻¹ x) = x := by
  change op (U * U⁻¹) x = _
  rw [mul_inv_cancel, op_one]
  rfl

theorem adjoint_swap (U : Orth n) (u v : Amb n) :
    ⟪op U u, v⟫_ℝ = ⟪u, op U⁻¹ v⟫_ℝ := by
  rw [← op_inner U u (op U⁻¹ v), op_apply_inv]

theorem push_apply (U : Orth n) (T : End n) (u : Amb n) :
    push (op U) T u = op U (T (op U⁻¹ u)) := by
  rw [push, adj_op]
  rfl

theorem trace_push (U : Orth n) (T : End n) :
    tr n (push (op U) T) = tr n T := by
  rw [push, adj_op]
  change LinearMap.trace ℝ (Amb n) ((op U).toLinearMap.comp
    (T.toLinearMap.comp (op U⁻¹).toLinearMap)) = LinearMap.trace ℝ (Amb n) T.toLinearMap
  rw [LinearMap.trace_comp_comm']
  congr 1
  ext1 u
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, op_inv_apply]

theorem admissible_push (h : Admissible x T) (U : Orth n) :
    Admissible (op U x) (push (op U) T) := by
  refine ⟨?_, ?_, ?_, ?_, (trace_push U T).trans h.2.2.2.2⟩
  · rw [push_apply, op_inv_apply, h.1, map_zero]
  · intro u v
    rw [push_apply, push_apply, adjoint_swap, h.2.1,
      ← adj_op U, adj_inner]
  · intro u
    rw [push_apply, adjoint_swap]
    exact h.2.2.1 _
  · intro u
    rw [push_apply, adjoint_swap, ← op_norm U⁻¹ u]
    exact h.2.2.2.1 _

theorem admissible_norm_le (h : Admissible x T) : ‖T‖ ≤ 1 := by
  apply T.opNorm_le_bound (by norm_num)
  intro u
  rw [one_mul]
  have he := h.2.2.1 (u - T u)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h.2.1 (T u) u,
    real_inner_self_eq_norm_sq] at he
  exact le_of_sq_le_sq (by nlinarith [h.2.2.2.1 u, h.2.2.2.1 (T u)]) (norm_nonneg _)

/-- The cone before division by the mass. -/
def Cone (x : Amb n) (r : ℝ) (S : End n) : Prop :=
  S x = 0 ∧ (∀ u v, ⟪S u,v⟫_ℝ = ⟪u,S v⟫_ℝ) ∧
  (∀ u, 0 ≤ ⟪S u,u⟫_ℝ) ∧ (∀ u, ⟪S u,u⟫_ℝ ≤ r * ‖u‖^2) ∧ tr n S = r * n

theorem Cone.of_admissible (h : Admissible x T) (hr : 0 ≤ r) : Cone x r (r • T) := by
  refine ⟨by rw [smul_apply, h.1, smul_zero], ?_, ?_, ?_, ?_⟩
  · intro u v
    rw [smul_apply, smul_apply, real_inner_smul_left, real_inner_smul_right, h.2.1]
  · intro u
    rw [smul_apply, real_inner_smul_left]
    exact mul_nonneg hr (h.2.2.1 _)
  · intro u
    rw [smul_apply, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (h.2.2.2.1 _) hr
  · rw [map_smul, smul_eq_mul, show tr n T = _ from h.2.2.2.2]

theorem Cone.add (h : Cone x r S) (g : Cone x q T) : Cone x (r+q) (S+T) := by
  refine ⟨by simp [h.1,g.1], ?_, ?_, ?_, ?_⟩
  · intro u v
    simp only [add_apply, inner_add_left, inner_add_right, h.2.1, g.2.1]
  · intro u
    rw [add_apply, inner_add_left]
    exact add_nonneg (h.2.2.1 _) (g.2.2.1 _)
  · intro u
    rw [add_apply, inner_add_left, add_mul]
    exact add_le_add (h.2.2.2.1 _) (g.2.2.2.1 _)
  · rw [map_add, h.2.2.2.2, g.2.2.2.2, add_mul]

theorem Cone.normalize (h : Cone x r S) (hr : 0 < r) : Admissible x (r⁻¹ • S) := by
  refine ⟨by rw [smul_apply, h.1, smul_zero], ?_, ?_, ?_, ?_⟩
  · intro u v
    rw [smul_apply, smul_apply, real_inner_smul_left, real_inner_smul_right, h.2.1]
  · intro u
    rw [smul_apply, real_inner_smul_left]
    exact mul_nonneg (by positivity) (h.2.2.1 _)
  · intro u
    rw [smul_apply, real_inner_smul_left, inv_mul_le_iff₀ hr]
    exact h.2.2.2.1 _
  · change tr n (r⁻¹ • S) = _
    rw [map_smul, smul_eq_mul, h.2.2.2.2, inv_mul_cancel_left₀ hr.ne']

theorem kernel_cone (k : ℕ) (U : Orth n) (h : Admissible x T) (hxy : ‖x‖ = ‖y‖) :
    Cone y (scalarK k x y (op U)) (tensorK k x y (op U) T) := by
  rw [tensorK_eq]
  apply Cone.of_admissible _ (scalarK_nonneg _ _ _ _)
  simpa only [turn_sends hxy] using admissible_push h (turn x y U)

/-- A linear scalar probe for a pair of ambient vectors. -/
def slot (u v : Amb n) : End n →L[ℝ] ℝ :=
  (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ (Amb n) u)

theorem slot_apply (u v : Amb n) (T : End n) : slot u v T = ⟪T u,v⟫_ℝ := real_inner_comm (T u) v

theorem continuous_slot {X : Type*} [TopologicalSpace X] {u v : X → Amb n}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun x => slot (u x) (v x)) :=
  ((innerSL ℝ).continuous.comp hv).clm_comp
    ((ContinuousLinearMap.apply ℝ (Amb n)).continuous.comp hu)

theorem Cone.integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m : X → ℝ} {F : X → End n} (hm : Integrable m μ) (hF : Integrable F μ)
    (h : ∀ᵐ a ∂μ, Cone x (m a) (F a)) :
    Cone x (∫ a, m a ∂μ) (∫ a, F a ∂μ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ContinuousLinearMap.integral_apply hF, integral_eq_zero_of_ae]
    exact h.mono (fun a ha => ha.1)
  · intro u v
    rw [real_inner_comm ((∫ a, F a ∂μ) v) u]
    rw [← slot_apply, ← slot_apply, ← (slot u v).integral_comp_comm hF,
      ← (slot v u).integral_comp_comm hF]
    apply integral_congr_ae
    filter_upwards [h] with a ha
    simp only [slot_apply, ha.2.1 u v]
    exact real_inner_comm _ _
  · intro u
    rw [← slot_apply, ← (slot u u).integral_comp_comm hF]
    apply integral_nonneg_of_ae
    exact h.mono fun a ha => by simp only [Pi.zero_apply, slot_apply]; exact ha.2.2.1 u
  · intro u
    rw [← slot_apply, ← (slot u u).integral_comp_comm hF, ← integral_mul_const]
    apply integral_mono_ae ((slot u u).integrable_comp hF) (hm.mul_const _)
    exact h.mono fun a ha => by simp only [slot_apply]; exact ha.2.2.2.1 u
  · rw [← (tr n).integral_comp_comm hF, ← integral_mul_const]
    exact integral_congr_ae (h.mono fun a ha => ha.2.2.2.2)

end YauGap.Smoothing
