module

public import Gap.Angular.ActualSampledWedge
public import Gap.Moving.MovingBivector
public import Gap.Angular.ProjectedScore
public import Gap.Endpoint.TransferWedge
public import Gap.Moving.ActualPrimitiveTime

/-! # The cutoff energy is the exact averaged projected derivative in (W19) -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Transfer YauGap.Heat
open scoped ContDiff Topology InnerProductSpace TensorProduct

namespace YauGap.Geometry

variable {n : ℕ}

theorem scalePrimitiveGradient_tangent (hn : 0 < n) (v : ℝ → Amb n → ℝ) (t : ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ⟪scalePrimitiveGradient v t x,x⟫_ℝ = 0 := by
  let F l := l⁻¹ • gradS (v l) x
  let μ := volume.restrict (Ioo (0:ℝ) t)
  by_cases hI : Integrable F μ
  · rw [real_inner_comm]
    change innerSL ℝ x (∫ l,F l ∂μ) = 0
    rw [← (innerSL ℝ x).integral_comp_comm hI]
    apply integral_eq_zero_of_ae
    exact ae_of_all _ fun l => by
      change ⟪x,l⁻¹ • gradS (v l) x⟫_ℝ = 0
      have hG : ⟪gradS (v l) x,x⟫_ℝ = 0 := proj_tangent hn hx _
      rw [real_inner_smul_right,(real_inner_comm _ _).trans hG,mul_zero]
  · change ⟪∫ l,F l ∂μ,x⟫_ℝ = 0
    rw [integral_undef hI,inner_zero_left]

theorem sphereBivector_lineComplement_norm (hn : 0 < n) {x u d : Amb n}
    (hx : ‖x‖ = Real.sqrt n) (hu : ⟪u,x⟫_ℝ = 0) (hd : ⟪d,x⟫_ℝ = 0) :
    ‖lineComplement (sphereBivector n x u) (sphereBivector n x d)‖^2 =
      ‖d-(rankOne ℝ u u) d‖^2 := by
  let B := sphereBivectorCLM n x
  have hE : lineComplement (B u) (B d) = B (d-(rankOne ℝ u u) d) := by
    rw [lineComplement_apply,map_sub,rankOne_apply,map_smul]
    change B d-⟪sphereBivector n x u,sphereBivector n x d⟫_ℝ • B u =
      B d-⟪u,d⟫_ℝ • B u
    rw [sphereBivector_inner_tangent hn hx hu]
  have hT : ⟪d-(rankOne ℝ u u) d,x⟫_ℝ = 0 := by
    rw [rankOne_apply,inner_sub_left,real_inner_smul_left,hd,hu,mul_zero,sub_zero]
  change ‖lineComplement (B u) (B d)‖^2 = _
  rw [hE]
  exact sphereBivector_norm_sq_tangent hn hx hT

set_option maxHeartbeats 650000 in
theorem common_time_cutoff_projection_energy {κ : Type*} [Fintype κ]
    (hn : 0 < n) (v : ℝ → Amb n → ℝ) (p : κ → ℝ) (ν : κ → Amb n)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hν : ∀ i, ‖ν i‖ = 1 ∧ ⟪ν i,x⟫_ℝ = 0) (hP : ∑ i,p i = 1)
    (A : End n) (hA : (∑ i,p i • rankOne ℝ (ν i) (ν i)) = proj x-A)
    (t : ℝ) {s C : ℝ} (hs : 0 < s) (htv : 0 < v t x) (hC : v t x ≤ C*s)
    (f : ℝ → ℝ) {K : ℝ}
    (hh : (deriv f (scalePrimitive v t x/s))^2 ≤ K*f (scalePrimitive v t x/s))
    (hp : ∀ i, 0 ≤ p i) :
    let D := scalePrimitiveGradient v t x
    let dH := deriv f (scalePrimitive v t x/s) • (s⁻¹ • D)
    let M i := lineComplement (sphereBivector n x (ν i)) (sphereBivector n x D)
    s*⟪A dH,dH⟫_ℝ ≤
      K*C*f (scalePrimitive v t x/s)*(∑ i,p i*‖M i‖^2)/(v t x) := by
  intro D dH M
  have hDT := scalePrimitiveGradient_tangent hn v t hx
  have hId : (∑ i,p i*‖M i‖^2) = ⟪D,A D⟫_ℝ := by
    calc
      _ = ∑ i,p i*‖D-(rankOne ℝ (ν i) (ν i)) D‖^2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show ‖M i‖^2 = _ from sphereBivector_lineComplement_norm hn hx (hν i).2 hDT]
      _ = _ := projected_sampled_normal_energy p ν (fun i => (hν i).1) hP D A hDT hA
  have hN : 0 ≤ ∑ i,p i*‖M i‖^2 := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  let h := f (scalePrimitive v t x/s)
  let h' := deriv f (scalePrimitive v t x/s)
  have hKh : 0 ≤ K*h := (sq_nonneg h').trans hh
  have hId' : s*⟪A dH,dH⟫_ℝ = h'^2*(∑ i,p i*‖M i‖^2)/s := by
    rw [hId,show ⟪D,A D⟫_ℝ = ⟪A D,D⟫_ℝ from real_inner_comm _ _]
    simp only [dH,h',map_smul,real_inner_smul_left,real_inner_smul_right]
    field_simp [hs.ne']
    <;> ring
  rw [hId']
  change h'^2*(∑ i,p i*‖M i‖^2)/s ≤ K*C*h*(∑ i,p i*‖M i‖^2)/(v t x)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh hN) hs.le).trans ?_
  rw [div_le_div_iff₀ hs htv]
  have he := mul_le_mul_of_nonneg_left hC (mul_nonneg hKh hN)
  nlinarith only [he]

end YauGap.Geometry
