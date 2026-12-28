module
public import R552.ActualDegreeTwoGeometry
@[expose] public section
noncomputable section
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate RealInnerProductSpace Interval

theorem degreeTwoWeight_affine (l : ℝ) (hl : 0<l) (x : ℝ) :
    degreeTwoWeight l (degreeTwoValue l x) = l⁻¹*(Real.sqrt (1-x^2))⁻¹ := by
  unfold degreeTwoWeight degreeTwoValue
  rw [show (1-(1-l+l*x))*(1-l+l*x+2*l-1)=l^2*(1-x^2) by ring,
    Real.sqrt_mul (sq_nonneg l),Real.sqrt_sq hl.le,mul_inv]

theorem degreeTwo_circle_arcsine (l : ℝ) (hl : 0<l) (f : ℝ→ℝ) (hf:Continuous f) :
    (∫ x : CirclePoint, f (degreeTwoValue l (AddCircle.toCircle x:ℂ).re) ∂circleProbability) =
      Real.pi⁻¹ * ∫ x in 1-2*l..1, f x*degreeTwoWeight l x := by
  rw [circleProbability,AddCircle.integral_haarAddCircle,←AddCircle.intervalIntegral_preimage (2*Real.pi) (-Real.pi)]
  have he : -Real.pi+2*Real.pi=Real.pi := by ring
  rw [he]
  have hcos (t : ℝ) : (AddCircle.toCircle (t:CirclePoint):ℂ).re=Real.cos t := by
    simp [circle_toCircle_real,Complex.exp_re,Complex.mul_re,Complex.mul_im]
  simp_rw [hcos]
  let g := fun x : ℝ => f (degreeTwoValue l x)
  change (2*Real.pi)⁻¹ • (∫ t in -Real.pi..Real.pi,g (Real.cos t)) = _
  have hc : Continuous (fun t : ℝ => g (Real.cos t)) := hf.comp (by unfold degreeTwoValue; fun_prop)
  have heven : (∫ t in -Real.pi..0,g (Real.cos t)) = ∫ t in 0..Real.pi,g (Real.cos t) := by
    have H := intervalIntegral.integral_comp_neg (a:=0) (b:=Real.pi) (fun t => g (Real.cos t))
    simpa only [Real.cos_neg,neg_zero] using H.symm
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-Real.pi) 0) (hc.intervalIntegrable 0 Real.pi),heven]
  rw [←Chebyshev.integral_measureT_eq_integral_cos (f:=g),Chebyshev.integral_measureT]
  have H := intervalIntegral.integral_comp_mul_add (a:=(-1:ℝ)) (b:=1) (c:=l) (fun x=>f x*degreeTwoWeight l x) hl.ne' (1-l)
  simp only [smul_eq_mul] at H ⊢
  rw [show l*(-1)+(1-l)=1-2*l by ring, show l*1+(1-l)=1 by ring] at H
  have H' : (∫ x in -1..1, f (degreeTwoValue l x)*degreeTwoWeight l (degreeTwoValue l x)) =
       l⁻¹*∫ x in 1-2*l..1,f x*degreeTwoWeight l x := by
    convert H using 2 <;> simp [degreeTwoValue] <;> ring
  rw [show (fun x => f (degreeTwoValue l x)*degreeTwoWeight l (degreeTwoValue l x))=
      (fun x => l⁻¹*(g x*(Real.sqrt (1-x^2))⁻¹)) by
      funext x; rw [degreeTwoWeight_affine l hl]; unfold g; ring,
      intervalIntegral.integral_const_mul] at H'
  have hI := (mul_left_cancel₀ (inv_ne_zero hl.ne') H')
  simp_rw [Real.sqrt_inv, hI]
  field_simp
  ring


theorem degreeTwoWeight_intervalIntegrable (l : ℝ) (hl : 0<l) :
    IntervalIntegrable (degreeTwoWeight l) volume (1-2*l) 1 := by
  have h : IntervalIntegrable (fun x : ℝ => (Real.sqrt (1-x^2))⁻¹) volume (-1) 1 := by
    simpa only [Real.sqrt_inv] using Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv
  have h' : IntervalIntegrable (fun x => degreeTwoWeight l (degreeTwoValue l x)) volume (-1) 1 := by
    simp_rw [degreeTwoWeight_affine l hl]
    exact h.const_mul _
  have h'' : IntervalIntegrable (fun x => degreeTwoWeight l (degreeTwoValue l (l⁻¹*x))) volume
      ((-1)/l⁻¹) (1/l⁻¹) := h'.comp_mul_left
  have h''' := h''.comp_add_right (l-1)
  convert h''' using 1
  · funext x
    congr 1; unfold degreeTwoValue
    field_simp; ring
  · field_simp; ring
  · field_simp; ring

theorem degreeTwo_integrable (l : ℝ) (hl : 0<l) {f : ℝ→ℝ}
    (hf : Continuous f) : IntervalIntegrable (fun x=>f x*degreeTwoWeight l x) volume (1-2*l) 1 :=
  (degreeTwoWeight_intervalIntegrable l hl).continuousOn_mul hf.continuousOn

end R552
