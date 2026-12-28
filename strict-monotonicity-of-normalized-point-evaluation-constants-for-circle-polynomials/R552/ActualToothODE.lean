module
public import R552.ActualToothODEIntegrals
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_toothKernel_product_integrable {n : ℕ} (p : StrictExponent) {w s : ℂ}
    (hw : ‖w‖<1) (hs : s=1 ∨ s∈(extremalPolynomial n p).roots) :
    Integrable (fun t : CirclePoint => toothKernel w (AddCircle.toCircle t:ℂ)*
      toothKernel s (AddCircle.toCircle t:ℂ)*(toothWeight n p (AddCircle.toCircle t:ℂ):ℂ))
      circleProbability := by
  let f (t : CirclePoint) := toothKernel w (AddCircle.toCircle t:ℂ)
  let g (t : CirclePoint) := toothKernel s (AddCircle.toCircle t:ℂ)*(toothWeight n p (AddCircle.toCircle t:ℂ):ℂ)
  have hf : Continuous f := actual_toothKernel_inside_continuous hw
  have hg : Integrable g circleProbability := actual_toothKernel_root_weight_integrable p hs
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image hf.norm.continuousOn
  have H := hg.bdd_mul hf.aestronglyMeasurable (ae_of_all _ fun t => hC ⟨t,mem_univ _,rfl⟩)
  simpa [f,g,mul_assoc] using H

theorem actual_diskToothHerglotz_ODE {n : ℕ} (hn : 0<n) (p : StrictExponent)
    {w : ℂ} (hw : ‖w‖<1) :
    w*deriv (diskToothHerglotz n p) w=toothAngularCoeff n p w*diskToothHerglotz n p w+1 := by
  classical
  let S := (extremalPolynomial n p).roots.toFinset
  let H := diskToothHerglotz n p w
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  let V (t : CirclePoint) : ℂ := (toothWeight n p (z t):ℂ)
  let T := ∫ t,V t ∂circleProbability
  let c : ℂ := ((p:ℝ):ℂ)/2
  have hcard : S.card=n := by
    rw [Multiset.toFinset_card_of_nodup (actual_extremal_roots_nodup n p)]
    exact actual_extremal_roots_card n p
  have hm : (1+(n:ℂ)*c)*T=1 := by
    unfold T V c z
    rw [integral_complex_ofReal,←mul_div_assoc]
    exact_mod_cast actual_toothWeight_mass hn p
  have h := actual_tooth_integration_by_parts (n:=n) p hw
  rw [actual_circleAverage_haar] at h
  have he (t : CirclePoint) :
      toothKernel w (z t)*toothAngularCoeff n p (z t)*V t=
        toothKernel w (z t)*toothKernel 1 (z t)*V t+
          c*∑ s∈S,toothKernel w (z t)*toothKernel s (z t)*V t := by
    change toothKernel w (z t)*(toothKernel 1 (z t)+c*∑ s∈S,toothKernel s (z t))*V t=_
    rw [←Finset.sum_mul,←Finset.mul_sum]
    ring
  change _=(∫ t,toothKernel w (z t)*toothAngularCoeff n p (z t)*V t ∂circleProbability) at h
  simp_rw [he] at h
  have hInt1 := actual_toothKernel_product_integrable (n:=n) p hw (Or.inl (rfl : (1:ℂ)=1))
  have hIntS (s : ℂ) (hs : s∈S) :=
    actual_toothKernel_product_integrable (n:=n) p hw (Or.inr (by simpa [S] using hs))
  rw [integral_add hInt1 ((integrable_finsetSum S hIntS).const_mul _),integral_const_mul,
    integral_finsetSum S hIntS,actual_toothKernel_product_integral (n:=n) p hw (Or.inl rfl)] at h
  have hS (s : ℂ) (hs : s∈S) :
      (∫ t : CirclePoint,toothKernel w (z t)*toothKernel s (z t)*V t ∂circleProbability)=T+toothKernel s w*H :=
    actual_toothKernel_product_integral (n:=n) p hw (Or.inr (by simpa [S] using hs))
  rw [Finset.sum_congr rfl hS,Finset.sum_add_distrib,Finset.sum_const,←Finset.sum_mul,hcard,nsmul_eq_mul] at h
  change w*deriv (diskToothHerglotz n p) w=T+toothKernel 1 w*H+c*((n:ℂ)*T+
    (∑ s∈S,toothKernel s w)*H) at h
  rw [h]
  unfold toothAngularCoeff
  change _=(toothKernel 1 w+c*∑ s∈S,toothKernel s w)*H+1
  linear_combination hm

def actual_periodic_G_upper (n : ℕ) (p : StrictExponent) (z : ℂ) : ℂ :=
    diskToothG n p (Complex.exp (z*Complex.I))

theorem actual_periodic_G_positive {n : ℕ} (p : StrictExponent) {z : ℂ} (hz : 0<z.im) :
    0<(actual_periodic_G_upper n p z).im := by
  apply diskToothG_positive_im p
  rw [Complex.norm_exp]
  have h : (z*Complex.I).re=-z.im := by simp [Complex.mul_re]
  rw [h,←Real.exp_zero]
  exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr hz)

end R552
