module
public import R564R566.ParameterJensen
public import R564R566.ParameterCylinder
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
namespace PTZ.R564R566

variable {G I Ω : Type*} [AddCommGroup G] [Fintype I] [MeasurableSpace Ω]

def shiftedProduct (T : G  →  Ω  →  Ω) (f : I  →  Ω  →  ComplexDisk)
    (a:I → G) (n:ℤ) (x:Ω) : ℂ :=
  ∏ i, (f i (T (n • a i) x) : ℂ)

theorem shiftedProduct_norm_le (T : G  →  Ω  →  Ω) (f : I  →  Ω  →  ComplexDisk)
    (a:I → G) (n:ℤ) (x:Ω) : ‖shiftedProduct T f a n x‖ ≤ 1 := by
  unfold shiftedProduct
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _=>norm_nonneg _) (fun _ _=>disk_norm_le _)

def lastAverage (T : G  →  Ω  →  Ω) (f : I  →  Ω  →  ComplexDisk) (a:I → G)
    (last:G) (w:IntWeights) (g:Ω → ℂ) (x:Ω) : ℂ :=
  intAverage w (fun n=>shiftedProduct T f a n x*g (T (n • last) x))

def lastDual (T : G  →  Ω  →  Ω) (f : I  →  Ω  →  ComplexDisk) (a:I → G)
    (last:G) (w:IntWeights) (φ:Ω → ComplexDisk) (x:Ω) : ℂ :=
  intAverage w (fun s=>(φ (T ((-s) • last) x):ℂ)*
    ∏ i, star (f i (T (s • (a i-last)) x):ℂ))

theorem lastDual_integrand_norm_le (T : G  →  Ω  →  Ω) (f : I  →  Ω  →  ComplexDisk) (a:I → G)
    (last:G) (φ:Ω → ComplexDisk) (s:ℤ) (x:Ω) :
    ‖(φ (T ((-s) • last) x):ℂ)*(∏ i,star (f i (T (s • (a i-last)) x):ℂ))‖ ≤ 1 := by
  rw [norm_mul,norm_prod]
  apply mul_le_one₀ (disk_norm_le _) (by positivity)
  exact Finset.prod_le_one₀ (fun _ _=>norm_nonneg _) (fun _ _=>by simpa using disk_norm_le _)

theorem lastDual_norm_le (T : G  →  Ω  →  Ω) (f : I  →  Ω  →  ComplexDisk) (a:I → G)
    (last:G) (w:IntWeights) (hw:IsFiniteProb w) (φ:Ω → ComplexDisk) (x:Ω) :
    ‖lastDual T f a last w φ x‖ ≤ 1 :=
  intAverage_prob_norm_le w hw _ 1 (fun s=>lastDual_integrand_norm_le T f a last φ s x)

theorem lastAverage_norm_le (T : G  →  Ω  →  Ω) (f : I  →  Ω  →  ComplexDisk) (a:I → G)
    (last:G) (w:IntWeights) (hw:IsFiniteProb w) (g:Ω → ℂ)
    (hg:∀ x,‖g x‖≤1) (x:Ω) :
    ‖lastAverage T f a last w g x‖≤1 := by
  apply intAverage_prob_norm_le w hw
  intro n
  rw [norm_mul]
  exact mul_le_one₀ (shiftedProduct_norm_le T f a n x) (norm_nonneg _) (hg _)

def reducedAverage (T : G  →  Ω  →  Ω) (f : I  →  Ω  →  ComplexDisk) (a:I → G)
    (last:G) (α β w:IntWeights) (φ:Ω → ComplexDisk) (x:Ω) : ℂ :=
  intAverage α (fun d=>intAverage w (fun s=>
    (φ (T ((d-s) • last) x):ℂ) *
      orderCylinderAverage a last d β (orbitEncode T (orbitPair T f a last s) x)))

/-- Exact cancellation when translating the upper sample by the lower tail.
The outer test φ no longer depends on the lower h. -/
theorem shift_cancellation (T : G  →  Ω  →  Ω) (f : I  →  Ω  →  ComplexDisk)
    (hadd:∀ h k x,T (h+k) x=T h (T k x)) (a:I → G)
    (last:G) (φ:Ω → ComplexDisk) (d h s:ℤ) (x:Ω) :
    shiftedProduct T f a (d+h) x *
      (φ (T ((-(s+h)) • last) (T ((d+h) • last) x)) : ℂ) *
      (∏ i, star (f i (T ((s+h) • (a i-last)) (T ((d+h) • last) x)) : ℂ)) =
    (φ (T ((d-s) • last) x):ℂ) *
      orderCylinder a last d h (orbitEncode T (orbitPair T f a last s) x) := by
  rw [orderCylinder_actual T f hadd]
  unfold shiftedProduct
  rw [Finset.prod_mul_distrib]
  have he1 : (-(s+h)) • last + (d+h) • last = (d-s) • last := by
    simp only [neg_zsmul,add_zsmul,sub_zsmul]; abel
  rw [←hadd,he1]
  have he2 : ∀ i, (s+h) • (a i-last)+(d+h) • last =
      (s+h) • a i+(d-s) • last := by
    intro i; simp only [smul_sub,add_zsmul,sub_zsmul]; abel
  simp_rw [←hadd,he2]
  ring

/-- Exact law replacement and Fubini at finite samples; bound is pointwise, with
support hypotheses only on the actual lower tail. -/
theorem lower_reduction_pointwise (T : G  →  Ω  →  Ω) (f : I  →  Ω  →  ComplexDisk)
    (hadd:∀ h k x,T (h+k) x=T h (T k x)) (a:I → G) (last:G) (α β w:IntWeights)
    (hα:IsFiniteProb α) (hβ:IsFiniteProb β) (hw:IsFiniteProb w) (φ:Ω → ComplexDisk)
    (η:ℝ) (herr:∀ h∈β.coeff.support, lawL1 (lawTranslate h w-w) ≤ η) (x:Ω) :
    ‖lastAverage T f a last (α*β) (lastDual T f a last w φ) x -
        reducedAverage T f a last α β w φ x‖ ≤ η := by
  let F : ℤ → ℤ → ℤ → ℂ := fun d h s =>
    shiftedProduct T f a (d+h) x *
       (φ (T ((-s) • last) (T ((d+h) • last) x)) : ℂ) *
       (∏ i, star (f i (T (s • (a i-last)) (T ((d+h) • last) x)) : ℂ))
  have hF : ∀ d h s,‖F d h s‖ ≤ 1 := by
    intro d h s
    change ‖_ * _ * _‖≤1
    rw [mul_assoc,norm_mul]
    exact mul_le_one₀ (shiftedProduct_norm_le T f a (d+h) x) (norm_nonneg _)
      (lastDual_integrand_norm_le T f a last φ s _)
  have hActual : lastAverage T f a last (α*β) (lastDual T f a last w φ) x =
      intAverage α (fun d=>intAverage β (fun h=>intAverage w (F d h))) := by
    rw [lastAverage,intAverage_convolution]
    congr 1
    funext d; congr 1
    funext h
    rw [lastDual,←intAverage_mul_left]
    congr 1; funext s
    exact (mul_assoc _ _ _).symm
  have hReduced : reducedAverage T f a last α β w φ x =
      intAverage α (fun d=>intAverage β (fun h=>intAverage w (fun s=>F d h (s+h)))) := by
    unfold reducedAverage
    congr 1; funext d
    rw [intAverage_comm β w]
    congr 1; funext s
    unfold orderCylinderAverage
    rw [←intAverage_mul_left]
    congr 1; funext h
    exact (shift_cancellation T f hadd a last φ d h s x).symm
  rw [hActual,hReduced,←intAverage_fun_sub]
  apply intAverage_prob_norm_le α hα
  intro d
  rw [←intAverage_fun_sub]
  apply intAverage_prob_support_norm_le β hβ
  intro h hh
  rw [norm_sub_rev]
  exact (intAverage_translation_error w (F d h) h (hF d h)).trans (herr h hh)

/-- Jensen removes the bounded outer factor without losing dependence on lower
choices: the residual is the squared norm of the actual cylinder difference. -/
theorem reduced_difference_square (T : G  →  Ω  →  Ω) (f : I  →  Ω  →  ComplexDisk)
    (a:I → G) (last:G) (α β β' w:IntWeights) (hα:IsFiniteProb α) (hw:IsFiniteProb w)
    (φ:Ω → ComplexDisk) (x:Ω) :
    ‖reducedAverage T f a last α β w φ x -
        reducedAverage T f a last α β' w φ x‖^2 ≤
    intAverage α (fun d=>intAverage w (fun s=>
      ‖orderCylinderAverage a last d β (orbitEncode T (orbitPair T f a last s) x) -
       orderCylinderAverage a last d β' (orbitEncode T (orbitPair T f a last s) x)‖^2)) := by
  unfold reducedAverage
  rw [←intAverage_fun_sub]
  refine (intAverage_jensen_square α hα _).trans ?_
  apply intAverage_fun_mono α hα
  intro d hd
  rw [←intAverage_fun_sub]
  refine (intAverage_jensen_square w hw _).trans ?_
  apply intAverage_fun_mono w hw
  intro s hs
  rw [←mul_sub,norm_mul,mul_pow]
  have hφ : ‖(φ (T ((d-s) • last) x):ℂ)‖^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (disk_norm_le (φ (T ((d-s) • last) x))) 2
  exact mul_le_of_le_one_left (sq_nonneg _) hφ

end PTZ.R564R566
