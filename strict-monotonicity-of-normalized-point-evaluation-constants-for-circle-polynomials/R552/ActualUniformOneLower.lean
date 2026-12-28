module
public import R552.ActualCapacityConstants
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def uniformOneCosKernel (ρ u : ℝ) : ℝ :=
  (1-ρ^2)/((1+ρ)^2-4*ρ*u^2)

theorem uniformOneCosKernel_den {ρ u : ℝ} (hρ : 0<ρ) (hρ' : ρ<1) (hu : u∈Icc (-1:ℝ) 1) :
    0<(1+ρ)^2-4*ρ*u^2 := by
  have hs : u^2≤1 := (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr hu)
  nlinarith [mul_le_mul_of_nonneg_left hs hρ.le,sq_pos_of_pos (sub_pos.mpr hρ')]

theorem uniformOneCosKernel_continuous {ρ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1) :
    ContinuousOn (uniformOneCosKernel ρ) (Icc (-1:ℝ) 1) := by
  unfold uniformOneCosKernel
  exact continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul (continuous_id.pow 2).continuousOn))
    (fun u hu=>(uniformOneCosKernel_den hρ hρ' hu).ne')

theorem uniformRadiusR_one_cos {ρ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1) :
    uniformRadiusR 1 ρ=∫ u in 0..1,uniformOneCosKernel ρ u := by
  unfold uniformRadiusR
  rw [uniformMoment_one,circleProbability,AddCircle.integral_haarAddCircle,←AddCircle.intervalIntegral_preimage (2*Real.pi) 0,zero_add]
  change (2*Real.pi)⁻¹*(∫ t in 0..2*Real.pi,uniformWeight 1 (t:CirclePoint)*uniformPoisson ρ (t:CirclePoint))/(2/Real.pi)=_
  let g := uniformOneCosKernel ρ
  let f (t : ℝ) := Real.cos (t/2)
  let d (t : ℝ) := -Real.sin (t/2)/2
  have hd (t : ℝ) : HasDerivAt f (d t) t := by
    have H := (Real.hasDerivAt_cos (t/2)).comp t ((hasDerivAt_id t).div_const 2)
    simpa [f,d,Function.comp_def,div_eq_mul_inv] using H
  have hc : Continuous d := (Real.continuous_sin.comp (continuous_id.div_const 2)).neg.div_const 2
  have hImg : f '' uIcc 0 (2*Real.pi)⊆Icc (-1:ℝ) 1 := by
    rintro u ⟨t,ht,rfl⟩
    exact ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have H := intervalIntegral.integral_comp_mul_deriv' (a:=0) (b:=2*Real.pi)
    (fun x _=>hd x) hc.continuousOn ((uniformOneCosKernel_continuous hρ hρ').mono hImg)
  have hInt : (∫ t in 0..2*Real.pi,uniformWeight 1 (t:CirclePoint)*uniformPoisson ρ (t:CirclePoint))=
      -2*(∫ t in 0..2*Real.pi,(g ∘ f) t*d t) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by positivity)] at ht
    have hs : 0≤Real.sin (t/2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
    change uniformWeight 1 (t:CirclePoint)*uniformPoisson ρ (t:CirclePoint)= -2*((g ∘ f) t*d t)
    unfold uniformWeight
    rw [Real.rpow_one,uniformPoisson_formula hρ,uniformChord_arc,abs_of_nonneg hs]
    unfold f d g uniformOneCosKernel
    simp only [Function.comp_apply]
    have he : (1-ρ)^2+4*ρ*(Real.sin (t/2))^2=(1+ρ)^2-4*ρ*(Real.cos (t/2))^2 := by
      nlinarith [congrArg (fun x:ℝ=>4*ρ*x) (Real.sin_sq_add_cos_sq (t/2))]
    rw [he]
    ring
  rw [hInt,H]
  have he0 : f 0=1 := by simp [f]
  have he1 : f (2*Real.pi)= -1 := by unfold f; rw [show 2*Real.pi/2=Real.pi by ring,Real.cos_pi]
  rw [he0,he1,intervalIntegral.integral_symm]
  have hG : ContinuousOn g (Icc (-1:ℝ) 1) := uniformOneCosKernel_continuous hρ hρ'
  have hL : IntervalIntegrable g volume (-1) 0 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤0)]
    exact hG.mono (Icc_subset_Icc_right (by norm_num))
  have hR : IntervalIntegrable g volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]
    exact hG.mono (Icc_subset_Icc_left (by norm_num))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hL hR
  have hEven : ∫ t in -1..0,g t=∫ t in 0..1,g t := by
    have H := intervalIntegral.integral_comp_neg (f:=g) (a:=0) (b:=1)
    simp only [neg_zero] at H
    rw [←H]
    apply intervalIntegral.integral_congr
    intro t ht
    unfold g uniformOneCosKernel
    simp
  rw [←hsplit,hEven]
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem uniformOneR_rational_substitution {ρ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1) :
    (∫ u in 0..1,uniformOneCosKernel ρ u)=∫ s in 0..1,(1-ρ)/(1-ρ*s^2) := by
  let f (s : ℝ) := (1+ρ)*s/(1+ρ*s^2)
  let d (s : ℝ) := (1+ρ)*(1-ρ*s^2)/(1+ρ*s^2)^2
  have hden (s : ℝ) : 0<1+ρ*s^2 := by positivity
  have hd (s : ℝ) : HasDerivAt f (d s) s := by
    have H := ((hasDerivAt_id s).const_mul (1+ρ)).div
      (((hasDerivAt_id s).pow 2).const_mul ρ |>.const_add 1) (hden s).ne'
    convert H using 1
    · rfl
    · unfold d; simp [id_eq,Pi.pow_apply]; ring
  have hc : Continuous d := (continuous_const.mul (continuous_const.sub (continuous_const.mul (continuous_id.pow 2)))).div
    ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).pow 2) (fun s=>pow_ne_zero _ (hden s).ne')
  have hImg : f '' uIcc (0:ℝ) 1⊆Icc (-1:ℝ) 1 := by
    rintro u ⟨s,hs,rfl⟩
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hs
    have h0 : 0≤f s := by unfold f; positivity [hs.1]
    refine ⟨by linarith,?_⟩
    unfold f
    apply (div_le_iff₀ (hden s)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (show 0≤1-ρ*s by nlinarith [mul_le_mul_of_nonneg_left hs.2 hρ.le])]
  have H := intervalIntegral.integral_comp_mul_deriv' (a:=0) (b:=1) (fun x _=>hd x) hc.continuousOn
    ((uniformOneCosKernel_continuous hρ hρ').mono hImg)
  have h0 : f 0=0 := by simp [f]
  have h1 : f 1=1 := by
    unfold f
    field_simp [show 1+ρ≠0 by positivity]
  rw [h0,h1] at H
  rw [←H]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hs
  have hs2 : s^2≤1 := by nlinarith [mul_self_le_mul_self hs.1 hs.2]
  have hp : 0<1-ρ*s^2 := by nlinarith [mul_le_mul_of_nonneg_left hs2 hρ.le]
  simp only [Function.comp_apply]
  unfold uniformOneCosKernel f d
  have hEq : (1+ρ)^2-4*ρ*(((1+ρ)*s/(1+ρ*s^2))^2)=(1+ρ)^2*(1-ρ*s^2)^2/(1+ρ*s^2)^2 := by
    field_simp [(hden s).ne']
    ring
  rw [hEq]
  field_simp [(hden s).ne',hp.ne',show 1+ρ≠0 by positivity]
  <;> ring

theorem uniformRadiusR_one_deficit {ρ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1) :
    1-uniformRadiusR 1 ρ=∫ s in 0..1,ρ*(1-s^2)/(1-ρ*s^2) := by
  rw [uniformRadiusR_one_cos hρ hρ',uniformOneR_rational_substitution hρ hρ']
  have hden (s : ℝ) (hs : s∈Icc 0 1) : 0<1-ρ*s^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show s^2≤1 by nlinarith [mul_self_le_mul_self hs.1 hs.2]) hρ.le]
  have hI : IntervalIntegrable (fun s:ℝ=>(1-ρ)/(1-ρ*s^2)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]
    exact continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul (continuous_id.pow 2).continuousOn)) (fun s hs=>(hden s hs).ne')
  calc
    _=(∫ s in (0:ℝ)..1,(1:ℝ))-(∫ s in (0:ℝ)..1,(1-ρ)/(1-ρ*s^2)) := by norm_num
    _=_ := by
      rw [←intervalIntegral.integral_sub intervalIntegrable_const hI]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hs
      field_simp [(hden s hs).ne']
      <;> ring

end R552
