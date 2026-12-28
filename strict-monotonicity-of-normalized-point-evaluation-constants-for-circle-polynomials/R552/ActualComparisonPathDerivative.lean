module
public import R552.ActualComparisonChannel
public import R552.ActualLogPotentialTrace
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def actualChannelVelocity (n : ℕ) (hn : 0<n) (p : StrictExponent) (j : ℕ) (η : ℝ) : ℂ :=
    ((Real.pi*p:ℝ):ℂ)*diskToothHerglotz n p (periodicExp (actualComparisonChannel n hn p j η))/
      (uniformHeightR (p:ℝ) η:ℝ)

def actualComparisonChord (z : ℂ) : ℂ := -periodicExp z/(1-periodicExp z)^2

def actualComparisonU (z : ℂ) : ℝ := ((1+periodicExp z)/(1-periodicExp z)).re

def actualComparisonEnergyPath (n : ℕ) (hn : 0<n) (p : StrictExponent) (j : ℕ) (η : ℝ) : ℝ :=
    toothSlope n p*(actualAngularLogPotential n p (actualComparisonChannel n hn p j η)).re+
      actualComparisonU (actualComparisonChannel n hn p j η)/2

theorem actualUniformChannel_Herglotz (p : StrictExponent) (j : ℕ) {η : ℝ} (hη : 0<η) :
    uniformHerglotz (p:ℝ) (periodicExp (((j:ℝ)*(2*Real.pi):ℝ)+(2*Real.pi*η:ℝ)*Complex.I))=
      (uniformMoment (p:ℝ)*uniformHeightR (p:ℝ) η:ℝ) := by
  rw [add_comm]
  have h := periodicExp_int_period (((2*Real.pi*η:ℝ):ℂ)*Complex.I) (j:ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  exact uniformHerglotz_height (by linarith [p.2]) hη

theorem actualComparisonChannel_derivative {n : ℕ} (hn : 0<n) (p : StrictExponent) {j : ℕ}
    (hj : 1≤j) (hj' : j≤n) {η : ℝ} (hη : 0<η) :
    HasDerivAt (actualComparisonChannel n hn p j) (Complex.I*actualChannelVelocity n hn p j η) η := by
  let u : ℂ := ((j:ℝ)*(2*Real.pi):ℝ)+(2*Real.pi*η:ℝ)*Complex.I
  have hu : u∈upperHalfPlane := by simp [u,upperHalfPlane,Complex.add_im,Complex.mul_im,Real.pi_pos,hη]
  have hdom := actualComparisonChannel_domain p hj hj' hη
  have hlin : HasDerivAt (fun y : ℝ=>((j:ℝ)*(2*Real.pi):ℝ)+(2*Real.pi*y:ℝ)*Complex.I)
      (((2*Real.pi:ℝ):ℂ)*Complex.I) η := by
    have h := ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=η)).const_mul (((2*Real.pi:ℝ):ℂ))).mul_const Complex.I
    have H := h.const_add (((j:ℝ)*(2*Real.pi):ℝ):ℂ)
    simpa only [id_eq,mul_one,Complex.ofRealCLM_apply,Complex.ofReal_one,smul_eq_mul,one_mul,Complex.ofReal_mul] using H
  have h1 := ((uniformToothMap_derivative p.2 hu).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt η hlin
  have h2 := ((actualToothInverse_derivative hn p hdom).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt η h1
  simp only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul] at h2
  convert h2 using 1
  · rfl
  · unfold actualChannelVelocity uniformForcing
    rw [←show actualComparisonChannel n hn p j η=actualToothInverse n hn p (actualUniformChannel p j η) from rfl]
    rw [show uniformHerglotz (p:ℝ) (periodicExp u)=(uniformMoment (p:ℝ)*uniformHeightR (p:ℝ) η:ℝ) from actualUniformChannel_Herglotz p j hη]
    push_cast
    have hK : (uniformMoment (p:ℝ):ℂ)≠0 := by exact_mod_cast (uniformMoment_positive (by linarith [p.2] : 0<(p:ℝ))).ne'
    have hR : (uniformHeightR (p:ℝ) η:ℂ)≠0 := by exact_mod_cast (actual_uniformHeightR_range (by linarith [p.2] : 0<(p:ℝ)) hη).1.ne'
    field_simp [hK,hR]

theorem actualComparisonChord_cos {z : ℂ} (hz : z∈upperHalfPlane) :
    actualComparisonChord z=1/(2*(1-Complex.cos z)) := by
  let w := periodicExp z
  have hw0 : w≠0 := Complex.exp_ne_zero _
  have hw1 : w≠1 := by intro h; have H : ‖w‖<1 := periodicExp_norm_lt hz; rw [h,norm_one] at H; linarith
  have hcos : w+w⁻¹=2*Complex.cos z := by rw [Complex.cos]; unfold w periodicExp; rw [←Complex.exp_neg]; ring
  have he : (1-w)^2= -2*w*(1-Complex.cos z) := by
    field_simp [hw0] at hcos
    linear_combination hcos
  have hc : 1-Complex.cos z≠0 := by
    intro h
    rw [h,mul_zero] at he
    exact pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hw1)) he
  unfold actualComparisonChord
  change -w/(1-w)^2=_
  rw [he]
  field_simp [hw0,hc]

theorem actualComparisonU_chain {z : ℂ} (hz : z∈upperHalfPlane) {η : ℝ} {u : ℝ→ℂ} {v : ℂ}
    (hu : u η=z) (hd : HasDerivAt u (Complex.I*v) η) :
    HasDerivAt (fun η=>actualComparisonU (u η)) (2* (actualComparisonChord z*v).re) η := by
  let w := periodicExp z
  have hw1 : w≠1 := by intro h; have H : ‖w‖<1 := periodicExp_norm_lt hz; rw [h,norm_one] at H; linarith
  have hnum := (periodicExp_derivative z).const_add 1
  have hden := (hasDerivAt_const z (1:ℂ)).sub (periodicExp_derivative z)
  have H := hnum.div hden (sub_ne_zero.mpr (Ne.symm hw1))
  have hA : HasDerivAt (fun z : ℂ=>(1+periodicExp z)/(1-periodicExp z)) (2*Complex.I*w/(1-w)^2) z := by
    convert H using 1
    dsimp [w]
    ring
  rw [←hu] at hA
  have h := (hA.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt η hd
  have h' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt η h
  simp only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,Complex.reCLM_apply] at h'
  convert h' using 1
  · rfl
  · unfold actualComparisonChord
    have H : Complex.I*v*(2*Complex.I*w/(1-w)^2)=2*(-w/(1-w)^2*v) := by
      ring_nf
      simp [Complex.I_sq]
    rw [H,Complex.mul_re]
    norm_num [Complex.mul_re]
    rfl

theorem actualComparisonEnergyPath_derivative {n : ℕ} (hn : 0<n) (p : StrictExponent) {j : ℕ}
    (hj : 1≤j) (hj' : j≤n) {η : ℝ} (hη : 0<η) :
    HasDerivAt (actualComparisonEnergyPath n hn p j)
      (actualComparisonChord (actualComparisonChannel n hn p j η)*actualChannelVelocity n hn p j η*
        (1-(actualComparisonLambda n p*uniformHeightR (p:ℝ) η:ℝ)*actualChannelVelocity n hn p j η)).re η := by
  let z := actualComparisonChannel n hn p j η
  let v := actualChannelVelocity n hn p j η
  let H := diskToothHerglotz n p (periodicExp z)
  let C := actualComparisonChord z
  have hz := actualComparisonChannel_upper hn p hj hj' hη
  have hd := actualComparisonChannel_derivative hn p hj hj' hη
  have hS := ((actualAngularLogPotential_derivative (n:=n) p hz).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt η hd
  have Hs := Complex.reCLM.hasFDerivAt.comp_hasDerivAt η hS
  simp only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,Complex.reCLM_apply] at Hs
  have hu := actualComparisonU_chain hz rfl hd
  have h := (Hs.const_mul (toothSlope n p)).add (hu.div_const 2)
  convert h using 1
  · rfl
  · change (C*v*(1-(actualComparisonLambda n p*uniformHeightR (p:ℝ) η:ℝ)*v)).re=
      toothSlope n p*(Complex.I*v*(-(Complex.I*periodicExp z)*H/(1-periodicExp z)^2)).re+2*(C*v).re/2
    have he : Complex.I*v*(-(Complex.I*periodicExp z)*H/(1-periodicExp z)^2)= -C*v*H := by
      unfold C actualComparisonChord
      ring_nf
      simp [Complex.I_sq]
    have hH : (toothSlope n p:ℝ)*H=(actualComparisonLambda n p*uniformHeightR (p:ℝ) η:ℝ)*v := by
      unfold v actualChannelVelocity actualComparisonLambda
      change (toothSlope n p:ℝ)*H=(toothSlope n p/(Real.pi*p)*uniformHeightR (p:ℝ) η:ℝ)*((Real.pi*p:ℝ)*H/(uniformHeightR (p:ℝ) η:ℝ))
      push_cast
      field_simp [show (Real.pi:ℂ)≠0 from by exact_mod_cast Real.pi_ne_zero,
        show (p:ℝ)≠0 by linarith [p.2],
        show (uniformHeightR (p:ℝ) η:ℂ)≠0 from by exact_mod_cast (actual_uniformHeightR_range (by linarith [p.2] : 0<(p:ℝ)) hη).1.ne']
    rw [he]
    have hX : C*v*(1-(actualComparisonLambda n p*uniformHeightR (p:ℝ) η:ℝ)*v)=
        C*v-(toothSlope n p:ℝ)*(C*v*H) := by rw [←hH]; ring
    rw [hX]
    simp only [Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring

end R552
