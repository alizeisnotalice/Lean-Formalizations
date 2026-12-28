module
public import R552.ActualSmallTanh
public import R552.ActualSmallExponentNumericalBudget
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology

def smallAnglePrimitive (θ y:ℝ) : ℝ :=
  if θ=0 then smallTanh (y/2) else (2/Real.sin θ)*Real.arctan (Real.tan (θ/2)*smallTanh (y/2))

theorem smallAnglePrimitive_deriv {θ:ℝ} (hθ:0≤θ) (hθ':θ<Real.pi/2) (y:ℝ) :
    HasDerivAt (smallAnglePrimitive θ) (1/(Real.cosh y+Real.cos θ)) y := by
  let t:=y/2
  have ht := (hasDerivAt_id y).div_const 2
  have H := (smallTanh_deriv t).comp y ht
  have H' : HasDerivAt (fun y:ℝ=>smallTanh (y/2)) ((1-smallTanh t^2)/2) y := by
    convert H using 1 <;> simp [t,Function.comp_def] <;> ring
  have C : Real.cosh y=Real.cosh t^2+Real.sinh t^2 := by rw [show y=2*t by dsimp [t];ring,Real.cosh_two_mul]
  have hcs := Real.cosh_sq_sub_sinh_sq t
  by_cases he:θ=0
  · rw [show smallAnglePrimitive θ=(fun y=>smallTanh (y/2)) by funext y; simp [smallAnglePrimitive,he],he,Real.cos_zero]
    convert H' using 1
    rw [C]
    unfold smallTanh
    field_simp [show Real.cosh t≠0 from (Real.cosh_pos t).ne',show Real.cosh t^2+Real.sinh t^2+1≠0 by positivity]
    nlinarith [sq_nonneg (Real.cosh t^2-Real.sinh t^2-1)]
  · rw [show smallAnglePrimitive θ=(fun y=>(2/Real.sin θ)*Real.arctan (Real.tan (θ/2)*smallTanh (y/2))) by funext y; simp [smallAnglePrimitive,he]]
    have hp : 0<θ := lt_of_le_of_ne hθ (Ne.symm he)
    let a:=θ/2
    have ha : 0<a := by dsimp [a]; positivity
    have ha' : a<Real.pi/2 := by dsimp [a]; linarith [Real.pi_pos]
    have hsin : 0<Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])
    have hcos : 0<Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],ha'⟩
    have hD := ((Real.hasDerivAt_arctan (Real.tan a*smallTanh t)).comp y (H'.const_mul (Real.tan a))).const_mul (2/Real.sin θ)
    convert hD using 1
    · rfl
    have hs : Real.sin θ=2*Real.sin a*Real.cos a := by rw [show θ=2*a by dsimp [a];ring,Real.sin_two_mul]
    have hc : Real.cos θ=Real.cos a^2-Real.sin a^2 := by rw [show θ=2*a by dsimp [a];ring,Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq a]
    have hden : 0<Real.cosh y+Real.cos θ := by linarith [Real.one_le_cosh y,Real.cos_pos_of_mem_Ioo (show θ∈Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],hθ'⟩)]
    change 1/(Real.cosh y+Real.cos θ)=(2/Real.sin θ)*(1/(1+(Real.tan a*smallTanh t)^2)*(Real.tan a*((1-smallTanh t^2)/2)))
    rw [Real.tan_eq_sin_div_cos,smallTanh,C,hc,hs]
    have hsa : 0<Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
    have hch : 0<Real.cosh t := Real.cosh_pos t
    field_simp [hcos.ne',hsa.ne',hch.ne',show Real.cosh t^2+Real.sinh t^2+(Real.cos a^2-Real.sin a^2)≠0 from by rw [←C,←hc]; exact hden.ne']
    nlinarith [Real.sin_sq_add_cos_sq a,
      congrArg (fun z:ℝ=>z*(Real.cosh t^2+Real.sinh t^2)) (Real.sin_sq_add_cos_sq a),
      congrArg (fun z:ℝ=>z*(Real.cos a^2-Real.sin a^2)) hcs]

theorem smallAnglePrimitive_range {θ y:ℝ} (hθ:0≤θ) (hθ':θ<Real.pi/2) (hy:0≤y) :
    0≤smallAnglePrimitive θ y ∧ smallAnglePrimitive θ y≤angleFactor θ := by
  by_cases he:θ=0
  · simp only [smallAnglePrimitive,angleFactor,he,if_pos]
    exact smallTanh_range (by positivity)
  · simp only [smallAnglePrimitive,angleFactor,if_neg he]
    have hp : 0<θ := lt_of_le_of_ne hθ (Ne.symm he)
    have hs : 0<Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])
    have ha : 0≤Real.tan (θ/2) := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity) (by linarith [Real.pi_pos])
    have H := smallTanh_range (show 0≤y/2 by positivity)
    have hu : 0≤Real.tan (θ/2)*smallTanh (y/2) := mul_nonneg ha H.1
    have hU : Real.tan (θ/2)*smallTanh (y/2)≤Real.tan (θ/2) := mul_le_of_le_one_right ha H.2
    have hA := Real.arctan_mono hU
    rw [Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at hA
    constructor
    · exact mul_nonneg (by positivity) (Real.arctan_nonneg.mpr hu)
    · calc _≤(2/Real.sin θ)*(θ/2) := mul_le_mul_of_nonneg_left hA (by positivity)
           _=_ := by ring

theorem smallAnglePrimitive_zero (θ:ℝ) : smallAnglePrimitive θ 0=0 := by
  simp [smallAnglePrimitive,smallTanh_zero]

end R552
