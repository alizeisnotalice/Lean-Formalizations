module
public import R552.ActualComparisonBoundary
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem actualToothMap_mid_reflect {n : ℕ} (p : StrictExponent) {z : ℂ} (hz : z∈upperHalfPlane) :
    actualToothMap n p ((2*Real.pi:ℝ)-conj z)=(toothPeriod n p:ℝ)-conj (actualToothMap n p z) := by
  rw [show ((2*Real.pi:ℝ):ℂ)-conj z= -conj z+(2*Real.pi:ℝ) by ring,actualToothMap_period,actualToothMap_reflect p hz]
  unfold toothPeriod toothSlope
  ring

theorem uniformToothMap_mid_reflect {n : ℕ} {p : ℝ} (hp : 1<p) {z : ℂ} (hz : z∈upperHalfPlane) :
    uniformToothMap p (((n+1:ℝ)*(2*Real.pi):ℝ)-conj z)=
      ((2*uniformOffset p+(n+1:ℝ)*uniformPeriod p:ℝ):ℂ)-conj (uniformToothMap p z) := by
  have h := actual_uniformMap_int_period p (-conj z) (n+1:ℤ)
  rw [Int.cast_add,Int.cast_natCast,Int.cast_one] at h
  rw [uniformToothMap_reflect hp hz] at h
  rw [show (((n+1:ℝ)*(2*Real.pi):ℝ):ℂ)-conj z= -conj z+((n+1:ℝ)*(2*Real.pi):ℝ) by ring,h]
  push_cast
  ring

theorem actualComparisonL_mid_reflect {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2≤(p:ℝ))
    {z : ℂ} (hz : z∈upperHalfPlane) (h0 : 0≤z.re) (h1 : z.re≤2*Real.pi) :
    actualComparisonL n p ((2*Real.pi:ℝ)-conj z)=((n+1:ℝ):ℂ)-conj (actualComparisonL n p z) := by
  have hdom := actualComparisonL_domain hn p hp hz h0 h1
  let u := uniformToothInverse (p:ℝ) p.2 (actualToothMap n p z)
  have hu := uniformToothInverse_right p.2 hdom
  let v := (((n+1:ℝ)*(2*Real.pi):ℝ):ℂ)-conj u
  have hv : v∈upperHalfPlane := by
    have H : 0<u.im := hu.1
    simpa [v,upperHalfPlane,Complex.sub_im] using H
  have h := uniformToothMap_mid_reflect (n:=n) p.2 hu.1
  rw [hu.2] at h
  have he : 2*uniformOffset (p:ℝ)+(n+1:ℝ)*uniformPeriod (p:ℝ)=toothPeriod n p := by
    unfold uniformOffset uniformPeriod; rw [actual_toothPeriod_eq]; ring
  rw [he,←actualToothMap_mid_reflect p hz] at h
  have hh := uniformToothInverse_left p.2 hv
  rw [show uniformToothMap (p:ℝ) v=actualToothMap n p ((2*Real.pi:ℝ)-conj z) from h] at hh
  unfold actualComparisonL
  rw [hh]
  change v/(2*Real.pi:ℝ)=((n+1:ℝ):ℂ)-conj (u/(2*Real.pi:ℝ))
  unfold v
  rw [map_div₀,Complex.conj_ofReal]
  push_cast
  field_simp [Real.pi_ne_zero,show (Real.pi:ℂ)≠0 from by exact_mod_cast Real.pi_ne_zero]

theorem actualComparisonL_midline {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2≤(p:ℝ))
    {y : ℝ} (hy : 0<y) :
    (actualComparisonL n p ((Real.pi:ℂ)+(y:ℂ)*Complex.I)).re=(n+1:ℝ)/2 := by
  let z := (Real.pi:ℂ)+(y:ℂ)*Complex.I
  have hz : z∈upperHalfPlane := by simp [z,upperHalfPlane,Complex.add_im,Complex.mul_im,hy]
  have h := actualComparisonL_mid_reflect hn p hp hz (by simp [z,Complex.add_re,Complex.mul_re,Real.pi_pos.le])
    (by simp [z,Complex.add_re,Complex.mul_re]; linarith [Real.pi_pos])
  have hZ : ((2*Real.pi:ℝ):ℂ)-conj z=z := by
    apply Complex.ext <;> simp [z,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im] <;> ring
  rw [hZ] at h
  have H := congrArg Complex.re h
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.conj_re] at H
  change (actualComparisonL n p z).re=(n+1:ℝ)/2
  linarith

end R552
