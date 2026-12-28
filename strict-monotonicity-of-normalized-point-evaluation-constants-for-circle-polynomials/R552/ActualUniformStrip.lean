module
public import R552.ActualUniformInverse
public import R552.ActualToothStrip
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem uniformToothMap_reflect {p : ℝ} (hp : 1<p) {z : ℂ} (hz : z∈upperHalfPlane) :
    uniformToothMap p (-conj z)=((2*uniformOffset p:ℝ):ℂ)-conj (uniformToothMap p z) := by
  let w := periodicExp z
  have hw : ‖w‖<1 := periodicExp_norm_lt hz
  have hH : 0<(uniformHerglotz p w).re := uniformHerglotz_positive_re (by linarith) hw
  have hlogH : Complex.log (uniformHerglotz p (periodicExp (-conj z)))=
      conj (Complex.log (uniformHerglotz p w)) := by
    rw [periodicExp_reflect,actual_uniformHerglotz_conj,Complex.log_conj _
      (Complex.slitPlane_arg_ne_pi (Or.inl hH))]
  have hf : periodicRootLog 1 (-conj z)=conj (periodicRootLog 1 z) := by
    unfold periodicRootLog
    rw [periodicExp_reflect,div_one,div_one]
    have ht : (1-w).re>0 := by simp [Complex.sub_re]; exact (Complex.re_le_norm w).trans_lt hw
    rw [←Complex.log_conj _ (Complex.slitPlane_arg_ne_pi (Or.inl ht))]
    simp [w]
  unfold uniformToothMap uniformOffset
  rw [hf,hlogH]
  simp only [map_add,map_sub,map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

theorem uniformToothMap_axis {p : ℝ} (hp : 1<p) {y : ℝ} (hy : 0<y) :
    (uniformToothMap p ((y:ℂ)*Complex.I)).re=uniformOffset p := by
  let z := (y:ℂ)*Complex.I
  have hz : z∈upperHalfPlane := by simpa [z,upperHalfPlane,Complex.mul_im] using hy
  have h := uniformToothMap_reflect hp hz
  have he : -conj z=z := by unfold z; simp
  rw [he] at h
  have H := congrArg Complex.re h
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.conj_re] at H
  linarith

theorem uniformToothMap_horizontal_derivative {p : ℝ} (hp : 1<p) {y : ℝ} (hy : 0<y) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (uniformToothMap p ((t:ℂ)+(y:ℂ)*Complex.I)).re)
      (uniformForcing p/uniformHerglotz p (periodicExp ((x:ℂ)+(y:ℂ)*Complex.I))).re x := by
  have hz : (x:ℂ)+(y:ℂ)*Complex.I∈upperHalfPlane := by simpa [upperHalfPlane,Complex.add_im,Complex.mul_im] using hy
  have h := ((uniformToothMap_derivative hp hz).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x
    ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt).add_const ((y:ℂ)*Complex.I))
  have H := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  simp only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,
    Complex.ofRealCLM_apply,Complex.reCLM_apply,Complex.ofReal_one,one_mul] at H
  exact H

theorem uniformToothMap_horizontal_strictMono {p : ℝ} (hp : 1<p) {y : ℝ} (hy : 0<y) :
    StrictMono (fun t : ℝ => (uniformToothMap p ((t:ℂ)+(y:ℂ)*Complex.I)).re) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(uniformToothMap_horizontal_derivative hp hy t).deriv,←(uniformToothMap_derivative hp (z:=((t:ℂ)+(y:ℂ)*Complex.I)) (by simpa [upperHalfPlane,Complex.add_im,Complex.mul_im] using hy)).deriv]
  exact uniformToothMap_deriv_re_pos hp (by simpa [upperHalfPlane,Complex.add_im,Complex.mul_im] using hy)

theorem uniformToothMap_channels {p : ℝ} (hp : 1<p) (k : ℤ) {y : ℝ} (hy : 0<y) :
    (uniformToothMap p (((k:ℝ)*(2*Real.pi):ℝ)+(y:ℂ)*Complex.I)).re=uniformOffset p+(k:ℝ)*uniformPeriod p := by
  rw [add_comm,actual_uniformMap_int_period,Complex.add_re,Complex.ofReal_re,uniformToothMap_axis hp hy]

theorem uniformToothMap_center {p : ℝ} (hp : 1<p) {y : ℝ} (hy : 0<y) :
    (uniformToothMap p ((Real.pi:ℂ)+(y:ℂ)*Complex.I)).re=Real.pi := by
  let z := (Real.pi:ℂ)+(y:ℂ)*Complex.I
  have hz : z∈upperHalfPlane := by simpa [z,upperHalfPlane,Complex.add_im,Complex.mul_im] using hy
  have he : -conj z+((1:ℝ)*(2*Real.pi):ℝ)=z := by
    apply Complex.ext <;> simp [z,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring
  have h := actual_uniformMap_int_period p (-conj z) 1
  rw [Int.cast_one,he,uniformToothMap_reflect hp hz] at h
  have H := congrArg Complex.re h
  simp only [Complex.add_re,Complex.sub_re,Complex.conj_re,Complex.ofReal_re,one_mul,uniformOffset,uniformPeriod] at H
  change _=Real.pi
  nlinarith

theorem uniformToothMap_vertical_strip_iff {p : ℝ} (hp : 1<p) {z : ℂ} (hz : z∈upperHalfPlane) (k l : ℤ) :
    ((k:ℝ)*(2*Real.pi)<z.re ∧ z.re<(l:ℝ)*(2*Real.pi)) ↔
    (uniformOffset p+(k:ℝ)*uniformPeriod p<(uniformToothMap p z).re ∧
      (uniformToothMap p z).re<uniformOffset p+(l:ℝ)*uniformPeriod p) := by
  let y := z.im
  have hy : 0<y := hz
  let f (t : ℝ) := (uniformToothMap p ((t:ℂ)+(y:ℂ)*Complex.I)).re
  have hm : StrictMono f := uniformToothMap_horizontal_strictMono hp hy
  have hk : f ((k:ℝ)*(2*Real.pi))=uniformOffset p+(k:ℝ)*uniformPeriod p := uniformToothMap_channels hp k hy
  have hl : f ((l:ℝ)*(2*Real.pi))=uniformOffset p+(l:ℝ)*uniformPeriod p := uniformToothMap_channels hp l hy
  have hZ : (z.re:ℂ)+(y:ℂ)*Complex.I=z := by
    apply Complex.ext <;> simp [y,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  rw [←hZ]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
  change _ ↔ uniformOffset p+(k:ℝ)*uniformPeriod p<f z.re ∧ f z.re<uniformOffset p+(l:ℝ)*uniformPeriod p
  rw [←hk,←hl,hm.lt_iff_lt,hm.lt_iff_lt]

theorem uniformToothDomain_channel {p : ℝ} (hp : 1<p) (j : ℤ) (y : ℝ) :
    ((uniformOffset p+(j:ℝ)*uniformPeriod p:ℝ):ℂ)+(y:ℂ)*Complex.I∈uniformToothDomain p := by
  intro k hk
  have hb : Real.pi*p/2≤|(uniformOffset p+(j:ℝ)*uniformPeriod p)-(Real.pi+(k:ℝ)*uniformPeriod p)| := by
    have h : (uniformOffset p+(j:ℝ)*uniformPeriod p)-(Real.pi+(k:ℝ)*uniformPeriod p)=Real.pi*p*((j:ℝ)-k-1/2) := by
      unfold uniformOffset uniformPeriod; ring
    rw [h,abs_mul,abs_of_pos (by positivity : 0<Real.pi*p)]
    have hhalf : 1/2≤|(j:ℝ)-k-1/2| := by
      by_cases hj : j≤k
      · have ht : (j:ℝ)≤k := by exact_mod_cast hj
        rw [abs_of_nonpos (by linarith)]; linarith
      · have ht : (k:ℝ)+1≤j := by exact_mod_cast (show k+1≤j by omega)
        rw [abs_of_nonneg (by linarith)]; linarith
    nlinarith [mul_le_mul_of_nonneg_left hhalf (by positivity : 0≤Real.pi*p)]
  have H := hk.1
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero] at H
  nlinarith [Real.pi_pos]

end R552
