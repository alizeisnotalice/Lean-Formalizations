module
public import R552.ActualComparisonAsymptotic
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def actualComparisonXi (n : ℕ) (p : StrictExponent) (y : ℝ) : ℝ :=
    (actualComparisonL n p ((y:ℂ)*Complex.I)).re

theorem actualComparisonL_seam_preimage {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ)) {y : ℝ} (hy : 0<y) :
    let u := uniformToothInverse (p:ℝ) p.2 (actualToothMap n p ((y:ℂ)*Complex.I))
    u∈upperHalfPlane ∧ 0<u.re ∧ u.re<Real.pi := by
  let z := (y:ℂ)*Complex.I
  have hz : z∈upperHalfPlane := by simp [z,upperHalfPlane,Complex.mul_im,hy]
  have hdom := actualComparisonL_domain hn p hp.le hz (by simp [z,Complex.mul_re]) (by simp [z,Complex.mul_re,Real.pi_pos.le])
  let u := uniformToothInverse (p:ℝ) p.2 (actualToothMap n p z)
  have hU := uniformToothInverse_right p.2 hdom
  let f (t : ℝ) := (uniformToothMap (p:ℝ) ((t:ℂ)+(u.im:ℂ)*Complex.I)).re
  have hm := uniformToothMap_horizontal_strictMono p.2 (show 0<u.im from hU.1)
  have h0 : f 0=uniformOffset (p:ℝ) := by simpa [f] using uniformToothMap_axis p.2 (show 0<u.im from hU.1)
  have h1 : f Real.pi=Real.pi := uniformToothMap_center p.2 (show 0<u.im from hU.1)
  have hEq : (u.re:ℂ)+(u.im:ℂ)*Complex.I=u := by apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  have hzero : f u.re=0 := by unfold f; rw [hEq,hU.2]; exact actualToothMap_axis p hy
  have hneg : uniformOffset (p:ℝ)<0 := by unfold uniformOffset; nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hp)]
  exact ⟨hU.1,hm.lt_iff_lt.mp (show f 0<f u.re from by rw [h0,hzero]; exact hneg),hm.lt_iff_lt.mp (show f u.re<f Real.pi from by rw [hzero,h1]; exact Real.pi_pos)⟩

theorem uniformHerglotz_im_negative {p : ℝ} (hp : 0<p) {u : ℂ} (hy : u∈upperHalfPlane)
    (h0 : 0<u.re) (h1 : u.re<Real.pi) :
    (uniformHerglotz p (periodicExp u)).im<0 := by
  let a : ℂ := periodicExp (u.re:ℂ)
  have ha : ‖a‖=1 := periodicExp_real_unit _
  have hai : 0<a.im := by
    unfold a periodicExp
    rw [Complex.exp_mul_I]
    simp only [Complex.cos_ofReal_im,Complex.cos_ofReal_re,Complex.sin_ofReal_im,Complex.sin_ofReal_re,Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,add_zero]
    simpa using Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hw : periodicExp u=(Real.exp (-u.im):ℂ)*a := by
    have H : u=(u.im:ℂ)*Complex.I+(u.re:ℂ) := by apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    conv_lhs => rw [H]
    unfold periodicExp
    rw [add_mul,Complex.exp_add]
    have he := periodicExp_imaginary u.im
    unfold periodicExp at he
    rw [he]
    rfl
  rw [hw]
  exact uniformHerglotz_im_negative_angular hp (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hy)) ha hai

theorem actualComparisonXi_derivative_pos {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ))
    {y : ℝ} (hy : 0<y) : 0<deriv (actualComparisonXi n p) y := by
  let z := (y:ℂ)*Complex.I
  have hz : z∈upperHalfPlane := by simp [z,upperHalfPlane,Complex.mul_im,hy]
  have hdom := actualComparisonL_domain hn p hp.le hz (by simp [z,Complex.mul_re]) (by simp [z,Complex.mul_re,Real.pi_pos.le])
  let u := uniformToothInverse (p:ℝ) p.2 (actualToothMap n p z)
  let H := uniformHerglotz (p:ℝ) (periodicExp u)
  let A := diskToothHerglotz n p (periodicExp z)
  have hu := actualComparisonL_seam_preimage hn p hp hy
  have him : H.im<0 := uniformHerglotz_im_negative (by linarith [p.2]) hu.1 hu.2.1 hu.2.2
  have hA : 0<A.re := by simpa [A,diskToothG,Complex.mul_im] using diskToothG_positive_im p (periodicExp_norm_lt hz)
  have hAim : A.im=0 := by
    have he : conj (periodicExp z)=periodicExp z := by rw [show z=(y:ℂ)*Complex.I from rfl,periodicExp_imaginary,Complex.conj_ofReal]
    have he' := actual_diskToothHerglotz_conj (n:=n) p (periodicExp z)
    rw [he] at he'
    have HH := congrArg Complex.im he'
    rw [Complex.conj_im] at HH
    change A.im= -A.im at HH
    linarith
  have hC : 0<(uniformForcing (p:ℝ)).re := uniformForcing_re_pos (by linarith [p.2])
  have hCi : (uniformForcing (p:ℝ)).im=0 := by unfold uniformForcing; simp [Complex.mul_im]
  have hAeq : A=(A.re:ℂ) := Complex.ext rfl (by simpa using hAim)
  have hCeq : uniformForcing (p:ℝ)=((uniformForcing (p:ℝ)).re:ℂ) := Complex.ext rfl (by simpa using hCi)
  have hlin : HasDerivAt (fun y : ℝ=>(y:ℂ)*Complex.I) Complex.I y := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=y)).mul_const Complex.I
  have h := ((actualComparisonL_derivative hn p hz hdom).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y hlin
  have h' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h
  simp only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,Complex.reCLM_apply] at h'
  have hd : HasDerivAt (actualComparisonXi n p) (Complex.I*(H/uniformForcing (p:ℝ)*A⁻¹/(2*Real.pi:ℝ))).re y := h'
  rw [hd.deriv,hAeq,hCeq,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,Complex.div_ofReal_im,Complex.mul_im]
  rw [←Complex.ofReal_inv,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,Complex.div_ofReal_im]
  exact neg_pos.mpr (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos him hC) (inv_pos.mpr hA)) (by positivity))

theorem actualComparisonXi_strictMono {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ)) :
    StrictMonoOn (actualComparisonXi n p) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro y hy
    have hz : (y:ℂ)*Complex.I∈upperHalfPlane := by simpa [upperHalfPlane,Complex.mul_im] using hy
    have hd := actualComparisonL_domain hn p hp.le hz (by simp [Complex.mul_re]) (by simp [Complex.mul_re,Real.pi_pos.le])
    unfold actualComparisonXi
    exact (Complex.continuous_re.continuousAt.comp ((actualComparisonL_derivative hn p hz hd).continuousAt.comp (f:=fun t : ℝ => (t:ℂ)*Complex.I)
      (Complex.continuous_ofReal.mul (continuous_const (y:=Complex.I))).continuousAt)).continuousWithinAt
  · intro y hy
    exact actualComparisonXi_derivative_pos hn p hp (interior_subset hy)

end R552
