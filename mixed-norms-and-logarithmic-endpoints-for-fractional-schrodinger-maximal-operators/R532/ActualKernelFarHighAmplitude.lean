module
public import R532.ActualKernelFarHighPhase

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualFar_IBP_amplitudes
    (A dA ddA:ℝ→ℂ)(u du ddu:ℝ→ℝ)(x:ℝ)
    {V X L:ℝ}(hV:0≤V)(hX:0≤X)(hL:0≤L)
    (hU:u x≠0)(hUs:|u x|⁻¹≤L)
    (hA:‖A x‖≤V)(hdA:‖dA x‖≤V*X)(hddA:‖ddA x‖≤V*X^2)
    (hDU:|du x|≤X)(hDDU:|ddu x|≤2*X^2):
    ‖actualIBPAmplitude A dA u du x‖≤V*X*(L+L^2) ∧
    ‖actualIBPTwiceAmplitude A dA ddA u du ddu x‖≤V*X^2*(L^2+5*L^3+3*L^4):=by
  let B:ℂ:=(u x:ℂ)⁻¹
  have hB:‖B‖≤L:=by simpa only [B,norm_inv,Complex.norm_real,Real.norm_eq_abs] using hUs
  have hPow(k:ℕ):‖B^k‖≤L^k:=by
    rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) hB _
  have hD:‖(du x:ℂ)‖≤X:=by simpa only [Complex.norm_real,Real.norm_eq_abs] using hDU
  have hDD:‖(ddu x:ℂ)‖≤2*X^2:=by simpa only [Complex.norm_real,Real.norm_eq_abs] using hDDU
  have H1:‖dA x*B‖≤V*X*L:=by rw [norm_mul];exact mul_le_mul hdA hB (norm_nonneg _) (by positivity)
  have H2:‖A x*(du x:ℂ)*B^2‖≤V*X*L^2:=by
    simp only [norm_mul]
    exact mul_le_mul (mul_le_mul hA hD (norm_nonneg _) hV) (hPow 2) (norm_nonneg _) (by positivity)
  have H3:‖ddA x*B^2‖≤V*X^2*L^2:=by rw [norm_mul];exact mul_le_mul hddA (hPow 2) (norm_nonneg _) (by positivity)
  have H4:‖3*dA x*(du x:ℂ)*B^3‖≤3*(V*X)*X*L^3:=by
    simp only [norm_mul,show ‖(3:ℂ)‖=3 by norm_num]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hdA (by norm_num)) hD (norm_nonneg _) (by positivity)) (hPow 3) (norm_nonneg _) (by positivity)
  have H5:‖A x*(ddu x:ℂ)*B^3‖≤V*(2*X^2)*L^3:=by
    simp only [norm_mul]
    exact mul_le_mul (mul_le_mul hA hDD (norm_nonneg _) hV) (hPow 3) (norm_nonneg _) (by positivity)
  have H6:‖3*A x*(du x:ℂ)^2*B^4‖≤3*V*X^2*L^4:=by
    simp only [norm_mul,show ‖(3:ℂ)‖=3 by norm_num,norm_pow (du x:ℂ)]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num))
      (pow_le_pow_left₀ (norm_nonneg _) hD 2) (by positivity) (by positivity)) (hPow 4) (norm_nonneg _) (by positivity)
  unfold actualIBPAmplitude actualIBPTwiceAmplitude
  simp only [div_eq_mul_inv,←inv_pow]
  change ‖Complex.I*(dA x*B-A x*(du x:ℂ)*B^2)‖≤_ ∧
    ‖-(ddA x*B^2-3*dA x*(du x:ℂ)*B^3-A x*(ddu x:ℂ)*B^3+3*A x*(du x:ℂ)^2*B^4)‖≤_
  rw [norm_mul,Complex.norm_I,one_mul,norm_neg]
  constructor
  · exact (norm_sub_le _ _).trans ((add_le_add H1 H2).trans_eq (by ring))
  · calc
      _ ≤ ‖ddA x*B^2-3*dA x*(du x:ℂ)*B^3-A x*(ddu x:ℂ)*B^3‖+‖3*A x*(du x:ℂ)^2*B^4‖:=norm_add_le _ _
      _ ≤ (‖ddA x*B^2-3*dA x*(du x:ℂ)*B^3‖+‖A x*(ddu x:ℂ)*B^3‖)+‖3*A x*(du x:ℂ)^2*B^4‖:=
        add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ((‖ddA x*B^2‖+‖3*dA x*(du x:ℂ)*B^3‖)+‖A x*(ddu x:ℂ)*B^3‖)+‖3*A x*(du x:ℂ)^2*B^4‖:=
        add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ _ := (add_le_add (add_le_add (add_le_add H3 H4) H5) H6).trans_eq (by ring)

theorem actualFar_two_amplitudes {α δ r t s γ κ τ M x:ℝ}(hα:0<α)(hα1:α<1)
    (hδ:δ=1∨δ= -1)(hr:1≤r)(ht:|t| ≤ 1)(hx:1≤x)(hM:0<M)
    (hBound:∀y≥1,|actualFarHigh s γ κ τ y|≤M*y^(-s/2)∧
      |deriv (actualFarHigh s γ κ τ) y|≤M*y^(-s/2-1)∧
      |deriv (deriv (actualFarHigh s γ κ τ)) y|≤M*y^(-s/2-2)):
    let A:=fun y=>(actualFarHigh s γ κ τ y:ℂ)
    let dA:=fun y=>((deriv (actualFarHigh s γ κ τ) y:ℝ):ℂ)
    let ddA:=fun y=>((deriv (deriv (actualFarHigh s γ κ τ)) y:ℝ):ℂ)
    let u:=actualEnvelopeSlope α (δ*r) t
    let du:=actualEnvelopeCurvature α t
    let ddu:=actualFarCurvatureD α t
    let l:=(1-α)⁻¹
    ‖actualIBPAmplitude A dA u du x‖≤M*(l+l^2)/r*x^(-s/2-1) ∧
      ‖actualIBPTwiceAmplitude A dA ddA u du ddu x‖≤M*(l^2+5*l^3+3*l^4)/r^2*x^(-s/2-2):=by
  dsimp only
  let w:=actualFarHigh s γ κ τ
  let u:=actualEnvelopeSlope α (δ*r) t
  let du:=actualEnvelopeCurvature α t
  let ddu:=actualFarCurvatureD α t
  let l:=(1-α)⁻¹
  let L:=l/r
  have hr0:0<r:=zero_lt_one.trans_le hr
  have hx0:0<x:=zero_lt_one.trans_le hx
  have hl:0<l:=inv_pos.mpr (sub_pos.mpr hα1)
  have hL:0<L:=div_pos hl hr0
  have H:=actualFarPhase_bounds hα hα1 hδ hr ht hx
  have hU:0 < |u x| :=(mul_pos (sub_pos.mpr hα1) hr0).trans_le H.1
  have hUi:|u x|⁻¹≤L:=by
    calc
      _≤((1-α)*r)⁻¹:=inv_anti₀ (mul_pos (sub_pos.mpr hα1) hr0) H.1
      _=_:=by dsimp[L,l];rw [mul_inv_rev,div_eq_mul_inv,mul_comm]
  have hX:0≤x⁻¹:=inv_nonneg.mpr hx0.le
  have hV:0≤M*x^(-s/2):=by positivity
  have HA:=hBound x hx
  have he1:x^(-s/2-1)=x^(-s/2)*x⁻¹:=by rw [Real.rpow_sub hx0,Real.rpow_one,div_eq_mul_inv]
  have he2:x^(-s/2-2)=x^(-s/2)*(x⁻¹)^2:=by rw [Real.rpow_sub hx0,Real.rpow_two,div_eq_mul_inv,inv_pow]
  have hD:|deriv w x|≤M*x^(-s/2)*x⁻¹:=by simpa only [he1,←mul_assoc] using HA.2.1
  have hDD:|deriv (deriv w) x|≤M*x^(-s/2)*(x⁻¹)^2:=by simpa only [he2,←mul_assoc] using HA.2.2
  have h2:|ddu x|≤2*(x⁻¹)^2:=by
    have he:2/x^2=2*(x⁻¹)^2:=by ring
    simpa only [he] using H.2.2
  have K:=actualFar_IBP_amplitudes (fun y=>(w y:ℂ)) (fun y=>((deriv w y:ℝ):ℂ))
    (fun y=>((deriv (deriv w) y:ℝ):ℂ)) u du ddu x hV hX hL.le (abs_pos.mp hU) hUi
    (by simpa only [Complex.norm_real,Real.norm_eq_abs] using HA.1)
    (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hD)
    (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hDD)
    (by simpa only [one_div] using H.2.1) h2
  have hLpow (j:ℕ)(hj:1≤j): L^j≤l^j/r:=by
    rw [show L=l/r from rfl,div_pow]
    apply div_le_div_of_nonneg_left (by positivity) hr0
    exact le_self_pow₀ hr (by omega)
  have hLpow2 (j:ℕ)(hj:2≤j): L^j≤l^j/r^2:=by
    rw [show L=l/r from rfl,div_pow]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_right₀ hr hj
  have h1:L+L^2≤(l+l^2)/r:=by
    rw [add_div];exact add_le_add (by simpa using hLpow 1 (by norm_num)) (hLpow 2 (by norm_num))
  have h3:L^2+5*L^3+3*L^4≤(l^2+5*l^3+3*l^4)/r^2:=by
    rw [add_div,add_div,mul_div_assoc,mul_div_assoc]
    exact add_le_add (add_le_add (hLpow2 2 le_rfl)
      (mul_le_mul_of_nonneg_left (hLpow2 3 (by norm_num)) (by norm_num)))
      (mul_le_mul_of_nonneg_left (hLpow2 4 (by norm_num)) (by norm_num))
  constructor
  · refine K.1.trans ?_
    calc
      _≤(M*x^(-s/2)*x⁻¹)*((l+l^2)/r):=mul_le_mul_of_nonneg_left h1 (by positivity)
      _=_:=by rw [he1];ring
  · refine K.2.trans ?_
    calc
      _≤(M*x^(-s/2)*(x⁻¹)^2)*((l^2+5*l^3+3*l^4)/r^2):=mul_le_mul_of_nonneg_left h3 (by positivity)
      _=_:=by rw [he2];ring

end
end R532
