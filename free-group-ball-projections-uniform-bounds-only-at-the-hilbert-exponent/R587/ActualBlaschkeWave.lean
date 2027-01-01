module
public import R587.ActualToeplitzPhase
@[expose] public section
noncomputable section
namespace R587
open Complex

/-- The actual Blaschke offset in §4, with r=1−δ. -/
def blaschkeWave (δ:ℝ)(z:ℂ):ℂ:= (-(δ:ℂ))*(1+z)/(1-(1-(δ:ℂ))*z)

theorem blaschke_den_ne {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1){z:ℂ}(hz:‖z‖=1):
    1-(1-(δ:ℂ))*z≠0:=by
  intro he
  have h:(1-(δ:ℂ))*z=1:=by linear_combination -he
  have hn:=congrArg norm h
  rw [norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hδ1),hz,mul_one] at hn
  norm_num at hn
  linarith

theorem blaschke_den_sq {δ:ℝ}{z:ℂ}(hz:‖z‖=1):
    ‖1-(1-(δ:ℂ))*z‖^2=δ^2+(1-δ)*‖1-z‖^2:=by
  have hzn:Complex.normSq z=1:=by rw [Complex.normSq_eq_norm_sq,hz];norm_num
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im] at *
  nlinarith [congrArg (fun x:ℝ=>(1-δ)^2*x) hzn]

theorem blaschke_den_lower {δ:ℝ}(hδ:0≤δ)(hδ1:δ≤1){z:ℂ}(hz:‖z‖=1):
    δ≤‖1-(1-(δ:ℂ))*z‖:=by
  nlinarith [blaschke_den_sq (δ:=δ) hz,mul_nonneg (sub_nonneg.mpr hδ1) (sq_nonneg ‖1-z‖),norm_nonneg (1-(1-(δ:ℂ))*z)]

theorem blaschke_den_chord {δ:ℝ}(hδ:δ≤1/2){z:ℂ}(hz:‖z‖=1):
    ‖1-z‖/2≤‖1-(1-(δ:ℂ))*z‖:=by
  have h:=blaschke_den_sq (δ:=δ) hz
  nlinarith [mul_nonneg (show 0≤1/2-δ by linarith) (sq_nonneg ‖1-z‖),sq_nonneg δ,
    norm_nonneg (1-(1-(δ:ℂ))*z),norm_nonneg (1-z)]

theorem blaschke_unit_offset {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1){z:ℂ}(hz:‖z‖=1):
    ‖1+blaschkeWave δ z‖=1:=by
  have he:1+blaschkeWave δ z=((1-(δ:ℂ))-z)/(1-(1-(δ:ℂ))*z):=by
    unfold blaschkeWave
    apply (eq_div_iff (blaschke_den_ne hδ hδ1 hz)).2
    rw [add_mul,div_mul_cancel₀ _ (blaschke_den_ne hδ hδ1 hz)]
    ring
  have hzn:Complex.normSq z=1:=by rw [Complex.normSq_eq_norm_sq,hz];norm_num
  have hs:‖(1-(δ:ℂ))-z‖^2=‖1-(1-(δ:ℂ))*z‖^2:=by
    simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im] at *
    nlinarith [congrArg (fun x:ℝ=>((1-δ)^2-1)*x) hzn]
  have heq:‖(1-(δ:ℂ))-z‖=‖1-(1-(δ:ℂ))*z‖:=by
    nlinarith [norm_nonneg ((1-(δ:ℂ))-z),norm_nonneg (1-(1-(δ:ℂ))*z)]
  rw [he,norm_div,heq,div_self (norm_ne_zero_iff.mpr (blaschke_den_ne hδ hδ1 hz))]

theorem blaschkeWave_norm_le {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1){z:ℂ}(hz:‖z‖=1):
    ‖blaschkeWave δ z‖≤2:=by
  have H:=norm_sub_le (1+blaschkeWave δ z) (1:ℂ)
  rw [add_sub_cancel_left,blaschke_unit_offset hδ hδ1 hz,norm_one] at H
  norm_num at H ⊢
  exact H

theorem blaschkeWave_chord_le {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/2){z:ℂ}(hz:‖z‖=1):
    ‖blaschkeWave δ z‖*‖1-z‖≤4*δ:=by
  have hDen:=blaschke_den_chord hδ1 hz
  have hp:0<‖1-(1-(δ:ℂ))*z‖:=norm_pos_iff.mpr (blaschke_den_ne hδ (by linarith) hz)
  unfold blaschkeWave
  rw [norm_div,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ,div_mul_eq_mul_div]
  apply (div_le_iff₀ hp).mpr
  have hA:‖1+z‖≤2:=by simpa [hz,show (1:ℝ)+1=2 by norm_num] using norm_add_le (1:ℂ) z
  calc
    _≤δ*2*‖1-z‖:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hδ.le) (norm_nonneg _)
    _≤4*δ*‖1-(1-(δ:ℂ))*z‖:=by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hDen)]

theorem blaschkeWave_near {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1){z:ℂ}(hz:‖z‖=1):
    ‖blaschkeWave δ z+2‖≤2*‖1-z‖/δ:=by
  have he:blaschkeWave δ z+2=(2-(δ:ℂ))*(1-z)/(1-(1-(δ:ℂ))*z):=by
    unfold blaschkeWave
    apply (eq_div_iff (blaschke_den_ne hδ hδ1 hz)).2
    rw [add_mul,div_mul_cancel₀ _ (blaschke_den_ne hδ hδ1 hz)]
    ring
  rw [he,norm_div,norm_mul,←Complex.ofReal_ofNat,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by linarith:0≤2-δ)]
  have hp:0<‖1-(1-(δ:ℂ))*z‖:=norm_pos_iff.mpr (blaschke_den_ne hδ hδ1 hz)
  have hden:=blaschke_den_lower hδ.le hδ1 hz
  apply (div_le_div_iff₀ hp hδ).mpr
  nlinarith [mul_nonneg hδ.le (norm_nonneg (1-z)),mul_nonneg (norm_nonneg (1-z)) (sub_nonneg.mpr hden)]

theorem blaschke_two_wave_identity (a b:ℂ)(ha:‖1+a‖=1)(hb:‖1+b‖=1):
    ‖1+a+b‖^2-1=2*(a*star b).re:=by
  have hA:Complex.normSq (1+a)=1:=by rw [Complex.normSq_eq_norm_sq,ha];norm_num
  have hB:Complex.normSq (1+b)=1:=by rw [Complex.normSq_eq_norm_sq,hb];norm_num
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,
    Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im] at *
  nlinarith

end R587
