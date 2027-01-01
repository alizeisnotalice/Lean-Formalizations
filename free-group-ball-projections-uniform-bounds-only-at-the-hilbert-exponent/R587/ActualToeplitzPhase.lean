module
public import R587.PublicPaperVocabulary
public import R587.ActualToeplitzKernelError
@[expose] public section
noncomputable section
namespace R587
open Complex

-- R587.toeplitzPhase is defined in the literal public mathematical vocabulary.

theorem toeplitzPhase_norm (u:ℝ):‖toeplitzPhase u‖=1:=Complex.norm_exp_I_mul_ofReal u

theorem toeplitzPhase_im (u:ℝ):(toeplitzPhase u).im=Real.sin u:=by
  unfold toeplitzPhase
  rw [mul_comm,Complex.exp_ofReal_mul_I_im]

theorem toeplitzPhase_chord (u:ℝ):‖1-toeplitzPhase u‖≤|u|:=by
  rw [norm_sub_rev]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem toeplitzPhase_pow (a:ℤ)(u:ℝ):
    toeplitzPhase u ^ a=toeplitzPhase ((a:ℝ)*u):=by
  unfold toeplitzPhase
  push_cast
  rw [←Complex.exp_intCast_mul]
  congr 1
  ring

theorem toeplitzPhase_small {u:ℝ}(hu:0<u)(hU:u≤1/20):
    u/2≤‖1-toeplitzPhase u‖ ∧ ‖1-toeplitzPhase u‖≤u ∧ toeplitzPhase u≠1:=by
  have hs: u/2≤Real.sin u:=by
    have h := Real.sin_ge_sub_cube (x:=u) hu.le
    nlinarith [mul_nonneg hu.le (show 0≤1-u^2 by nlinarith)]
  have hnorm:u/2≤‖1-toeplitzPhase u‖:=by
    calc
      _≤Real.sin u:=hs
      _≤|(1-toeplitzPhase u).im|:=by
        rw [Complex.sub_im,Complex.one_im,toeplitzPhase_im,zero_sub,abs_neg,abs_of_nonneg (by linarith)]
      _≤_:=Complex.abs_im_le_norm _
  exact ⟨hnorm,by simpa [abs_of_pos hu] using toeplitzPhase_chord u,by
      intro h;rw [h,sub_self,norm_zero] at hnorm;linarith⟩

theorem toeplitzPhase_inv_im {u:ℝ}(hu:0<u)(hU:u≤1/20):
    1/(2*u)≤((1-toeplitzPhase u)⁻¹).im:=by
  obtain ⟨hl,hh,hn⟩:=toeplitzPhase_small hu hU
  have hp:0<‖1-toeplitzPhase u‖:=by linarith
  have hs:u/2≤Real.sin u:=by
    have h := Real.sin_ge_sub_cube (x:=u) hu.le
    nlinarith [mul_nonneg hu.le (show 0≤1-u^2 by nlinarith)]
  rw [Complex.inv_im,Complex.sub_im,Complex.one_im,zero_sub,neg_neg,toeplitzPhase_im,Complex.normSq_eq_norm_sq]
  calc
    _=(u/2)/u^2:=by field_simp
    _≤Real.sin u/u^2:=div_le_div_of_nonneg_right hs (by positivity)
    _≤_:=div_le_div_of_nonneg_left (by linarith) (by positivity) (pow_le_pow_left₀ hp.le hh 2)

theorem toeplitzPhase_leading_error {k:ℕ}(hk:0<k)(r a:ℤ){u:ℝ}(hu:0<u)(hU:u≤1/20):
    ‖toeplitzKernel k r a (toeplitzPhase u)-
      (toeplitzWeight k (r+a):ℂ)*(1-toeplitzPhase u)⁻¹‖≤
      20/((k:ℝ)*u^2)+2*|(a:ℝ)|:=by
  obtain ⟨hl,hh,hn⟩:=toeplitzPhase_small hu hU
  have hp:0<‖1-toeplitzPhase u‖:=by linarith
  have hK:=toeplitzKernel_error hk r a (toeplitzPhase_norm u) hn
  have hK':‖toeplitzKernel k r a (toeplitzPhase u)-
      (toeplitzWeight k (r+a):ℂ)*toeplitzPhase u^a/(1-toeplitzPhase u)‖≤20/((k:ℝ)*u^2):=by
    refine hK.trans ?_
    have hden:0<(k:ℝ)*u^2:=by positivity
    have hk':0<(k:ℝ):=by exact_mod_cast hk
    apply (div_le_div_iff₀ (by positivity) hden).mpr
    have hs: (u/2)^2≤‖1-toeplitzPhase u‖^2:=pow_le_pow_left₀ (by positivity) hl 2
    nlinarith [mul_nonneg hk'.le (sub_nonneg.mpr hs)]
  have hW:=toeplitzWeight_nonneg k (r+a)
  have hW' := toeplitzWeight_le_one hk (r+a)
  have hshift:‖(toeplitzWeight k (r+a):ℂ)*toeplitzPhase u^a/(1-toeplitzPhase u)-
      (toeplitzWeight k (r+a):ℂ)*(1-toeplitzPhase u)⁻¹‖≤2*|(a:ℝ)|:=by
    rw [show (toeplitzWeight k (r+a):ℂ)*toeplitzPhase u^a/(1-toeplitzPhase u)-
      (toeplitzWeight k (r+a):ℂ)*(1-toeplitzPhase u)⁻¹=
      (toeplitzWeight k (r+a):ℂ)*(toeplitzPhase u^a-1)/(1-toeplitzPhase u) by ring,
      norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hW,toeplitzPhase_pow]
    have h:=toeplitzPhase_chord ((a:ℝ)*u)
    rw [norm_sub_rev,abs_mul,abs_of_pos hu] at h
    apply (div_le_iff₀ hp).mpr
    calc
      _≤1*(|(a:ℝ)| * u):=mul_le_mul hW' h (norm_nonneg _) (by norm_num)
      _≤_:=by nlinarith [mul_nonneg (abs_nonneg (a:ℝ)) (sub_nonneg.mpr hl)]
  have htri:=dist_triangle (toeplitzKernel k r a (toeplitzPhase u))
      ((toeplitzWeight k (r+a):ℂ)*toeplitzPhase u^a/(1-toeplitzPhase u))
      ((toeplitzWeight k (r+a):ℂ)*(1-toeplitzPhase u)⁻¹)
  simp only [dist_eq_norm] at htri
  exact htri.trans (add_le_add hK' hshift)

end R587
