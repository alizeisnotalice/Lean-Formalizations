module
public import R587.ActualToeplitzPhase
@[expose] public section
noncomputable section
namespace R587
open Complex

theorem toeplitzKernel_norm_bound {k:ℕ}(hk:0<k)(r a:ℤ){h u:ℝ}
    (hh:0<h)(hmax:h≤1/100)(hu:h≤u)(hu':u≤5*h)(hkh:1600≤(k:ℝ)*h):
    ‖toeplitzKernel k r a (toeplitzPhase u)‖≤3/h:=by
  have hup:0<u:=hh.trans_le hu
  have hu20:u≤1/20:=by linarith
  obtain ⟨hl,hu₀,hn⟩:=toeplitzPhase_small hup hu20
  have hd:0<‖1-toeplitzPhase u‖:=by linarith
  have hK:=toeplitzKernel_error hk r a (toeplitzPhase_norm u) hn
  let E:ℂ:=(toeplitzWeight k (r+a):ℂ)*toeplitzPhase u^a/(1-toeplitzPhase u)
  have hW:=toeplitzWeight_nonneg k (r+a)
  have hW' := toeplitzWeight_le_one hk (r+a)
  have hnorm:‖E‖≤2/h:=by
    unfold E
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hW,norm_zpow,toeplitzPhase_norm,one_zpow,mul_one]
    apply (div_le_iff₀ hd).mpr
    have H:h/2≤‖1-toeplitzPhase u‖:=by linarith
    have hp:0<(2/h):=by positivity
    have H':1≤(2/h)*‖1-toeplitzPhase u‖:=by
      calc
        _=(2/h)*(h/2):=by field_simp
        _≤_:=mul_le_mul_of_nonneg_left H hp.le
    exact hW'.trans H'
  have hk':0<(k:ℝ):=by exact_mod_cast hk
  have herr:5/((k:ℝ)*‖1-toeplitzPhase u‖^2)≤1/(80*h):=by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hs:(h/2)^2≤‖1-toeplitzPhase u‖^2:=pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc
      _≤((k:ℝ)*h)*(h/4):=by nlinarith [mul_nonneg (sub_nonneg.mpr hkh) hh.le]
      _=(k:ℝ)*(h/2)^2:=by ring
      _≤_:=by simpa only [one_mul] using mul_le_mul_of_nonneg_left hs hk'.le
  have htri:‖toeplitzKernel k r a (toeplitzPhase u)‖≤
      ‖toeplitzKernel k r a (toeplitzPhase u)-E‖+‖E‖:=by
    convert norm_add_le (toeplitzKernel k r a (toeplitzPhase u)-E) E using 1 <;> simp
  calc
    _≤_:=htri
    _≤1/(80*h)+2/h:=add_le_add (hK.trans herr) hnorm
    _≤_:=by field_simp [hh.ne'];norm_num

theorem toeplitzWeight_good {k:ℕ}(hk:0<k)(r a:ℤ){h η:ℝ}
    (hh:0<h)(hη:0≤η)(hη':η≤1/1000)(hkh:1600≤(k:ℝ)*h)
    (hr:|(r:ℝ)|≤(k:ℝ)/4)(ha:h*|(a:ℝ)|≤η):
    1/2≤toeplitzWeight k (r+a):=by
  have hk':0<(k:ℝ):=by exact_mod_cast hk
  rw [toeplitzWeight_formula hk]
  apply le_max_of_le_right
  have ha':|(a:ℝ)|≤(k:ℝ)/4:=by
    apply (le_of_mul_le_mul_left ?_ hh)
    calc
      _≤η:=ha
      _≤(k:ℝ)*h/4:=by linarith
      _=_:=by ring
  have hab:|((r+a:ℤ):ℝ)|≤(k:ℝ)/2:=by
    push_cast
    exact (abs_add_le _ _).trans (by linarith)
  have hdiv:|((r+a:ℤ):ℝ)|/(k:ℝ)≤1/2:=(div_le_iff₀ hk').mpr (by linarith)
  linarith

/-- Quantitative good term of (5.3), uniformly in all large integer k. -/
theorem toeplitzKernel_good_im {k:ℕ}(hk:0<k)(r a:ℤ){h u η:ℝ}
    (hh:0<h)(hmax:h≤1/100)(hu:h≤u)(hu':u≤5*h)(hkh:1600≤(k:ℝ)*h)
    (hη:0≤η)(hη':η≤1/1000)(hr:|(r:ℝ)|≤(k:ℝ)/4)(ha:h*|(a:ℝ)|≤η):
    1/(40*h)≤(toeplitzKernel k r a (toeplitzPhase u)).im:=by
  have hup:0<u:=hh.trans_le hu
  have hu20:u≤1/20:=by linarith
  let E:ℂ:=(toeplitzWeight k (r+a):ℂ)*(1-toeplitzPhase u)⁻¹
  have hW:=toeplitzWeight_good hk r a hh hη hη' hkh hr ha
  have hbase:1/(20*h)≤E.im:=by
    unfold E
    rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    have hi:=toeplitzPhase_inv_im hup hu20
    have hip:0<(1/(2*u):ℝ):=by positivity
    calc
      _≤(1/2)*(1/(2*u)):=by
        field_simp [hh.ne',hup.ne']
        <;> linarith
      _≤_:=mul_le_mul hW hi hip.le (by positivity)
  have herr:=toeplitzPhase_leading_error hk r a hup hu20
  have hk':0<(k:ℝ):=by exact_mod_cast hk
  have hfirst:20/((k:ℝ)*u^2)≤1/(80*h):=by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _≤((k:ℝ)*h)*h:=by nlinarith [mul_nonneg (sub_nonneg.mpr hkh) hh.le]
      _=(k:ℝ)*h^2:=by ring
      _≤_:=by simpa only [one_mul] using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hu 2) hk'.le
  have hsecond:2*|(a:ℝ)|≤2*η/h:=by
    apply (le_div_iff₀ hh).mpr
    nlinarith [ha]
  have hbound:‖toeplitzKernel k r a (toeplitzPhase u)-E‖≤1/(80*h)+2*η/h:=
    herr.trans (add_le_add hfirst hsecond)
  have him:= (Complex.abs_im_le_norm (toeplitzKernel k r a (toeplitzPhase u)-E)).trans hbound
  rw [Complex.sub_im] at him
  have hlow: E.im-(1/(80*h)+2*η/h)≤(toeplitzKernel k r a (toeplitzPhase u)).im:=by
    linarith [neg_abs_le ((toeplitzKernel k r a (toeplitzPhase u)).im-E.im)]
  have hnum:1/(40*h)≤1/(20*h)-(1/(80*h)+2*η/h):=by
    field_simp [hh.ne']
    linarith
  exact hnum.trans (by linarith)

end R587
