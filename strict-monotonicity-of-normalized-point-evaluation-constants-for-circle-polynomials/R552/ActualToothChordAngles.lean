module
public import R552.ActualRootAngles
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem complex_chord_arg_pos {t : ℝ} (ht : 0<t) (hT : t<2*Real.pi) :
    (1-periodicExp (t:ℂ)).arg=t/2-Real.pi/2 := by
  have hsin : 0<Real.sin (t/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hrepr : 1-periodicExp (t:ℂ)=((2*Real.sin (t/2):ℝ):ℂ)*
      (Complex.cos ((t/2-Real.pi/2:ℝ):ℂ)+Complex.sin ((t/2-Real.pi/2:ℝ):ℂ)*Complex.I) := by
    apply Complex.ext
    · unfold periodicExp
      simp only [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,Real.cos_sub_pi_div_two,Real.sin_sub_pi_div_two,
        Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
        mul_zero,zero_mul,zero_add,add_zero,sub_zero,mul_one,zero_sub]
      have H := Real.cos_two_mul (t/2)
      rw [show 2*(t/2)=t by ring] at H
      nlinarith [Real.sin_sq_add_cos_sq (t/2)]
    · unfold periodicExp
      simp only [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,Real.cos_sub_pi_div_two,Real.sin_sub_pi_div_two,
        Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
        mul_zero,zero_mul,zero_add,add_zero,sub_zero,mul_one,zero_sub]
      have H := Real.sin_two_mul (t/2)
      rw [show 2*(t/2)=t by ring] at H
      linarith
  rw [hrepr]
  exact Complex.arg_mul_cos_add_sin_mul_I (by positivity) ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩

theorem periodicExp_neg_real (t : ℝ) : periodicExp (-t:ℝ)=conj (periodicExp t) := by
  unfold periodicExp
  rw [←Complex.exp_conj]
  push_cast
  simp [map_mul,Complex.conj_ofReal,Complex.conj_I]

theorem complex_chord_arg_neg {t : ℝ} (ht : t<0) (hT : -2*Real.pi<t) :
    (1-periodicExp (t:ℂ)).arg=t/2+Real.pi/2 := by
  have h := complex_chord_arg_pos (t:= -t) (by linarith) (by linarith)
  have hc : 1-periodicExp (t:ℂ)=conj (1-periodicExp (-t:ℝ)) := by
    rw [map_sub,map_one,←periodicExp_neg_real,neg_neg]
  rw [hc,Complex.arg_conj,h,if_neg (by linarith [Real.pi_pos])]
  ring

theorem actual_rootChord_arg {t : ℝ} {s : ℂ} (ht : 0<t) (hT : t<2*Real.pi)
    (hs : ‖s‖=1) (hs1 : s≠1) (hne : periodicExp (t:ℂ)≠s) :
    (1-periodicExp (t:ℂ)/s).arg=t/2-rootAngle s/2+Real.pi/2-(if rootAngle s<t then Real.pi else 0) := by
  have hσ := actual_rootAngle_bounds hs hs1
  have he : periodicExp (t:ℂ)/s=periodicExp ((t-rootAngle s:ℝ):ℂ) := by
    have H := actual_rootAngle_exp hs
    unfold periodicExp at H ⊢
    rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub,H]
  have hne' : t≠rootAngle s := by intro h; exact hne (by rw [h,actual_rootAngle_exp hs])
  rw [he]
  by_cases h : rootAngle s<t
  · rw [if_pos h,complex_chord_arg_pos (by linarith : 0<t-rootAngle s) (by linarith)]
    ring
  · rw [if_neg h,complex_chord_arg_neg (by linarith [lt_of_le_of_ne (le_of_not_gt h) hne']) (by linarith)]
    ring

def rootsBefore (n : ℕ) (p : StrictExponent) (t : ℝ) : ℕ :=
    ((extremalPolynomial n p).roots.toFinset.filter fun s => rootAngle s<t).card

theorem actual_rootChord_arg_sum {n : ℕ} (p : StrictExponent) {t : ℝ} (ht : 0<t)
    (hT : t<2*Real.pi) (hne : (extremalPolynomial n p).eval (periodicExp (t:ℂ))≠0) :
    (∑ s∈(extremalPolynomial n p).roots.toFinset,(1-periodicExp (t:ℂ)/s).arg)=
      (n:ℝ)*t/2-(rootsBefore n p t:ℝ)*Real.pi := by
  classical
  let S := (extremalPolynomial n p).roots.toFinset
  have hcard : S.card=n := by
    rw [show S=(extremalPolynomial n p).roots.toFinset from rfl,Multiset.toFinset_card_of_nodup (actual_extremal_roots_nodup n p)]
    exact actual_extremal_roots_card n p
  have he (s : ℂ) (hs : s∈S) : (1-periodicExp (t:ℂ)/s).arg=
      t/2-rootAngle s/2+Real.pi/2-(if rootAngle s<t then Real.pi else 0) := by
    have H := actual_extremal_root_property p (by simpa [S] using hs)
    apply actual_rootChord_arg ht hT H.1 H.2
    intro he
    have hr := (Polynomial.mem_roots (extremalPolynomial_ne_zero n p)).mp (by simpa [S] using hs)
    exact hne (he ▸ hr)
  have hcount : (∑ s∈S,(if rootAngle s<t then Real.pi else 0))=(rootsBefore n p t:ℝ)*Real.pi := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    rfl
  change (∑ s∈S,(1-periodicExp (t:ℂ)/s).arg)=_
  rw [Finset.sum_congr rfl he,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.sum_const,←Finset.sum_div,hcard,hcount]
  rw [show (∑ s∈S,rootAngle s)=(n:ℝ)*Real.pi from actual_rootAngles_sum p]
  simp [nsmul_eq_mul]
  ring

end R552
