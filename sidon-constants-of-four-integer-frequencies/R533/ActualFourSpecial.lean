module
public import R533.ActualSidonOperators
public import R533.Core
public import R533.Golden
public import R533.SignUpper

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

def fourTuple (A B H:ℕ):Fin 4→ℤ:=![0,(A:ℤ),(B:ℤ),(H:ℤ)]

def normalizedTuple (A B H:ℕ):Prop:=0<A∧A<B∧B<H∧Nat.gcd A (Nat.gcd B H)=1∧A+B≤H

theorem fourTuple_injective {A B H:ℕ}(ha:0<A)(hab:A<B)(hbh:B<H):
    Function.Injective (fourTuple A B H):=by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp[fourTuple] at h ⊢ <;> omega

theorem four_eval (A B H:ℕ)(a:Fin 4→ℂ)(z:ℂ):
    evalLaurent (fourTuple A B H) a z=a 0+a 1*z^A+a 2*z^B+a 3*z^H :=by
  simp[evalLaurent,fourTuple,Fin.sum_univ_four,zpow_natCast]

theorem four_mass (a:Fin 4→ℂ):
    coefficientMass a=‖a 0‖+‖a 1‖+‖a 2‖+‖a 3‖:=by
  simp[coefficientMass,Fin.sum_univ_four]

theorem four_0134_bound_iff (C:ℝ):
    sidonBound (fourTuple 1 3 4) C↔
    ∀(a b c d:ℂ)(M:ℝ),(∀z:ℂ,‖z‖=1→‖R533.p0134 a b c d z‖≤M)→
      (‖a‖+‖d‖)+(‖b‖+‖c‖)≤C*M :=by
  constructor
  · intro h a b c d M hP
    have hh:=h ![a,b,c,d] M (by
      intro z hz
      rw[four_eval]; simpa[R533.p0134] using hP z hz)
    rw[four_mass] at hh
    change ‖a‖+‖b‖+‖c‖+‖d‖≤C*M at hh
    linarith
  · intro h a M hP
    have hh:=h (a 0) (a 1) (a 2) (a 3) M fun z hz=>by
      have H:=hP z hz
      rw[four_eval] at H
      simpa only[R533.p0134,pow_one] using H
    rw[four_mass]
    linarith

theorem actual_golden_sidon:
    sidonConstant (fourTuple 1 3 4)=(1+Real.sqrt 5)/2 :=by
  have h:=sidonConstant_isLeast (by decide : 0<4) (fourTuple 1 3 4)
    (fourTuple_injective (by decide) (by decide) (by decide))
  have hg:=R533.goldenSidonConstant
  apply le_antisymm
  · exact h.2 ((four_0134_bound_iff _).2 hg.1)
  · exact hg.2 ((four_0134_bound_iff _).1 h.1)

theorem actual_consecutive_lower:
    (5/3:ℝ)≤sidonConstant (fourTuple 1 2 3) :=by
  let a:Fin 4→ℂ:=![-4,6,3,2]
  have hP:laurentBound (fourTuple 1 2 3) a 9:=by
    intro z hz
    rw[four_eval]
    have hz':Complex.normSq z=1:=by rw[Complex.normSq_eq_norm_sq,hz];norm_num
    have h:=R533.consecutivePolynomial_norm_le_nine z hz'
    simpa[a,R533.consecutivePolynomial] using h
  have hm:coefficientMass a=15:=by rw[four_mass]; norm_num[a]
  have H:=(sidonConstant_isLeast (by decide :0<4) (fourTuple 1 2 3)
    (fourTuple_injective (by decide) (by decide) (by decide))).1 a 9 hP
  rw[hm] at H
  linarith

theorem four_sign_bound_iff (k:ℕ)(S:ℂ→Prop)(C:ℝ):
    signOperatorBound (fourTuple k 3 6) S C↔R533.Phase.operatorBound k S C:=by
  classical
  constructor
  · intro h a b c d M hP u v w y hu hv hw hy z hz
    have hbound:laurentBound (fourTuple k 3 6) ![a,b,c,d] M:=by
      intro z hz
      rw[four_eval]; simpa[R533.Phase.eval] using hP z hz
    have H:=h ![a,b,c,d] M hbound ![u,v,w,y] (by intro i; fin_cases i <;> assumption) z hz
    rw[four_eval] at H
    simpa[R533.Phase.eval] using H
  · intro h a M hP s hs z hz
    have hp:∀z:ℂ,‖z‖=1→‖R533.Phase.eval k (a 0) (a 1) (a 2) (a 3) z‖≤M:=by
      intro z hz
      have H:=hP z hz
      rw[four_eval] at H
      simpa[R533.Phase.eval] using H
    have H:=h (a 0) (a 1) (a 2) (a 3) M hp
      (s 0) (s 1) (s 2) (s 3) (hs 0) (hs 1) (hs 2) (hs 3) z hz
    rw[four_eval]
    simpa[R533.Phase.eval] using H

theorem actual_two_real_sign_constants (k:ℕ)(hk:k=1∨k=2):
    signOperatorConstant (fourTuple k 3 6) realSign=Real.sqrt 2 :=by
  have hn:Function.Injective (fourTuple k 3 6):=fourTuple_injective (by omega) (by omega) (by decide)
  have h:=realSignConstant_isLeast (by decide : 0<4) (fourTuple k 3 6) hn
  apply le_antisymm
  · exact h.2 ((four_sign_bound_iff k realSign _).2 (R533.Phase.real_upper k hk))
  · exact R533.Phase.real_lower k _ ((four_sign_bound_iff k realSign _).1 h.1)

theorem actual_two_complex_sign_strict (k:ℕ)(hk:k=1∨k=2):
    Real.sqrt 2<signOperatorConstant (fourTuple k 3 6) complexSign :=by
  have hn:Function.Injective (fourTuple k 3 6):=fourTuple_injective (by omega) (by omega) (by decide)
  rw[complexSign_constant_eq_sidon]
  have h:=(sidonConstant_isLeast (by decide :0<4) (fourTuple k 3 6) hn).1
  exact R533.Phase.complex_lower k hk _ ((four_sign_bound_iff k complexSign _).1 ((complexSignBound_iff_sidonBound _ _).2 h))
end
end R533.Actual
