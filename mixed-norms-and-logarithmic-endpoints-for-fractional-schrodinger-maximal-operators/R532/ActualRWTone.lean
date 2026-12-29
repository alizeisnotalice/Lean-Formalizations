module
public import Mathlib
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators Interval FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

/-- Actual integer trigonometric polynomial with the same 2π Fourier
normalization as Mathlib. -/
def rwTone (n:ℤ)(x:ℝ):ℂ:=Complex.exp (((2*Real.pi*(n:ℝ)*x:ℝ):ℂ)*Complex.I)

def rwPoly (S:Finset ℤ)(c:ℤ→ℂ)(x:ℝ):ℂ:=∑ n∈S,c n*rwTone n x

theorem rwTone_continuous (n:ℤ):Continuous (rwTone n):=by
  unfold rwTone;fun_prop

theorem rwTone_zero (x:ℝ):rwTone 0 x=1:=by simp [rwTone]

theorem rwTone_conj_mul (m n:ℤ)(x:ℝ):rwTone m x*star (rwTone n x)=rwTone (m-n) x:=by
  unfold rwTone
  change Complex.exp _*(starRingEnd ℂ) (Complex.exp _)=_
  rw [←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem rwTone_integral_unit (n:ℤ)(u:ℝ):
    (∫x in u..u+1,rwTone n x)=if n=0 then 1 else 0:=by
  by_cases h:n=0
  · rw [if_pos h,h];simp only [rwTone_zero,intervalIntegral.integral_const];rw [show u+1-u=1 by ring,one_smul]
  · rw [if_neg h]
    let a:ℂ:=(2*(Real.pi:ℂ)*(n:ℂ))*Complex.I
    have ha:a≠0:=by unfold a;exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by exact_mod_cast h)) Complex.I_ne_zero
    have he:rwTone n=(fun x:ℝ=>Complex.exp (a*x)):=by
      funext x;unfold rwTone a;push_cast;ring_nf
    rw [he,integral_exp_mul_complex ha]
    have H:Complex.exp (a*(u+1))=Complex.exp (a*u):=by
      rw [mul_add,mul_one,Complex.exp_add]
      have hE:Complex.exp a=1:=by
        unfold a
        rw [show 2*(Real.pi:ℂ)*(n:ℂ)*Complex.I=(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by ring]
        exact Complex.exp_int_mul_two_pi_mul_I n
      rw [hE,mul_one]
    push_cast
    rw [H,sub_self,zero_div]

theorem rwPoly_continuous (S:Finset ℤ)(c:ℤ→ℂ):Continuous (rwPoly S c):=
  continuous_finsetSum _ (fun n hn=>continuous_const.mul (rwTone_continuous n))

theorem rwPoly_sq_expand (S:Finset ℤ)(c:ℤ→ℂ)(x:ℝ):
    (‖rwPoly S c x‖^2:ℂ)=∑ m∈S,∑ n∈S,c m*star (c n)*rwTone (m-n) x:=by
  rw [←Complex.mul_conj' (rwPoly S c x)]
  unfold rwPoly
  simp only [map_sum,map_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [←rwTone_conj_mul m n x]
  change c m*rwTone m x*(star (c n)*star (rwTone n x))=_
  ring

/-- Exact Parseval energy on every full unit period, with arbitrary
complex coefficients and arbitrary finite integer frequency set. -/
theorem rwPoly_integral_unit (S:Finset ℤ)(c:ℤ→ℂ)(u:ℝ):
    (∫x in u..u+1,‖rwPoly S c x‖^2)=∑ n∈S,‖c n‖^2:=by
  apply Complex.ofReal_injective
  rw [←intervalIntegral.integral_ofReal]
  push_cast
  simp_rw [rwPoly_sq_expand]
  rw [intervalIntegral.integral_finsetSum (f:=fun m x=>∑ n∈S,c m*star (c n)*rwTone (m-n) x)
    (fun m hm=>(continuous_finsetSum _ (fun n hn=>continuous_const.mul (rwTone_continuous (m-n)))).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro m hm
  rw [intervalIntegral.integral_finsetSum (f:=fun n x=>c m*star (c n)*rwTone (m-n) x)
    (fun n hn=>(continuous_const.mul (rwTone_continuous (m-n))).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul,rwTone_integral_unit,sub_eq_zero]
  rw [Finset.sum_eq_single m]
  · rw [if_pos rfl,mul_one]
    exact Complex.mul_conj' _
  · intro n hn hne
    rw [if_neg hne.symm,mul_zero]
  · intro h;exact (h hm).elim

end
end R532
