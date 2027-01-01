module
public import R604.ActualConflictHalfChoice

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

/-- The exact scalar estimate used after the half-sample retaining
a segment. This holds for all probabilities including zero and one. -/
theorem conflict_exponential_moment (b:ℝ)(hb:0<b):
    ∃C:ℝ,0<C∧∀m:ℕ,∀p∈Icc (0:ℝ) 1,p^b*(1-p)^m≤C*((m+1:ℕ):ℝ)^(-b):=by
  let C:ℝ:=1+(2*b)^b
  refine ⟨C,by dsimp [C];positivity,fun m p hp=>?_⟩
  by_cases hm:m=0
  · subst m
    have hp':p^b≤1:=by simpa using Real.rpow_le_rpow hp.1 hp.2 hb.le
    simpa [C] using hp'.trans (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _))
  · have hm':1≤m:=Nat.pos_of_ne_zero hm
    let z:ℝ:=((m+1:ℕ):ℝ)*p
    have hz:0≤z:=mul_nonneg (Nat.cast_nonneg _) hp.1
    have hβ:0<2*b:=by positivity
    have hExp:1-p≤Real.exp (-p):=by linarith [Real.add_one_le_exp (-p)]
    have hPow:(1-p)^m≤Real.exp (-(m:ℝ)*p):=by
      apply (pow_le_pow_left₀ (sub_nonneg.mpr hp.2) hExp _).trans_eq
      rw [←Real.exp_nat_mul]
      congr 1
      ring
    have hzExp:z≤(2*b)*Real.exp (z/(2*b)):=by
      have H:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z/(2*b))) hβ.le
      have H':2*b*(z/(2*b)+1)=z+2*b:=by field_simp
      rw [H'] at H
      linarith
    have hZpow:z^b≤(2*b)^b*Real.exp (z/2):=by
      apply (Real.rpow_le_rpow hz hzExp hb.le).trans_eq
      rw [Real.mul_rpow hβ.le (Real.exp_pos _).le,←Real.exp_mul]
      congr 2
      field_simp
    have hmp:z/2≤(m:ℝ)*p:=by
      have H:((m+1:ℕ):ℝ)/2≤m:=by push_cast; linarith [show (1:ℝ)≤m by exact_mod_cast hm']
      dsimp [z]
      nlinarith [mul_le_mul_of_nonneg_right H hp.1]
    have hP' : (p^b*(1-p)^m)*((m+1:ℕ):ℝ)^b≤(2*b)^b:=by
      calc
        _=z^b*(1-p)^m:=by
          rw [show z^b=((m+1:ℕ):ℝ)^b*p^b by exact Real.mul_rpow (Nat.cast_nonneg _) hp.1]
          ring
        _≤((2*b)^b*Real.exp (z/2))*Real.exp (-(m:ℝ)*p):=
          mul_le_mul hZpow hPow (pow_nonneg (sub_nonneg.mpr hp.2) _) (by positivity)
        _=(2*b)^b*Real.exp (z/2-(m:ℝ)*p):=by rw [mul_assoc,←Real.exp_add];congr 2;ring
        _≤(2*b)^b*1:=mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hmp)) (by positivity)
        _=_:=mul_one _
    have hM:0<((m+1:ℕ):ℝ)^b:=Real.rpow_pos_of_pos (by positivity) _
    have hDiv: p^b*(1-p)^m≤(2*b)^b/((m+1:ℕ):ℝ)^b:=(le_div_iff₀ hM).mpr hP'
    rw [div_eq_mul_inv,←Real.rpow_neg (Nat.cast_nonneg _)] at hDiv
    exact hDiv.trans (mul_le_mul_of_nonneg_right (by dsimp [C];exact le_add_of_nonneg_left zero_le_one) (by positivity))

end
end R604
