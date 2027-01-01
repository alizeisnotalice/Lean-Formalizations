module
public import R604.ActualComparisonSamplingTelescope
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

theorem twoDimensional_geometric (J:ℕ):
    (∑j∈Finset.range J,((2:ℝ)^j)^(1/4:ℝ))≤8*((2:ℝ)^J)^(1/4:ℝ):=by
  have hq:(9/8:ℝ)≤(2:ℝ)^(1/4:ℝ):=by
    have h:((9/8:ℝ)^4)^(1/4:ℝ)≤(2:ℝ)^(1/4:ℝ):=
      Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(9/8:ℝ)),show ((4:ℕ):ℝ)*(1/4)=1 by norm_num,Real.rpow_one] at h
    exact h
  induction J with
  | zero=>simp
  | succ J ih =>
    rw [Finset.sum_range_succ,pow_succ,Real.mul_rpow (by positivity) (by norm_num:0≤(2:ℝ))]
    have H:=mul_le_mul_of_nonneg_right hq (show 0≤((2:ℝ)^J)^(1/4:ℝ) by positivity)
    nlinarith

theorem twoDimensional_scale_choice {N:ℕ}(hN:1≤N):
    ∃J:ℕ,(∑j∈Finset.range J,((2:ℝ)^j)^(1/4:ℝ))≤16*(N:ℝ)^(1/8:ℝ)∧
      (N:ℝ)/((2:ℝ)^J)≤(N:ℝ)^(1/2:ℝ):=by
  let J:=Nat.clog 4 N
  have hJ₁:N≤4^J:=Nat.le_pow_clog (by norm_num) _
  have hJ₂:(2:ℝ)^J≤2*(N:ℝ)^(1/2:ℝ):=by
    by_cases h:J=0
    · rw [h,pow_zero]
      have H:1≤(N:ℝ)^(1/2:ℝ):=Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
      linarith
    · have hN':1<N:=by
        by_contra! hN'
        have hEq:N=1:=by omega
        simp [J,hEq] at h
      have hlow:4^(J-1)<N:=Nat.pow_pred_clog_lt_self 4 hN'
      have H:(4:ℝ)^(J-1)≤(N:ℝ):=by exact_mod_cast hlow.le
      have hpow:((4:ℝ)^(J-1))^(1/2:ℝ)=(2:ℝ)^(J-1):=by
        rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(4:ℝ)),mul_comm,Real.rpow_mul (by norm_num:0≤(4:ℝ)),Real.rpow_natCast]
        rw [show (4:ℝ)^(1/2:ℝ)=2 by rw [←Real.sqrt_eq_rpow];nlinarith [Real.sq_sqrt (by norm_num:0≤(4:ℝ)),Real.sqrt_nonneg (4:ℝ)]]
      have H':(2:ℝ)^(J-1)≤(N:ℝ)^(1/2:ℝ):=hpow ▸ Real.rpow_le_rpow (by positivity) H (by norm_num)
      have hw:J=J-1+1:=by omega
      conv_lhs => rw [hw,pow_succ]
      linarith
  have hJ₃:(N:ℝ)^(1/2:ℝ)≤(2:ℝ)^J:=by
    have H:(N:ℝ)≤(4:ℝ)^J:=by exact_mod_cast hJ₁
    have hpow:((4:ℝ)^J)^(1/2:ℝ)=(2:ℝ)^J:=by
      rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(4:ℝ)),mul_comm,Real.rpow_mul (by norm_num:0≤(4:ℝ)),Real.rpow_natCast]
      rw [show (4:ℝ)^(1/2:ℝ)=2 by rw [←Real.sqrt_eq_rpow];nlinarith [Real.sq_sqrt (by norm_num:0≤(4:ℝ)),Real.sqrt_nonneg (4:ℝ)]]
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) H (by norm_num)).trans_eq hpow
  refine ⟨J,?_,?_⟩
  · apply (twoDimensional_geometric J).trans
    have H:=Real.rpow_le_rpow (by positivity:0≤(2:ℝ)^J) hJ₂ (by norm_num:0≤(1/4:ℝ))
    rw [Real.mul_rpow (by norm_num:0≤(2:ℝ)) (by positivity),←Real.rpow_mul (Nat.cast_nonneg _),show (1/2:ℝ)*(1/4)=1/8 by norm_num] at H
    have HH:(2:ℝ)^(1/4:ℝ)≤2:=(Real.rpow_le_rpow_of_exponent_le (by norm_num:1≤(2:ℝ)) (by norm_num: (1/4:ℝ)≤1)).trans_eq (Real.rpow_one _)
    nlinarith [mul_le_mul_of_nonneg_right HH (show 0≤(N:ℝ)^(1/8:ℝ) by positivity)]
  · rw [div_le_iff₀ (by positivity)]
    have hh:((N:ℝ)^(1/2:ℝ))*((N:ℝ)^(1/2:ℝ))=(N:ℝ):=by
      rw [←Real.rpow_add (by exact_mod_cast (show 0<N by omega)),show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one]
    calc
      (N:ℝ)=_:=hh.symm
      _≤_:=mul_le_mul_of_nonneg_left hJ₃ (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end
end R604
