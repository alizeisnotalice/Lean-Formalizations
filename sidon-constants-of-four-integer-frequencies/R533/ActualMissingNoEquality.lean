module
public import R533.ActualCyclotomicTotient

@[expose] public section
namespace R533.Actual
open Real
noncomputable section

theorem missing_AStar_ne_c {l g:ℕ}(hl:4≤l)(hEven:Even l)(hg:0<g)(hgl:g<l)(p:ℤ):
    missingAStar (g:ℝ) ((π/l)*(p:ℝ))≠cos (π/l):=by
  intro he
  have hL:0<(l:ℝ):=by exact_mod_cast (show 0<l by omega)
  have hθ:0<π/l:=div_pos Real.pi_pos hL
  have hθ':π/l<π/2:=div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast (show 2<l by omega))
  have hc:0<cos (π/l):=Real.cos_pos_of_mem_Ioo ⟨by linarith[Real.pi_pos],hθ'⟩
  by_cases hg1:g=1
  · subst g
    rw[Nat.cast_one,missingAStar_g_one] at he
    linarith[abs_nonneg (cos ((π/l)*(p:ℝ)))]
  have h3:=missing_equal_g_three hl hEven (show 2≤g by omega) hgl p he
  subst g
  have h4:l=4:=by
    by_contra! hne
    obtain ⟨k,hk⟩:=hEven
    have h6:6≤l:=by omega
    have H:=missingAStar_eq_cyclotomic hl (by norm_num : 2≤3) hgl p he 1 (Nat.coprime_one_left _)
    norm_num [Real.cos_pi_div_three] at H
    have hθ6:π/l≤π/6:=div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast h6)
    have Hc:=Real.cos_le_cos_of_nonneg_of_le_pi hθ.le (by linarith[Real.pi_pos]) hθ6
    rw[Real.cos_pi_div_six] at Hc
    nlinarith[Real.sq_sqrt (show 0≤(3:ℝ) by norm_num),Real.sqrt_nonneg (3:ℝ)]
  subst l
  obtain ⟨r,hr,hR⟩:=circular_half_integer_phase (l:=4) (by norm_num) p
  rw[actual_missingAStar_formula _ _ (by norm_num),hR] at he
  norm_num only[Nat.cast_ofNat] at he
  rw[Real.cos_pi_div_three,Real.cos_pi_div_four] at he
  have hr2:r≤2:=by omega
  interval_cases r
  · have harg:(π-2*(π/4*(0:ℕ)))/3=π/3:=by push_cast;ring
    rw[harg,Real.cos_pi_div_three] at he
    nlinarith[Real.sq_sqrt (show 0≤(2:ℝ) by norm_num)]
  · have harg:(π-2*(π/4*(1:ℕ)))/3=π/6:=by push_cast;ring
    rw[harg,Real.cos_pi_div_six] at he
    have h2:=Real.sq_sqrt (show 0≤(2:ℝ) by norm_num)
    have h3:=Real.sq_sqrt (show 0≤(3:ℝ) by norm_num)
    have H:Real.sqrt 3=2*Real.sqrt 2-1:=by linarith
    rw[H] at h3
    have H2:Real.sqrt 2=3/2:=by nlinarith
    rw[H2] at h2
    norm_num at h2
  · have harg:(π-2*(π/4*(2:ℕ)))/3=0:=by push_cast;ring
    rw[harg,Real.cos_zero] at he
    nlinarith[Real.sq_sqrt (show 0≤(2:ℝ) by norm_num)]

end
end R533.Actual
