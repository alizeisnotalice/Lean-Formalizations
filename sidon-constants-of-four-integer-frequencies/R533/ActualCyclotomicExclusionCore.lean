module
public import R533.ActualCyclotomicAngles

@[expose] public section
namespace R533.Actual
open Real Polynomial
noncomputable section

theorem cosine_cyclotomic_sum_transport {N a b c u:ℕ}(hN:0<N)(ha:a≤N)(hb:b≤N)(hc:c≤N)
    (hu:Nat.Coprime u N)
    (hEq:cos ((a:ℝ)*(2*π/N))+cos ((b:ℝ)*(2*π/N))=2*cos ((c:ℝ)*(2*π/N))):
    cos ((a:ℝ)*(2*π*(u:ℝ)/N))+cos ((b:ℝ)*(2*π*(u:ℝ)/N))=
      2*cos ((c:ℝ)*(2*π*(u:ℝ)/N)):=by
  let P:ℚ[X]:=(X^a+X^(N-a))+(X^b+X^(N-b))-2*(X^c+X^(N-c))
  have hP:Polynomial.aeval (cis (2*π/N)) P=0:=by
    unfold P
    simp only[map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat]
    have h0:cis (2*π/N)=cis (2*π*(1:ℕ)/N):=by simp
    rw[h0,show cis (2*π*(1:ℕ)/N)^a+cis (2*π*(1:ℕ)/N)^(N-a)=
      ((2*cos ((a:ℝ)*(2*π/N)):ℝ):ℂ) by simpa using (cis_cos_pair (u:=1) hN ha),
      show cis (2*π*(1:ℕ)/N)^b+cis (2*π*(1:ℕ)/N)^(N-b)=
      ((2*cos ((b:ℝ)*(2*π/N)):ℝ):ℂ) by simpa using (cis_cos_pair (u:=1) hN hb),
      show cis (2*π*(1:ℕ)/N)^c+cis (2*π*(1:ℕ)/N)^(N-c)=
      ((2*cos ((c:ℝ)*(2*π/N)):ℝ):ℂ) by simpa using (cis_cos_pair (u:=1) hN hc)]
    have H:((cos ((a:ℝ)*(2*π/N)):ℝ):ℂ)+((cos ((b:ℝ)*(2*π/N)):ℝ):ℂ)=
      2*((cos ((c:ℝ)*(2*π/N)):ℝ):ℂ):=by exact_mod_cast hEq
    simp only[Complex.ofReal_mul,Complex.ofReal_ofNat] 
    linear_combination 2*H
  have H:=cyclotomic_aeval_transport (n:=N) hN hu P hP
  unfold P at H
  simp only[map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat] at H
  rw[cis_cos_pair (u:=u) hN ha,cis_cos_pair (u:=u) hN hb,cis_cos_pair (u:=u) hN hc] at H
  have H' := congrArg Complex.re H
  simp only[Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at H'
  norm_num at H'
  linarith

theorem missingAStar_eq_cyclotomic {l g:ℕ}(hl:4≤l)(hg:2≤g)(hgl:g<l)(p:ℤ)
    (he:missingAStar (g:ℝ) ((π/l)*(p:ℝ))=cos (π/l))
    (u:ℕ)(hu:Nat.Coprime u (2*l*g)):
    cos (π*(u:ℝ)/g)≥2*cos (π*(u:ℝ)/l)-1:=by
  obtain ⟨r,hr,hR⟩:=circular_half_integer_phase (l:=l) (by omega) p
  rw[actual_missingAStar_formula _ _ (by exact_mod_cast hg),hR] at he
  let N:=2*l*g
  let b:=l-2*r
  have hN:0<N:=by unfold N;positivity
  have ha:l≤N:=by unfold N;nlinarith
  have hb:b≤N:=by unfold b;omega
  have hc:g≤N:=by unfold N;nlinarith
  have hL:0<(l:ℝ):=by exact_mod_cast (show 0<l by omega)
  have hG:0<(g:ℝ):=by exact_mod_cast (show 0<g by omega)
  have hEq:cos ((l:ℝ)*(2*π/N))+cos ((b:ℝ)*(2*π/N))=2*cos ((g:ℝ)*(2*π/N)):=by
    have H1:(l:ℝ)*(2*π/N)=π/g:=by unfold N;push_cast;field_simp <;> ring
    have H2:(b:ℝ)*(2*π/N)=(π-2*(π/l*(r:ℝ)))/g:=by
      unfold b N
      rw[Nat.cast_sub hr]
      push_cast
      field_simp <;> ring
    have H3:(g:ℝ)*(2*π/N)=π/l:=by unfold N;push_cast;field_simp <;> ring
    rw[H1,H2,H3]
    linarith
  have H:=cosine_cyclotomic_sum_transport hN ha hb hc hu hEq
  have H1:(l:ℝ)*(2*π*(u:ℝ)/N)=π*(u:ℝ)/g:=by unfold N;push_cast;field_simp <;> ring
  have H3:(g:ℝ)*(2*π*(u:ℝ)/N)=π*(u:ℝ)/l:=by unfold N;push_cast;field_simp <;> ring
  rw[H1,H3] at H
  linarith[Real.cos_le_one ((b:ℝ)*(2*π*(u:ℝ)/N))]

theorem cos_period_nat_mod_one {l u:ℕ}(hl:0<l)(hu:Nat.ModEq (2*l) u 1):
    cos (π*(u:ℝ)/l)=cos (π/l):=by
  have hmod:u%(2*l)=1:=by
    change u%(2*l)=1%(2*l) at hu
    rw[Nat.mod_eq_of_lt (show 1<2*l by omega)] at hu
    exact hu
  have he:u=1+(2*l)*(u/(2*l)):=by
    have h:=Nat.mod_add_div u (2*l)
    rw[hmod] at h
    omega
  let q:ℕ:=u/(2*l)
  apply phaseCongruent_cos
  refine ⟨(q:ℤ),?_⟩
  have hL:0<(l:ℝ):=by exact_mod_cast hl
  have heq:u=1+2*l*q:=he
  have H:(u:ℝ)=1+2*(l:ℝ)*(q:ℝ):=by exact_mod_cast heq
  rw[H,Int.cast_natCast]
  field_simp <;> ring

theorem cosine_gt_double_of_ge_four {l:ℕ}(hl:4≤l):2*cos (π/l)-1>cos (2*π/l):=by
  have hL:0<(l:ℝ):=by exact_mod_cast (show 0<l by omega)
  have hθ:0<π/l:=div_pos Real.pi_pos hL
  have hθ':π/l<π/2:=div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast (show 2<l by omega))
  have hcos:0<cos (π/l):=Real.cos_pos_of_mem_Ioo ⟨by linarith[Real.pi_pos],hθ'⟩
  have hcos':cos (π/l)<1:=by simpa only[Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi (show 0≤(0:ℝ) by rfl) (by linarith[Real.pi_pos]) hθ
  rw[show 2*π/l=2*(π/l) by ring,Real.cos_two_mul]
  nlinarith[mul_pos hcos (sub_pos.mpr hcos')]

end
end R533.Actual
