module
public import R533.ActualLPMaxTaylor

@[expose] public section
namespace R533.Actual
open Real Set Finset Filter
open scoped BigOperators
noncomputable section

theorem actual_norm_one_extremal (n:Fin 4→ℤ)(hn:Function.Injective n):
    ∃a:Fin 4→ℂ,circleNorm n a=1∧coefficientMass a=sidonConstant n:=by
  obtain ⟨a,ha,hp0,hS,_⟩:=sidonConstant_maximum_ratio (by decide :0<4) n hn
  have ha0:a≠0:=by
    intro H
    have HH:coefficientMass a=0:=(coefficientMass_eq_zero_iff a).2 H
    linarith
  have hp:=circleNorm_positive n hn a ha0
  let C:ℂ:=↑((circleNorm n a)⁻¹)
  let b:Fin 4→ℂ:=fun i=>C*a i
  have hC:‖C‖=(circleNorm n a)⁻¹:=Complex.norm_of_nonneg (inv_nonneg.mpr hp.le)
  refine ⟨b,?_,?_⟩
  · unfold b
    rw[circleNorm_mul,hC,inv_mul_cancel₀ hp.ne']
  · unfold b
    rw[coefficientMass_mul,hC,hS,div_eq_mul_inv,mul_comm]

theorem actual_extremal_first_two_real {A B H:ℕ}(hn:normalizedTuple A B H):
    ∃a:Fin 4→ℂ,laurentBound (fourTuple A B H) a 1∧
      coefficientMass a=sidonConstant (fourTuple A B H)∧
      a 0=(‖a 0‖:ℂ)∧a 1=(‖a 1‖:ℂ):=by
  let n:=fourTuple A B H
  obtain ⟨a,ha,hS⟩:=actual_norm_one_extremal n (fourTuple_injective hn.1 hn.2.1 hn.2.2.1)
  have hA:0<(A:ℝ):=by exact_mod_cast hn.1
  let s:= -(a 0).arg
  let t:=((a 0).arg-(a 1).arg)/(A:ℝ)
  let b:Fin 4→ℂ:=fun i=>cis s*(cis t)^(n i)*a i
  have hB(i:Fin 4):b i=(‖a i‖:ℂ)*cis ((a i).arg+s+(n i:ℝ)*t):=by
    unfold b
    conv_lhs=>rw[coefficient_arg_rep (a i)]
    rw[←cis_zpow]
    calc
      _=(‖a i‖:ℂ)*(cis (a i).arg*cis s*cis ((n i:ℝ)*t)):=by ring
      _=_:=by rw[←cis_add,←cis_add]
  have hN(i:Fin 4):‖b i‖=‖a i‖:=by
    rw[hB,norm_mul,cis_norm,Complex.norm_of_nonneg (norm_nonneg _),mul_one]
  refine ⟨b,?_,?_,?_,?_⟩
  · intro z hz
    have he:evalLaurent n b z=cis s*evalLaurent n a (cis t*z):=by
      unfold evalLaurent b
      simp_rw[mul_zpow,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw[he,norm_mul,cis_norm,one_mul,←ha]
    exact circleNorm_bound n a _ (by simp[norm_mul,cis_norm,hz])
  · rw[←hS]
    unfold coefficientMass
    simp_rw[hN]
  · rw[hN,hB]
    have hn0:n 0=0:=rfl
    rw[hn0,Int.cast_zero,zero_mul,add_zero]
    unfold s
    rw[add_neg_cancel,cis_zero,mul_one]
  · rw[hN,hB]
    have hn1:n 1=(A:ℤ):=rfl
    rw[hn1,Int.cast_natCast]
    have hEq:(a 1).arg+s+(A:ℝ)*t=0:=by unfold s t;field_simp;ring
    rw[hEq,cis_zero,mul_one]

theorem rationalLP_align_grid_loss {N:ℕ}(hN:0<N)(a:ℂ):
    ∃ξ∈rationalLPGrid N,(1-1/(2*(N:ℝ)^2))*‖a‖≤(ξ*a).re:=by
  obtain ⟨s,hs⟩:=rotate_to_real a
  obtain ⟨δ,hδ,hξ⟩:=rationalLPGrid_angular hN (cis_norm s)
  refine ⟨cis s*cis δ,hξ,?_⟩
  have he:(cis s*cis δ)*a=cis δ*(cis s*a):=by ring
  rw[he,hs,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero,cis_re]
  have hCos:=Real.one_sub_sq_div_two_le_cos (x:=δ)
  have hSq:=pow_le_pow_left₀ (abs_nonneg δ) hδ 2
  rw[sq_abs] at hSq
  have hEq:(1/(N:ℝ))^2/2=1/(2*(N:ℝ)^2):=by ring
  have hh:1-1/(2*(N:ℝ)^2)≤cos δ:=by rw[←hEq];linarith
  exact mul_le_mul_of_nonneg_right hh (norm_nonneg a)

end
end R533.Actual
