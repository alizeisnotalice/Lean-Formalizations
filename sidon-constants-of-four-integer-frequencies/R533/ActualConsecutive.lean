module
public import R533.ActualGramShift
public import R533.ActualFourSpecial

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators InnerProductSpace ComplexConjugate
noncomputable section

def consecutiveGram (ξ:ℂ):Fin 4→EuclideanSpace ℂ (Fin 3):=
  ![WithLp.toLp 2 ![0,3,1],WithLp.toLp 2 ![(Real.sqrt 6:ℂ),0,2],
    WithLp.toLp 2 ![(Real.sqrt 6:ℂ),0,-2],WithLp.toLp 2 ![0,3*ξ,-1]]

theorem consecutiveGram_shift (ξ:ℂ)(hξ:‖ξ‖=1):
    ∀i j:Fin 3,⟪consecutiveGram ξ i.castSucc,consecutiveGram ξ j.castSucc⟫_ℂ=
      ⟪consecutiveGram ξ i.succ,consecutiveGram ξ j.succ⟫_ℂ:=by
  have hξc:conj ξ*ξ=1:=by
    rw[mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hξ];norm_num
  have h6:((Real.sqrt 6:ℝ):ℂ)^2=6:=by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤6)
  have hN(i:Fin 4):‖consecutiveGram ξ i‖^2=10:=by
    fin_cases i <;> rw[EuclideanSpace.norm_sq_eq] <;>
      norm_num[consecutiveGram,Fin.sum_univ_three,norm_mul,norm_pow,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num : (0:ℝ)≤6),hξ]
  intro i j
  by_cases he:i=j
  · subst j
    rw[inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
    exact_mod_cast ((hN i.castSucc).trans (hN i.succ).symm)
  · fin_cases i <;> fin_cases j <;> (try contradiction) <;>
      norm_num[consecutiveGram,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,
        Fin.sum_univ_three,Complex.star_def,Complex.conj_ofReal,map_ofNat,h6] <;> first | linear_combination h6 | linear_combination -h6

theorem consecutiveGram_normSq (ξ a b c d:ℂ):
    ‖∑i:Fin 4,(![a,b,c,d] : Fin 4→ℂ) i • consecutiveGram ξ i‖^2=
      6*‖b+c‖^2+9*‖a+ξ*d‖^2+‖a+2*b-2*c-d‖^2:=by
  rw[EuclideanSpace.norm_sq_eq]
  simp[Fin.sum_univ_three,Fin.sum_univ_four,consecutiveGram,smul_eq_mul]
  -- Rearrange the three actual component sums.
  rw[show b*(Real.sqrt 6:ℂ)+c*(Real.sqrt 6:ℂ)=(Real.sqrt 6:ℂ)*(b+c) by ring,
    show a*3+d*(3*ξ)=3*(a+ξ*d) by ring,
    show a+b*2+-(c*2)+ -d=a+2*b-2*c-d by ring,norm_mul,norm_mul,
    mul_pow,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num : (0:ℝ)≤6)]
  norm_num

theorem actual_consecutive_upper:
    sidonBound (fourTuple 1 2 3) (5/3:ℝ):=by
  intro a M hP
  have hM:0≤M:=(norm_nonneg _).trans (hP 1 norm_one)
  obtain ⟨z,hz,hbc⟩:=R533.GoldenMoments.exists_alignment (a 1) (a 2)
  let α:Fin 4→ℂ:=![a 0,a 1*z,a 2*z^2,a 3*z^3]
  have hrot:∀u:ℂ,‖u‖=1→‖∑i,α i*u^i.val‖≤M:=by
    intro u hu
    have hm:‖z*u‖=1:=by simp[norm_mul,hz,hu]
    have H:=hP (z*u) hm
    rw[four_eval] at H
    have he:(∑i,α i*u^i.val)=a 0+a 1*(z*u)+a 2*(z*u)^2+a 3*(z*u)^3:=by
      simp[α,Fin.sum_univ_four,mul_pow]
      ring
    rw[he]
    simpa only[pow_one] using H

  obtain ⟨ξ,hξ,hξnorm⟩:=R533.GoldenMoments.exists_alignment (α 0) (α 3)
  have hB:=consecutive_gram_polynomial_bound (n:=3) (consecutiveGram ξ) (consecutiveGram_shift ξ hξ)
    α hM hrot
  have hEq:α=![α 0,α 1,α 2,α 3]:=by funext i;fin_cases i <;> rfl
  have hnorm:‖consecutiveGram ξ 0‖^2=10:=by
    rw[EuclideanSpace.norm_sq_eq]
    norm_num[consecutiveGram,Fin.sum_univ_three]
  have hbc':‖α 1+α 2‖=‖a 1‖+‖a 2‖:=by
    change ‖a 1*z+a 2*z^2‖=_
    rw[show a 1*z+a 2*z^2=z*(a 1+a 2*z) by ring,norm_mul,hz,one_mul,hbc]
  have had':‖α 0+ξ*α 3‖=‖a 0‖+‖a 3‖:=by
    rw[mul_comm ξ,hξnorm]
    change ‖a 0‖+‖a 3*z^3‖=_
    simp[norm_mul,norm_pow,hz]
  have hsq:‖∑i,α i • consecutiveGram ξ i‖^2≤10*M^2:=by
    have H:=pow_le_pow_left₀ (norm_nonneg _) hB 2
    rwa[mul_pow,hnorm,mul_comm] at H
  rw[hEq,consecutiveGram_normSq,hbc',had'] at hsq
  rw[four_mass]
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith[sq_nonneg (3*(‖a 0‖+‖a 3‖)-2*(‖a 1‖+‖a 2‖)),
    sq_nonneg ‖α 0+2*α 1-2*α 2-α 3‖]

theorem actual_consecutive_sidon:
    sidonConstant (fourTuple 1 2 3)=(5/3:ℝ):=
  le_antisymm ((sidonConstant_isLeast (by decide) _ (fourTuple_injective (by decide) (by decide) (by decide))).2 actual_consecutive_upper)
    actual_consecutive_lower

end
end R533.Actual
