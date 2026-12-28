module
public import R533.ActualAPClassify

@[expose] public section
namespace R533.Actual
open Real Finset
open scoped BigOperators
noncomputable section

theorem normalized_not_all_even {A B H:ℕ}(hn:normalizedTuple A B H):
    ¬(A%2=0∧B%2=0∧H%2=0):=by
  rintro ⟨ha,hb,hh⟩
  have h:2∣Nat.gcd A (Nat.gcd B H):=Nat.dvd_gcd (by omega) (Nat.dvd_gcd (by omega) (by omega))
  rw[hn.2.2.2.1] at h
  norm_num at h

theorem apRow_two_mid_odd {A B H:ℕ}(hn:normalizedTuple A B H)(j:Fin 4)
    {b:Fin 4→ℤ}(hb:affineBasis (fourTuple A B H) (apRow j) b)
    (hg:apStep A B H j=2)(hbj:b j=(apStep A B H j:ℤ)):
    b (apMid j)%2=1:=by
  have hAP:affineRelation (fourTuple A B H) (apRow j):=(twoRows_are_relations hb.1).1
  obtain ⟨hSum,hDot⟩:=(twoRows_are_relations hb.1).2
  have hEven:=normalized_not_all_even hn
  obtain ⟨hA,hAB,hBH,hcop,hS⟩:=hn
  simp only[Fin.sum_univ_four] at hSum
  norm_num[Fin.sum_univ_four,fourTuple] at hDot
  fin_cases j
  · change B-A=2 at hg
    change b 0=↑(B-A) at hbj
    rw[hg] at hbj
    norm_num[affineRelation,Fin.sum_univ_four,fourTuple,apRow] at hAP
    have hB:B=A+2:=by omega
    have hH:H=A+4:=by omega
    have hAodd:A%2=1:=by omega
    have hEq:b 2+2*b 3=(A:ℤ):=by
      have hb':(B:ℤ)=A+2:=by exact_mod_cast hB
      have hh':(H:ℤ)=A+4:=by exact_mod_cast hH
      rw[hb',hh'] at hDot
      have hb0:b 0=2:=by exact_mod_cast hbj
      have H:2*(b 2+2*b 3-(A:ℤ))=0:=by linear_combination hDot-(A:ℤ)*hSum+(A:ℤ)*hb0
      omega
    change b 2%2=1
    omega
  · change B=2 at hg
    change b 1=(B:ℤ) at hbj
    norm_num[affineRelation,Fin.sum_univ_four,fourTuple,apRow] at hAP
    have hH:H=4:=by omega
    have hA':A=1:=by omega
    rw[hg,hH,hA'] at hDot
    rw[hg] at hbj
    change b 2%2=1
    omega
  · change A=2 at hg
    change b 2=(A:ℤ) at hbj
    norm_num[affineRelation,Fin.sum_univ_four,fourTuple,apRow] at hAP
    have hH:H=4:=by omega
    have hB':B=3:=by omega
    rw[hg,hH,hB'] at hDot
    rw[hg] at hbj
    change b 1%2=1
    omega
  · change A=2 at hg
    change b 3=(A:ℤ) at hbj
    norm_num[affineRelation,Fin.sum_univ_four,fourTuple,apRow] at hAP
    have hB:B=4:=by omega
    have hHodd:H%2=1:=by omega
    rw[hg,hB] at hDot
    rw[hg] at hbj
    have hEq:b 1+2*b 2=-(H:ℤ):=by
      rw[hbj] at hDot
      norm_num at hDot
      omega
    change b 1%2=1
    omega

theorem missingAStar_two_integer(q:ℤ):missingAStar 2 ((q:ℝ)*π)=0:=by
  rw[show (q:ℝ)*π=0+(q:ℝ)*π by ring,missingAStar_alpha_shift,actual_missingAStar_formula _ _ (by norm_num)]
  have h:halfCircularDistance 0=0:=by unfold halfCircularDistance;rw[mul_zero,circularDistance_eq_abs (by simp[Real.pi_nonneg])];simp
  rw[h]
  simp[Real.cos_pi_div_two]

theorem missingAStar_three_quarter:missingAStar 3 (π/4)=(1+Real.sqrt 3)/4:=by
  rw[actual_missingAStar_formula _ _ (by norm_num)]
  have h:halfCircularDistance (π/4)=π/4:=by
    unfold halfCircularDistance
    rw[circularDistance_eq_abs (by rw[abs_of_nonneg (by positivity)];linarith[Real.pi_pos]),abs_of_nonneg (by positivity)]
    ring
  rw[h,show (π-2*(π/4))/3=π/6 by ring,Real.cos_pi_div_three,Real.cos_pi_div_six]
  ring

theorem apRow_small_AStar {A B H:ℕ}(hn:normalizedTuple A B H)(j:Fin 4)
    {b:Fin 4→ℤ}(hb:affineBasis (fourTuple A B H) (apRow j) b)
    (hg:apStep A B H j<4)(hbj:b j=(apStep A B H j:ℤ)):
    missingAStar (apStep A B H j:ℝ) (relationDot b (fun i=>angleSign (apRow j i)*(π/relationLength (apRow j))))<
      cos (π/relationLength (apRow j)):=by
  rw[apRow_alpha_formula hn j hb,apRow_len, Nat.cast_ofNat,Real.cos_pi_div_four]
  have hPos:=apStep_pos hn j
  have h2: (7/5:ℝ)<Real.sqrt 2:=by
    apply lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
    rw[Real.sq_sqrt (by norm_num:0≤(2:ℝ))]
    norm_num
  rcases (show apStep A B H j=1∨apStep A B H j=2∨apStep A B H j=3 by omega) with h|h|h
  · rw[h,Nat.cast_one,missingAStar_g_one]
    have H:=abs_nonneg (cos (π/4*(-(b j:ℝ)-2*(b (apMid j):ℝ))))
    linarith
  · have hOdd:=apRow_two_mid_odd hn j hb h hbj
    rw[h] at hbj
    have he:∃q:ℤ,-b j-2*b (apMid j)=4*q:=by
      refine ⟨(-b j-2*b (apMid j))/4,?_⟩
      omega
    obtain ⟨q,hq⟩:=he
    have H:(-(b j:ℝ)-2*(b (apMid j):ℝ))=4*(q:ℝ):=by exact_mod_cast hq
    rw[h,Nat.cast_ofNat,H,show π/4*(4*(q:ℝ))=(q:ℝ)*π by ring,missingAStar_two_integer]
    linarith
  · rw[h] at hbj
    have hOdd:(-b j-2*b (apMid j))%2=1:=by omega
    have hCases:(∃q:ℤ,-b j-2*b (apMid j)=4*q+1)∨(∃q:ℤ,-b j-2*b (apMid j)=4*q-1):=by
      by_cases H:(-b j-2*b (apMid j))%4=1
      · exact Or.inl ⟨(-b j-2*b (apMid j))/4,by omega⟩
      · exact Or.inr ⟨(-b j-2*b (apMid j)+1)/4,by omega⟩
    have h3:Real.sqrt 3<7/4:=by
      apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
      rw[Real.sq_sqrt (by norm_num:0≤(3:ℝ))]
      norm_num
    rw[h,Nat.cast_ofNat]
    rcases hCases with ⟨q,hq⟩|⟨q,hq⟩
    · have H:(-(b j:ℝ)-2*(b (apMid j):ℝ))=4*(q:ℝ)+1:=by exact_mod_cast hq
      rw[H,show π/4*(4*(q:ℝ)+1)=π/4+(q:ℝ)*π by ring,missingAStar_alpha_shift,missingAStar_three_quarter]
      linarith
    · have H:(-(b j:ℝ)-2*(b (apMid j):ℝ))=4*(q:ℝ)-1:=by exact_mod_cast hq
      rw[H,show π/4*(4*(q:ℝ)-1)= -(π/4)+(q:ℝ)*π by ring,missingAStar_alpha_shift,missingAStar_alpha_neg,missingAStar_three_quarter]
      linarith
end
end R533.Actual
