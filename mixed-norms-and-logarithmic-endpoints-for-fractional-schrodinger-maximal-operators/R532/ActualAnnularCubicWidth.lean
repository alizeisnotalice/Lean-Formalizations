module
public import R532.ActualAnnularScaledInverse
public import R532.ActualAnnularNarrowSeries

@[expose] public section
namespace R532
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators Classical
noncomputable section

theorem annular_inverse_width_sum (S:Finset ℕ)(L ζ:ℝ)(hL:0<L)(hζ:0<ζ)
    (hW:∀j∈S,L≤annularFreqWidth j):
    ∑j∈S,(annularFreqWidth j)^(-ζ)≤L^(-ζ)/(1-(2:ℝ)^(-ζ)):=by
  let q:ℝ:=(2:ℝ)^(-ζ)
  have hq:0<q:=Real.rpow_pos_of_pos (by norm_num) _
  have hq1:q<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hDen:0<1-q:=by linarith
  by_cases hS:S.Nonempty
  · let n:=S.max' hS
    have hn:n∈S:=Finset.max'_mem _ _
    have hSub:S⊆Finset.range (n+1):=by
      intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' _ _ hj))
    have hGeom:∀k:ℕ,∑j∈Finset.range k,q^j≤(1-q)⁻¹:=by
      intro k
      have HE:(∑j∈Finset.range k,q^j)*(1-q)=1-q^k:=by
        induction k with
        | zero=>simp
        | succ k ih=>rw[Finset.sum_range_succ,add_mul,ih,pow_succ];ring
      rw[←one_div]
      exact (le_div_iff₀ hDen).mpr (by rw[HE];linarith[pow_nonneg hq.le k])
    calc
      _≤∑j∈Finset.range (n+1),(annularFreqWidth j)^(-ζ):=Finset.sum_le_sum_of_subset_of_nonneg hSub
        (fun j _ _=>Real.rpow_nonneg (annularFreqWidth_pos _).le _)
      _=∑j∈Finset.range (n+1),(annularFreqWidth (n-j))^(-ζ):=by
        rw[←Finset.sum_range_reflect]
        simp
      _≤∑j∈Finset.range (n+1),L^(-ζ)*q^j:=by
        apply Finset.sum_le_sum
        intro j hj
        have hj':j≤n:=Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have he:annularFreqWidth (n-j)=annularFreqWidth n*(2:ℝ)^j:=by
          unfold annularFreqWidth
          rw[show n=(n-j)+j by omega,pow_add]
          -- undo the substitution in the left exponent
          have hN:(n-j+j-j)=n-j:=by omega
          rw[hN]
          field_simp
        rw[he,Real.mul_rpow (annularFreqWidth_pos _).le (by positivity),←Real.rpow_natCast_mul (by norm_num:0≤(2:ℝ)),
          mul_comm (j:ℝ) (-ζ),Real.rpow_mul_natCast (by norm_num:0≤(2:ℝ))]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hL (hW n hn) (by linarith)) (by positivity)
      _=L^(-ζ)*(∑j∈Finset.range (n+1),q^j):=(Finset.mul_sum ..).symm
      _≤_:=by rw[div_eq_mul_inv];exact mul_le_mul_of_nonneg_left (hGeom _) (Real.rpow_nonneg hL.le _)
  · have he:S=∅:=Finset.not_nonempty_iff_eq_empty.mp hS
    rw[he,Finset.sum_empty]
    exact div_nonneg (Real.rpow_nonneg hL.le _) hDen.le

def cubicScale (m r:ℝ):ℝ:=2*max r (m^(-1/4:ℝ))

theorem cubic_width_sum (S:Finset ℕ)(m β ζ ε:ℝ)(hm:1≤m)(hβ:0<β)(hζ:0<ζ)
    (hε:0<ε)(hζε:ζ≤ε/10000)
    (hW:∀j∈S,(m^4)^(-100:ℝ)≤annularFreqWidth j∧annularFreqWidth j≤(m^4)^(-β)):
    ∑j∈S,(annularFreqWidth j)^(-ζ)*(cubicScale m (annularFreqWidth j))^(2*ε)≤
      (2:ℝ)^(2*ε)*
        (m^(-4*β*(2*ε-ζ))/(1-(2:ℝ)^(-(2*ε-ζ)))+
         m^(400*ζ-ε/2)/(1-(2:ℝ)^(-ζ))):=by
  have hm0:0<m:=by linarith
  have hK:0<m^4:=by positivity
  have hpos:0<2*ε-ζ:=by linarith
  let F:=S.filter (fun j=>m^(-1/4:ℝ)≤annularFreqWidth j)
  let G:=S.filter (fun j=>¬m^(-1/4:ℝ)≤annularFreqWidth j)
  have hF:∀j∈F,annularFreqWidth j≤(m^4)^(-β):=fun j hj=>(hW j (Finset.mem_filter.mp hj).1).2
  have hG:∀j∈G,(m^4)^(-100:ℝ)≤annularFreqWidth j:=fun j hj=>(hW j (Finset.mem_filter.mp hj).1).1
  have hH:∀j∈F,(annularFreqWidth j)^(-ζ)*(cubicScale m (annularFreqWidth j))^(2*ε)=
      (2:ℝ)^(2*ε)*(annularFreqWidth j)^(2*ε-ζ):=by
    intro j hj
    unfold cubicScale
    rw[max_eq_left (Finset.mem_filter.mp hj).2,Real.mul_rpow (by norm_num) (annularFreqWidth_pos _).le,
      ←mul_assoc,mul_comm ((annularFreqWidth j)^(-ζ)) _,mul_assoc,←Real.rpow_add (annularFreqWidth_pos _)]
    congr 2;ring
  have hL:∀j∈G,(annularFreqWidth j)^(-ζ)*(cubicScale m (annularFreqWidth j))^(2*ε)=
      ((2:ℝ)^(2*ε)*m^(-ε/2))*(annularFreqWidth j)^(-ζ):=by
    intro j hj
    unfold cubicScale
    rw[max_eq_right (le_of_not_ge (Finset.mem_filter.mp hj).2),
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hm0.le _),
      ←Real.rpow_mul hm0.le,show (-1/4:ℝ)*(2*ε)= -ε/2 by ring]
    ring
  rw[←Finset.sum_filter_add_sum_filter_not S (fun j=>m^(-1/4:ℝ)≤annularFreqWidth j)]
  change (∑j∈F,_) + (∑j∈G,_) ≤ _
  rw[Finset.sum_congr rfl hH,Finset.sum_congr rfl hL,←Finset.mul_sum,←Finset.mul_sum]
  have HF:=annular_width_power_sum F ((m^4)^(-β)) (2*ε-ζ) (Real.rpow_pos_of_pos hK _) hpos hF
  have HG:=annular_inverse_width_sum G ((m^4)^(-100:ℝ)) ζ (Real.rpow_pos_of_pos hK _) hζ hG
  have H:=add_le_add (mul_le_mul_of_nonneg_left HF (show 0≤(2:ℝ)^(2*ε) by positivity))
    (mul_le_mul_of_nonneg_left HG (by positivity:0≤(2:ℝ)^(2*ε)*m^(-ε/2)))
  apply H.trans_eq
  have H1:((m^4)^(-β))^(2*ε-ζ)=m^(-4*β*(2*ε-ζ)):=by
    rw[←Real.rpow_natCast_mul hm0.le,←Real.rpow_mul hm0.le]
    norm_num <;> ring
  have H2:((m^4)^(-100:ℝ))^(-ζ)=m^(400*ζ):=by
    rw[←Real.rpow_natCast_mul hm0.le,←Real.rpow_mul hm0.le]
    norm_num <;> ring
  rw[H1,H2]
  have H3:m^(-ε/2)*m^(400*ζ)=m^(400*ζ-ε/2):=by rw[←Real.rpow_add hm0];congr 1;ring
  rw[mul_add]
  congr 1
  calc
    _=(2:ℝ)^(2*ε)*((m^(-ε/2)*m^(400*ζ))/(1-(2:ℝ)^(-ζ))):=by ring
    _=_:=by rw[H3]

end
end R532
