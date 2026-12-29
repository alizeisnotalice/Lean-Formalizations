module
public import R532.DW24.LocalRatios

@[expose] public section
namespace R532.OS29
open Set Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5500000

/-- Exact entropy product for DW: count all actual reference points,
subtracting only the total length of discarded scale bins. -/
theorem dw_ratio_product_count {ι:Type*}{T m J l:ℕ}{s ε h loss c K R ν:ℝ}
    (hT:0 < T)(hs:0 ≤ s)(hs1:s ≤ 1)(hε:0 ≤ ε)(hεs:ε ≤ s/2)(hLoss:0 ≤ loss)
    (hc:0 < c)(hc1:c ≤ 1)(hK:1 ≤ K)(hR:0 ≤ R)
    {P:Finset GridPoint}(hP:P.Nonempty)
    {G:Finset ι}{a b:ι → ℕ}(S:BranchSchedule a b G m)
    (hG:G.card ≤ J)(hLen:S.L.length ≤ l)(hInt:∀i∈G,a i ≤ b i)
    (v:ι → ℝ)(r:ℕ → ℝ)(hRat:∀j < S.L.length,1 ≤ r j)
    (hProd:∏j∈Finset.range S.L.length,r j ≤ K^(7*S.L.length)*R)
    (hLocal:∀i∈G,c*(delta (T*(b i-a i)))^(-(s+v i)/2+ε) ≤ r (S.index i))
    (hCover:(m:ℝ)-loss*m ≤ ∑i∈G,((b i:ℝ)-a i))
    (hEntropy:dwProfile T m P m-h*m-2*loss*m ≤ ∑i∈G,v i*((b i:ℝ)-a i))
    (hBudget:K^(14*l) ≤ c^(2*J)*(delta (T*m))^(-ν+2*(ε+2*loss+h/2))):
    (P.card:ℝ) ≤ (delta (T*m))^(s-ν)*R^2:=by
  let f:=dwProfile T m P
  let e:=ε+2*loss+h/2
  let x:=((s*(m:ℝ)+f m)/2-e*m)
  let u:=fun i:ι=>((s+v i)/2-ε)*((b i:ℝ)-a i)
  have hEntropy':x ≤ ∑i∈G,u i:=by
    have he:∑i∈G,u i=(s/2-ε)*(∑i∈G,((b i:ℝ)-a i))+(1/2)*(∑i∈G,v i*((b i:ℝ)-a i)):=by
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi;dsimp [u];ring
    rw [he]
    have h1:=mul_le_mul_of_nonneg_left hCover (sub_nonneg.mpr hεs)
    have h2:=mul_le_mul_of_nonneg_left hEntropy (by norm_num : 0 ≤ (1:ℝ)/2)
    have h3:(s/2-ε)*(loss*m) ≤ loss*m:=by
      simpa using mul_le_mul_of_nonneg_right (show s/2-ε ≤ 1 by linarith) (mul_nonneg hLoss (by positivity : 0 ≤ (m:ℝ)))
    dsimp [x,e,f]
    nlinarith only [h1,h2,h3]
  have hPow (i:ι)(hi:i∈G):(delta (T*(b i-a i)))^(-(s+v i)/2+ε)=(2:ℝ)^((T:ℝ)*u i):=by
    rw [delta_rpow,Nat.cast_mul,Nat.cast_sub (hInt i hi)]
    congr 1;dsimp [u];ring
  have hProduct:∏i∈G,c*(delta (T*(b i-a i)))^(-(s+v i)/2+ε)=
      c^G.card*(2:ℝ)^((T:ℝ)*(∑i∈G,u i)):=by
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_congr rfl hPow,
      ←Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2),←Finset.mul_sum]
  have hC:c^J ≤ c^G.card:=pow_le_pow_of_le_one hc.le hc1 hG
  have hPowX:(2:ℝ)^((T:ℝ)*x) ≤ (2:ℝ)^((T:ℝ)*(∑i∈G,u i)):=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hEntropy' (Nat.cast_nonneg _))
  have hLow:c^J*(2:ℝ)^((T:ℝ)*x) ≤ K^(7*l)*R:=by
    calc
      _ ≤ c^G.card*(2:ℝ)^((T:ℝ)*(∑i∈G,u i)):=mul_le_mul hC hPowX (Real.rpow_nonneg (by norm_num) _) (pow_nonneg hc.le _)
      _=∏i∈G,c*(delta (T*(b i-a i)))^(-(s+v i)/2+ε):=hProduct.symm
      _ ≤ ∏i∈G,r (S.index i):=Finset.prod_le_prod₀ (fun i hi=>mul_nonneg hc.le (Real.rpow_nonneg (delta_pos _).le _)) hLocal
      _=∏j∈G.image S.index,r j:=(Finset.prod_image S.injective).symm
      _ ≤ ∏j∈Finset.range S.L.length,r j:=by
        have hSub:G.image S.index ⊆ Finset.range S.L.length:=by intro j hj;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj;exact Finset.mem_range.mpr (S.index_lt i hi)
        exact Finset.prod_le_prod_of_subset_of_one_le₀ hSub
          (fun j hj=>zero_le_one.trans (hRat j (Finset.mem_range.mp (hSub hj))))
          (fun j hj _=>hRat j (Finset.mem_range.mp hj))
      _ ≤ K^(7*S.L.length)*R:=hProd
      _ ≤ _:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by omega)) hR
  have hFinal:(branchNodes T m P m).card=P.card:=by
    rw [branch_nodes_eq,Nat.sub_self,Nat.mul_zero,show coarseLabel 0=id by funext z;unfold coarseLabel gridBase;simp,Finset.image_id]
  have hCount:=dwProfile_count (m:=m) (j:=m) hT hP
  rw [hFinal] at hCount
  have hX:((2:ℝ)^((T:ℝ)*x))^2=(delta (T*m))^(-s+2*e)*(P.card:ℝ):=by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)),←hCount,delta_rpow,←Real.rpow_add (by norm_num : 0 < (2:ℝ))]
    congr 1
    dsimp [x,f];push_cast;ring
  have hSq:=pow_le_pow_left₀ (mul_nonneg (pow_nonneg hc.le _) (Real.rpow_nonneg (by norm_num) _)) hLow 2
  rw [mul_pow,mul_pow,hX,←pow_mul,←pow_mul,show J*2=2*J by omega,show 7*l*2=14*l by omega] at hSq
  have hBound:c^(2*J)*((delta (T*m))^(-s+2*e)*(P.card:ℝ)) ≤ 
      c^(2*J)*(delta (T*m))^(-ν+2*e)*R^2:=hSq.trans (mul_le_mul_of_nonneg_right hBudget (sq_nonneg _))
  have hDiv:= (mul_le_mul_iff_right₀ (show 0 < c^(2*J) by positivity)).mp (by simpa [mul_assoc] using hBound)
  have hPos:0 < (delta (T*m))^(-s+2*e):=Real.rpow_pos_of_pos (delta_pos _) _
  apply (mul_le_mul_iff_right₀ hPos).mp
  rw [←mul_assoc,←Real.rpow_add (delta_pos _),show -s+2*e+(s-ν)=-ν+2*e by ring]
  exact hDiv

end
end R532.OS29
