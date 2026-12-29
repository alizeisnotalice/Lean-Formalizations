module
public import R532.ActualDiagonalAmplitudeScalar
@[expose] public section
namespace R532
open Set Filter Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem diagonalGeom_int_low (I:Finset ℤ)(k:ℤ){ρ:ℝ}(hρ:0≤ρ)(hρ1:ρ<1):
    ∑i∈I.filter (fun i=>i≤k),ρ^(k-i).toNat≤(1-ρ)⁻¹:=by
  let S:=I.filter (fun i=>i≤k)
  let f:=fun i:ℤ=>(k-i).toNat
  have hInj:Set.InjOn f (S:Set ℤ):=by
    intro i hi j hj h
    have hi':i≤k:=(Finset.mem_filter.mp hi).2
    have hj':j≤k:=(Finset.mem_filter.mp hj).2
    unfold f at h
    omega
  change ∑i∈S,ρ^(f i)≤_
  rw[←Finset.sum_image hInj]
  have H:=summable_geometric_of_norm_lt_one (by rw[Real.norm_of_nonneg hρ];exact hρ1)
  exact (H.sum_le_tsum (S.image f) (fun n _=>pow_nonneg hρ _)).trans_eq (tsum_geometric_of_lt_one hρ hρ1)

theorem diagonalGeom_int_high (I:Finset ℤ)(k:ℤ){ρ:ℝ}(hρ:0≤ρ)(hρ1:ρ<1):
    ∑i∈I.filter (fun i=>k < i),ρ^(i-(k+1)).toNat≤(1-ρ)⁻¹:=by
  let S:=I.filter (fun i=>k < i)
  let f:=fun i:ℤ=>(i-(k+1)).toNat
  have hInj:Set.InjOn f (S:Set ℤ):=by
    intro i hi j hj h
    have hi':k < i:=(Finset.mem_filter.mp hi).2
    have hj':k<j:=(Finset.mem_filter.mp hj).2
    unfold f at h
    omega
  change ∑i∈S,ρ^(f i)≤_
  rw[←Finset.sum_image hInj]
  have H:=summable_geometric_of_norm_lt_one (by rw[Real.norm_of_nonneg hρ];exact hρ1)
  exact (H.sum_le_tsum (S.image f) (fun n _=>pow_nonneg hρ _)).trans_eq (tsum_geometric_of_lt_one hρ hρ1)

theorem diagonalAmplitude_sum {r ε:ℝ}(hr:0<r)(hε:0<ε)(hε1:ε<1):
    ∃C≥0,∀(I:Finset ℤ)(X:ℤ→ℝ),(∀i∈I,0≤X i)→
      (∑i∈I,2^(i:ℝ)*X i)^r≤
        C*∑i∈I,(2^(i:ℝ))^r*((X i)^(r*(1-ε))+(X i)^(r*(1+ε))) :=by
  let cPos:=ε/(1+ε)
  let cNeg:=ε/(1-ε)
  let ρPos:ℝ:=2^(-cPos)
  let ρNeg:ℝ:=2^(-cNeg)
  have hcPos:0<cPos:=by dsimp[cPos];positivity
  have hcNeg:0<cNeg:=div_pos hε (sub_pos.mpr hε1)
  have hρPos:0 < ρPos:=by dsimp[ρPos];positivity
  have hρNeg:0 < ρNeg:=by dsimp[ρNeg];positivity
  have hρPos1:ρPos<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hcPos)
  have hρNeg1:ρNeg<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hcNeg)
  let C₀:ℝ:=(1-ρPos)⁻¹+(1-ρNeg)⁻¹
  have hC₀:0≤C₀:=add_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hρPos1.le)) (inv_nonneg.mpr (sub_nonneg.mpr hρNeg1.le))
  refine ⟨C₀^r,Real.rpow_nonneg hC₀ _,?_⟩
  intro I X hX
  let W:=fun i:ℤ=>(2^(i:ℝ):ℝ)^r*((X i)^(r*(1-ε))+(X i)^(r*(1+ε)))
  let S:=∑i∈I,W i
  have hW:∀i∈I,0≤W i:=fun i hi=>by have H:=hX i hi;dsimp[W];positivity
  have hS:0≤S:=Finset.sum_nonneg hW
  rcases eq_or_lt_of_le hS with h0|hPos
  · have hZero:∀i∈I,X i=0:=by
      intro i hi
      have H:W i≤S:=Finset.single_le_sum hW hi
      have HH:W i=0:=le_antisymm (H.trans_eq h0.symm) (hW i hi)
      rcases eq_or_lt_of_le (hX i hi) with h|h
      · exact h.symm
      · have hP:0<W i:=by dsimp[W];positivity
        linarith
    have H:∑i∈I,(2^(i:ℝ):ℝ)*X i=0:=Finset.sum_eq_zero fun i hi=>by rw[hZero i hi,mul_zero]
    rw[H,Real.zero_rpow hr.ne']
    exact mul_nonneg (Real.rpow_nonneg hC₀ _) hS
  let A:=S^(1/r)
  have hA:0<A:=Real.rpow_pos_of_pos hPos _
  have hAr:A^r=S:=by unfold A;rw[←Real.rpow_mul hS,one_div_mul_cancel hr.ne',Real.rpow_one]
  let t:=Real.log A/Real.log 2
  let k:ℤ:=⌊t⌋
  have ht:(2:ℝ)^t=A:=by
    rw[Real.rpow_def_of_pos (by norm_num)]
    unfold t
    rw[show Real.log 2*(Real.log A/Real.log 2)=Real.log A by field_simp [Real.log_pos (by norm_num:1<(2:ℝ)) |>.ne'],Real.exp_log hA]
  have hk:(2:ℝ)^(k:ℝ)≤A:=ht ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le t)
  have hk':A≤(2:ℝ)^((k:ℝ)+1):=ht ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.lt_floor_add_one t).le
  have hB:∀i∈I,(2^(i:ℝ):ℝ)*X i≤A*(if i≤k then ρPos^(k-i).toNat else ρNeg^(i-(k+1)).toNat):=by
    intro i hi
    have Hm:W i≤S:=Finset.single_le_sum hW hi
    rw[←hAr] at Hm
    have HH₁:(2^(i:ℝ):ℝ)^r*(X i)^(r*(1-ε))≤A^r:=by
      refine le_trans ?_ Hm
      unfold W
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg (hX i hi) _)) (by positivity)
    have HH₂:(2^(i:ℝ):ℝ)^r*(X i)^(r*(1+ε))≤A^r:=by
      refine le_trans ?_ Hm
      unfold W
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg (hX i hi) _)) (by positivity)
    have H:=diagonalAmplitude_scalar hr hε hε1 hA (by positivity) (hX i hi) HH₁ HH₂
    by_cases hil:i≤k
    · rw[if_pos hil]
      refine H.1.trans ?_
      apply mul_le_mul_of_nonneg_left _ hA.le
      have Hratio:(2^(i:ℝ):ℝ)/A≤(2:ℝ)^((i:ℝ)-(k:ℝ)):=by
        rw[Real.rpow_sub (by norm_num:0<(2:ℝ))]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hk
      refine (Real.rpow_le_rpow (by positivity) Hratio hcPos.le).trans_eq ?_
      rw[←Real.rpow_mul (by norm_num:0≤(2:ℝ)),←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
      congr 1
      rw[show ((k-i).toNat:ℝ)=(k-i:ℤ) by exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hil)]
      push_cast;ring
    · rw[if_neg hil]
      refine H.2.trans ?_
      apply mul_le_mul_of_nonneg_left _ hA.le
      have Hratio:A/(2^(i:ℝ):ℝ)≤(2:ℝ)^((k:ℝ)+1-(i:ℝ)):=by
        rw[Real.rpow_sub (by norm_num:0<(2:ℝ))]
        exact div_le_div_of_nonneg_right hk' (by positivity)
      refine (Real.rpow_le_rpow (by positivity) Hratio hcNeg.le).trans_eq ?_
      rw[←Real.rpow_mul (by norm_num:0≤(2:ℝ)),←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
      congr 1
      have hi0:0 ≤ i-(k+1):=by omega
      rw[show ((i-(k+1)).toNat:ℝ)=(i-(k+1):ℤ) by exact_mod_cast Int.toNat_of_nonneg hi0]
      push_cast;ring
  have hTotal:∑i∈I,(2^(i:ℝ):ℝ)*X i≤A*C₀:=by
    refine (Finset.sum_le_sum hB).trans ?_
    rw[←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hA.le
    rw[Finset.sum_ite,show (I.filter fun i=>¬i≤k)=I.filter (fun i=>k < i) by ext i;simp]
    exact add_le_add (diagonalGeom_int_low I k hρPos.le hρPos1) (diagonalGeom_int_high I k hρNeg.le hρNeg1)
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun i hi=>by have H:=hX i hi;positivity) hTotal hr.le).trans_eq ?_
  rw[Real.mul_rpow hA.le hC₀,hAr,mul_comm]
end
end R532
