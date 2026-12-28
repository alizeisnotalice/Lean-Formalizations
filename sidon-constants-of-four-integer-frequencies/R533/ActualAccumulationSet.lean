module
public import R533.ActualAccumulationFamilies

@[expose] public section
namespace R533.Actual
open Real Set Filter Finset
open scoped BigOperators Topology
noncomputable section

def normalizedSidonValues:Set ℝ:={s|∃A B H:ℕ,normalizedTuple A B H∧sidonConstant (fourTuple A B H)=s}

def sidonAccumulation (x:ℝ):Prop:=∀ε:ℝ,0<ε→∃s∈normalizedSidonValues,s≠x∧|s-x|<ε

theorem arbitrary_small_nat_inverse_square (C:ℝ){ε:ℝ}(hC:0≤C)(hε:0<ε)(N:ℕ):
    ∃M:ℕ,N≤M∧0<M∧C/(M:ℝ)^2<ε:=by
  obtain ⟨M,hM⟩:=exists_nat_gt (max (N:ℝ) (max 1 (C/ε)))
  have hN:(N:ℝ)<M:=lt_of_le_of_lt (le_max_left _ _) hM
  have h1:1<(M:ℝ):=lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hM
  have hR:C/ε<(M:ℝ):=lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hM
  have hh:C<(M:ℝ)*ε:=(div_lt_iff₀ hε).1 hR
  refine ⟨M,by exact_mod_cast hN.le,by exact_mod_cast (show 0<(M:ℝ) by linarith),?_⟩
  apply (div_lt_iff₀ (by positivity)).2
  have H:ε*(M:ℝ)≤ε*(M:ℝ)^2:=by
    apply mul_le_mul_of_nonneg_left _ hε.le
    nlinarith
  linarith

theorem fullSupportFamily_strict {j M:ℕ}(hj:2≤j)(hM:2*j*j<M):
    (cos (π/(2*j)))⁻¹<sidonConstant (fourTuple 1 M (M+j-1)):=by
  have hn:=fullSupportFamily_norm hj (show 2≤M by nlinarith)
  have hk:=fullSupportFamily_shortest hj hM
  obtain ⟨k,b,hB⟩:=normalized_four_basis_exists hn
  obtain ⟨B,hB'⟩:=shortest_completes_basis hB hk
  have H:=actual_fullSupport_strict hn hB' (by rw[fullSupportFamily_row_length hj];omega)
    (fullSupportFamily_row_support hj)
  rw[fullSupportFamily_row_length hj] at H
  have hpos:=normalized_cL_positive hn
  rw[sidonConstant_inverse_actualCL (by decide : 0<4) _ (fourTuple_injective hn.1 hn.2.1 hn.2.2.1)]
  have hc:0<cos (π/(2*j)):=by push_cast at H;linarith
  push_cast at H ⊢
  exact (inv_lt_inv₀ hc hpos).2 H

theorem secant_is_actual_accumulation {j:ℕ}(hj:2≤j):sidonAccumulation ((cos (π/(2*j)))⁻¹):=by
  intro ε hε
  obtain ⟨M,hM,hMp,hSmall⟩:=arbitrary_small_nat_inverse_square (π^2*(2*(j:ℝ))^2/2) (by positivity) hε (2*j*j+8*j+1)
  have hM':2*j*j<M:=by omega
  have hn:=fullSupportFamily_norm hj (show 2≤M by omega)
  have hk:=fullSupportFamily_shortest hj hM'
  let s:=sidonConstant (fourTuple 1 M (M+j-1))
  have hs: s∈normalizedSidonValues:=⟨1,M,M+j-1,hn,rfl⟩
  have hstrict:=fullSupportFamily_strict hj hM'
  have hH:4*relationLength (fullSupportFamilyRow j)≤M+j-1:=by rw[fullSupportFamily_row_length hj];omega
  have H:=actual_fixed_relation_upper hn hk hH
  rw[fullSupportFamily_row_length hj] at H
  push_cast at H
  have hHpos:0<(M+j-1:ℕ):=by omega
  have hle:(M:ℝ)≤(M+j-1:ℕ):=by exact_mod_cast (show M≤M+j-1 by omega)
  have hcompare:π^2*(2*(j:ℝ))^2/(2*((M+j-1:ℕ):ℝ)^2)≤π^2*(2*(j:ℝ))^2/2/(M:ℝ)^2:=by
    rw[div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤(M:ℝ)) hle 2) (by norm_num))
  refine ⟨s,hs,ne_of_gt hstrict,?_⟩
  rw[abs_of_pos (sub_pos.mpr hstrict)]
  have hU:s-(cos (π/(2*(j:ℝ))))⁻¹≤π^2*(2*(j:ℝ))^2/(2*((M+j-1:ℕ):ℝ)^2):=H.2
  exact hU.trans_lt (hcompare.trans_lt hSmall)

theorem one_is_actual_accumulation:sidonAccumulation 1:=by
  intro ε hε
  obtain ⟨B,hB,hBp,hSmall⟩:=arbitrary_small_nat_inverse_square (5*π^2) (by positivity) hε 10
  let M:=B+2
  have hn:=growingFamily_norm (show 2≤M by omega)
  obtain ⟨k,b,hk,hb⟩:=normalized_shortest_basis hn
  have hLen:=growingFamily_shortest_length (le_rfl : B+2≤M) hk
  have H:=actual_growing_relation_bounds hn hk (by omega)
  let s:=sidonConstant (fourTuple 1 M (M^2))
  have hstrict:1<s:=by
    have H' : 0<2/(relationLength k:ℝ)^2:=by
      have hpos:0<(relationLength k:ℝ):=by exact_mod_cast (show 0<relationLength k by omega)
      positivity
    linarith[H.1]
  refine ⟨s,⟨1,M,M^2,hn,rfl⟩,ne_of_gt hstrict,?_⟩
  rw[abs_of_pos (sub_pos.mpr hstrict)]
  have hle:(B:ℝ)≤relationLength k:=by exact_mod_cast hLen.le
  have hcomp:5*π^2/(relationLength k:ℝ)^2≤5*π^2/(B:ℝ)^2:=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hle 2)
  exact H.2.trans_lt (hcomp.trans_lt hSmall)

end
end R533.Actual
