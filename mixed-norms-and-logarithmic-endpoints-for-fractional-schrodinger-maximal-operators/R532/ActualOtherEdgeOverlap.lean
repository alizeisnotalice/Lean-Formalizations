module
public import R532.ActualOtherEdgeFourierPair
public import R532.ActualLogWeight
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2000000

theorem otherEdgeWide_band {j:ℤ}{ξ:ℝ}(h:otherEdgeWide (ξ/2^(j:ℝ))≠0):
    (2:ℝ)^(j:ℝ)/4≤|ξ|∧|ξ|≤4*(2:ℝ)^(j:ℝ):=by
  have H:=otherEdgeWide_support (subset_closure (show ξ/2^(j:ℝ)∈Function.support otherEdgeWide from h))
  change 1/4≤|ξ/2^(j:ℝ)|∧|ξ/2^(j:ℝ)|≤4 at H
  rw[abs_div,abs_of_pos (by positivity:(0:ℝ)<2^(j:ℝ))] at H
  exact ⟨by linarith[(le_div_iff₀ (by positivity:(0:ℝ)<2^(j:ℝ))).mp H.1],
    (div_le_iff₀ (by positivity:(0:ℝ)<2^(j:ℝ))).mp H.2⟩

theorem otherEdgeWide_overlap (J:Finset ℤ)(ξ:ℝ):
    (J.filter (fun j:ℤ=>otherEdgeWide (ξ/2^(j:ℝ))≠0)).card≤5:=by
  let S:Finset ℤ:=J.filter (fun j:ℤ=>otherEdgeWide (ξ/2^(j:ℝ))≠0)
  by_cases hS:S.Nonempty
  · let a:=S.min' hS
    have ha:a∈S:=S.min'_mem hS
    have hNear(j:ℤ)(hj:j∈S):j≤a+4:=by
      have H₁:=otherEdgeWide_band (Finset.mem_filter.mp ha).2
      have H₂:=otherEdgeWide_band (Finset.mem_filter.mp hj).2
      by_contra hn
      have Hpow:(2:ℝ)^((a:ℝ)+5)≤2^(j:ℝ):=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast (show a+5≤j by omega))
      rw[Real.rpow_add (by norm_num:0<(2:ℝ))] at Hpow
      rw[show (2:ℝ)^(5:ℝ)=32 by norm_num] at Hpow
      nlinarith only [H₁.2,H₂.1,Hpow,Real.rpow_pos_of_pos (by norm_num:0<(2:ℝ)) (a:ℝ)]
    apply (Finset.card_le_card_of_injOn (fun j:ℤ=>(j-a).toNat) (t:=Finset.range 5) ?_ ?_).trans_eq (Finset.card_range 5)
    · intro j hj
      exact Finset.mem_range.mpr (by have H:=hNear j hj;change (j-a).toNat<5;omega)
    · intro i hi j hj h
      have hi':a ≤ i :=S.min'_le _ hi
      have hj':a ≤ j :=S.min'_le _ hj
      dsimp at h
      omega
  · change S.card≤5
    rw[Finset.not_nonempty_iff_eq_empty.mp hS];simp

theorem otherEdgeWide_weight {j:ℤ}(hj:0≤j){ξ:ℝ}(h:otherEdgeWide (ξ/2^(j:ℝ))≠0):
    (2:ℝ)^(-(j:ℝ)/2)≤3*(actualJapanese ξ)^(-(1/2):ℝ):=by
  let N:ℝ:=2^(j:ℝ)
  have hN:0<N:=by positivity
  have hN1:1≤N:=by unfold N;exact Real.one_le_rpow (by norm_num) (by exact_mod_cast hj)
  have hξ:= (otherEdgeWide_band h).2
  have hJ:actualJapanese ξ≤9*N:=by
    unfold actualJapanese
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have H:ξ^2≤(4*N)^2:=by rw[←sq_abs ξ];exact pow_le_pow_left₀ (abs_nonneg _) hξ 2
    nlinarith [sq_nonneg (N-1)]
  have hJ0:0<actualJapanese ξ:=zero_lt_one.trans_le (actualJapanese_ge_one ξ)
  have H:(9*N)^(-(1/2):ℝ)≤(actualJapanese ξ)^(-(1/2):ℝ):=
    Real.rpow_le_rpow_of_nonpos hJ0 hJ (by norm_num)
  have He:(9*N)^(-(1/2):ℝ)=(2:ℝ)^(-(j:ℝ)/2)/3:=by
    rw[Real.mul_rpow (by norm_num) hN.le,show (9:ℝ)^(-(1/2):ℝ)=1/3 by rw[Real.rpow_neg (by norm_num),←Real.sqrt_eq_rpow];norm_num]
    unfold N
    rw[←Real.rpow_mul (by norm_num:0≤(2:ℝ)),show (j:ℝ)*(-(1/2))=-(j:ℝ)/2 by ring]
    ring
  rw[He] at H
  linarith

theorem otherEdgeWeightedOverlap (J:Finset ℤ)(hJ:∀j∈J,0≤j)(ξ:ℝ):
    (∑j∈J,((2:ℝ)^(-(j:ℝ)/2))*‖otherEdgeWide (ξ/2^(j:ℝ))‖^2)≤
      15*(actualJapanese ξ)^(-(1/2):ℝ):=by
  let S:Finset ℤ:=J.filter (fun j:ℤ=>otherEdgeWide (ξ/2^(j:ℝ))≠0)
  have he:(∑j∈J,((2:ℝ)^(-(j:ℝ)/2))*‖otherEdgeWide (ξ/2^(j:ℝ))‖^2)=
      ∑j∈S,((2:ℝ)^(-(j:ℝ)/2))*‖otherEdgeWide (ξ/2^(j:ℝ))‖^2:=by
    rw[Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h:otherEdgeWide (ξ/2^(j:ℝ))=0
    · rw[if_neg (not_not_intro h),h,norm_zero,zero_pow (by norm_num:2≠0),mul_zero]
    · rw[if_pos h]
  rw[he]
  calc
    _≤∑j∈S,3*(actualJapanese ξ)^(-(1/2):ℝ):=by
      apply Finset.sum_le_sum
      intro j hj
      have hh:=Finset.mem_filter.mp hj
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (otherEdgeWide_norm _))).trans (otherEdgeWide_weight (hJ j hh.1) hh.2)
    _=(S.card:ℝ)*(3*(actualJapanese ξ)^(-(1/2):ℝ)):=by simp
    _≤_:=by
      have Hnat:S.card≤5:=otherEdgeWide_overlap J ξ
      have H:(S.card:ℝ)≤5:=by exact_mod_cast Hnat
      nlinarith [mul_le_mul_of_nonneg_right H (show 0≤3*(actualJapanese ξ)^(-(1/2):ℝ) by positivity[actualJapanese_ge_one ξ])]
end
end R532
