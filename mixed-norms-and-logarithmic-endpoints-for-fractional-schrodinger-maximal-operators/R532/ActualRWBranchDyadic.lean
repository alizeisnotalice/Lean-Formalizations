module
public import R532.ActualRWBranchLocalBounds
public import R532.ActualRWMaxBall

@[expose] public section
namespace R532
open Set Filter Metric MeasureTheory Finset
open scoped Classical Topology ENNReal NNReal BigOperators
noncomputable section

theorem rwBranchScale_block (T k:ℕ):
    rwScale 2 (T*k)=((1/((2^T:ℕ):ℝ))^k):=by
  unfold rwScale
  rw [Nat.cast_pow,div_pow,one_pow,one_div,←pow_mul]

theorem rwBranchBlockIndex {T L j:ℕ}(hT:0 < T) (hj:j ≤ T*L):
    j/T ≤ L∧T*(j/T) ≤ j∧j < T*(j/T)+T:=by
  have hK:=Nat.div_le_div_right (c:=T) hj
  rw [Nat.mul_div_cancel_left _ hT] at hK
  have h1:=Nat.div_mul_le_self j T
  have h2:=Nat.mod_add_div j T
  have h3:=Nat.mod_lt j hT
  exact ⟨hK,by omega,by omega⟩

theorem rwBranchParent_coarse_subset (A:Finset (ℤ×ℤ)) {L l k:ℕ}(hkl:k ≤ l) (hl:l ≤ L)
    (q:ℤ×ℤ):
    A.filter (fun p=>rwParent (2^(L-l)) p=q)⊆
      A.filter (fun p=>rwParent (2^(L-k)) p=rwParent (2^(l-k)) q):=by
  intro p hp
  obtain ⟨hpA,hpq⟩:=Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨hpA,?_⟩
  rw [←hpq,rwParent_compose (by positivity) (by positivity),←pow_add,
    show L-l+(l-k)=L-k by omega]

theorem rwBranchDyadic_upper_factor {T L j:ℕ}(hT:0 < T) (hj:j ≤ T*L)
    {v:ℝ}(hv:0 ≤ v) (hv2:v ≤ 2):
    (rwScale 2 (T*(j/T)))^v ≤ ((2:ℝ)^(2*T))*((rwScale 2 j)^v):=by
  obtain ⟨hk,hK,hJ⟩:=rwBranchBlockIndex hT hj
  have hW:rwScale 2 (T*(j/T)) ≤ (2:ℝ)^T*rwScale 2 j:=by
    rw [←rwScale_two_coarse_factor hK,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show j-T*(j/T) ≤ T by omega))
      (rwScale_pos (by norm_num) j).le
  have H:=Real.rpow_le_rpow (rwScale_pos (by norm_num) _).le hW hv
  rw [Real.mul_rpow (by positivity) (rwScale_pos (by norm_num) j).le] at H
  refine H.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (rwScale_pos (by norm_num) j).le _))
  exact (Real.rpow_le_rpow_of_exponent_le (by
    exact one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hv2).trans_eq (by rw [Real.rpow_two,←pow_mul,mul_comm])

/-- Arbitrary dyadic scale semi-well density, with literal loss S² from
rounding down to the nearest physical block scale. -/
theorem rwBranchLocal_tent_dyadic {T N c d:ℕ}(hT:0 < T) (hcd:c < d) (hd:d ≤ N)
    {P:Finset (ℤ×ℤ)}(hP:P.Nonempty)
    (hU:∀r ≤ N,rwUniformAt P ((2^T)^(N-r))) {q:ℤ×ℤ}(hq:q∈rwBranchNodes (2^T) N P c)
    {ε s:ℝ}(hs:0 ≤ s) (hs1:s ≤ 1)
    (hTent:rwBranchTent (rwBranchActualProfile (2^T) N P) s (2-s) ε c d):
    let L:=rwBranchLocalNodes (2^T) N P c d q
    let δ:=rwScale 2 (T*(d-c))
    let A:=(1/((2^T:ℕ):ℝ))^(-ε*((d:ℝ)-c))*(2:ℝ)^(2*T)
    ∀j ≤ T*(d-c),∀r:ℤ×ℤ,
      ((L.filter (fun p=>rwParent (2^(T*(d-c)-j)) p=r)).card:ℝ) ≤
      A * max ((rwScale 2 j)^(2-s)*(L.card:ℝ)) ((rwScale 2 j/δ)^s):=by
  intro L δ A j hj r
  let k:=j/T
  have hS:1 < 2^T:=one_lt_pow₀ (by norm_num : 1 < (2:ℕ)) hT.ne'
  obtain ⟨hk,hK,hJ⟩:=rwBranchBlockIndex hT hj
  have hkd:c+k ≤ d:=by dsimp[k];omega
  have hck:c ≤ c+k:=Nat.le_add_right _ _
  have hFin:T*k ≤ T*(d-c):=Nat.mul_le_mul_left T hk
  have hEq:(2^T)^(d-(c+k))=(2:ℕ)^(T*(d-c)-T*k):=by
    rw [←pow_mul,show d-(c+k)=d-c-k by omega,Nat.mul_sub]
  have hScale:rwScale 2 (T*k)=(1/((2^T:ℕ):ℝ))^k:=rwBranchScale_block T k
  have hDelta:δ=(1/((2^T:ℕ):ℝ))^(d-c):=rwBranchScale_block T (d-c)
  let r':=rwParent (2^(j-T*k)) r
  have Hsub:(L.filter (fun p=>rwParent (2^(T*(d-c)-j)) p=r)).card ≤
      (L.filter (fun p=>rwParent ((2^T)^(d-(c+k))) p=r')).card:=by
    rw [hEq]
    exact Finset.card_le_card (rwBranchParent_coarse_subset L hK hj r)
  have Hbound:=rwBranchLocal_tent_aligned (S:=2^T) hS hck hkd hd hcd hP hU hq hTent r'
  have hCount:((L.filter (fun p=>rwParent (2^(T*(d-c)-j)) p=r)).card:ℝ) ≤
      (1/((2^T:ℕ):ℝ))^(-ε*((d:ℝ)-c))*max ((rwScale 2 (T*k))^(2-s)*(L.card:ℝ)) ((rwScale 2 (T*k)/δ)^s):=by
    have Hsub':((L.filter (fun p=>rwParent (2^(T*(d-c)-j)) p=r)).card:ℝ) ≤ ((L.filter (fun p=>rwParent ((2^T)^(d-(c+k))) p=r')).card:ℝ):=by exact_mod_cast Hsub
    exact Hsub'.trans (by
      rw [hScale,hDelta]
      simpa only [Nat.add_sub_cancel_left] using Hbound)
  have hW1:=rwBranchDyadic_upper_factor hT hj (v:=2-s) (by linarith) (by linarith)
  have hW2:=rwBranchDyadic_upper_factor hT hj hs (hs1.trans (by norm_num))
  have hDiv:((rwScale 2 (T*k)/δ)^s) ≤ (2:ℝ)^(2*T)*((rwScale 2 j/δ)^s):=by
    have hδ:0 < δ:=rwScale_pos (by norm_num) _
    rw [Real.div_rpow (rwScale_pos (by norm_num) _).le hδ.le,
      Real.div_rpow (rwScale_pos (by norm_num) _).le hδ.le]
    exact (div_le_div_of_nonneg_right hW2 (Real.rpow_nonneg hδ.le _)).trans_eq (by ring)
  have hMax:max ((rwScale 2 (T*k))^(2-s)*(L.card:ℝ)) ((rwScale 2 (T*k)/δ)^s) ≤
      (2:ℝ)^(2*T)*max ((rwScale 2 j)^(2-s)*(L.card:ℝ)) ((rwScale 2 j/δ)^s):=by
    apply max_le
    · exact (mul_le_mul_of_nonneg_right hW1 (Nat.cast_nonneg _)).trans
        ((by ring : ((2:ℝ)^(2*T)*(rwScale 2 j)^(2-s))*(L.card:ℝ)=
          (2:ℝ)^(2*T)*((rwScale 2 j)^(2-s)*(L.card:ℝ))).le.trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
    · exact hDiv.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  exact hCount.trans ((mul_le_mul_of_nonneg_left hMax (Real.rpow_nonneg (by positivity) _)).trans_eq (by unfold A;ring))

end
end R532
