module
public import R532.ActualRWBranchDyadic

@[expose] public section
namespace R532
open Set Filter Metric MeasureTheory Finset
open scoped Classical Topology ENNReal NNReal BigOperators
noncomputable section

theorem rwBranchBlockIndex_fine {T L j:ℕ}(hT:0 < T) (hj:j ≤ T*L):
    ∃k:ℕ,k ≤ L∧j ≤ T*k∧T*k ≤ j+T:=by
  obtain ⟨hk,hK,hJ⟩:=rwBranchBlockIndex hT hj
  by_cases h:j/T=L
  · exact ⟨L,le_rfl,hj,by rw [←h];omega⟩
  · refine ⟨j/T+1,by omega,?_,?_⟩
    · rw [Nat.mul_succ];omega
    · rw [Nat.mul_succ];omega

theorem rwBranchDyadic_lower_factor {T j k:ℕ}(hjk:j ≤ k) (hK:k ≤ j+T)
    {t:ℝ}(ht:0 ≤ t) (ht2:t ≤ 2):
    (rwScale 2 j)^t ≤ (2:ℝ)^(2*T)*((rwScale 2 k)^t):=by
  have H:rwScale 2 j ≤ (2:ℝ)^T*rwScale 2 k:=by
    rw [←rwScale_two_coarse_factor hjk,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show k-j ≤ T by omega))
      (rwScale_pos (by norm_num) k).le
  have H':=Real.rpow_le_rpow (rwScale_pos (by norm_num) j).le H ht
  rw [Real.mul_rpow (by positivity) (rwScale_pos (by norm_num) k).le] at H'
  refine H'.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (rwScale_pos (by norm_num) k).le _))
  exact (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (2:ℝ)^T by exact one_le_pow₀ (by norm_num)) ht2).trans_eq
    (by rw [Real.rpow_two,←pow_mul,mul_comm])

/-- True two-sided parent-density at every actual dyadic scale, with
upper for all cells and lower for each occupied cell. This is the absolute
AD part of RW Lemma 6.6, with explicit S² rounding loss. -/
theorem rwBranchLocal_linear_dyadic {T N c d:ℕ}(hT:0 < T) (hcd:c < d) (hd:d ≤ N)
    {P:Finset (ℤ×ℤ)}(hP:P.Nonempty)
    (hU:∀r ≤ N,rwUniformAt P ((2^T)^(N-r))) {q:ℤ×ℤ}(hq:q∈rwBranchNodes (2^T) N P c)
    {ε:ℝ}(hLin:rwBranchLinear (rwBranchActualProfile (2^T) N P) ε c d)
    (ht:0 ≤ rwBranchSlope (rwBranchActualProfile (2^T) N P) c d)
    (ht2:rwBranchSlope (rwBranchActualProfile (2^T) N P) c d ≤ 2):
    let L:=rwBranchLocalNodes (2^T) N P c d q
    let t:=rwBranchSlope (rwBranchActualProfile (2^T) N P) c d
    let A:=(1/((2^T:ℕ):ℝ))^(-ε*((d:ℝ)-c))*(2:ℝ)^(2*T)
    (∀j ≤ T*(d-c),∀r:ℤ×ℤ,
      ((L.filter (fun p=>rwParent (2^(T*(d-c)-j)) p=r)).card:ℝ) ≤ A*((rwScale 2 j)^t)*(L.card:ℝ))∧
    ∀j ≤ T*(d-c),∀r∈L.image (rwParent (2^(T*(d-c)-j))),
      ((rwScale 2 j)^t)*(L.card:ℝ)/A ≤
      ((L.filter (fun p=>rwParent (2^(T*(d-c)-j)) p=r)).card:ℝ):=by
  intro L t A
  let Δ:=1/((2^T:ℕ):ℝ)
  have hΔ:0 < Δ:=by dsimp[Δ];positivity
  have hS:1 < 2^T:=one_lt_pow₀ (by norm_num : 1 < (2:ℕ)) hT.ne'
  have hA:0 < A:=by unfold A;positivity
  constructor
  · intro j hj r
    let k:=j/T
    obtain ⟨hk,hK,hJ⟩:=rwBranchBlockIndex hT hj
    have hkd:c+k ≤ d:=by dsimp[k];omega
    have hck:c ≤ c+k:=Nat.le_add_right _ _
    have hEq:(2^T)^(d-(c+k))=(2:ℕ)^(T*(d-c)-T*k):=by
      rw [←pow_mul,show d-(c+k)=d-c-k by omega,Nat.mul_sub]
    let r':=rwParent (2^(j-T*k)) r
    have Hsub:(L.filter (fun p=>rwParent (2^(T*(d-c)-j)) p=r)).card ≤
        (L.filter (fun p=>rwParent ((2^T)^(d-(c+k))) p=r')).card:=by
      rw [hEq]
      exact Finset.card_le_card (rwBranchParent_coarse_subset L hK hj r)
    have Hbound:=(rwBranchLocal_linear_aligned hS hck hkd hd hcd hP hU hq hLin).2 r'
    have hW:=rwBranchDyadic_upper_factor hT hj ht ht2
    have hScale:rwScale 2 (T*k)=Δ^k:=rwBranchScale_block T k
    have hCo:((L.filter (fun p=>rwParent ((2^T)^(d-(c+k))) p=r')).card:ℝ) ≤
        Δ^(-ε*((d:ℝ)-c))*((rwScale 2 (T*k))^t)*(L.card:ℝ):=by
      rw [hScale]
      simpa only [Nat.add_sub_cancel_left] using Hbound
    calc
      _ ≤ ((L.filter (fun p=>rwParent ((2^T)^(d-(c+k))) p=r')).card:ℝ):=by exact_mod_cast Hsub
      _ ≤ _:=hCo
      _ ≤ _:=by
        unfold A
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (Real.rpow_nonneg hΔ.le _)) (Nat.cast_nonneg _)).trans_eq (by ring)
  · intro j hj r hr
    obtain ⟨k,hk,hK,hJ⟩:=rwBranchBlockIndex_fine hT hj
    have hkd:c+k ≤ d:=by omega
    have hck:c ≤ c+k:=Nat.le_add_right _ _
    have hFin:T*k ≤ T*(d-c):=Nat.mul_le_mul_left T hk
    have hEq:(2^T)^(d-(c+k))=(2:ℕ)^(T*(d-c)-T*k):=by
      rw [←pow_mul,show d-(c+k)=d-c-k by omega,Nat.mul_sub]
    obtain ⟨p,hp,hpr⟩:=Finset.mem_image.mp hr
    let r':=rwParent ((2^T)^(d-(c+k))) p
    have hr':r'∈L.image (rwParent ((2^T)^(d-(c+k)))):=Finset.mem_image_of_mem _ hp
    have Hsub:(L.filter (fun p=>rwParent ((2^T)^(d-(c+k))) p=r')).card ≤
      (L.filter (fun p=>rwParent (2^(T*(d-c)-j)) p=r)).card:=by
      apply Finset.card_le_card
      rw [hEq]
      have H:=rwBranchParent_coarse_subset L hK hFin r'
      have hrEq:rwParent (2^(T*k-j)) r'=r:=by
        unfold r'
        rw [hEq,rwParent_compose (by positivity) (by positivity),←pow_add,
          show T*(d-c)-T*k+(T*k-j)=T*(d-c)-j by omega]
        exact hpr
      rwa [hrEq] at H
    have Hbound:=(rwBranchLocal_linear_aligned hS hck hkd hd hcd hP hU hq hLin).1 r' hr'
    have hScale:rwScale 2 (T*k)=Δ^k:=rwBranchScale_block T k
    have hCo:Δ^(ε*((d:ℝ)-c))*((rwScale 2 (T*k))^t)*(L.card:ℝ) ≤
        ((L.filter (fun p=>rwParent ((2^T)^(d-(c+k))) p=r')).card:ℝ):=by
      rw [hScale]
      simpa only [Nat.add_sub_cancel_left] using Hbound
    have hW:=rwBranchDyadic_lower_factor hK hJ ht ht2
    have hEqA:A*Δ^(ε*((d:ℝ)-c))=(2:ℝ)^(2*T):=by
      unfold A
      change Δ^(-ε*((d:ℝ)-c))*(2:ℝ)^(2*T)*Δ^(ε*((d:ℝ)-c))=_
      rw [show Δ^(-ε*((d:ℝ)-c))*(2:ℝ)^(2*T)*Δ^(ε*((d:ℝ)-c))=
        (2:ℝ)^(2*T)*(Δ^(-ε*((d:ℝ)-c))*Δ^(ε*((d:ℝ)-c))) by ring,←Real.rpow_add hΔ,
        show -ε*((d:ℝ)-c)+ε*((d:ℝ)-c)=0 by ring,Real.rpow_zero,mul_one]
    calc
      _ ≤ (Δ^(ε*((d:ℝ)-c))*((rwScale 2 (T*k))^t)*(L.card:ℝ)):=by
        apply (div_le_iff₀ hA).2
        calc
          _ ≤ ((2:ℝ)^(2*T)*((rwScale 2 (T*k))^t))*(L.card:ℝ):=mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg _)
          _ = _:=by rw [←hEqA];ring
      _ ≤ _:=hCo
      _ ≤ _:=by exact_mod_cast Hsub

end
end R532
