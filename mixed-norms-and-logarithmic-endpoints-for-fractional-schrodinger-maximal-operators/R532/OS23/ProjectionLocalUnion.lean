module
public import R532.OS23.ProjectionLocalDirection

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def localHighLift (n j k:ℕ)(θ W M:ℝ)(P:Finset GridPoint):Finset GridPoint:=
  P.filter (fun p=>coarseLabel (n-j) p∈localTubeHigh j θ W (4*delta k) M (P.image (coarseLabel (n-j))))

theorem localHighLift_card {n j k:ℕ}{θ W M t K:ℝ}
    (hj:j  ≤  n){P:Finset GridPoint}(hReg:regularCover n t K P):
    ((localHighLift n j k θ W M P).card:ℝ) ≤ 
      (K*(delta (n-j))^(-t))*((localTubeHigh j θ W (4*delta k) M (P.image (coarseLabel (n-j)))).card:ℝ):=by
  let Q:=localTubeHigh j θ W (4*delta k) M (P.image (coarseLabel (n-j)))
  let V:=localHighLift n j k θ W M P
  have hMap:∀p∈V,coarseLabel (n-j) p∈Q:=fun p hp=>(Finset.mem_filter.mp hp).2
  have he:=Finset.card_eq_sum_card_fiberwise (f:=coarseLabel (n-j)) (s:=V) (t:=Q) hMap
  change (V.card:ℝ) ≤ _
  rw [he,Nat.cast_sum]
  calc
    _  ≤  ∑q∈Q,K*(delta (n-j))^(-t):=Finset.sum_le_sum fun q hq=>by
      have hsub:pointFiber (n-j) V q ⊆ pointFiber (n-j) P q:=Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      exact (by exact_mod_cast Finset.card_le_card hsub : ((pointFiber (n-j) V q).card:ℝ) ≤ (pointFiber (n-j) P q).card).trans (regular_cover_fiber hj hReg q)
    _ = _:=by simp [Q,nsmul_eq_mul,mul_comm]

theorem delta_shift_neg_sigma {d:ℕ}{σ:ℝ}(hσ:σ ≤ 1):
    (delta (d+4))^(-σ) ≤ 16*(delta d)^(-σ):=by
  rw [delta_add,Real.mul_rpow (delta_pos _).le (delta_pos _).le]
  have hh:(delta 4)^(-σ) ≤ (delta 4)^(-1:ℝ):=Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) (by linarith)
  rw [delta_inv_base] at hh
  norm_num at hh
  exact (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (delta_pos _).le _)).trans_eq (by ring)

theorem localHighLift_threshold {n j k:ℕ}{θ W t K σ:ℝ}(hk:k  ≤  j)(hj:j  ≤  n)(hσ:σ ≤ 1)
    {P:Finset GridPoint}(hReg:regularCover n t K P):
    ((localHighLift n j k θ W (16*(delta (j-k))^(-σ)) P).card:ℝ) ≤ 
      (K*(delta (n-j))^(-t))*
        ((localTubeHigh j θ W (4*delta k) ((delta ((j-k)+4))^(-σ)) (P.image (coarseLabel (n-j)))).card:ℝ):=by
  have h:=localHighLift_card (M:=16*(delta (j-k))^(-σ)) (θ:=θ) (W:=W) (k:=k) hj hReg
  have hD:=delta_shift_neg_sigma (d:=j-k) hσ
  have hsub:localTubeHigh j θ W (4*delta k) (16*(delta (j-k))^(-σ)) (P.image (coarseLabel (n-j))) ⊆ 
      localTubeHigh j θ W (4*delta k) ((delta ((j-k)+4))^(-σ)) (P.image (coarseLabel (n-j))):=by
    intro p hp
    obtain ⟨hpP,hpM⟩:=Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpP,hD.trans hpM⟩
  by_cases hK:0 ≤ K
  · exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hsub)
      (mul_nonneg hK (Real.rpow_nonneg (delta_pos _).le _)))
  · have hP:P=∅:=by
      by_contra! hP
      obtain ⟨p,hp⟩:=hP
      have hF: p∈pointFiber (n-j) P (coarseLabel (n-j) p):=Finset.mem_filter.mpr ⟨hp,rfl⟩
      have hPos:0 < (((pointFiber (n-j) P (coarseLabel (n-j) p)).card):ℝ):=by exact_mod_cast Finset.card_pos.mpr ⟨p,hF⟩
      have hneg:K*(delta (n-j))^(-t)<0:=mul_neg_of_neg_of_pos (lt_of_not_ge hK) (Real.rpow_pos_of_pos (delta_pos _) _)
      linarith [regular_cover_fiber hj hReg (coarseLabel (n-j) p)]
    simp [hP,localHighLift,localTubeHigh]

def localScalePairs (n l:ℕ):Finset (ℕ×ℕ):=
    ((Finset.range (n+1)).product (Finset.range (n+1))).filter (fun a=>a.2+l ≤ a.1)

def allLocalHigh (n l:ℕ)(θ W σ:ℝ)(P:Finset GridPoint):Finset GridPoint:=
    (localScalePairs n l).biUnion (fun a=>localHighLift n a.1 a.2 θ W (16*(delta (a.1-a.2))^(-σ)) P)

theorem localScalePairs_card (n l:ℕ):(localScalePairs n l).card ≤ (n+1)^2:=by
  exact (Finset.card_filter_le _ _).trans_eq (by simp [pow_two])

theorem allLocalHigh_subset {n l j k:ℕ}{θ W σ:ℝ}{P:Finset GridPoint}
    (hj:j ≤ n)(hk:k+l ≤ j):
    localHighLift n j k θ W (16*(delta (j-k))^(-σ)) P ⊆ allLocalHigh n l θ W σ P:=by
  intro p hp
  unfold allLocalHigh
  exact Finset.mem_biUnion.mpr ⟨(j,k),by simp [localScalePairs];omega,hp⟩

/-- Real union over every admissible dyadic pair, not just a chosen
radius. The mass loss is precisely the finite number of pairs. -/
theorem allLocalHigh_mean {ι:Type*}{n l:ℕ}{θ:ι → ℝ}{W σ B:ℝ}
    (D:Finset ι)(P:Finset GridPoint)(hB:0 ≤ B)
    (hPair:∀j ≤ n,∀k, k+l ≤ j → 
      ∑x∈D,((localHighLift n j k (θ x) W (16*(delta (j-k))^(-σ)) P).card:ℝ) ≤ B*D.card):
    ∑x∈D,((allLocalHigh n l (θ x) W σ P).card:ℝ) ≤  ((n+1:ℕ):ℝ)^2*B*D.card:=by
  let S:=localScalePairs n l
  have hCard:(S.card:ℝ) ≤ ((n+1:ℕ):ℝ)^2:=by exact_mod_cast localScalePairs_card n l
  calc
    _  ≤  ∑x∈D,∑a∈S,((localHighLift n a.1 a.2 (θ x) W (16*(delta (a.1-a.2))^(-σ)) P).card:ℝ):=
      Finset.sum_le_sum fun x hx=>by exact_mod_cast Finset.card_biUnion_le
    _ = ∑a∈S,∑x∈D,((localHighLift n a.1 a.2 (θ x) W (16*(delta (a.1-a.2))^(-σ)) P).card:ℝ):=Finset.sum_comm
    _  ≤  ∑a∈S,B*D.card:=Finset.sum_le_sum fun a ha=>by
      have hh: a.1 ≤ n∧a.2+l ≤ a.1:=by
        have h:=Finset.mem_filter.mp ha
        have hRange:=Finset.mem_product.mp h.1
        exact ⟨by have h:=Finset.mem_range.mp hRange.1;omega,h.2⟩
      exact hPair a.1 hh.1 a.2 hh.2
    _ ≤ _:=by
      simp only [Finset.sum_const,nsmul_eq_mul]
      calc
        _  ≤  ((n+1:ℕ):ℝ)^2*(B*D.card):=mul_le_mul_of_nonneg_right hCard (mul_nonneg hB (by positivity))
        _ = _:=by ring

end
end R532.OS23
