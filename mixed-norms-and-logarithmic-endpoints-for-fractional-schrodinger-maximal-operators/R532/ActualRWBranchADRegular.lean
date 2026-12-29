module
public import R532.ActualRWBranchADAbsolute

@[expose] public section
namespace R532
open Set Filter Metric MeasureTheory Finset
open scoped Classical Topology ENNReal NNReal BigOperators
noncomputable section

/-- Exact relative ancestor covering property of an AD-regular dyadic set.
This is the actual scale-invariant covering part of OS23 Definition 4.2. -/
def rwADRegularParent (P:Finset (ℤ×ℤ)) (N:ℕ) (t A:ℝ):Prop:=
  ∀j≤N,∀k≤N,j ≤ k→∀q:ℤ×ℤ,
    ((((P.image (rwParent (2^(N-k)))).filter (fun p=>rwParent (2^(k-j)) p=q)).card):ℝ) ≤
      A*(rwScale 2 j/rwScale 2 k)^t

theorem rwADRegularParent_of_absolute (P:Finset (ℤ×ℤ)) (hP:P.Nonempty) (N:ℕ)
    {t A:ℝ}(hA:0 < A)
    (hUpper:∀j≤N,∀q:ℤ×ℤ,((P.filter (fun p=>rwParent (2^(N-j)) p=q)).card:ℝ)≤ A*(rwScale 2 j)^t*P.card)
    (hLower:∀j≤N,∀q∈P.image (rwParent (2^(N-j))),
      (rwScale 2 j)^t*(P.card:ℝ)/A≤((P.filter (fun p=>rwParent (2^(N-j)) p=q)).card:ℝ)):
    rwADRegularParent P N t (A^2):=by
  intro j hj k hk hjk q
  let W:=2^(N-k)
  let V:=2^(k-j)
  let U:=2^(N-j)
  have hW:0 < W:=by dsimp[W];positivity
  have hV:0 < V:=by dsimp[V];positivity
  have hWV:W*V=U:=by dsimp[W,V,U];rw [←pow_add];congr;omega
  let C:=(P.image (rwParent W)).filter (fun p=>rwParent V p=q)
  let Q:=P.filter (fun p=>rwParent U p=q)
  have hQeq:Q.image (rwParent W)=C:=by
    ext a
    constructor
    · intro ha
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
      obtain ⟨hpP,hpQ⟩:=Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpP,by rwa [rwParent_compose hW hV,hWV]⟩
    · intro ha
      obtain ⟨haP,haQ⟩:=Finset.mem_filter.mp ha
      obtain ⟨p,hp,hpa⟩:=Finset.mem_image.mp haP
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,by rw [←hWV,←rwParent_compose hW hV,hpa];exact haQ⟩,hpa⟩
  have hQF:∀a∈C,(Q.filter (fun p=>rwParent W p=a))=P.filter (fun p=>rwParent W p=a):=by
    intro a ha
    ext p
    simp only [Q,Finset.mem_filter]
    constructor
    · intro H;exact ⟨H.1.1,H.2⟩
    · intro H;exact ⟨⟨H.1,by rw [←hWV,←rwParent_compose hW hV,H.2];exact (Finset.mem_filter.mp ha).2⟩,H.2⟩
  have hCount:(C.card:ℝ)*((rwScale 2 k)^t*(P.card:ℝ)/A)≤Q.card:=by
    rw [Finset.card_eq_sum_card_image (rwParent W) Q,hQeq,Nat.cast_sum]
    calc
      _=∑a∈C,(rwScale 2 k)^t*(P.card:ℝ)/A:=by simp
      _≤_:=Finset.sum_le_sum (fun a ha=>by rw [hQF a ha];exact hLower k hk a (Finset.mem_filter.mp ha).1)
  have hUpper':(Q.card:ℝ)≤A*(rwScale 2 j)^t*P.card:=hUpper j hj q
  have hB:0 < (rwScale 2 k)^t*(P.card:ℝ):=
    mul_pos (Real.rpow_pos_of_pos (rwScale_pos (by norm_num) _) _) (by exact_mod_cast Finset.card_pos.mpr hP)
  have hN:((C.card:ℝ)*((rwScale 2 k)^t*(P.card:ℝ))) ≤ A^2*(rwScale 2 j)^t*(P.card:ℝ):=by
    have H:=hCount.trans hUpper'
    rw [←mul_div_assoc] at H
    exact ((div_le_iff₀ hA).1 H).trans_eq (by ring)
  change (C.card:ℝ) ≤ _
  apply (mul_le_mul_iff_of_pos_right hB).mp
  calc
    _ ≤ _:=hN
    _ = _:=by
      rw [Real.div_rpow (rwScale_pos (by norm_num) _).le (rwScale_pos (by norm_num) _).le]
      have hR:rwScale 2 k ^ t≠0:=(Real.rpow_pos_of_pos (rwScale_pos (by norm_num) k) t).ne'
      field_simp [hR] <;> ring

theorem rwBranchLocal_linear_regular {T N c d:ℕ}(hT:0 < T) (hcd:c < d) (hd:d ≤ N)
    {P:Finset (ℤ×ℤ)}(hP:P.Nonempty)
    (hU:∀r ≤ N,rwUniformAt P ((2^T)^(N-r))) {q:ℤ×ℤ}(hq:q∈rwBranchNodes (2^T) N P c)
    {ε:ℝ}(hLin:rwBranchLinear (rwBranchActualProfile (2^T) N P) ε c d)
    (ht:0 ≤ rwBranchSlope (rwBranchActualProfile (2^T) N P) c d)
    (ht2:rwBranchSlope (rwBranchActualProfile (2^T) N P) c d ≤ 2):
    let L:=rwBranchLocalNodes (2^T) N P c d q
    let t:=rwBranchSlope (rwBranchActualProfile (2^T) N P) c d
    let A:=(1/((2^T:ℕ):ℝ))^(-ε*((d:ℝ)-c))*(2:ℝ)^(2*T)
    rwADRegularParent L (T*(d-c)) t (A^2):=by
  intro L t A
  have hS:1 < 2^T:=one_lt_pow₀ (by norm_num : 1 < (2:ℕ)) hT.ne'
  obtain ⟨hU',hL'⟩:=rwBranchLocal_linear_dyadic hT hcd hd hP hU hq hLin ht ht2
  exact rwADRegularParent_of_absolute L (rwBranchLocalNodes_nonempty (by omega : 0 < 2^T) hcd.le hd hq) _ (by unfold A;positivity) hU' hL'

/-- The relative covering condition is hereditary under genuine subsets. -/
theorem rwADRegularParent_subset {P Q:Finset (ℤ×ℤ)}(hQ:Q⊆P){N:ℕ}{t A:ℝ}
    (h:rwADRegularParent P N t A):
    rwADRegularParent Q N t A:=by
  intro j hj k hk hkj q
  exact (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.image_subset_image hQ)) : (_:ℝ)≤_).trans (h j hj k hk hkj q)

/-- The actual ball growth bound follows from the parent bound, with the
ball touching at most 25 cells at the enclosing dyadic scale. -/
theorem rwADUpper_ball (P:Finset (ℤ×ℤ)) (N:ℕ){t A:ℝ}(ht:0 ≤ t) (ht2:t ≤ 2) (hA:0 ≤ A)
    (h:∀j≤N,∀q:ℤ×ℤ,((P.filter (fun p=>rwParent (2^(N-j)) p=q)).card:ℝ)≤ A*(rwScale 2 j)^t*P.card):
    rwBallDensity P (rwScale 2 N) t (100*A):=by
  intro z r hr hr1
  obtain ⟨j,hj,hrw,hwr⟩:=rwActual_dyadic_cover N hr hr1
  let W:=2^(N-j)
  let w:=rwScale 2 j
  let δ:=rwScale 2 N
  let X:=rwMeetingCells P δ r z
  let Q:=rwMeetingCells (P.image (rwParent W)) w r z
  have hw:0 < w:=rwScale_pos (by norm_num) j
  have hδ:0 < δ:=rwScale_pos (by norm_num) N
  have hW0:0 < W:=by dsimp[W];positivity
  have hEq:(W:ℝ)*δ=w:=rwScale_two_coarse_factor hj
  have hMap:(↑X:Set (ℤ×ℤ)).MapsTo (rwParent W) Q:=by
    intro p hp
    obtain ⟨hpP,_,⟨x,hx,rfl⟩,hB⟩:=Finset.mem_filter.mp hp
    have hx':x∈rwCell w (rwParent W p):=by
      rw [←hEq];exact rwCell_parent hδ hW0 p hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpP,⟨rwComplexPoint x,Set.mem_image_of_mem _ hx',hB⟩⟩
  have hQ:Q.card≤25:=by have H:=rwGridMeeting_card hw 1 (by simpa using hrw) (P.image (rwParent W)) z;norm_num at H;exact H
  have hCount:(X.card:ℝ)≤(Q.card:ℝ)*(A*w^t*P.card):=by
    rw [Finset.card_eq_sum_card_fiberwise hMap,Nat.cast_sum]
    calc
      _≤∑q∈Q,A*w^t*P.card:=Finset.sum_le_sum (fun q hq=>
        (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) : (_:ℝ)≤_).trans (h j hj q))
      _=_:=by simp
  have hr0:0 < r:=(rwScale_pos (by norm_num) N).trans_le hr
  have hW:w^t ≤ 4*r^t:=by
    have H:=Real.rpow_le_rpow hw.le hwr ht
    rw [Real.mul_rpow (by norm_num) hr0.le] at H
    exact H.trans (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) ht2).trans_eq (by norm_num [Real.rpow_two])) (Real.rpow_nonneg hr0.le _))
  exact hCount.trans ((mul_le_mul (by exact_mod_cast hQ : (Q.card:ℝ)≤25)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hA) (Nat.cast_nonneg _)) (mul_nonneg (mul_nonneg hA (Real.rpow_nonneg hw.le _)) (Nat.cast_nonneg _)) (by norm_num)).trans_eq (by ring))

end
end R532
