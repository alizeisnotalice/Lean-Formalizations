module
public import R532.OS23.ProjectionSparseSlices
public import R532.OS23.DirectionContactStrong

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5500000

def safeProjectionPoint (n l:ℕ)(θ W σ:ℝ)(P:Finset GridPoint)(p:GridPoint):Prop:=
    ∀j ≤ n,∀k,k+l ≤ j  → 
      ((localTubeNear j θ W (4*delta k) (P.image (coarseLabel (n-j))) (coarseLabel (n-j) p)).card:ℝ)
        <16*(delta (j-k))^(-σ)

theorem safe_coarse_of_no_bad {n b l:ℕ}{θ θ' W W₀ σ:ℝ}{P:Finset GridPoint}{p:GridPoint}
    (hb:b ≤ n)(hW:W+1 ≤ W₀)(hSnap:|θ-θ'| ≤ delta b)(hBox:∀p∈P,inBox n p)(hp:p∈P)
    (hGood:p∉allLocalHigh n l θ W₀ σ P):
    safeProjectionPoint b l θ' W σ (P.image (coarseLabel (n-b))) (coarseLabel (n-b) p):=by
  intro j hj k hk
  have hjn:j ≤ n:=hj.trans hb
  have hImage:(P.image (coarseLabel (n-b))).image (coarseLabel (b-j))=P.image (coarseLabel (n-j)):=by
    rw [branch_coarse_image,show n-b+(b-j)=n-j by omega]
  have hCoarse:coarseLabel (b-j) (coarseLabel (n-b) p)=coarseLabel (n-j) p:=by
    rw [branch_coarse_comp,show n-b+(b-j)=n-j by omega]
  rw [hImage,hCoarse]
  let Q:=P.image (coarseLabel (n-j))
  let q:=coarseLabel (n-j) p
  have hQbox:∀x∈Q,inBox j x:=by
    intro x hx;obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
    exact coarseLabel_box_general j (n-j) (by rw [show j+(n-j)=n by omega];exact hBox y hy)
  have hqQ:q∈Q:=Finset.mem_image_of_mem _ hp
  have hD:delta b ≤ delta j:=by rw [←show j+(b-j)=b by omega];exact delta_add_le_left _ _
  have hsub:localTubeNear j θ' W (4*delta k) Q q ⊆ localTubeNear j θ W₀ (4*delta k) Q q:=by
    intro x hx
    obtain ⟨hxQ,hxProj,hxDist⟩:=Finset.mem_filter.mp hx
    have hθ':|θ'-θ| ≤ (1:ℝ)*delta j:=by rw [abs_sub_comm,one_mul];exact hSnap.trans hD
    have hh:=projection_direction_difference (hQbox q hqQ) (hQbox x hxQ) hθ'
    have ht:=abs_sub_le (regularProjection j θ x-regularProjection j θ q) (regularProjection j θ' x-regularProjection j θ' q) 0
    simp only [sub_zero] at ht
    exact Finset.mem_filter.mpr ⟨hxQ,by
      have hMul:=mul_le_mul_of_nonneg_right hW (delta_pos j).le
      norm_num at hh
      linarith only [ht,hh,hxProj,hMul],hxDist⟩
  have hBad:p∉localHighLift n j k θ W₀ (16*(delta (j-k))^(-σ)) P:=
    fun h=>hGood (allLocalHigh_subset hjn hk h)
  have hs:((localTubeNear j θ W₀ (4*delta k) Q q).card:ℝ)<16*(delta (j-k))^(-σ):=by
    by_contra! h
    exact hBad (Finset.mem_filter.mpr ⟨hp,Finset.mem_filter.mpr ⟨hqQ,h⟩⟩)
  exact (by exact_mod_cast Finset.card_le_card hsub : ((localTubeNear j θ' W (4*delta k) Q q).card:ℝ) ≤ 
    (localTubeNear j θ W₀ (4*delta k) Q q).card).trans_lt hs

def retainedCoarseSource (n b l:ℕ)(θ W W₀ M σ:ℝ)(P:Finset GridPoint):Finset GridPoint:=
    coarseTubeHigh n b θ (W+4) M P\allLocalHigh n l θ W₀ σ P

/-- True scale replacement, with the loss only a fixed polynomial in
the original tube width (not in the induction exponent). -/
theorem scale_replace_retained {n b l:ℕ}{θ W W₀ N M σ B H:ℝ}{P:Finset GridPoint}
    (hb:b+l ≤ n)(hθ:|θ| ≤ 1)(hW:0 ≤ W)(hW₀:2*W+3 ≤ W₀)(hN:0<N)(hM:0<M)
    (hThreshold:16*(delta (n-b))^(-σ) ≤ N/(2*M))
    (hHigh:H ≤ ((projectionHigh n θ W N P).card:ℝ))
    (hBad:((allLocalHigh n l θ W₀ σ P).card:ℝ) ≤ B):
    H-(2*(2*W+3)+1)*B ≤ ((retainedCoarseSource n b l θ W W₀ M σ P).card:ℝ):=by
  let Q:=projectionHigh n θ W N P
  let C:=coarseTubeHigh n b θ (W+4) M P
  let L:=allLocalHigh n l θ W₀ σ P
  let R:=retainedCoarseSource n b l θ W W₀ M σ P
  have hbn:b ≤ n:=by omega
  have hsub:localTubeHigh n θ (2*W+3) (delta b) (N/(2*M)) P ⊆ L:=by
    intro p hp
    obtain ⟨hpP,hpM⟩:=Finset.mem_filter.mp hp
    have hNear:localTubeNear n θ (2*W+3) (delta b) P p ⊆ localTubeNear n θ W₀ (4*delta b) P p:=by
      intro x hx
      obtain ⟨hxP,hxProj,hxDist⟩:=Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxP,hxProj.trans (mul_le_mul_of_nonneg_right hW₀ (delta_pos n).le),hxDist.trans (by linarith [delta_pos b])⟩
    have hHigh':p∈localTubeHigh n θ W₀ (4*delta b) (16*(delta (n-b))^(-σ)) P:=
      Finset.mem_filter.mpr ⟨hpP,hThreshold.trans (hpM.trans (by exact_mod_cast Finset.card_le_card hNear))⟩
    have hZero:coarseLabel 0=id:=by funext x;unfold coarseLabel gridBase;simp
    apply allLocalHigh_subset (j:=n) (k:=b) le_rfl hb
    simpa [localHighLift,Nat.sub_self,hZero,hpP,localTubeHigh] using hHigh'
  have hSplit:=actual_projection_scale_split hbn hθ hW hN hM P
  have hDiff:((Q\C).card:ℝ) ≤ 2*(2*W+3)*B:=hSplit.trans
    (mul_le_mul_of_nonneg_left ((by exact_mod_cast Finset.card_le_card hsub :
      ((localTubeHigh n θ (2*W+3) (delta b) (N/(2*M)) P).card:ℝ) ≤ L.card).trans hBad) (by linarith))
  have hCard:Q.card ≤ (Q\C).card+L.card+R.card:=by
    have hsub':Q ⊆ (Q\C)∪L∪R:=by
      intro p hp
      by_cases hC:p∈C
      · by_cases hL:p∈L
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hL)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hC,hL⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp,hC⟩))
    exact (Finset.card_le_card hsub').trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hCard':(Q.card:ℝ) ≤ (Q\C).card+L.card+R.card:=by exact_mod_cast hCard
  change _ ≤ (R.card:ℝ)
  nlinarith only [hHigh,hDiff,hBad,hCard']

theorem retained_source_subset {n b l:ℕ}{θ W W₀ M σ:ℝ}{P:Finset GridPoint}:
    retainedCoarseSource n b l θ W W₀ M σ P ⊆ P:=by
  intro p hp
  exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1

theorem retained_coarse_high {n b l:ℕ}{θ θ' W W₀ M σ:ℝ}{P:Finset GridPoint}
    (hb:b ≤ n)(hθ:|θ| ≤ 1)(hSnap:|θ-θ'| ≤ delta b)(hBox:∀p∈P,inBox n p):
    (retainedCoarseSource n b l θ W W₀ M σ P).image (coarseLabel (n-b)) ⊆ 
      projectionHigh b θ' (W+7) M (P.image (coarseLabel (n-b))):=by
  intro q hq
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
  obtain ⟨hpP,hpHigh⟩:=Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1
  let Q:=P.image (coarseLabel (n-b))
  let q:=coarseLabel (n-b) p
  have hQbox:∀x∈Q,inBox b x:=by
    intro x hx;obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hx
    exact coarseLabel_box_general b (n-b) (by rw [show b+(n-b)=n by omega];exact hBox v hv)
  have hqQ:q∈Q:=Finset.mem_image_of_mem _ hpP
  have hsub:coarseTubeDepth n b θ (W+4) P p ⊆ projectionNear b θ' (W+7) Q q:=by
    intro x hx
    obtain ⟨hxQ,hxProj⟩:=Finset.mem_filter.mp hx
    have hpErr:=projection_coarse_general hb hθ p
    have ht:=abs_sub_le (regularProjection b θ x) (regularProjection n θ p) (regularProjection b θ q)
    have hSnap':|θ-θ'| ≤ (1:ℝ)*delta b:=by simpa using hSnap
    have hDiff:=projection_direction_difference (hQbox q hqQ) (hQbox x hxQ) hSnap'
    have hTr:=abs_sub_le (regularProjection b θ' x-regularProjection b θ' q) (regularProjection b θ x-regularProjection b θ q) 0
    simp only [sub_zero,one_mul] at hTr hDiff
    exact Finset.mem_filter.mpr ⟨hxQ,by linarith only [hxProj,hpErr,ht,hDiff,hTr]⟩
  exact Finset.mem_filter.mpr ⟨hqQ,hpHigh.trans (by exact_mod_cast Finset.card_le_card hsub)⟩

theorem retained_coarse_mass {n b l:ℕ}{θ W W₀ M σ t K:ℝ}{P:Finset GridPoint}
    (hb:b ≤ n)(hK:0 ≤ K)(hReg:regularCover n t K P):
    ((retainedCoarseSource n b l θ W W₀ M σ P).card:ℝ) ≤ 
      (( (retainedCoarseSource n b l θ W W₀ M σ P).image (coarseLabel (n-b))).card:ℝ)*(K*(delta (n-b))^(-t)):=by
  let R:=retainedCoarseSource n b l θ W W₀ M σ P
  have h:=actual_pool_mass (n:=b) (m:=n-b) (by rwa [show b+(n-b)=n by omega] : regularCover (b+(n-b)) t K P)
    hK (Q:=R.image (coarseLabel (n-b)))
  have hsub:R ⊆ P.filter (fun p=>coarseLabel (n-b) p∈R.image (coarseLabel (n-b))):=by
    intro p hp
    exact Finset.mem_filter.mpr ⟨retained_source_subset hp,Finset.mem_image_of_mem _ hp⟩
  exact (by exact_mod_cast Finset.card_le_card hsub : (R.card:ℝ) ≤ _).trans h

end
end R532.OS23
