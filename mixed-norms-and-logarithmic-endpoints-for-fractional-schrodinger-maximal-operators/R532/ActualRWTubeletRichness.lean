module
public import R532.ActualRWLocalRescale

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def rwTubeletPointSet (δ w:ℝ)(U W:ℕ)(P:Finset (ℤ×ℤ))(Q B u:ℤ×ℤ):Finset (ℤ×ℤ):=
  P.filter (fun p=>rwParent W p=Q ∧ rwTubeletLabel δ w U B p=u)

def rwTubeletRichParents (δ w:ℝ)(U W V:ℕ)(P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)
    (β:ℝ)(Q B u:ℤ×ℤ):Finset (ℤ×ℤ):=
  ((rwTubeletPointSet δ w U W P Q B u).image (rwParent V)).filter
    (fun r=>β≤rwWeightedParentMass (rwTubeletPointSet δ w U W P Q B u) v V r)

def rwTubeletPatch (δ w:ℝ)(U W:ℕ)(P T:Finset (ℤ×ℤ))(B:ℤ×ℤ):Finset ((ℤ×ℤ)×(ℤ×ℤ)):=
  (P.image (fun p=>(rwParent W p,rwTubeletLabel δ w U B p))).filter
    (fun a=>∃t∈T,rwParent U t=B∧|rwCornerResidual w a.2 (rwTubeRemainder U t)| ≤15*w)

theorem rwTubelet_parent_mass_le_local {δ w:ℝ}(hδ:0<δ)(hw:0<w){U V K:ℕ}(hU:0<U)(hV:0<V)
    (hUw:(U:ℝ)*w=1)(hW:((V*K:ℕ):ℝ)*((U:ℝ)*δ)=1)
    (P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(hv:∀p∈P,0≤v p)
    (Q B u r:ℤ×ℤ)(hB:|((U:ℝ)*δ)*B.1| ≤1):
    rwWeightedParentMass (rwTubeletPointSet δ w U (V*K) P Q B u) v V r≤
      rwTubeCoarseMass (rwLocalPointSet (V*K) P Q) (rwLocalWeight (V*K) Q v) ((U:ℝ)*δ) V
        (rwLocalTubelet U (V*K) Q B u) (rwLocalPoint K Q r):=by
  let W:=V*K
  let ρ:ℝ:=(U:ℝ)*δ
  let F:=(rwTubeletPointSet δ w U W P Q B u).filter (fun p=>rwParent V p=r)
  let T:=rwLocalTubelet U W Q B u
  let L:=rwLocalPointSet W P Q
  let l:=rwLocalPoint W Q
  let E:=L.filter (fun a=>rwParent V a=rwLocalPoint K Q r)
  have hSub:F.image l⊆E:=by
    intro a ha
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨hpU,hpR⟩:=Finset.mem_filter.mp hp
    obtain ⟨hpP,hpQ,hpU'⟩:=Finset.mem_filter.mp hpU
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hpP,hpQ⟩),?_⟩
    rw [rwLocalPoint_parent hV K Q p,hpR]
  have hWeight (p:ℤ×ℤ)(hp:p∈F):rwTubePointWeight (rwLocalWeight W Q v) ρ T (l p)=v p:=by
    obtain ⟨hpU,hpR⟩:=Finset.mem_filter.mp hp
    have hpU':rwTubeletLabel δ w U B p=u:=(Finset.mem_filter.mp hpU).2.2
    have HI:=rwTubeletLocal_six hδ hw hU hUw hW Q B p hB
    rw [hpU'] at HI
    unfold rwTubePointWeight
    rw [if_pos HI]
    exact congrArg v (rwLocalPoint_leftInv W Q p)
  change (∑p∈F,v p)≤∑a∈E,rwTubePointWeight (rwLocalWeight W Q v) ρ T a
  calc
    _=∑p∈F,rwTubePointWeight (rwLocalWeight W Q v) ρ T (l p):=
      Finset.sum_congr rfl (fun p hp=>(hWeight p hp).symm)
    _=∑a∈F.image l,rwTubePointWeight (rwLocalWeight W Q v) ρ T a:=
      (Finset.sum_image (rwLocalPoint_injective W Q).injOn).symm
    _≤_:=by
      apply Finset.sum_le_sum_of_subset_of_nonneg hSub
      intro a ha _
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp ha).1
      unfold rwTubePointWeight
      split_ifs
      · rw [rwLocalWeight,rwLocalPoint_leftInv]
        exact hv p (Finset.mem_filter.mp hp).1
      · exact le_rfl

theorem rwTubelet_rich_count_le_local {δ w:ℝ}(hδ:0<δ)(hw:0<w){U V K:ℕ}(hU:0<U)(hV:0<V)
    (hUw:(U:ℝ)*w=1)(hW:((V*K:ℕ):ℝ)*((U:ℝ)*δ)=1)
    (P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(hv:∀p∈P,0≤v p)
    (β:ℝ)(Q B u:ℤ×ℤ)(hB:|((U:ℝ)*δ)*B.1| ≤1):
    (rwTubeletRichParents δ w U (V*K) V P v β Q B u).card ≤
      (rwRichCoarseCells (rwLocalPointSet (V*K) P Q) (rwLocalWeight (V*K) Q v) ((U:ℝ)*δ) V β
        (rwLocalTubelet U (V*K) Q B u)).card:=by
  let R:=rwTubeletRichParents δ w U (V*K) V P v β Q B u
  let L:=rwLocalPointSet (V*K) P Q
  let l:=rwLocalPoint K Q
  have hSub:R.image l⊆rwRichCoarseCells L (rwLocalWeight (V*K) Q v) ((U:ℝ)*δ) V β
    (rwLocalTubelet U (V*K) Q B u):=by
    intro r hr
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hr
    obtain ⟨hqA,hqMass⟩:=Finset.mem_filter.mp hq
    obtain ⟨p,hp,hpr⟩:=Finset.mem_image.mp hqA
    obtain ⟨hpP,hpQ,_⟩:=Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨rwLocalPoint (V*K) Q p,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hpP,hpQ⟩),?_⟩,
      hqMass.trans (rwTubelet_parent_mass_le_local hδ hw hU hV hUw hW P v hv Q B u q hB)⟩
    rw [rwLocalPoint_parent hV K Q p,hpr]
  rw [←Finset.card_image_of_injOn (rwLocalPoint_injective K Q).injOn (s:=R)]
  exact Finset.card_le_card hSub

end
end R532
