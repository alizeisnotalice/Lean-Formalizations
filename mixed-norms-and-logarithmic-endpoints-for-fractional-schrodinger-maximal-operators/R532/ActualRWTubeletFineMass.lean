module
public import R532.ActualRWTubeletHighLowSum

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def rwFourCoarseMass (P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(δ:ℝ)(V:ℕ)(t q:ℤ×ℤ):ℝ:=
  ∑p∈P.filter (fun p=>rwParent V p=q ∧ rwFourIncidence δ p t),v p

def rwFourRichParents (P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(δ:ℝ)(V:ℕ)(β:ℝ)(t:ℤ×ℤ):Finset (ℤ×ℤ):=
  (P.image (rwParent V)).filter (fun q=>β≤rwFourCoarseMass P v δ V t q)

def rwTubeletFineRows (δ w:ℝ)(U W:ℕ)(P T:Finset (ℤ×ℤ))(t:ℤ×ℤ):Finset ((ℤ×ℤ)×(ℤ×ℤ)):=
  (rwTubeletPatch δ w U W P T (rwParent U t)).filter
    (fun a=>|rwCornerResidual w a.2 (rwTubeRemainder U t)| ≤15*w)

theorem rwTubelet_fine_rich_mass {δ w:ℝ}(hδ:0<δ)(hw:0<w){U V K:ℕ}(hU:0<U)(hV:0<V)(hK:0<K)
    (hUw:(U:ℝ)*w=1)(hScale:((V*K:ℕ):ℝ)*δ=w)
    (P T:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(hv:∀p∈P,0≤v p)
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    {t q:ℤ×ℤ}(ht:t∈T)(hT:-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)
    {b:ℝ}(hb:0<b)(hq:q∈rwFourRichParents P v δ V b t):
    ∃a∈rwTubeletFineRows δ w U (V*K) P T t,
      q∈rwTubeletRichParents δ w U (V*K) V P v (b/63) a.1 (rwParent U t) a.2:=by
  let F:=P.filter (fun p=>rwParent V p=q ∧ rwFourIncidence δ p t)
  let Q:=rwParent K q
  let B:=rwParent U t
  let l:=rwTubeletLabel δ w U B
  let A:=F.image l
  have hW:0<V*K:=Nat.mul_pos hV hK
  have hM:b≤∑p∈F,v p:=(Finset.mem_filter.mp hq).2
  have hF:F.Nonempty:=by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at hM
    exact (not_le_of_gt hb) hM
  have hA:A.Nonempty:=hF.image _
  have hQ:∀p∈F,rwParent (V*K) p=Q:=by
    intro p hp
    rw [←rwParent_compose hV hK,(Finset.mem_filter.mp hp).2.1]
  have hX:∀u∈A,u.1=Q.1:=by
    intro u hu
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hu
    exact rwTubeletLabel_x hδ hw hW hScale (hQ p hp)
  have hY:∀u∈A,|rwCornerResidual w u (rwTubeRemainder U t)| ≤15*w:=by
    intro u hu
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨hpP,hpq,hpt⟩:=Finset.mem_filter.mp hp
    exact rwTubeletLabel_fine hδ hw hU hUw (rwFour_corner_residual hδ hT (hP p hpP) hpt)
  have hCard: (A.card:ℝ)≤63:=by
    have H:=rwResidual_row_card hw A Q.1 (rwTubeRemainder U t) (show 0≤(15:ℝ) by norm_num) hX hY
    linarith only [H]
  let m(u:ℤ×ℤ):ℝ:=∑p∈F.filter (fun p=>l p=u),v p
  have hSum:(∑u∈A,m u)=∑p∈F,v p:=Finset.sum_fiberwise_of_maps_to (fun p hp=>Finset.mem_image_of_mem l hp) v
  obtain ⟨u,hu,hMax⟩:=Finset.exists_max_image A m hA
  have hU:b/63≤ m u:=by
    have hM':b≤(A.card:ℝ)*m u:=by
      apply hM.trans
      rw [←hSum]
      exact (Finset.sum_le_sum hMax).trans_eq (by simp [nsmul_eq_mul])
    have hNon:0≤ m u:=Finset.sum_nonneg (fun p hp=>hv p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
    have hC:=mul_le_mul_of_nonneg_right hCard hNon
    linarith only [hM',hC]
  obtain ⟨p,hp,hpu⟩:=Finset.mem_image.mp hu
  have hpP:p∈P:=(Finset.mem_filter.mp hp).1
  have hpQ:rwParent (V*K) p=Q:=hQ p hp
  have hRow:(Q,u)∈rwTubeletFineRows δ w U (V*K) P T t:=by
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,hpP,Prod.ext hpQ hpu⟩,
      t,ht,rfl,hY u hu⟩,hY u hu⟩
  refine ⟨(Q,u),hRow,Finset.mem_filter.mpr ⟨?_,?_⟩⟩
  · exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hpP,hpQ,hpu⟩,(Finset.mem_filter.mp hp).2.1⟩
  · apply hU.trans
    unfold rwWeightedParentMass
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hpF,hpu⟩:=Finset.mem_filter.mp hp
      obtain ⟨hpP,hpq,hpt⟩:=Finset.mem_filter.mp hpF
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpP,hQ p hpF,hpu⟩,hpq⟩
    · intro p hp _;exact hv p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1

theorem rwTubelet_fine_rich_count {δ w:ℝ}(hδ:0<δ)(hw:0<w){U V K:ℕ}(hU:0<U)(hV:0<V)(hK:0<K)
    (hUw:(U:ℝ)*w=1)(hScale:((V*K:ℕ):ℝ)*δ=w)
    (P T:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(hv:∀p∈P,0≤v p)
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    {t:ℤ×ℤ}(ht:t∈T)(hT:-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)
    {b:ℝ}(hb:0<b):
    (rwFourRichParents P v δ V b t).card≤
      ∑a∈rwTubeletFineRows δ w U (V*K) P T t,
        (rwTubeletRichParents δ w U (V*K) V P v (b/63) a.1 (rwParent U t) a.2).card:=by
  let F:=rwTubeletFineRows δ w U (V*K) P T t
  let R(a:(ℤ×ℤ)×(ℤ×ℤ)):=rwTubeletRichParents δ w U (V*K) V P v (b/63) a.1 (rwParent U t) a.2
  have hSub:rwFourRichParents P v δ V b t⊆F.biUnion R:=by
    intro q hq
    obtain ⟨a,ha,hqa⟩:=rwTubelet_fine_rich_mass hδ hw hU hV hK hUw hScale P T v hv hP ht hT hb hq
    exact Finset.mem_biUnion.mpr ⟨a,ha,hqa⟩
  exact (Finset.card_le_card hSub).trans Finset.card_biUnion_le

end
end R532
