module
public import R604.ActualCADAnalyticSelectedRoot

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem cadFiberStackSet_root {T:Finset ℝ}{k:ℕ}(hk:k<T.card)(t:ℝ):
    t∈cadFiberStackSet T k true↔t=rankedRootValue T k:=by
  have hR:=rankedRootValue_spec T k (realRootRank_exists T k hk)
  constructor
  · intro h
    exact realRootRank_injective_on T (of_decide_eq_true h.2) hR.1 (h.1.trans hR.2.symm)
  · rintro rfl
    exact ⟨hR.2,decide_eq_true hR.1⟩

theorem cadFiberStackSet_sector {T:Finset ℝ}{k:ℕ}(hk:k≤T.card)(t:ℝ):
    t∈cadFiberStackSet T k false↔
      ∀j:Fin T.card,if j.val<k then rankedRootValue T j.val<t else t<rankedRootValue T j.val:=by
  constructor
  · intro ht j
    have hR:=rankedRootValue_spec T j.val (realRootRank_exists T j.val j.isLt)
    have hN:t∉T:=of_decide_eq_false ht.2
    have H:rankedRootValue T j.val<t↔j.val<k:=by
      rw [root_lt_iff_rank_lt hR.1,hR.2,ht.1]
    by_cases hj:j.val<k
    · simp [hj,H.mpr hj]
    · have hne:t≠rankedRootValue T j.val:=fun he=>hN (he.symm▸hR.1)
      simp [hj,lt_of_le_of_ne (le_of_not_gt (fun h=>hj (H.mp h))) hne]
  · intro h
    have hCompare:∀r∈T,r<t↔realRootRank T r<k:=by
      intro r hr
      let j:Fin T.card:=⟨realRootRank T r,realRootRank_lt_card hr⟩
      have H:=h j
      have he:rankedRootValue T j.val=r:=rankedRootValue_eq hr rfl
      rw [he] at H
      by_cases hj:j.val<k
      · exact iff_of_true (by simpa [hj] using H) hj
      · have hlt:t<r:=by simpa [hj] using H
        exact iff_of_false (not_lt_of_ge hlt.le) hj
    have hRank:realRootRank T t=k:=by
      let A:=T.filter (·<t)
      have hImage:A.image (realRootRank T)=Finset.range k:=by
        ext j
        simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_range,A]
        constructor
        · rintro ⟨r,⟨hr,hlt⟩,rfl⟩
          exact (hCompare r hr).mp hlt
        · intro hj
          obtain ⟨r,hr,hrj⟩:=realRootRank_exists T j (hj.trans_le hk)
          exact ⟨r,⟨hr,(hCompare r hr).mpr (hrj.symm▸hj)⟩,hrj⟩
      unfold realRootRank
      rw [←Finset.card_range k,←hImage,Finset.card_image_of_injOn]
      intro a ha b hb he
      exact realRootRank_injective_on T (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 he
    refine ⟨hRank,?_⟩
    have hNon:t∉T:=by
      intro ht
      have H:=h (⟨realRootRank T t,realRootRank_lt_card ht⟩:Fin T.card)
      change (if realRootRank T t<k then rankedRootValue T (realRootRank T t)<t
        else t<rankedRootValue T (realRootRank T t)) at H
      rw [rankedRootValue_eq ht rfl] at H
      simp at H
    exact decide_eq_false hNon

/-- The actual sector in free product coordinates is relatively open when the
base chart is open. This includes both exterior sectors and empty root roster. -/
theorem actual_cad_sector_open_product {E:Type*}[TopologicalSpace E] {n s D N:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (C:Set (Ambient n))(hC:∀x∈C,∀y∈C,CADSameProjectionZeroPattern (D:=D) F x y)
    (hN:∀x:C,(cadRealRootUnion (D:=D) F x.val).card=N)
    (U:Set E)(hU:IsOpen U)(f:E→Ambient n)(hf:MapsTo f U C)(hCont:ContinuousOn f U)
    (k:ℕ)(hk:k≤N):
    IsOpen {z:E×ℝ|z.1∈U∧z.2∈cadFiberStackSet (cadRealRootUnion (D:=D) F (f z.1)) k false}:=by
  let S: Set (E×ℝ):={z|z.1∈U∧z.2∈cadFiberStackSet (cadRealRootUnion (D:=D) F (f z.1)) k false}
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hzU:z.1∈U:=hz.1
  have hUevent:∀ᶠw in 𝓝 z,w.1∈U:=continuous_fst.continuousAt.tendsto.eventually (hU.mem_nhds hzU)
  have hCard: (cadRealRootUnion (D:=D) F (f z.1)).card=N:=hN ⟨f z.1,hf hzU⟩
  have hzFor:∀j:Fin N,if j.val<k then cadRankedSection (D:=D) F j.val (f z.1)<z.2
      else z.2<cadRankedSection (D:=D) F j.val (f z.1):=by
    have H:=(cadFiberStackSet_sector (by rw [hCard];exact hk) z.2).mp hz.2
    intro j
    exact H (Fin.cast hCard.symm j)
  have hRCont:∀j:Fin N,ContinuousAt (fun u:E=>cadRankedSection (D:=D) F j.val (f u)) z.1:=by
    intro j
    have H:ContinuousOn (fun u:E=>cadRankedSection (D:=D) F j.val (f u)) U:=by
      apply continuousOn_iff_continuous_domRestrict.mpr
      let fU:U→C:=fun y=>⟨f y.val,hf y.property⟩
      have hfU:Continuous fU:=hCont.mapsToRestrict hf
      have hg:Continuous (fun y:C=>cadRankedSection (D:=D) F j.val y.val):=
        cadRankedSection_continuous (D:=D) F hF C hC j.val
      have H:=hg.comp hfU
      change Continuous (fun y:U=>cadRankedSection (D:=D) F j.val (f y.val))
      exact H
    exact (H z.1 hzU).continuousAt (hU.mem_nhds hzU)
  have hEach:∀j:Fin N,∀ᶠw:E×ℝ in 𝓝 z,(if j.val<k then
      cadRankedSection (D:=D) F j.val (f w.1)<w.2
      else w.2<cadRankedSection (D:=D) F j.val (f w.1)):=by
    intro j
    have hR:ContinuousAt (fun w:E×ℝ=>cadRankedSection (D:=D) F j.val (f w.1)) z:=
      (hRCont j).comp continuous_fst.continuousAt
    by_cases hj:j.val<k
    · have hzJ:=hzFor j
      rw [if_pos hj] at hzJ
      simp only [if_pos hj]
      exact hR.eventually_lt continuous_snd.continuousAt hzJ
    · have hzJ:=hzFor j
      rw [if_neg hj] at hzJ
      simp only [if_neg hj]
      exact continuous_snd.continuousAt.eventually_lt hR hzJ
  have H:=Filter.eventually_all.mpr hEach
  filter_upwards [hUevent,H] with w hw hW
  refine ⟨hw,?_⟩
  have hCard':(cadRealRootUnion (D:=D) F (f w.1)).card=N:=hN ⟨f w.1,hf hw⟩
  apply (cadFiberStackSet_sector (by rw [hCard'];exact hk) w.2).mpr
  intro j
  exact hW (Fin.cast hCard' j)

end
end R604
