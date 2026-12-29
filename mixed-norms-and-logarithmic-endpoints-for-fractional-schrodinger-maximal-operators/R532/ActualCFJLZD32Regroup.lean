module
public import R532.ActualCFJLZD32PacketIdentity

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem cfjlzTubeMass_zero_evolution (T:BetaFrequencyTree)(h:ℝ→ℂ)(W:ℝ)(i:ℕ)(l:ℤ)
    (hZero:cfjlzTubeMass T h W i l=0)(φ:ℝ→ℝ)(m:ℝ→ℂ)(z:Plane):
    actualPhaseEvolution φ (cfjlzTubeFrequency T h W i l) m z=0:=by
  have hs:(∑j∈cfjlzTubeGroup T.H W l,‖cfjlzTubeCoeff T h i j‖^2)=0:=by
    unfold cfjlzTubeMass at hZero
    exact (mul_eq_zero.mp hZero).resolve_left (inv_ne_zero T.H_pos.ne')
  have hC:∀j∈cfjlzTubeGroup T.H W l,cfjlzTubeCoeff T h i j=0:=by
    intro j hj
    have h:= (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>sq_nonneg ‖cfjlzTubeCoeff T h i j‖)).mp hs j hj
    exact norm_eq_zero.mp (by nlinarith [h])
  have hF:cfjlzTubeFrequency T h W i l=(fun _=>0):=by
    funext ξ
    unfold cfjlzTubeFrequency
    rw [Finset.sum_eq_zero (fun j hj=>by rw [hC j hj,zero_mul]),mul_zero]
  simp [hF,actualPhaseEvolution,physicalPhaseDensity]

theorem d32_regroup {E:Type*}[NormedAddCommGroup E][CompleteSpace E]
    (T:BetaFrequencyTree)(k:ℕ)(f:ℕ→ℤ→E)
    (hS:Summable (fun i:R532.Decoupling.TubeIndex=>if d32Valid T i∧d32Leaf T i∈T.block 0 k then f (d32Key T i) i.2 else 0)):
    (∑'i:R532.Decoupling.TubeIndex,if d32Valid T i∧d32Leaf T i∈T.block 0 k then f (d32Key T i) i.2 else 0)=
      ∑i∈treeDesc T T.freqKeys BetaFrequencyTree.freqLeaf 0 k,∑'l:ℤ,f i l:=by
  let g:=fun i:R532.Decoupling.TubeIndex=>if d32Valid T i∧d32Leaf T i∈T.block 0 k then f (d32Key T i) i.2 else 0
  have hRange:Function.support g⊆Set.range (d32Index T):=by
    intro i hi
    have hv:d32Valid T i:=by by_contra! hv;exact hi (by simp [g,hv])
    exact ⟨(⟨d32Key T i,hv.2⟩,i.2),d32Valid_inverse T i hv⟩
  have hg:∀t:SelectionTubeIndex T,g (d32Index T t)=
      if BetaFrequencyTree.freqLeaf t.1.val∈T.block 0 k then f t.1.val t.2 else 0:=by
    intro t
    simp only [g,d32Index_valid,d32Leaf,d32Index_key,true_and]
    rfl
  have hS':Summable (fun t:SelectionTubeIndex T=>g (d32Index T t)):=hS.comp_injective (d32Index_injective T)
  change (∑'i,g i)=_
  rw [←(d32Index_injective T).tsum_eq hRange,hS'.tsum_prod]
  simp_rw [hg,tsum_fintype]
  have hE:(∑i:↥T.freqKeys,(if BetaFrequencyTree.freqLeaf i.val∈T.block 0 k then ∑'l:ℤ,f i.val l else 0))=
      ∑i∈T.freqKeys,(if BetaFrequencyTree.freqLeaf i∈T.block 0 k then ∑'l:ℤ,f i l else 0):=by
    apply Finset.sum_bij (fun i _=>i.val)
    · exact fun i _=>i.property
    · exact fun i _ j _ h=>Subtype.ext h
    · exact fun i hi=>⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩
    · intros;rfl
  have hRow (i:↥T.freqKeys):
      (∑'l:ℤ,if BetaFrequencyTree.freqLeaf i.val∈T.block 0 k then f i.val l else 0)=
        if BetaFrequencyTree.freqLeaf i.val∈T.block 0 k then ∑'l:ℤ,f i.val l else 0:=by
    split_ifs with H <;> simp [H]
  simp_rw [hRow]
  rw [hE,←Finset.sum_filter]
  rfl

end R532.CFJLZSelection
