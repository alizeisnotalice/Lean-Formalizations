module
public import R532.ActualRWMultiScaleConfig

@[expose] public section
namespace R532.OS29
open Set Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 4000000

/-- Complete reversed block list, including all actual intervening
gaps. Zero gaps may be retained as zero-length refinement blocks.
Every selected structured interval occurs at its true endpoints. -/
theorem rwMulti_interval_blocks (F:Finset (ℕ×ℕ)):
    ∀N:ℕ,(∀p∈F,p.1 < p.2 ∧ p.2 ≤ N) → 
      (↑F:Set (ℕ×ℕ)).PairwiseDisjoint (fun p=>Set.Ioo (p.1:ℝ) (p.2:ℝ)) → 
      ∃L:List ℕ,rwMultiTotal L=N ∧ L.length ≤ 2*F.card+1 ∧ 
        ∀p∈F,∃j<L.length,rwMultiSuffix L j=N-p.2 ∧ 
          rwMultiSuffix L (j+1)=N-p.1 ∧ rwMultiBlock L j=p.2-p.1:=by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro N hF hD
    by_cases hF0:F.Nonempty
    · obtain ⟨p,hp,hMax⟩:=Finset.exists_max_image F Prod.snd hF0
      let G:=F.erase p
      have hGsub:G⊂F:=Finset.erase_ssubset hp
      have hP:=hF p hp
      have hBefore:∀q∈G,q.2 ≤ p.1:=by
        intro q hq
        have hqF: q∈F:=Finset.mem_of_mem_erase hq
        have hne:q≠p:=Finset.ne_of_mem_erase hq
        have hqMax:q.2 ≤ p.2:=hMax q hqF
        by_contra! hBad
        have hq0:=hF q hqF
        let z:ℝ:=((max q.1 p.1:ℕ):ℝ)/2+((q.2:ℕ):ℝ)/2
        have h1:max q.1 p.1<q.2:=max_lt hq0.1 hBad
        have h1':((max q.1 p.1:ℕ):ℝ)<q.2:=by exact_mod_cast h1
        have hp1:(p.1:ℝ) ≤ (max q.1 p.1:ℕ):=by exact_mod_cast le_max_right q.1 p.1
        have hq1:(q.1:ℝ) ≤ (max q.1 p.1:ℕ):=by exact_mod_cast le_max_left q.1 p.1
        have hq2:(q.2:ℝ) ≤ p.2:=by exact_mod_cast hqMax
        have hzq:z∈Set.Ioo (q.1:ℝ) q.2:=by dsimp[z];exact ⟨by linarith,by linarith⟩
        have hzp:z∈Set.Ioo (p.1:ℝ) p.2:=by dsimp[z];exact ⟨by linarith,by linarith⟩
        exact Set.disjoint_left.mp (hD hqF hp hne) hzq hzp
      obtain ⟨L,hTotal,hLen,hGood⟩:=ih G hGsub p.1
        (fun q hq=>⟨(hF q (Finset.mem_of_mem_erase hq)).1,hBefore q hq⟩)
        (fun x hx y hy hne => hD (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hne)
      let L':=(N-p.2)::(p.2-p.1)::L
      have hL't:rwMultiTotal L'=N:=by
        simp only [L',rwMultiTotal,hTotal]
        omega
      have hLen':L'.length ≤ 2*F.card+1:=by
        have hG:G.card+1=F.card:=by
          dsimp[G]
          rw [Finset.card_erase_of_mem hp]
          have h:=hF0.card_pos
          omega
        simp only [L',List.length_cons]
        omega
      refine ⟨L',hL't,hLen',?_⟩
      intro q hq
      by_cases he:q=p
      · subst q
        refine ⟨1,by simp[L'],?_,?_,?_⟩
        · simp [L',rwMultiSuffix]
        · simp only [L',rwMultiSuffix,List.take_succ_cons,List.take_zero,List.sum_cons,List.sum_nil,add_zero]
          omega
        · simp [L',rwMultiBlock]
      · have hqG:q∈G:=Finset.mem_erase.mpr ⟨he,hq⟩
        obtain ⟨j,hj,hj1,hj2,hj3⟩:=hGood q hqG
        refine ⟨j+2,by simp[L'];omega,?_,?_,?_⟩
        · dsimp only [L']
          rw [show j+2=(j+1)+1 by omega,rwMultiSuffix_cons,rwMultiSuffix_cons,hj1]
          have h:=hBefore q hqG
          omega
        · dsimp only [L']
          rw [show j+2+1=(j+1+1)+1 by omega,rwMultiSuffix_cons,rwMultiSuffix_cons,hj2]
          have h:=hBefore q hqG
          have h':=hF q hq
          omega
        · simpa [L',rwMultiBlock,List.getD_cons_succ] using hj3
    · obtain rfl:=Finset.not_nonempty_iff_eq_empty.mp hF0
      exact ⟨[N],by simp [rwMultiTotal],by simp,by simp⟩

end
end R532.OS29
