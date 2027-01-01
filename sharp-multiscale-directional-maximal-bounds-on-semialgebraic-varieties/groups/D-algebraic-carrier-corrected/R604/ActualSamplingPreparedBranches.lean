module
public import R604.ActualSamplingPreparedConstants

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

theorem actual_prepared_near_branch {m n s E:ℕ}{α:Type*}(P:SamplingPreparedCell m n s E α)
    (Q:ℕ[X])(z:α)(e:ℝ)(hρ:0< |e-P.t z|)(hSmall:|e-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z)/(20*P.K)):
    ∃q:Fin s→Fin n→ℝ,
      (∀i,P.original z i=∑j:Fin n,q i j • markerPaddedVector (fun k:Fin (P.b i+1)=>P.X i k.val (P.y z) e) j)∧
      ∀ξ:Ambient n,ξ∉actualFiberMarkBad (P.D z) (P.t z) |e-P.t z|→∀i j,
        |q i j*⟪ξ,markerPaddedVector (fun k:Fin (P.b i+1)=>P.X i k.val (P.y z) e) j⟫_ℝ|≤
          samplingAnalyticBudget m n s P.b Q E*|⟪ξ,P.original z i⟫_ℝ|:=by
  have he:e∈Ioo (P.a z) (P.c z):=(marker_near_interval (P.ht z) P.hK hρ hSmall e ⟨by linarith [neg_abs_le (e-P.t z)],by linarith [le_abs_self (e-P.t z)]⟩).1
  have hρd:|e-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z):=hSmall.trans (div_le_self (markerDistance_pos (P.ht z)).le (by linarith [P.hK]))
  have H:∀i:Fin s,∃q:Fin n→ℝ,
      P.original z i=∑j:Fin n,q j • markerPaddedVector (fun k:Fin (P.b i+1)=>P.X i k.val (P.y z) e) j∧
      ∀ξ:Ambient n,ξ∉actualFiberMarkBad (P.D z) (P.t z) |e-P.t z|→∀j,
        |q j*⟪ξ,markerPaddedVector (fun k:Fin (P.b i+1)=>P.X i k.val (P.y z) e) j⟫_ℝ|≤
          samplingAnalyticBudget m n s P.b Q E*|⟪ξ,P.original z i⟫_ℝ|:=by
    intro i
    have hNear:=(Classical.choose_spec (actual_near_marker_joint_uniform m n (P.b i))).2 (E:=E)
    obtain ⟨G,hGS,hGD,H⟩:=hNear (P.V i) (P.S i) (P.X i) (P.A i) (P.hAS i) (P.hAD i) (P.hA i)
    obtain ⟨w,hw,hUni,hX,hU,hSum,hGood⟩:=H (P.y z) (P.hy z i) (P.D z i) (P.hac z) (P.hb z i)
      (by rw [P.hDom z i]) (P.hX z i) P.hK (P.dw z i) (P.hwDer z i) (P.hRel z i) (P.t z) (P.ht z) e hρ hSmall
    have hUP:markerReadU w=fun k:Fin (P.b i+1)=>P.X i k.val (P.y z) e:=by
      funext j
      rw [hU j,P.hX z i j.val (by rw [P.hb z i];omega) e he]
    have hB:P.b i+1≤n:=by have H:=(P.D z i).length_lt_dim (P.hac z);rw [P.hb z i] at H;omega
    refine ⟨markerPaddedCoeff (markerReadA w),?_,?_⟩
    · unfold SamplingPreparedCell.original
      rw [chainExtended_agrees (P.D z i) (P.hac z) 0 (Nat.zero_le _) (P.ht z)]
      rw [←hUP]
      exact marker_padded_expansion hB _ _ _ hSum
    · intro ξ hξ j
      have hMono:markerMonotone (P.D z i) (P.t z) e ξ:=
        actual_sampling_good_monotone (P.D z) (P.hac z) (P.ht z) hρ hρd ξ hξ i
      unfold SamplingPreparedCell.original
      rw [chainExtended_agrees (P.D z i) (P.hac z) 0 (Nat.zero_le _) (P.ht z),←hUP]
      exact (marker_padded_good _ _ _ ξ (samplingNearConstant m n (P.b i))
        (samplingNearConstant_pos _ _ _).le (hGood ξ hMono) j).trans
        (mul_le_mul_of_nonneg_right (samplingNearConstant_le m n s E P.b Q i) (abs_nonneg _))
  choose q hq hGood using H
  exact ⟨q,hq,fun ξ hξ i j=>hGood i ξ hξ j⟩

/-- All far graph rosters for the fixed prepared chains, chosen
jointly before any sample. A far comparison uses a tuple of their
genuine single-valued graphs, and its coefficients are independent
of the tested frequency. -/
theorem actual_prepared_far_branches {m n s E:ℕ}{α:Type*}(P:SamplingPreparedCell m n s E α)
    (Q:ℕ[X])(hQ:P.K≤((Q.eval E:ℕ):ℝ)):
    ∃L:∀i:Fin s,Finset (SAExpr (FarWitnessDim m n (P.b i))),
      (∀i,(L i).card≤(cadFarMarkerJointBudgetPoly m n (P.b i)).eval E∧
        ∀B∈L i,cadVectorFiberGraph (n:=m+2) (m:=Fintype.card (FarWitnessSlots n (P.b i))) B∧
          B.size≤(cadFarMarkerJointBudgetPoly m n (P.b i)).eval E∧B.degree≤(cadFarMarkerJointBudgetPoly m n (P.b i)).eval E)∧
      ∀z:α,∀e:ℝ,markerDistance (P.a z) (P.c z) (P.t z)/(20*P.K)< |e-P.t z| →
        0< |e-P.t z| → |e-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z)→
          ∃G:∀i:Fin s,↥(L i),∃w:∀i:Fin s,FarWitnessSlots n (P.b i)→ℝ,
          ∃q:Fin s→Fin n→ℝ,
            (∀i,(G i).val.holds (concatAmbient (cadTuplePoint (P.y z) ![P.a z,P.c z]) (namedPoint (w i))))∧
            (∀i,P.original z i=∑j:Fin n,q i j • markerPaddedVector (farBasisRead (w i) (Fin.last (P.b i))) j)∧
            ∀ξ:Ambient n,ξ∉actualFiberMarkBad (P.D z) (P.t z) |e-P.t z|→∀i j,
              |q i j*⟪ξ,markerPaddedVector (farBasisRead (w i) (Fin.last (P.b i))) j⟫_ℝ|≤
                samplingAnalyticBudget m n s P.b Q E*|⟪ξ,P.original z i⟫_ℝ|:=by
  have H:∀i:Fin s,∃L:Finset (SAExpr (FarWitnessDim m n (P.b i))),
      L.card≤(cadFarMarkerJointBudgetPoly m n (P.b i)).eval E∧
      (∀B∈L,cadVectorFiberGraph (n:=m+2) (m:=Fintype.card (FarWitnessSlots n (P.b i))) B∧
        B.size≤(cadFarMarkerJointBudgetPoly m n (P.b i)).eval E∧B.degree≤(cadFarMarkerJointBudgetPoly m n (P.b i)).eval E)∧
      ∀z:α,∀e:ℝ,markerDistance (P.a z) (P.c z) (P.t z)/(20*P.K)< |e-P.t z| →
        0< |e-P.t z| → |e-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z)→
          ∃G∈L,∃w:FarWitnessSlots n (P.b i)→ℝ,∃q:Fin n→ℝ,
            G.holds (concatAmbient (cadTuplePoint (P.y z) ![P.a z,P.c z]) (namedPoint w))∧
            P.original z i=∑j:Fin n,q j • markerPaddedVector (farBasisRead w (Fin.last (P.b i))) j∧
            ∀ξ:Ambient n,ξ∉actualFiberMarkBad (P.D z) (P.t z) |e-P.t z|→∀j,
              |q j*⟪ξ,markerPaddedVector (farBasisRead w (Fin.last (P.b i))) j⟫_ℝ|≤
                samplingAnalyticBudget m n s P.b Q E*|⟪ξ,P.original z i⟫_ℝ|:=by
    intro i
    have hFar:=(Classical.choose_spec (actual_far_marker_joint_uniform m n (P.b i))).2 (E:=E)
    obtain ⟨L,hLC,hLP,HL⟩:=hFar (P.V i) (P.S i) (P.X i) (P.A i) (P.hAS i) (P.hAD i) (P.hA i)
    refine ⟨L,hLC,hLP,?_⟩
    intro z e hfar hρ hDist
    obtain ⟨G,hG,w,hw,F,hFU,hGood⟩:=HL (P.y z) (P.hy z i) (P.D z i) (P.hac z) (P.hb z i)
      (by rw [P.hDom z i]) (P.hX z i) P.hK (P.dw z i) (P.hwDer z i) (P.hRel z i) (P.t z) (P.ht z)
    have hB:P.b i+1≤n:=by have H:=(P.D z i).length_lt_dim (P.hac z);rw [P.hb z i] at H;omega
    refine ⟨G,hG,w,markerPaddedCoeff (fun j=>F.A j (P.t z)),hw,?_,?_⟩
    · unfold SamplingPreparedCell.original
      rw [chainExtended_agrees (P.D z i) (P.hac z) 0 (Nat.zero_le _) (P.ht z),←hFU]
      exact marker_padded_expansion hB _ _ _ (F.expansion (P.t z) (P.ht z))
    · intro ξ hξ j
      have hMono:=actual_sampling_good_monotone (P.D z) (P.hac z) (P.ht z) hρ hDist ξ hξ i
      rw [←hFU]
      apply (marker_padded_good _ _ _ ξ _ (by
        unfold samplingAnalyticBudget;positivity [samplingAnalyticConstant_ge_one m n s P.b]) ?_ j)
      intro k
      have H:=hGood hfar ξ hMono k
      exact H.trans (mul_le_mul_of_nonneg_right (samplingFarConstant_le m n s E P.b Q i P.hK hQ) (abs_nonneg _))
  choose L hLC hLP hChoose using H
  refine ⟨L,fun i=>⟨hLC i,hLP i⟩,?_⟩
  intro z e hFar hρ hDist
  choose G hG w q hw hU hGood using fun i=>hChoose i z e hFar hρ hDist
  exact ⟨fun i=>⟨G i,hG i⟩,w,q,hw,hU,fun ξ hξ i j=>hGood i ξ hξ j⟩

end
end R604
