module
public import R532.ActualCFJLZFirstHeavy

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem betaTreeCap_pos (T:BetaFrequencyTree)(β:ℝ){Λ:ℝ}(hΛ:0<Λ)(r:ℕ):
    0<betaTreeCap T β Λ r:=mul_pos hΛ (Real.rpow_pos_of_pos (T.scale_pos r) _)

theorem firstHeavy_count_relative {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)
    (e:ι→X→ℝ)(β Λ κ:ℝ)(hΛ:0<Λ)(hκ:0≤κ)(he:∀i∈S,∀z,0≤e i z)(z:X)
    (r:ℕ)(J:FrequencyNode)(hJ:T.validNode J)(hr:r≤J.1):
    (((firstHeavyNodes T S leaf e β Λ (T.H^(-κ)) z).filter
        (fun I=>I.1=r∧T.ancestor I J)).card:ℝ)≤T.H^κ*(T.scale r/T.scale J.1)^β:=by
  have hH:1≤T.H:=by rw [←T.scale_zero];exact T.scale_one_le _
  have hθ:T.H^(-κ)≤1:=Real.rpow_le_one_of_one_le_of_nonpos hH (by linarith)
  have hraw:=firstHeavy_weight_count_raw T S leaf e β Λ (T.H^(-κ)) hΛ.le hθ he z r J hJ hr
  have hw:betaTreeWeight T S leaf e β Λ J.1 J.2 z≤betaTreeCap T β Λ J.1:=by rw [betaTreeWeight_min];exact min_le_right _ _
  have hp:0<T.H^(-κ)*betaTreeCap T β Λ r:=mul_pos (Real.rpow_pos_of_pos T.H_pos _) (betaTreeCap_pos T β hΛ r)
  have heq: (T.H^κ*(T.scale r/T.scale J.1)^β)*(T.H^(-κ)*betaTreeCap T β Λ r)=
      betaTreeCap T β Λ J.1:=by
    unfold betaTreeCap
    rw [Real.div_rpow (T.scale_pos r).le (T.scale_pos J.1).le,Real.rpow_neg T.H_pos.le,Real.rpow_neg (T.scale_pos r).le,Real.rpow_neg (T.scale_pos J.1).le]
    field_simp [(Real.rpow_pos_of_pos T.H_pos κ).ne',(Real.rpow_pos_of_pos (T.scale_pos r) β).ne',
      (Real.rpow_pos_of_pos (T.scale_pos J.1) β).ne']
  exact le_of_mul_le_mul_right ((hraw.trans hw).trans_eq heq.symm) hp

theorem firstHeavy_no_cap {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)
    (e:ι→X→ℝ)(β Λ θ:ℝ)(hΛ:0<Λ)(hθ:θ<1)(he:∀i∈S,∀z,0≤e i z)(z:X)
    (i:ι)(hi:i∈S)(hleaf:leaf i<T.Hnat)
    (hOut:∀I∈firstHeavyNodes T S leaf e β Λ θ z,leaf i∉T.block I.1 I.2):
    ∀r≤T.depth,betaTreeMass T S leaf e β Λ r (leaf i/T.branching^r) z<betaTreeCap T β Λ r:=by
  have hvalid:∀r≤T.depth,T.validNode (r,leaf i/T.branching^r):=by
    intro r hr
    apply T.ancestor_valid (I:=(0,leaf i))
    · exact ⟨Nat.zero_le _,by simpa [BetaFrequencyTree.nodeCount,BetaFrequencyTree.Hnat] using hleaf⟩
    · exact hr
    · simp [BetaFrequencyTree.ancestor]
  let F:Finset ℕ:=(Finset.range (T.depth+1)).filter (fun r=>
    betaTreeCap T β Λ r≤betaTreeMass T S leaf e β Λ r (leaf i/T.branching^r) z)
  intro r hr
  by_contra! hn
  have hF:F.Nonempty:=⟨r,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn⟩⟩
  let q:=F.max' hF
  have hq:=Finset.mem_filter.mp (Finset.max'_mem F hF)
  let I:FrequencyNode:=(q,leaf i/T.branching^q)
  have hqd:q≤T.depth:=by have:=Finset.mem_range.mp hq.1;omega
  have hI:I∈firstHeavyNodes T S leaf e β Λ θ z:=by
    apply Finset.mem_filter.mpr
    refine ⟨(T.nodes_mem_iff I).mpr (hvalid q hqd),?_,?_⟩
    · have H:θ*betaTreeCap T β Λ q<betaTreeCap T β Λ q:=by simpa using mul_lt_mul_of_pos_right hθ (betaTreeCap_pos T β hΛ q)
      exact H.trans_le hq.2
    · intro J hJ hne hA
      have hJ':= (T.nodes_mem_iff J).mp hJ
      have hlt:q<J.1:=by
        by_contra! H
        have heq:q=J.1:=le_antisymm hA.1 H
        have H2:=hA.2
        change (leaf i/T.branching^q)/T.branching^(J.1-q)=J.2 at H2
        rw [show J.1-q=0 by omega,pow_zero,Nat.div_one] at H2
        exact hne (Prod.ext heq H2)
      have hA':T.ancestor I (J.1,leaf i/T.branching^J.1):=T.leaf_ancestor _ _ (T.block_of_quotient _ _) hA.1
      have heq:J.2=leaf i/T.branching^J.1:=hA.2.symm.trans hA'.2
      rw [heq]
      by_contra! H
      have hm:J.1∈F:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have:=hJ'.1;omega),H⟩
      exact (not_le_of_gt hlt) (Finset.le_max' _ _ hm)
  exact hOut I hI (T.block_of_quotient _ _)

theorem firstHeavy_outside_final {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)
    (e:ι→X→ℝ)(β Λ θ:ℝ)(hΛ:0<Λ)(hθ:θ<1)(he:∀i∈S,∀z,0≤e i z)(z:X)
    (i:ι)(hi:i∈S)(hleaf:leaf i<T.Hnat)
    (hOut:∀I∈firstHeavyNodes T S leaf e β Λ θ z,leaf i∉T.block I.1 I.2):
    betaFinalMass T S leaf e β Λ i z=e i z:=by
  have hN:=firstHeavy_no_cap T S leaf e β Λ θ hΛ hθ he z i hi hleaf hOut
  unfold betaFinalMass
  rw [betaPathMass_uncapped_range T S leaf e β Λ hΛ.le he i hi z (Nat.zero_le T.depth)
    (fun s _ hs=>(hN s hs).le)]
  apply betaPathMass_uncapped_zero T S leaf e β Λ he i hi z
  simpa using (hN 0 (Nat.zero_le _)).le

end R532.CFJLZSelection
