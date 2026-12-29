module
public import R532.ActualRWMultiProductEntropy
public import R532.ActualRWReferenceThinning
public import R532.OS29.RegularRatio

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- Exact local AD-regular incidence gain still to be supplied by the independent
OS23 asymmetric projection and regular-point theorem. The assumptions in this
interface are only original physical incidence, relative dyadic parent upper
counts, and actual retained cardinality. -/
def RWADLocalGain (s γ ε C₀ c:ℝ) (N₀:ℕ):Prop:=
  ∀n ≥ N₀,∀t A C:ℝ,s ≤ t → t ≤ 2-s → 1 ≤ A → A ≤ (delta n)^(-γ) →
    C+2 ≤ C₀ → ∀M:ℕ,0 < M → ∀D:NiceConfig n s A C M,
    (delta n)^(γ-t) ≤ (D.P.card:ℝ) → (D.P.card:ℝ) ≤ (delta n)^(-t) →
    R532.rwADRegularParent D.P n t ((delta n)^(-γ)) →
    c*(delta n)^(-(s+t)/2+ε) ≤ (D.U.card:ℝ)/M

/-- Both scale dictionaries really use the same physical mesh. -/
theorem rwMulti_rwScale_delta (n:ℕ):R532.rwScale 2 n=delta n:=by
  unfold R532.rwScale delta
  rw [zpow_neg,zpow_natCast]
  norm_num

/-- Transfer a true cardinality loss on the reference block into a small
power in the retained physical local configuration. -/
theorem rwMulti_block_card_loss {n:ℕ}{t γ B:ℝ}{P Q:Finset GridPoint}
    (hQ:Q⊆P)(hCard:(P.card:ℝ)=(delta n)^(-t))
    (hMass:(P.card:ℝ) ≤ B*Q.card)
    (hB:B ≤ (delta n)^(-γ)):
    (delta n)^(γ-t) ≤ (Q.card:ℝ) ∧ (Q.card:ℝ) ≤ (delta n)^(-t):=by
  have hd:=delta_pos n
  have hW:0 < (delta n)^(-γ):=Real.rpow_pos_of_pos hd _
  refine ⟨?_,?_⟩
  · have H:(delta n)^(-t) ≤ (delta n)^(-γ)*(Q.card:ℝ):=by
      rw [←hCard]
      exact hMass.trans (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))
    apply le_of_mul_le_mul_left _ hW
    calc
      _ = (delta n)^(-t):=by rw [←Real.rpow_add (delta_pos n)];congr 1;ring
      _ ≤ _:=H
  · rw [←hCard]
    exact_mod_cast Finset.card_le_card hQ

/-- A genuinely retained structured physical block gives the local gain:
AD branch uses the separately stated regular estimate, while the tent
branch uses the already proved semicell high-low theorem. -/
theorem rw_actual_structured_block_lower {T N c d n:ℕ}{s εb t A₀ γ ε C₀ c₁ c₂ B A' C':ℝ}
    {P:Finset GridPoint}(hP:P.Nonempty)(hT:0 < T)(hcd:c < d)(hd:d ≤ N)
    (hU:∀r ≤ N,R532.rwUniformAt P ((2^T)^(N-r)))
    {q:GridPoint}(hq:q∈R532.rwBranchNodes (2^T) N P c)
    (hn:n=T*(d-c))
    (ht:t=R532.rwBranchSlope (R532.rwBranchActualProfile (2^T) N P) c d)
    (hA₀:A₀=(1/((2^T:ℕ):ℝ))^(-εb*((d:ℝ)-c))*(2:ℝ)^(2*T))
    (hGood:R532.rwBranchGoodOn (R532.rwBranchActualProfile (2^T) N P) s (2-s) εb N ((c:ℝ),(d:ℝ)))
    (hs:0 ≤ s)(hs1:s ≤ 1)(hγ:0 ≤ γ)(hB:1 ≤ B)
    (hBδ:B ≤ (delta n)^(-γ))(hADδ:A₀^2 ≤ (delta n)^(-γ))
    (hSemiδ:A₀*B ≤ (delta n)^(-γ))(hAδ:A' ≤ (delta n)^(-γ))(hC:C'+2 ≤ C₀)
    {M:ℕ}(hM:0 < M)(E:NiceConfig n s A' C' M)
    (hSub:E.P⊆R532.rwBranchLocalNodes (2^T) N P c d q)
    (hMass:((R532.rwBranchLocalNodes (2^T) N P c d q).card:ℝ) ≤ B*E.P.card)
    (hAD:∀t A C:ℝ,s ≤ t→t ≤ 2-s→1 ≤ A→A ≤ (delta n)^(-γ)→C+2 ≤ C₀→
      ∀M:ℕ,0 < M→∀D:NiceConfig n s A C M,
      (delta n)^(γ-t) ≤ (D.P.card:ℝ)→(D.P.card:ℝ) ≤ (delta n)^(-t)→
      R532.rwADRegularParent D.P n t ((delta n)^(-γ))→
      c₁*(delta n)^(-(s+t)/2+ε) ≤ (D.U.card:ℝ)/M)
    (hSemi:∀t A C:ℝ,s ≤ t→t ≤ 2-s→1 ≤ A→A ≤ (delta n)^(-γ)→C+2 ≤ C₀→
      ∀M:ℕ,0 < M→∀D:NiceConfig n s A C M,
      (delta n)^(γ-t) ≤ (D.P.card:ℝ)→(D.P.card:ℝ) ≤ (delta n)^(-t)→
      (∀j ≤ n,∀q:GridPoint,((D.P.filter (fun p=> R532.rwParent (2^(n-j)) p=q)).card:ℝ) ≤ (delta n)^(-γ)*max ((R532.rwScale 2 j)^(2-s)*D.P.card) ((R532.rwScale 2 j/delta n)^s))→
      c₂*(delta n)^(-(s+t)/2+ε) ≤ (D.U.card:ℝ)/M):
    min c₁ c₂*(delta n)^(-(s+t)/2+ε) ≤ (E.U.card:ℝ)/M:=by
  have hW:1 ≤ (delta n)^(-γ):=Real.one_le_rpow_of_pos_of_le_one_of_nonpos (delta_pos n) (delta_le_one n) (by linarith)
  let E₀:=E.enlarge hAδ
  obtain ⟨hPos,hBox,hCard,ht0,ht1,hLoc⟩:=R532.rw_actual_branch_local_types hT hcd hd hP hU hq hs hs1 hGood
  rw [←ht,←hA₀,←hn,rwMulti_rwScale_delta] at hLoc
  rw [←ht,←hn,rwMulti_rwScale_delta] at hCard
  rw [←ht] at ht0 ht1
  obtain ⟨hLo,hUp⟩:=rwMulti_block_card_loss hSub hCard hMass hBδ
  rcases hLoc with hL|hS
  · have hR:=R532.rwADRegularParent_subset hSub hL.2.1
    have hR' : R532.rwADRegularParent E₀.P n t ((delta n)^(-γ)):=by
      intro j hj k hk hjk p
      exact (hR j hj k hk hjk p).trans (mul_le_mul_of_nonneg_right hADδ (Real.rpow_nonneg (by positivity [R532.rwScale_pos (by norm_num : 0 < 2) j,R532.rwScale_pos (by norm_num : 0 < 2) k]) _))
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (delta_pos n).le _)).trans
      (hAD t _ C' ht0 ht1 hW le_rfl hC M hM E₀ hLo hUp hR')
  · have hA₀p:0 ≤ A₀:=by rw [hA₀];positivity
    have hS':∀j ≤ n,∀p:GridPoint,((E₀.P.filter (fun p'=> R532.rwParent (2^(n-j)) p'=p)).card:ℝ) ≤ A₀*B*max ((R532.rwScale 2 j)^(2-s)*E₀.P.card) ((R532.rwScale 2 j/delta n)^s):=by
      have H:=rwMulti_semi_subset hA₀p hB hSub hMass (by rwa [rwMulti_rwScale_delta])
      change ∀j ≤ n,∀p:GridPoint,((E.P.filter (fun p'=>R532.rwParent (2^(n-j)) p'=p)).card:ℝ) ≤
        A₀*B*max ((R532.rwScale 2 j)^(2-s)*E.P.card) ((R532.rwScale 2 j/delta n)^s)
      simpa only [rwMulti_rwScale_delta] using H
    have hS'' : ∀j ≤ n,∀p:GridPoint,((E₀.P.filter (fun p'=> R532.rwParent (2^(n-j)) p'=p)).card:ℝ) ≤ (delta n)^(-γ)*max ((R532.rwScale 2 j)^(2-s)*E₀.P.card) ((R532.rwScale 2 j/delta n)^s):=by
      intro j hj p
      exact (hS' j hj p).trans (mul_le_mul_of_nonneg_right hSemiδ (le_trans (by positivity [R532.rwScale_pos (by norm_num : 0 < 2) j]) (le_max_left _ _)))
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (delta_pos n).le _)).trans
      (hSemi t _ C' ht0 ht1 hW le_rfl hC M hM E₀ hLo hUp hS'')

end
end R532.OS29
