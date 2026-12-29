module
public import R532.ActualRWStructuredBlockLower
public import R532.ActualRWBranchAssemblySmall
public import R532.OS29.WeakRatio

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 6000000

/-- The exact chosen indices are injective, since the two physical suffix
depths determine both interval endpoints. -/
theorem rwMulti_actual_interval_index {N:ℕ}{F:Finset (ℕ×ℕ)}
    (hF:∀p∈F,p.1 < p.2∧p.2 ≤ N)
    (hD:(↑F:Set (ℕ×ℕ)).PairwiseDisjoint (fun p=> Ioo (p.1:ℝ) (p.2:ℝ))):
    ∃L:List ℕ,∃I:(ℕ×ℕ)→ℕ,rwMultiTotal L=N∧L.length ≤ 2*F.card+1∧
      Set.InjOn I F∧∀p∈F,I p < L.length∧rwMultiSuffix L (I p)=N-p.2∧
        rwMultiSuffix L (I p+1)=N-p.1∧rwMultiBlock L (I p)=p.2-p.1:=by
  obtain ⟨L,hL,hLen,H⟩:=rwMulti_interval_blocks F N hF hD
  let I:=fun p:ℕ×ℕ=> if hp:p∈F then (H p hp).choose else 0
  have hI:∀p∈F,I p < L.length∧rwMultiSuffix L (I p)=N-p.2∧
      rwMultiSuffix L (I p+1)=N-p.1∧rwMultiBlock L (I p)=p.2-p.1:=by
    intro p hp
    dsimp [I]
    rw [dif_pos hp]
    exact ⟨(H p hp).choose_spec.1,(H p hp).choose_spec.2⟩
  refine ⟨L,I,hL,hLen,?_,hI⟩
  intro p hp q hq he
  have h1:=hI p hp
  have h2:=hI q hq
  rw [he,h2.2.1,h2.2.2.1] at h1
  have hp0:=hF p hp
  have hq0:=hF q hq
  exact Prod.ext (by omega) (by omega)

/-- Actual local tolerance and retained reference loss are simultaneously
bounded by fixed powers of the global K parameter. -/
theorem rwMulti_fixed_local_costs {K:ℝ}{l j:ℕ}(hK:4 ≤ K)(hj:j ≤ l):
    rwMultiLoss K j 1 ≤ K^(12^(l+1)) ∧
    K*K^(7*j) ≤ K^(1+7*l):=by
  have hK1:1 ≤ K:=by linarith
  refine ⟨?_,?_⟩
  · have H:=rwMultiLoss_polynomial hK (by norm_num : (1:ℝ) ≤ 1) j
    rw [mul_one] at H
    exact H.trans (pow_le_pow_right₀ hK1 (pow_le_pow_right₀ (by norm_num : (1:ℕ) ≤ 12) (by omega)))
  · rw [←pow_succ']
    apply pow_le_pow_right₀ hK1
    omega

/-- Genuine local ratio from same selected reference and actual prop6.7
common refinement, without any new geometric assumptions. The explicit
local AD theorem is the separate OS23 input; semiwells branch is actual. -/
theorem rw_actual_structured_ratios {T N M l:ℕ}{s t εb γ ε C C₀ K c₁ c₂:ℝ}
    (hs:0 ≤ s)(hs1:s ≤ 1)(hγ:0 ≤ γ)(hK:4 ≤ K)(hT:0 < T)
    {P:Finset GridPoint}(hP:P.Nonempty)
    (hU:∀k ≤ N,R532.rwUniformAt P ((2^T)^(N-k)))
    (F:Finset (ℕ×ℕ))(hF:∀p∈F,p.1 < p.2∧p.2 ≤ N∧
      R532.rwBranchGoodOn (R532.rwBranchActualProfile (2^T) N P) s (2-s) εb N ((p.1:ℝ),(p.2:ℝ)))
    (L₀:List ℕ)(I:(ℕ×ℕ)→ℕ)(hLen:L₀.length ≤ l)
    (hI:∀p∈F,I p < L₀.length∧rwMultiSuffix L₀ (I p)=N-p.2∧
        rwMultiSuffix L₀ (I p+1)=N-p.1∧rwMultiBlock L₀ (I p)=p.2-p.1)
    (D:NiceConfig (rwMultiTotal (L₀.map (T*·))) s K C M)
    (W:RWMultiResult (K:=K) (B:=1) (L₀.map (T*·)) D P)
    (hDP:D.P⊆P)(hC:C+4*l+2 ≤ C₀)
    (hLoss:∀p∈F,K^(12^(l+1)) ≤ (delta (T*(p.2-p.1)))^(-γ))
    (hADLoss:∀p∈F,((1/((2^T:ℕ):ℝ))^(-εb*((p.2:ℝ)-p.1))*(2:ℝ)^(2*T))^2 ≤ (delta (T*(p.2-p.1)))^(-γ))
    (hSemiLoss:∀p∈F,((1/((2^T:ℕ):ℝ))^(-εb*((p.2:ℝ)-p.1))*(2:ℝ)^(2*T))*K^(12^(l+1)) ≤ (delta (T*(p.2-p.1)))^(-γ))
    (hRowLoss:∀p∈F,K^(1+7*l) ≤ (delta (T*(p.2-p.1)))^(-γ))
    (hAD:∀p∈F,RWADLocalGain s γ ε C₀ c₁ (T*(p.2-p.1)))
    (hSemi:∀p∈F,∀u A C':ℝ,s ≤ u→u ≤ 2-s→1 ≤ A→A ≤ (delta (T*(p.2-p.1)))^(-γ)→C'+2 ≤ C₀→
      ∀M':ℕ,0 < M'→∀E:NiceConfig (T*(p.2-p.1)) s A C' M',
      (delta (T*(p.2-p.1)))^(γ-u) ≤ (E.P.card:ℝ)→(E.P.card:ℝ) ≤ (delta (T*(p.2-p.1)))^(-u)→
      (∀j ≤ T*(p.2-p.1),∀q:GridPoint,
        ((E.P.filter (fun z=> R532.rwParent (2^(T*(p.2-p.1)-j)) z=q)).card:ℝ) ≤ (delta (T*(p.2-p.1)))^(-γ)*max ((R532.rwScale 2 j)^(2-s)*E.P.card)
          ((R532.rwScale 2 j/delta (T*(p.2-p.1)))^s))→
      c₂*(delta (T*(p.2-p.1)))^(-(s+u)/2+ε) ≤ (E.U.card:ℝ)/M'):
    ∀p∈F,min c₁ c₂*(delta (T*(p.2-p.1)))^(-(s+R532.rwBranchSlope
       (R532.rwBranchActualProfile (2^T) N P) p.1 p.2)/2+ε) ≤ W.ratio (I p):=by
  intro p hp
  let L:=L₀.map (T*·)
  let j:=I p
  let n:=T*(p.2-p.1)
  let a:ℝ:=(1/((2^T:ℕ):ℝ))^(-εb*((p.2:ℝ)-p.1))*(2:ℝ)^(2*T)
  let B:=rwMultiLoss K L.length 1
  have hj:j < L.length:=by simpa [L,j] using (hI p hp).1
  have hBound:=hF p hp
  have hJ:=hI p hp
  have hn:rwMultiBlock L j=n:=by dsimp [L,j,n];rw [rwMulti_scale_block,hJ.2.2.2]
  have hLlen:L.length ≤ l:=by simpa [L] using hLen
  have hCost:=rwMulti_fixed_local_costs hK hLlen
  have hB:1 ≤ B:=rwMultiLoss_ge_one hK (by norm_num) _
  have hBδ:B ≤ (delta n)^(-γ):=hCost.1.trans (hLoss p hp)
  obtain ⟨q,hq⟩:=rwMultiParent_nonempty W.pos L j
  have hqP:q∈R532.rwBranchNodes (2^T) N P p.1:=by
    rw [←rwMulti_parent_reference_eq (T:=T) (N:=N) (L:=L₀) (j:=j) hJ.2.2.1 P]
    exact rwMultiParent_mono (W.sub.trans hDP) L j hq
  have hLocalP:=rwMulti_block_reference_eq (T:=T) hBound.1.le hBound.2.1 hJ.2.1 hJ.2.2.2 P q
  have hMass:=W.local_data j hj q hq
  obtain ⟨hMass,M',hM',A',C',hA',hC',E,hEP,hER⟩:=hMass
  let E₀:=E.castDepth hn
  have hE₀:E₀.P=E.P:=NiceConfig.castDepth_P E hn
  have hE₀U:E₀.U=E.U:=NiceConfig.castDepth_U E hn
  have hSub:E₀.P⊆R532.rwBranchLocalNodes (2^T) N P p.1 p.2 q:=by
    rw [hE₀,hEP,←hLocalP]
    exact rwMultiLocal_mono (W.sub.trans hDP) L j q
  have hRef:((R532.rwBranchLocalNodes (2^T) N P p.1 p.2 q).card:ℝ) ≤ B*E₀.P.card:=by
    rwa [hE₀,hEP,←hLocalP]
  have hAδ:A' ≤ (delta n)^(-γ):=hA'.trans (hCost.2.trans (hRowLoss p hp))
  have hCδ:C'+2 ≤ C₀:=by
    have hLenR:(L.length:ℝ) ≤ l:=by exact_mod_cast hLlen
    linarith
  have hSem:a*B ≤ (delta n)^(-γ):=
    (mul_le_mul_of_nonneg_left hCost.1 (by dsimp[a];positivity)).trans (hSemiLoss p hp)
  have H:=rw_actual_structured_block_lower hP hT hBound.1 hBound.2.1 hU hqP
    (n:=n) (t:=_) (A₀:=a) (B:=B) (γ:=γ) (ε:=ε) (C₀:=C₀) (c₁:=c₁) (c₂:=c₂)
    rfl rfl rfl hBound.2.2 hs hs1 hγ hB hBδ (hADLoss p hp) hSem hAδ hCδ hM' E₀ hSub hRef
    (hAD p hp n le_rfl) (hSemi p hp)
  rw [hE₀U] at H
  exact H.trans hER

end
end R532.OS29
