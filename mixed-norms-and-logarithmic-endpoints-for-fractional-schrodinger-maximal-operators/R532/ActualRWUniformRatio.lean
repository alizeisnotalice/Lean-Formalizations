module
public import R532.ActualRWSemiLocalGain

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 6500000

/-- Genuine total normalized ratio from the actual physical structured
partition and common refinement, with exact accumulated exponent.
The separate AD-local estimate is the only as-yet external mathematical
input, while local semi-well spacing is already proved. -/
theorem rw_actual_uniform_ratio {T N M J l N₀:ℕ}
    {s t γ ell ε εb τ b η C C₀ c₁ c₂:ℝ}
    (hs:0 ≤ s)(hs1:s ≤ 1)(hε:0 ≤ ε)(hεs:ε ≤ s/2)(hγ:0 < γ)(hell:0 ≤ ell)(hell1:ell ≤ 1)
    (hT:0 < T)(hN:0 < N)(hτ:0 < τ)(hb:0 ≤ b)
    (hLen:2*J+1 ≤ l)(hJ:1/τ ≤ (J:ℝ))
    (hBig:8/γ ≤ τ*N)(hDepth:(N₀:ℝ) ≤ τ*N)
    (hεb:εb ≤ γ/4)
    (hLoss:ell*((12^(l+1):ℕ):ℝ) ≤ γ*τ/4)(hRow:ell*((1+7*l:ℕ):ℝ) ≤ γ*τ/4)
    (hC:0 ≤ C)(hC₀:C+4*l+2 ≤ C₀)
    (hc₁:0 < c₁)(hc₂:0 < c₂)
    (hKD:4 ≤ (delta (T*N))^(-ell))
    (hKN:(2*(6*(T*N))+1:ℝ) ≤ (delta (T*N))^(-ell))
    (hKR:3*(2*C+1) ≤ (delta (T*N))^(-ell))
    (hM:0 < M)(D:NiceConfig (T*N) s ((delta (T*N))^(-ell)) C M)
    (hU:∀k ≤ N,R532.rwUniformAt D.P ((2^T)^(N-k)))
    (F:Finset (ℕ×ℕ))
    (hF:∀p∈F,p.1 < p.2∧p.2 ≤ N∧R532.rwBranchGoodOn
      (R532.rwBranchActualProfile (2^T) N D.P) s (2-s) εb N ((p.1:ℝ),(p.2:ℝ))∧τ*N ≤ (p.2:ℝ)-p.1)
    (hDisj:(↑F:Set (ℕ×ℕ)).PairwiseDisjoint (fun p=> Ioo (p.1:ℝ) (p.2:ℝ)))
    (hLength:(N:ℝ)-b*N ≤ ∑p∈F,((p.2:ℝ)-p.1))
    (hEntropy:t*N-η^2*N-2*b*N ≤ ∑p∈F,R532.rwBranchSlope (R532.rwBranchActualProfile (2^T) N D.P)
      p.1 p.2*((p.2:ℝ)-p.1))
    (hAD:RWADLocalGain s γ ε C₀ c₁ N₀)
    (hSemi:RWSemiLocalGain s γ ε C₀ c₂ N₀):
    (min (min c₁ c₂) 1)^J*(delta (T*N))^(-(s+t)/2+ε+2*b+η^2/2+ell*(7*l)) ≤ (D.U.card:ℝ)/M:=by
  let n:=T*N
  let K:=(delta n)^(-ell)
  have hKp:0 < K:=Real.rpow_pos_of_pos (delta_pos n) _
  have hK1:1 ≤ K:=by linarith
  let v:=fun p:ℕ×ℕ=> R532.rwBranchSlope (R532.rwBranchActualProfile (2^T) N D.P) p.1 p.2
  have hF' : ∀p∈F,p.1 < p.2∧p.2 ≤ N:=fun p hp=> ⟨(hF p hp).1,(hF p hp).2.1⟩
  have hFcount:(F.card:ℝ) ≤ 1/τ:=rwMulti_interval_count hN hτ
    (fun p hp=> ⟨(hF p hp).1.le,(hF p hp).2.1,(hF p hp).2.2.2⟩) hDisj
  have hFcard:F.card ≤ J:=by exact_mod_cast hFcount.trans hJ
  obtain ⟨L₀,I,hTotal,hLlen,hInj,hI⟩:=rwMulti_actual_interval_index hF' hDisj
  have hLlen':L₀.length ≤ l:=hLlen.trans (by omega)
  let L:=L₀.map (T*·)
  have hLTotal:rwMultiTotal L=n:=by dsimp[L,n];rw [rwMulti_scale_total,hTotal]
  let D₀:=D.restrictUsed.castDepth hLTotal.symm
  have hDP:D₀.P=D.P:=by dsimp only [D₀]; rw [NiceConfig.castDepth_P];rfl
  have hDU:D₀.U=D.used:=by dsimp only [D₀]; rw [NiceConfig.castDepth_U];rfl
  have hPcard:D₀.P.card ≤ 2^(6*n):=by
    rw [hDP]
    exact (gridBox_card n D.P D.P_box).trans (by rw [←pow_mul];apply pow_le_pow_right₀ (by decide);omega)
  have hMbound:(M:ℝ) ≤ (2:ℝ)^(2*n):=by
    have h:=nice_row_absolute hC D
    have hK2:K ≤ (2:ℝ)^n:=delta_inv_pow_le_base n hell1
    calc
      _ ≤ 3*(2*C+1)/delta n:=h
      _ ≤ (2:ℝ)^n/delta n:=div_le_div_of_nonneg_right (hKR.trans hK2) (delta_pos n).le
      _=_:=by rw [div_eq_mul_inv,←Real.rpow_neg_one,delta_inv_base,←pow_add]; congr 1;omega
  have hUcard:D₀.U.card ≤ 2^(6*n):=by
    rw [hDU]
    have hMnat:M ≤ 2^(2*n):=by exact_mod_cast hMbound
    apply (nice_used_card D).trans
    calc
      _ ≤ (2^n:ℕ)^2*2^(2*n):=Nat.mul_le_mul_left _ hMnat
      _=2^(4*n):=by rw [←pow_mul,←pow_add];congr 1;omega
      _ ≤ _:=pow_le_pow_right₀ (by decide) (by omega)
  have hBox₀:∀p∈D.P,inBox (rwMultiTotal L) p:=by rw [hLTotal];exact D.P_box
  have hUK:∀j ≤ L.length,rwMultiUniform D.P (rwMultiSuffix L j):=
    rwMulti_scaled_reference_uniform hTotal D.P hU
  have hKJ:(2*(6*n:ℕ)+1:ℝ) ≤ K:=by exact_mod_cast hKN
  obtain ⟨W⟩:=rw_actual_prop67_uniform L (6*n) hs hs1 hKD hKJ hK1 hC (by norm_num : (1:ℝ) ≤ 1)
    hM D₀ hPcard hUcard D.P (by rw [hDP]) hBox₀ (by rw [hDP];simp) hUK
  have hCosts:∀p∈F,
      K^(12^(l+1)) ≤ (delta (T*(p.2-p.1)))^(-γ) ∧
      ((1/((2^T:ℕ):ℝ))^(-εb*((p.2:ℝ)-p.1))*(2:ℝ)^(2*T))^2 ≤ (delta (T*(p.2-p.1)))^(-γ) ∧
      ((1/((2^T:ℕ):ℝ))^(-εb*((p.2:ℝ)-p.1))*(2:ℝ)^(2*T))*K^(12^(l+1)) ≤ (delta (T*(p.2-p.1)))^(-γ) ∧
      K^(1+7*l) ≤ (delta (T*(p.2-p.1)))^(-γ):=by
    intro p hp
    exact rwMulti_actual_structured_costs hγ hell hT (hF p hp).1.le (hF p hp).2.2.2 hBig hεb hLoss hRow
  have hLocalN:∀p∈F,N₀ ≤ T*(p.2-p.1):=by
    intro p hp
    have H:(N₀:ℝ) ≤ ((p.2-p.1:ℕ):ℝ):=by rw [Nat.cast_sub (hF p hp).1.le];exact hDepth.trans (hF p hp).2.2.2
    exact (by exact_mod_cast H : N₀ ≤ p.2-p.1).trans (by exact Nat.le_mul_of_pos_left _ hT)
  have hR:=rw_actual_structured_ratios (t:=t) hs hs1 hγ.le hKD hT D.P_pos hU F
    (fun p hp=> ⟨(hF p hp).1,(hF p hp).2.1,(hF p hp).2.2.1⟩)
    L₀ I hLlen' hI D₀ W (by rw [hDP]) hC₀
    (fun p hp=> (hCosts p hp).1) (fun p hp=> (hCosts p hp).2.1)
    (fun p hp=> (hCosts p hp).2.2.1) (fun p hp=> (hCosts p hp).2.2.2)
    (fun p hp n hn=> hAD n ((hLocalN p hp).trans hn))
    (fun p hp=> hSemi _ (hLocalN p hp))
  let c:=min (min c₁ c₂) 1
  have hc:0 < c:=lt_min (lt_min hc₁ hc₂) zero_lt_one
  have hc1:c ≤ 1:=min_le_right _ _
  have hI':∀p∈F,I p < L.length:=by simpa [L] using fun p hp=> (hI p hp).1
  have hR':∀p∈F,c*(delta (T*(p.2-p.1)))^(-(s+v p)/2+ε) ≤ W.ratio (I p):=by
    intro p hp
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (delta_pos _).le _)).trans (hR p hp)
  have hProd:=rwMulti_ratio_product v I W.ratio (fun p hp=> (hF p hp).1.le) hI' hInj hFcard W.ratio_one hc hc1 hs hs1 hε hεs hb hLength hEntropy hR'
  have hUpper:=hProd.trans W.product
  change c^J*(delta n)^(-(s+t)/2+ε+2*b+η^2/2) ≤ K^(7*L.length)*((D₀.U.card:ℝ)/M) at hUpper
  have hU':(D₀.U.card:ℝ)/M ≤ (D.U.card:ℝ)/M:=by
    rw [hDU]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card D.used_subset) (Nat.cast_nonneg _)
  have hL':L.length ≤ l:=by simpa[L] using hLlen'
  have hH:=hUpper.trans (mul_le_mul (pow_le_pow_right₀ hK1 (Nat.mul_le_mul_left 7 hL')) hU'
    (by positivity) (pow_nonneg hKp.le _))
  have hKK:K^(7*l)=(delta n)^(-ell*(7*l:ℕ)):=by
    dsimp[K];rw [delta_rpow_nat_pow]
  rw [hKK] at hH
  have he:(delta n)^(-ell*(7*l:ℕ))*(c^J*(delta n)^(-(s+t)/2+ε+2*b+η^2/2+ell*(7*l)))=
      c^J*(delta n)^(-(s+t)/2+ε+2*b+η^2/2):=by
    rw [←mul_assoc,mul_comm ((delta n)^(-ell*(7*l:ℕ))) (c^J),mul_assoc,←Real.rpow_add (delta_pos n)]
    congr 1
    congr 1
    push_cast
    ring
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos (delta_pos n) (-ell*(7*l:ℕ)))
  change (delta n)^(-ell*(7*l:ℕ))*(c^J*(delta n)^(-(s+t)/2+ε+2*b+η^2/2+ell*(7*l))) ≤ _
  rw [he]
  exact hH

end
end R532.OS29
