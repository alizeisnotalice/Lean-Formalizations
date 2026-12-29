module
public import R532.DW24.ProductCount

@[expose] public section
namespace R532.OS29
open Set Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 7000000

/-- Actual low branch: every selected long contact interval is a real
uniform point block with genuine relative NC; exact multiscale
refinement and full RW local ratio close the product. -/
theorem actual_dw_low_case {T m J q M l C₀ N₀:ℕ}{s₀ s η κ r a₀ c K C ν:ℝ}
    (hT:0 < T)(hm:0 < m)(hJ:0 < J)(hq:q ≤ J)(hs₀:0 < s₀)(hs:s₀ ≤ s)(hs1:s ≤ 1)
    (hη:0 ≤ η)(hκ:0 < κ)(hr:0 < r)(hrSmall:4*r ≤ s/2)
    (hh:3/J ≤ r)(hηr:η^(1/4:ℝ) ≤ r)
    (hTop:dwThreshold J q ≤ 2-s+η^(1/4:ℝ)+3/J)
    (hTop2:2-s+η^(1/4:ℝ)+3/J ≤ 2)
    (hLow:0 ≤ C)(hK:4 ≤ K)(hKJ:(12*(T*m:ℕ):ℝ)+1 ≤ K)
    (hKpow:K ≤ (2:ℝ)^(T*m))(hRow:3*(2*C+1) ≤ K)
    (hGeom:25*((2:ℝ)^T)^2 ≤ K)(hM:0 < M)(hl:2*J+1 ≤ l)(hc:0 < c)(hc1:c ≤ 1)
    (hC:C+4*l+2 ≤ C₀)(hRW:DWNiceLocal s₀ r a₀ c C₀ N₀)
    (hScale:∀d:ℕ,κ*(m:ℝ) ≤ d → N₀ ≤ T*d ∧ K^(branchFixedLoss l) ≤ (delta (T*d))^(-a₀))
    (hBudget:K^(14*l) ≤ c^(2*J)*(delta (T*m))^(-ν+2*(4*r+2*(η/(3/J:ℝ)+Real.sqrt η+J*κ)+(3/J:ℝ)/2)))
    (D:NiceConfig (T*m) s K C M)
    (hU:∀j ≤ m,branchUniformAt D.P (T*j))
    (hCover:∀j ≤ m,(delta (T*j))^(-s)*(delta (T*m))^η ≤ ((branchNodes T m D.P j).card:ℝ))
    (hTail:(m:ℝ)-dwBinStart J m (dwProfile T m D.P) q ≤ Real.sqrt η*m):
    (D.P.card:ℝ) ≤ (delta (T*m))^(s-ν)*((D.U.card:ℝ)/M)^2:=by
  let P:=D.P
  let f:=dwProfile T m P
  let G:=dwGoodBins J m q f s κ
  let a:=dwBinStart J m f
  let b:=fun i=>a (i+1)
  let v:=dwThreshold J
  let loss:=η/(3/J:ℝ)+Real.sqrt η+J*κ
  let n:=T*m
  have hK1:1 ≤ K:=by linarith
  have hK0:0 < K:=by linarith
  have hP:P.Nonempty:=D.P_pos
  have hBox:∀p∈P,inBox n p:=D.P_box
  have hF0:f 0=0:=dwProfile_zero hP hBox
  have hFmono:∀j ≤ m,f 0 ≤ f j:=fun j hj=>by linarith only [(dwProfile_increment hT (Nat.zero_le j) hj hP).1]
  have hFlip:∀i ≤ m,∀j ≤ m,i ≤ j → f j-f i ≤ 2*((j:ℝ)-i):=fun i hi j hj hij=>(dwProfile_increment hT hij hj hP).2
  have hFlower:=dwProfile_cover_lower hT hP hCover
  obtain ⟨hInt,hLong,hLength,hEntropy⟩:=dw_good_bins_energy hJ hm hq hη hκ hF0 hFmono hFlip hFlower hTail
  have hGsub:G ⊆ Finset.range J:=Finset.filter_subset _ _
  have hGCard:G.card ≤ J:=(Finset.card_le_card hGsub).trans_eq (Finset.card_range J)
  obtain ⟨S⟩:=actual_branch_schedule a b G m hInt (fun i hi j hj hne=>dwBin_disjoint J m f hne)
  have hLen:S.L.length ≤ l:=S.length.trans (by omega)
  let L:=S.L.map (T*·)
  have hLEq:rwMultiTotal L=n:=by dsimp [L,n];rw [rwMultiTotal_eq_sum,list_weight_sum,S.total]
  let D₀:=D.restrictUsed.castDepth hLEq.symm
  have hDP:D₀.P=P:=by dsimp only [D₀,P];rw [NiceConfig.castDepth_P];rfl
  have hDU:D₀.U=D.used:=by dsimp only [D₀];rw [NiceConfig.castDepth_U];rfl
  have hPCard:D₀.P.card ≤ 2^(6*n):=by
    rw [hDP]
    exact (gridBox_card n P hBox).trans (by rw [←pow_mul];exact pow_le_pow_right₀ (by decide) (by omega))
  have hMbound:(M:ℝ) ≤ (2:ℝ)^(2*n):=by
    calc
      _ ≤ 3*(2*C+1)/delta n:=nice_row_absolute hLow D
      _ ≤ (2:ℝ)^n/delta n:=div_le_div_of_nonneg_right (hRow.trans hKpow) (delta_pos _).le
      _=_:=by rw [div_eq_mul_inv,←Real.rpow_neg_one,delta_inv_base,←pow_add];congr 1;omega
  have hUCard:D₀.U.card ≤ 2^(6*n):=by
    rw [hDU]
    have hMnat:M ≤ 2^(2*n):=by exact_mod_cast hMbound
    apply (nice_used_card D).trans
    calc
      _ ≤ (2^n:ℕ)^2*2^(2*n):=Nat.mul_le_mul_left _ hMnat
      _=2^(4*n):=by rw [←pow_mul,←pow_add];congr 1;omega
      _ ≤ _:=pow_le_pow_right₀ (by decide) (by omega)
  have hBox₀:∀p∈P,inBox (rwMultiTotal L) p:=by rw [hLEq];exact hBox
  obtain ⟨W⟩:=rw_actual_prop67_uniform L (6*n) (hs₀.le.trans hs) hs1 hK
    (by dsimp [n];push_cast at *;linarith only [hKJ]) hK1 hLow (by norm_num : 1 ≤ (1:ℝ)) hM D₀ hPCard hUCard P
    (by rw [hDP]) hBox₀ (by rw [hDP];simp) (dw_schedule_uniform S T P hU)
  have hV (i:ℕ)(hi:i∈G):0 ≤ v i ∧ v i ≤ 2:=by
    have hh:=Finset.mem_filter.mp hi
    have hIq:i < q:=hh.2.1
    refine ⟨by dsimp [v,dwThreshold];positivity,?_⟩
    exact (dwThreshold_mono J hIq.le).trans (hTop.trans hTop2)
  have hLoc (i:ℕ)(hi:i∈G):∀j,a i ≤ j → j ≤ b i → v i*((j:ℝ)-a i) ≤ f j-f (a i):=by
    exact (dwContact_interval (m:=m) (f:=f) (dwThreshold_mono J (show i ≤ i+1 by omega))).2.2.1
  have hVbound (i:ℕ)(hi:i∈G):(s+v i)/2-4*r ≤ min (v i) (min ((s+v i)/2) 1)-r:=by
    have hhG:=Finset.mem_filter.mp hi
    have hLowV:s-2*(3/J:ℝ) ≤ v i:=hhG.2.2.1
    have hUpV:v i ≤ 2-s+η^(1/4:ℝ)+3/J:=(dwThreshold_mono J hhG.2.1.le).trans hTop
    apply (le_sub_iff_add_le).mpr
    apply le_min
    · linarith only [hLowV,hh,hr]
    · apply le_min  <;> linarith only [hUpV,hηr,hh,hr]
  have hScale' (i:ℕ)(hi:i∈G):N₀ ≤ T*(b i-a i) ∧ K^(branchFixedLoss l) ≤ (delta (T*(b i-a i)))^(-a₀):=by
    have hh:=hLong i hi
    change κ*(m:ℝ) ≤ (b i:ℝ)-a i at hh
    exact hScale (b i-a i) (by rwa [Nat.cast_sub (hInt i hi).1.le])
  have hRatio:=actual_dw_local_ratios hT hs₀ hs hs1 hK hM hP hU S hLen hInt v hV hLoc hc hRW hVbound
    (fun i hi=>(hScale' i hi).1) hGeom (fun i hi=>(hScale' i hi).2) hC D₀ hDP W
  have hRpos:0 ≤ (D₀.U.card:ℝ)/M:=div_nonneg (by positivity) (by positivity)
  have hCount:=dw_ratio_product_count (T:=T) (m:=m) (s:=s) (ε:=4*r) (h:=3/J) (loss:=loss) (c:=c) (K:=K)
    (R:=(D₀.U.card:ℝ)/M) (ν:=ν) hT (hs₀.le.trans hs) hs1 (by positivity) hrSmall (by dsimp [loss];positivity)
    hc hc1 hK1 hRpos hP S hGCard hLen (fun i hi=>(hInt i hi).1.le) v W.ratio
    (by simpa [L] using W.ratio_one) (by simpa [L] using W.product) hRatio hLength hEntropy hBudget
  have hUsed:D.used ⊆ D.U:=by intro x hx;obtain ⟨p,hp,hx⟩:=Finset.mem_biUnion.mp hx;exact D.row_sub p hp hx
  rw [hDU] at hCount
  change _ ≤ _
  exact hCount.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (by positivity) (by positivity))
    (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hUsed) (by positivity)) _) (Real.rpow_nonneg (delta_pos _).le _))

end
end R532.OS29
