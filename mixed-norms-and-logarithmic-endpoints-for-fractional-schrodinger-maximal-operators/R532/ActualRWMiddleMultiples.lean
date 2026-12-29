module
public import R532.ActualRWConditionalParameters

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 7000000

/-- Actual global RW middle-regime dyadic gain at multiples of a fixed
width. The width and input exponent are independent of fixed incidence
tolerance. The single precise remaining input is the OS23 local AD gain. -/
theorem rw_actual_nice_middle_multiples_of_AD {s t ε:ℝ}
    (hs:0 < s)(hst:s < t)(htu:t < 2-s)(hε:0 < ε)
    (hAD:∀u > 0,RWADInput s u):
    ∃a:ℝ,0 < a∧∃T:ℕ,0 < T∧∀C:ℝ,1 ≤ C→
      ∃c:ℝ,0 < c∧∃N₀:ℕ,∀N ≥ N₀,∀M:ℕ,0 < M→
        ∀D:NiceConfig (T*N) s ((delta (T*N))^(-a)) C M,
        pointNC (delta (T*N)) t ((delta (T*N))^(-a)) D.P→
        c*(delta (T*N))^(-(s+t)/2+ε) ≤ (D.U.card:ℝ)/M:=by
  let u:=min (ε/4) (s/4)
  have hu:0 < u:=lt_min (by positivity) (by positivity)
  have huε:4*u ≤ ε:=by have h:=min_le_left (ε/4) (s/4);linarith
  have hus:u ≤ s/2:=by have h:=min_le_right (ε/4) (s/4);linarith
  have hs1:s ≤ 1:=by linarith
  have ht:0 < t:=hs.trans hst
  have ht2:t < 2:=by linarith
  obtain ⟨γ₀,hγ₀,HAD⟩:=hAD u hu
  obtain ⟨e,he,heε⟩:=rwMulti_choose_semipower hu
  let γ:=min γ₀ ((1/(e:ℝ))^2)
  have he0:0 < (e:ℝ):=by exact_mod_cast (show 0 < e by omega)
  have hγ:0 < γ:=lt_min hγ₀ (by positivity)
  obtain ⟨εb,hεb,hεbγ,hεbLoss⟩:=rwMulti_choose_branch_error hγ hst htu hu
  obtain ⟨η,τ,hη,hηε,hτ,Nb,Hbranch⟩:=R532.rw_actual_uniform_branch_partition_small hs hst htu hεb
  let J:=⌈1/τ⌉₊
  let l:=2*J+1
  have hJ:1/τ ≤ (J:ℝ):=Nat.le_ceil _
  obtain ⟨ell,hell,hell1,hellLoss,hellRow,hellε⟩:=rwMulti_choose_global_loss hγ hτ hu l
  let a:=min (ell/4) (η^2/4)
  have ha:0 < a:=lt_min (by positivity) (by positivity)
  have haell:a ≤ ell:=by have h:=min_le_left (ell/4) (η^2/4);linarith
  have haη:2*a ≤ η^2/2:=by have h:=min_le_right (ell/4) (η^2/4);linarith
  obtain ⟨T,hT,hWeight⟩:=rwMulti_choose_uniform_width ha
  refine ⟨a,ha,T,hT,?_⟩
  intro C hC
  let C₀:=⌈C+4*l+2⌉₊
  have hC₀:C+4*l+2 ≤ (C₀:ℝ):=Nat.le_ceil _
  have hC₀p:0 < C₀:=by
    have H:0 < (C₀:ℝ):=(by positivity : 0 < C+4*l+2).trans_le hC₀
    exact_mod_cast H
  obtain ⟨c₁,hc₁,Na,hAD₀⟩:=HAD C₀ hC₀p
  have hAD':RWADLocalGain s γ u C₀ c₁ Na:=rwADLocalGain_shrink (min_le_left _ _) hAD₀
  obtain ⟨c₂,hc₂,Ns,hSemi⟩:=rw_actual_semi_local_gain hs.le hs1 (J:=C₀) he (min_le_right _ _) heε
  let Nlocal:=max Na Ns
  have hAD'':RWADLocalGain s γ u C₀ c₁ Nlocal:=by
    intro n hn;exact hAD' n ((le_max_left _ _).trans hn)
  have hSemi':RWSemiLocalGain s γ u C₀ c₂ Nlocal:=by
    intro n hn;exact hSemi n ((le_max_right _ _).trans hn)
  obtain ⟨Npoly,Hpoly⟩:=dyadic_poly_eventual hell (max 13 (3*(2*C+1))) (by positivity) 1
  obtain ⟨Nmass,Hmass⟩:=dyadic_poly_eventual (show 0 < η^2/2 by positivity) 113400 (by norm_num) 0
  let c:ℝ:=(min (min c₁ c₂) 1)^J
  have hc:0 < c:=pow_pos (lt_min (lt_min hc₁ hc₂) zero_lt_one) _
  let Nfloor:=⌈max (8/γ/τ) ((Nlocal:ℝ)/τ)⌉₊
  refine ⟨c,hc,max 1 (max Nb (max Nfloor (max Npoly Nmass))),?_⟩
  intro N hN M hM D hPnc
  let n:=T*N
  let K:=(delta n)^(-ell)
  let B:=((4/(t-s)+8/(2-s-t)+3)*εb^2)
  have hB:0 ≤ B:=by dsimp[B];positivity
  have hN0:0 < N:=by omega
  have hNn:N ≤ n:=Nat.le_mul_of_pos_left _ hT
  have hNb:Nb ≤ N:=by omega
  have hNpoly:Npoly ≤ n:=by omega
  have hNmass:Nmass ≤ n:=by omega
  have hNfloor:Nfloor ≤ N:=by omega
  have hBig:8/γ ≤ τ*N:=by
    have H:(8/γ)/τ ≤ (N:ℝ):=(le_max_left _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast hNfloor))
    have H':8/γ ≤ (N:ℝ)*τ:=(div_le_iff₀ hτ).1 H
    simpa only [mul_comm] using H'
  have hDepth:(Nlocal:ℝ) ≤ τ*N:=by
    have H:(Nlocal:ℝ)/τ ≤ (N:ℝ):=(le_max_right _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast hNfloor))
    have H':(Nlocal:ℝ) ≤ (N:ℝ)*τ:=(div_le_iff₀ hτ).1 H
    simpa only [mul_comm] using H'
  have hKpoly:=Hpoly n hNpoly
  have hKD:4 ≤ K:=by
    have H:13*((n:ℝ)+3)^1 ≤ K:=le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hKpoly
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hKN:(2*(6*(T*N))+1:ℝ) ≤ K:=by
    have H:13*((n:ℝ)+3)^1 ≤ K:=le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hKpoly
    dsimp[n] at H
    simp only [Nat.cast_mul,pow_one] at H
    linarith [show 0 ≤ (T:ℝ)*N by positivity]
  have hKR:3*(2*C+1) ≤ K:=by
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ 3*(2*C+1)) (by simp only [pow_one];linarith [Nat.cast_nonneg (α:=ℝ) n] : 1 ≤ ((n:ℝ)+3)^1)).trans
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hKpoly)
  have hMass:113400 ≤ (delta n)^(-η^2/2):=by simpa only [pow_zero,mul_one,neg_div] using Hmass n hNmass
  have hNCcost:113400*(delta n)^(-a)*(delta n)^(-a) ≤ (delta n)^(-η^2):=by
    calc
      _ ≤ (delta n)^(-η^2/2)*(delta n)^(-a)*(delta n)^(-a):=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMass (Real.rpow_nonneg (delta_pos n).le _)) (Real.rpow_nonneg (delta_pos n).le _)
      _=(delta n)^(-(η^2/2+2*a)):=by rw [←Real.rpow_add (delta_pos n),←Real.rpow_add (delta_pos n)];congr 1;ring
      _ ≤ _:=delta_loss_mono (by linarith : η^2/2+2*a ≤ η^2)
  have hMasscost:35 ≤ (delta n)^(-η^2):=(by norm_num : (35:ℝ) ≤ 113400).trans
    (hMass.trans (Real.rpow_le_rpow_of_exponent_ge (delta_pos n) (delta_le_one n) (by nlinarith)))
  have hA:1 ≤ (delta n)^(-a):=Real.one_le_rpow_of_pos_of_le_one_of_nonpos (delta_pos n) (delta_le_one n) (by linarith)
  obtain ⟨P,hP,hPpos,hPU,hPcard,hParent⟩:=rw_actual_uniform_reference ht ht2 hA ha hη hWeight hNCcost hMasscost D.P D.P_pos D.P_box hPnc
  have hBox:∀p∈P,0 ≤ p.1∧p.1 < ((2^T)^N:ℕ)∧0 ≤ p.2∧p.2 < ((2^T)^N:ℕ):=by
    intro p hp
    have H:=D.P_box p (hP hp)
    simpa [inBox,gridBase,pow_mul] using H
  have hCp:0 < (delta n)^(-η^2):=Real.rpow_pos_of_pos (delta_pos n) _
  have hCe:(delta n)^(-η^2) ≤ ((2^T:ℕ):ℝ)^(η^2*N):=by rw [rwMulti_reference_base_exp]
  obtain ⟨F,hF,hDisj,hLength,hEntropy⟩:=Hbranch N hNb T hT P hPpos hBox hPU _ hCp hCe hPcard hParent
  have hRowA:(delta n)^(-a) ≤ K:=delta_loss_mono haell
  let E:NiceConfig n s K C M:=(rwMultiRestrictNice D P hP hPpos).enlarge hRowA
  have hEP:E.P=P:=rfl
  have hEU:E.U=D.U:=rfl
  rw [←hEP] at hF hEntropy hPU
  have hEntropy' : t*N-η^2*N-2*B*N ≤ ∑p∈F,R532.rwBranchSlope (R532.rwBranchActualProfile (2^T) N E.P) p.1 p.2*((p.2:ℝ)-p.1):=by
    convert hEntropy using 1 <;> dsimp [B] <;> ring
  have hR:=rw_actual_uniform_ratio (t:=t) (η:=η) (b:=B) (εb:=εb) hs.le hs1 hu.le hus hγ hell.le hell1 hT hN0 hτ hB
    (le_refl l) hJ hBig hDepth hεbγ hellLoss hellRow (by linarith) hC₀ hc₁ hc₂ hKD hKN hKR hM E hPU F hF hDisj hLength hEntropy' hAD'' hSemi'
  rw [hEU] at hR
  have hηloss:η^2 ≤ εb^2:=pow_le_pow_left₀ hη.le hηε 2
  have hBη:2*B+η^2/2 ≤ u:=by dsimp [B];linarith
  have hExp:-(s+t)/2+u+2*B+η^2/2+ell*(7*l) ≤ -(s+t)/2+ε:=by linarith
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (delta_pos n) (delta_le_one n) hExp) hc.le).trans hR

end
end R532.OS29
