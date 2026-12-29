module
public import R532.ActualWWPositiveKatzTao

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 4500000

/-- Real positive-s Katz–Tao version of the RW estimate, as required
by WW Lemma 3.7. The only unsupplied external mathematical input is the
separate RW genuine AD-local result (through RWFurstenbergUniform).
In particular the absolute-to-relative filling is proved, not assumed. -/
theorem ww_actual_positive_KT_of_RW {s₀ ε:ℝ}(hs₀:0 < s₀)(hs₁:s₀  ≤  1)(hε:0 < ε)
    (H:RWFurstenbergUniform s₀ (ε/4)):
    ∃η c:ℝ,0 < η ∧ 0 < c ∧ ∃N₀:ℕ,∀n ≥ N₀,∀s t K C:ℝ,s₀  ≤  s → s ≤ 1 → 0 ≤ t → t ≤ 2 → 
      1 ≤ K → K ≤ (delta n)^(-η) → 1 ≤ C → C ≤ (delta n)^(-η) → 
      ∀P:Finset GridPoint,P.Nonempty → P⊆wwGridBlock (2^n) 0 → 
      (∀j ≤ n,∀q:GridPoint,((P∩wwGridBlock (2^(n-j)) q).card:ℝ) ≤ K*((((2:ℕ)^(n-j):ℕ):ℝ)^t)) → 
      ∀R:Finset (GridPoint×TubeLabel),∀M:ℕ,0 < M → 
      (∀x∈R,x.1∈P ∧ rwIncident (delta n) x.1 x.2) → 
      (∀u∈R.image Prod.snd,-1 ≤ delta n*u.1 ∧ delta n*((u.1:ℝ)+1) ≤ 1) → 
      (∀p∈P,(rwTubeRow R p).card=M) → 
      (∀p∈P,rwBallDensity (rwTubeRow R p) (delta n) s C) → 
      c*(delta n)^(t-rwFurstenbergExponent s t+ε)*(M:ℝ)*P.card ≤ (R.image Prod.snd).card:=by
  obtain ⟨a,c,ha,hc,N,H⟩:=H
  let η:=min (a/2) (ε/2)
  have hη:0 < η:=lt_min (by positivity) (by positivity)
  have hηa:η ≤ a/2:=min_le_left _ _
  have hηε:η ≤ ε/2:=min_le_right _ _
  obtain ⟨N',hPoly⟩:=dyadic_poly_eventual (show 0<a/2 by positivity) 16000 (by norm_num) 1
  refine ⟨η,c/(121*98),hη,by positivity,max 1 (max N N'),?_⟩
  intro n hn s t K C hs hs1 ht ht2 hK hKη hC hCη P hP hBox hKT R M hM hInc hSlope hDeg hNC
  let δ:=delta n
  let d:=delta (n+1)
  have hδ:0 < δ:=delta_pos n
  have hδ1:δ ≤ 1:=delta_le_one n
  have hn1:1 ≤ n:=(le_max_left _ _).trans hn
  have hδ2:δ ≤ 1/2:=by
    dsimp[δ]
    rw [delta,show (1/2:ℝ)=(2:ℝ)^(-1:ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (by omega)
  have hd:0 < d:=delta_pos (n+1)
  have hd1:d ≤ 1:=delta_le_one (n+1)
  have hHalf:d=δ/2:=wwDelta_succ_half n
  have hK0:0  ≤  K:=zero_le_one.trans hK
  obtain ⟨U,R',hUN,hUB,hRI,hRS,hDeg',hPG',hTG',hSize⟩:=
    ww_actual_translate_configuration n (hs₀.le.trans hs) hs1 ht ht2 hK0 hC P hP hBox hKT R hM hInc hSlope hDeg hNC
  have hPoly':16000*((n:ℝ)+3) ≤ δ^(-a/2):=by
    simpa only [pow_one,neg_div] using hPoly n ((le_max_right N N').trans ((le_max_right _ _).trans hn))
  have hE:1 ≤ δ^(-η):=Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hGrow:16000*((n:ℝ)+3)*δ^(-η) ≤ d^(-a):=by
    calc
      _ ≤ δ^(-a/2)*δ^(-η):=mul_le_mul_of_nonneg_right hPoly' (Real.rpow_nonneg hδ.le _)
      _=δ^(-a/2+-η):=by rw [←Real.rpow_add hδ]
      _ ≤ δ^(-a):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      _ ≤ d^(-a):=Real.rpow_le_rpow_of_nonpos hd (by rw [hHalf];linarith) (by linarith)
  have hPoint:3200*((n:ℝ)+1+4*K) ≤ d^(-a):=by
    apply le_trans _ hGrow
    have h1:((n:ℝ)+1) ≤ ((n:ℝ)+1)*δ^(-η):=by
      simpa using mul_le_mul_of_nonneg_left hE (show 0 ≤ (n:ℝ)+1 by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr hE)]
  have hTube:588*C ≤ d^(-a):=by
    apply le_trans _ hGrow
    have hh:588 ≤ 16000*((n:ℝ)+3):=by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    exact (mul_le_mul_of_nonneg_left hCη (by norm_num)).trans (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hδ.le _))
  have hMono:∀V:Finset GridPoint,∀u A B:ℝ,A ≤ B → rwBallDensity V d u A → rwBallDensity V d u B:=by
    intro V u A B hAB hVol z r hr hr1
    exact (hVol z r hr hr1).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAB
      (Real.rpow_nonneg (hd.le.trans hr) _)) (Nat.cast_nonneg _))
  have H':=H (n+1) (by omega) s t hs hs1 ht ht2 U hUN R' (wwShiftDegree M) (wwShiftDegree_bounds hM).1
    hUB hRI hRS hDeg' (hMono U t _ _ hPoint hPG') (fun p hp=>hMono _ s _ _ hTube (hTG' p hp))
  have hPCard:(P.card:ℝ) ≤ K*δ^(-t):=by
    have h0:=hKT 0 (by omega) 0
    have hp:P∩wwGridBlock (2^n) 0=P:=Finset.inter_eq_left.mpr hBox
    rw [Nat.sub_zero,hp,Nat.cast_pow,Nat.cast_ofNat] at h0
    simpa only [δ,delta_rpow,←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),neg_neg,mul_comm t] using h0
  have hDpow:((2:ℝ)^n)^t=δ^(-t):=by dsimp[δ];rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),delta_rpow];congr 1;ring
  rw [hDpow] at hSize
  change c*d^(-rwFurstenbergExponent s t+ε/4)*(wwShiftDegree M:ℝ) ≤ _ at H'
  rw [hHalf] at H'
  have hBound:=H'.trans hSize
  have hm:0 ≤ rwFurstenbergExponent s t:=le_min ht (le_min (by linarith [hs₀.le]) (by norm_num))
  exact ww_actual_KT_scale_loss hδ hδ1 hδ2 hε hm hηε hc hK hKη
    (by exact_mod_cast Finset.card_pos.mpr hP) (by exact_mod_cast hM) (by exact_mod_cast (wwShiftDegree_bounds hM).1)
    (by exact_mod_cast (wwShiftDegree_bounds hM).2) (Nat.cast_nonneg _) hPCard hBound

end
end R532.OS29
