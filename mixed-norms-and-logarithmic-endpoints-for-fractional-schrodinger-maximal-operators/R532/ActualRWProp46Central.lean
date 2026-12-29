module
public import R532.ActualRWProp46Aligned

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 8000000

/-- Explicit actual central-scale receiver. The single numerical cap
is only a comparison of explicit powers and logarithms independent
of the configuration, to be established in the scale-asymptotic
receiver. Every geometric refinement and strong incidence estimate
is constructed above. -/
theorem rw_actual_prop46_central (e:ℕ)(he:0< e):
    ∃A Cstar:ℝ,1≤ A∧0< Cstar∧∀l H N:ℕ,H*(e*l)≤ N→
    ∀s t C K:ℝ,0≤ s→ s≤1→1≤ C→1≤ K→2≤ s+t→
    let M:= H*(e*l)
    let V:=2^(N-M)
    let δ:= rwScale 2 N
    let Δ:= rwScale 2 M
    ∀D:RWNiceData δ s 0 C,∀L:ℕ,1≤ L→ rwRefinementLoss D.R.card≤ L→
    (∀U:ℕ,0< U→Δ*U≤1→∀q:ℤ×ℤ,
      ((D.P.filter (fun p=> rwParent (V*U) p= q)).card:ℝ)≤ C*(Δ*U)^t*D.P.card)→
    rwLocalKatzTaoCount D.P δ Δ s K→
    (∀p∈D.P,rwBallDensity (rwTubeRow D.R p) δ s K)→
    8*A^(e*l+1)*C^2*(2:ℝ)^H*(L:ℝ)^(12*(e*l)+13)≤Δ^(-(1/(e:ℝ)))→
    let Q:=2*(8*(L:ℝ)^(4*(e*l)+5))*(L:ℝ)*(⌈1200*K^2*(N+1)*(L:ℝ)^(3*(e*l)+3)⌉₊:ℝ)
    let T:ℝ:=(D.R.image Prod.snd).card
    (D.P.card:ℝ)*D.M/Q≤ T ∨
      (D.M:ℝ)/(Q*δ^(1-2*(1/(e:ℝ))))≤ T ∨
      Real.sqrt D.P.card*D.M*Real.sqrt D.M/(Q*Real.sqrt (Cstar*Q*δ^(-5*(1/(e:ℝ)))))≤ T:= by
  obtain ⟨A,hA,HA⟩:= rw_actual_prop46_refinement
  obtain ⟨Cstar,hCstar,HS⟩:= rw_actual_lemma51_original_dyadic e he (show (1:ℝ)≤1 by norm_num)
  refine ⟨A,Cstar,hA,hCstar,?_⟩
  intro l H N hN s t C K hs0 hs1 hC hK hst M V δ Δ D L hL hLoss hLarge hLocal hTG hCap Q Tall
  have hScale:(V:ℝ)*δ=Δ:= rwScale_two_coarse_factor hN
  have hΔ:Δ= rwScale (2^H) (e*l):=(rwScale_pow_two H (e*l)).symm
  have hV:0< V:= by dsimp[V];positivity
  have hS:1≤(2:ℕ)^H:= by exact Nat.one_le_pow H 2 (by norm_num)
  have hLarge':∀U:ℕ,0< U→((V:ℝ)*δ)*U≤1→∀q:ℤ×ℤ,
      ((D.P.filter (fun p=> rwParent (V*U) p= q)).card:ℝ)≤ C*(((V:ℝ)*δ)*U)^t*D.P.card:= by
    simpa only [hScale] using hLarge
  have hLocal':rwLocalKatzTaoCount D.P δ ((V:ℝ)*δ) s K:= by rwa [hScale]
  obtain ⟨P,hP,R,hR,hRne,hPimg,hCount,hSep,hUniform,hLocalCap,hRich⟩:=
    HA N (2^H) (e*l) V hS hV s t C K hs0 hs1 hC hK hst (hScale.trans hΔ) D L hL hLoss hLarge' hLocal' hTG
  have hPne:P.Nonempty:= hPimg ▸ hRne.image _
  rw [hScale] at hSep
  let B:=⌈1200*K^2*(N+1)*(L:ℝ)^(3*(e*l)+3)⌉₊
  have hB:0< B:= Nat.ceil_pos.mpr (by positivity)
  have hLocalCap':∀t'∈R.image Prod.snd,∀q,(R.filter (fun x=> x.2= t'∧ rwParent V x.1= q)).card≤ B:= by
    intro u hu q
    have hBnd:1200*K^2*(N+1)*(L:ℝ)^(3*(e*l)+3)≤(B:ℝ):=Nat.le_ceil _
    have HH:((R.filter (fun x=>x.2=u∧rwParent V x.1=q)).card:ℝ)≤(B:ℝ):=(hLocalCap q u).trans hBnd
    exact_mod_cast HH
  obtain ⟨T,hT,a,ha,hAcount,hAupper,hIncCount⟩:= rwAssignedParents_rich_class V R hRne B hLocalCap'
  have hδ:0<δ:= rwScale_pos (by norm_num) N
  have hPP:0<(D.P.card:ℝ):= by exact_mod_cast Finset.card_pos.mpr D.P_nonempty
  have hMM:0<(D.M:ℝ):= by exact_mod_cast D.M_pos
  have haR:0<(a:ℝ):= by exact_mod_cast ha
  have hTr:0<(T.card:ℝ):= by
    by_contra h
    have hzero:(T.card:ℝ)=0:= le_antisymm (le_of_not_gt h) (Nat.cast_nonneg _)
    rw [hzero,mul_zero] at hIncCount
    exact (not_le_of_gt (show 0<(R.card:ℝ) by exact_mod_cast Finset.card_pos.mpr hRne)) hIncCount
  have hLr:0<(L:ℝ):= by exact_mod_cast Nat.zero_lt_of_lt hL
  have hQ:0< Q:= by dsimp[Q];change 0<2*(8*(L:ℝ)^(4*(e*l)+5))*(L:ℝ)*(B:ℝ);positivity
  have hTall:(T.card:ℝ)≤ Tall:= by change (T.card:ℝ)≤(D.R.image Prod.snd).card; exact_mod_cast Finset.card_le_card (hT.trans (Finset.image_subset_image hR))
  have hLower:(D.P.card:ℝ)*D.M≤ Q*(a:ℝ)*T.card:= by
    have hCount':(D.P.card:ℝ)*D.M≤8*(L:ℝ)^(4*(e*l)+5)*R.card:= by
      rw [←Nat.cast_mul,←rwNice_R_card D]
      exact_mod_cast hCount
    have hLog:Nat.log 2 R.card+1≤ L:=(Nat.succ_le_succ (Nat.log_mono_right (Finset.card_le_card hR))).trans
      ((rwRefinementLoss_ge_log D.R.card).trans hLoss)
    have H₀:= mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show (Nat.log 2 R.card:ℝ)+1≤ L by exact_mod_cast hLog) (by norm_num : (0:ℝ)≤2)) (Nat.cast_nonneg B)) (Nat.cast_nonneg a)
    have hInc':(R.card:ℝ)≤2*(L:ℝ)*B*a*T.card:= hIncCount.trans (mul_le_mul_of_nonneg_right H₀ (Nat.cast_nonneg _))
    exact hCount'.trans ((mul_le_mul_of_nonneg_left hInc' (by positivity)).trans_eq (by change _=2*(8*(L:ℝ)^(4*(e*l)+5))*L*B*a*T.card;ring))
  have hAlt:(a:ℝ)≤1 ∨ (a:ℝ)≤δ^(1-2*(1/(e:ℝ)))*D.P.card ∨
      (T.card:ℝ)≤ Cstar*(D.P.card:ℝ)^2/(a:ℝ)^3*δ^(-5*(1/(e:ℝ))):= by
    by_cases hA₁:(a:ℝ)≤1
    · exact Or.inl hA₁
    by_cases hA₂:(a:ℝ)≤δ^(1-2*(1/(e:ℝ)))*D.P.card
    · exact Or.inr (Or.inl hA₂)
    right;right
    let F:= rwAlignedStrongPoints e l H N he hN P hPne (fun p hp=> D.points_unit p (hP hp)) hSep hUniform
    have hSlope:∀u∈T,-1≤δ*u.1∧δ*((u.1:ℝ)+1)≤1:= fun u hu=> D.slope u ((Finset.image_subset_image hR) (hT hu))
    have hRichStrong:∀u∈T,∀j≤ e,1≤ j→(rwSemiTubeCount N ((rwSemiWellRoundedSchedule M e he).d j) F.P u:ℝ)≤
      Δ^(-(1/(e:ℝ)))*rwScale 2 ((rwSemiWellRoundedSchedule M e he).d j)*(rwSemiParents N ((rwSemiWellRoundedSchedule M e he).d j) F.P).card:= by
      intro u hu j hj _
      obtain ⟨hk,hVe,hWe⟩:= rwAligned_strong_scale (l:= l) (H:= H) he hN hj
      have HH:= hRich (l*(e-j)) hk u (hT hu)
      rw [hScale,hVe,hWe] at HH
      unfold rwSemiTubeCount rwSemiParents
      change _≤Δ^(-(1/(e:ℝ)))*rwScale 2 ((rwSemiWellRoundedSchedule M e he).d j)*_
      exact HH.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hCap) (rwScale_pos (by norm_num) _).le) (Nat.cast_nonneg _))
    have ha2:2≤(a:ℝ):= by exact_mod_cast (show 2≤ a by
      by_contra hn;exact hA₁ (by exact_mod_cast (show a≤1 by omega)))
    have hThresh:δ^(1-2*(1/(e:ℝ)))*rwWeightTotal F.P F.v<(a:ℝ)*1:= by
      change δ^(1-2*(1/(e:ℝ)))*rwWeightTotal P (fun _=>1)<(a:ℝ)*1
      rw [rwWeightTotal_one,mul_one]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hP)
        (Real.rpow_nonneg hδ.le _)) (lt_of_not_ge hA₂)
    have hRichCount:∀u∈T,(a:ℝ)≤(rwFourRichParents F.P F.v δ V 1 u).card:= by
      intro u hu
      have hSub:= rwAssignedParents_rich hδ V P R (fun x hx=>⟨hPimg ▸ Finset.mem_image_of_mem Prod.fst hx,(D.incidence x (hR hx)).2⟩) u
      exact_mod_cast ((hAcount u hu).trans (Finset.card_le_card hSub))
    have Hbound:= HS M N hN F T hSlope hRichStrong a 1 ha2 (by norm_num) hThresh hRichCount
    change (T.card:ℝ)≤ Cstar*(rwWeightTotal P (fun _=>1))^2/((a:ℝ)^3*(1:ℝ)^2)*δ^(-5*(1/(e:ℝ))) at Hbound
    rw [rwWeightTotal_one,one_pow,mul_one] at Hbound
    exact Hbound.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Finset.card_le_card hP) 2) hCstar.le) (by positivity)) (Real.rpow_nonneg hδ.le _))
  rcases rwProp46_three_alternatives hPP hMM haR hTr hQ hCstar hδ hLower hAlt with h|h|h
  · exact Or.inl (h.trans hTall)
  · exact Or.inr (Or.inl (h.trans hTall))
  · exact Or.inr (Or.inr (h.trans hTall))

end
end R532
