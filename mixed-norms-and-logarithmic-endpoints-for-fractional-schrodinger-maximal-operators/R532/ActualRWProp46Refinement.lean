module
public import R532.ActualRWUniformCoarseFamilies
public import R532.ActualRWSemiWellProp46Algebra

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 8000000

theorem rwUniformLoss_le {R L n:ℕ}(hL:rwRefinementLoss R≤ L):
    (2*(Nat.log 2 R+1))^(n+2)≤ L^(n+2):= by
  apply Nat.pow_le_pow_left
  exact (Nat.le_self_pow (by norm_num : 5≠0) _).trans hL

theorem rwNice_restrict_card {δ s C:ℝ}(D:RWNiceData δ s 0 C)
    (P:Finset (ℤ×ℤ))(hP:P⊆D.P)(L:ℕ)
    (hLoss:D.R.card≤ L*(D.R.filter (fun x=> x.1∈P)).card):
    D.P.card≤ L*P.card:= rwPoint_subset_lower D P _ L hP (Finset.filter_subset _ _) (fun x hx=>(Finset.mem_filter.mp hx).2) hLoss

/-- Complete actual physical refinement in the central case of RW
Proposition 4.6. Both uniformizations are literal nested first-coordinate
fibers. The local pruning is measured against the original incidence
mass and the dyadic parity class preserves that actual mass. -/
theorem rw_actual_prop46_refinement:
    ∃A:ℝ,1≤ A∧∀N S n V:ℕ,1≤ S→0< V→
    ∀s t C K:ℝ,0≤ s→ s≤ 1→1≤ C→1≤ K→2≤ s+t→
    (V:ℝ)*rwScale 2 N= rwScale S n→
    ∀D:RWNiceData (rwScale 2 N) s 0 C,∀L:ℕ,1≤ L→ rwRefinementLoss D.R.card≤ L→
    (∀U:ℕ,0< U→((V:ℝ)*rwScale 2 N)*U≤1→∀q:ℤ×ℤ,
      ((D.P.filter (fun p=> rwParent (V*U) p= q)).card:ℝ)≤ C*(((V:ℝ)*rwScale 2 N)*U)^t*D.P.card)→
    rwLocalKatzTaoCount D.P (rwScale 2 N) ((V:ℝ)*rwScale 2 N) s K→
    (∀p∈D.P,rwBallDensity (rwTubeRow D.R p) (rwScale 2 N) s K)→
    ∃P⊆D.P,∃R⊆D.R,R.Nonempty∧ R.image Prod.fst= P∧
      D.R.card≤8*L^(4*n+5)*R.card∧
      rwCoarseSeparated P ((V:ℝ)*rwScale 2 N) V∧
      (∀k≤ n,rwUniformAt P (V*S^k))∧
      (∀q t',((R.filter (fun x=> x.2= t'∧ rwParent V x.1= q)).card:ℝ)≤
        1200*K^2*(N+1)*(L:ℝ)^(3*n+3))∧
      ∀k≤ n,∀t'∈R.image Prod.snd,
        (rwTubePointCount (P.image (rwParent (V*S^k))) ((S^k:ℕ)*((V:ℝ)*rwScale 2 N)) (rwParent (V*S^k) t'):ℝ)≤
          8*A^(n+1)*C^2*(S:ℝ)*(L:ℝ)^(12*n+13)*((S^k:ℕ)*((V:ℝ)*rwScale 2 N))*(P.image (rwParent (V*S^k))).card:= by
  obtain ⟨A,hA,HA⟩:= rw_actual_coarse_large_refinement
  refine ⟨A,hA,?_⟩
  intro N S n V hS hV s t C K hs0 hs1 hC hK hst hΔ D L hL hLoss hLarge hLocal hTG
  let δ:= rwScale 2 N
  let Δ:=(V:ℝ)*δ
  let U:= L^(n+2)
  let J:= L^(3*n+3)
  let G:=8*L^(4*n+5)
  let B:=1200*K^2*(N+1)*(L:ℝ)^(3*n+3)
  have hδ:0<δ:= rwScale_pos (by norm_num) N
  have hΔpos:0<Δ:= by dsimp[Δ];positivity
  have hLr:1≤(L:ℝ):= by exact_mod_cast hL
  have hUp:0< U:= pow_pos (Nat.zero_lt_of_lt hL) _
  have hJp:0< J:= pow_pos (Nat.zero_lt_of_lt hL) _
  have hB:0< B:= by dsimp[B];positivity
  obtain ⟨P₀,hP₀,R₀,hR₀,hR₀ne,hR₀eq,hP₀eq,hLoss₀,hU₀⟩:=
    rwUniform_coarse_incidence D.R (rwNice_R_nonempty D) V S n hV (Nat.zero_lt_of_lt hS)
  rw [rwNice_point_image D] at hP₀
  have hP₀ne:P₀.Nonempty:= hP₀eq ▸ hR₀ne.image _
  have hLoss₀':D.R.card≤ U*R₀.card:= hLoss₀.trans (Nat.mul_le_mul_right _ (rwUniformLoss_le hLoss))
  have hP₀loss:D.P.card≤ U*P₀.card:= rwNice_restrict_card D P₀ hP₀ U (hR₀eq ▸ hLoss₀')
  let D₀:= rwNice_restrict_points_zero D P₀ hP₀ hP₀ne hC
  let C₀:= C*(U:ℝ)
  have hCC:C≤ C₀:= by
    change C≤ C*(U:ℝ)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1≤(U:ℝ) by exact_mod_cast hUp) (zero_le_one.trans hC)
  let D₁:= rwNice_mono D₀ hδ hCC
  have hD₁R:D₁.R= R₀:= hR₀eq.symm
  have hL₁:rwRefinementLoss D₁.R.card≤ L:=(rwRefinementLoss_mono (show D₁.R.card≤ D.R.card by rw [hD₁R];exact Finset.card_le_card hR₀)).trans hLoss
  have hLarge₀:∀W:ℕ,0< W→Δ*W≤1→∀q:ℤ×ℤ,
      ((D₁.P.filter (fun p=> rwParent (V*W) p= q)).card:ℝ)≤ C₀*(Δ*W)^t*D₁.P.card:= by
    intro W hW hWidth q
    have hSub:P₀.filter (fun p=> rwParent (V*W) p= q)⊆D.P.filter (fun p=> rwParent (V*W) p= q):=
      Finset.filter_subset_filter _ hP₀
    have hP₀loss':(D.P.card:ℝ)≤(U:ℝ)*P₀.card:= by exact_mod_cast hP₀loss
    exact (by exact_mod_cast Finset.card_le_card hSub : (_:ℝ)≤ _).trans ((hLarge W hW hWidth q).trans
      ((mul_le_mul_of_nonneg_left hP₀loss' (mul_nonneg (zero_le_one.trans hC) (Real.rpow_nonneg (by positivity) _))).trans_eq (by change C*(Δ*W)^t*((U:ℝ)*P₀.card)=C*(U:ℝ)*(Δ*W)^t*P₀.card;ring)))
  obtain ⟨P₁,hP₁,R₁,hR₁,hR₁ne,hPoint₁,hLoss₁,hRich₁⟩:=
    HA S n V hS hV δ s t C₀ hδ (hC.trans hCC) hst hΔ D₁ L hL hL₁ hLarge₀
  have hR₁sub:R₁⊆D.R:= hR₁.trans (by rw [hD₁R];exact hR₀)
  have hTotal:D.R.card≤ J*R₁.card:= by
    have H:= hLoss₀'.trans (Nat.mul_le_mul_left U (hD₁R ▸ hLoss₁))
    refine H.trans_eq ?_
    dsimp[J,U]
    rw [←Nat.mul_assoc,←pow_add]
    congr 2;omega
  have hBad:= rwLocalAssigned_bad_bound N hV hs0 hs1 hK (show 0≤(D.M:ℝ) by positivity) hB D.P D.R
    D.points_unit D.incidence D.slope hLocal hTG (fun p hp=> by rw [rwTubeRow_card,D.degree p hp])
  have hBad':((D.R.filter (fun x=> B<(rwTubeDegree (rwLocalAssigned D.R V (rwParent V x.1)) x.2:ℝ))).card:ℝ)≤ R₁.card/2:= by
    have hJr:0<(J:ℝ):= by exact_mod_cast hJp
    have hTotal':(D.R.card:ℝ)≤(J:ℝ)*R₁.card:= by exact_mod_cast hTotal
    have he:(1/B)*(600*K^2*(D.M:ℝ)*(N+1))*D.P.card=(D.R.card:ℝ)/(2*(J:ℝ)):= by
      rw [rwNice_R_card D,Nat.cast_mul]
      dsimp[B,J];push_cast
      field_simp [show K≠0 by linarith,show (L:ℝ)≠0 by positivity] <;> ring
    rw [he] at hBad
    exact hBad.trans ((div_le_iff₀ (mul_pos (by norm_num) hJr)).2 (by nlinarith only [hTotal']))
  obtain ⟨R₂,hR₂,hCount₂,hCap₂⟩:= rwLocalAssigned_prune V D.R R₁ hR₁sub B hB.le
  have hLoss₂:R₁.card≤2*R₂.card:= by
    have H:(R₁.card:ℝ)≤2*R₂.card:= by linarith only [hCount₂,hBad']
    exact_mod_cast H
  obtain ⟨R₃,hR₃,hLoss₃,hSep⟩:= rwActual_parity_refinement V R₂ hΔpos
  have hR₃ne:R₃.Nonempty:= by
    have h₁:= Finset.card_pos.mpr hR₁ne
    apply Finset.card_pos.mp
    by_contra h
    have he:R₃.card=0:= by omega
    rw [he,mul_zero] at hLoss₃
    omega
  obtain ⟨P,hP,R,hR,hRne,hRe,hPimg,hLoss₄,hUniform⟩:=
    rwUniform_coarse_incidence R₃ hR₃ne V S n hV (Nat.zero_lt_of_lt hS)
  have hRsub₃:R₃⊆D.R:= hR₃.trans (hR₂.trans hR₁sub)
  have hRsub:R⊆D.R:= hR.trans hRsub₃
  have hP₁':P⊆P₁:= by
    intro p hp
    obtain ⟨x,hx,rfl⟩:= Finset.mem_image.mp (hP hp)
    exact hPoint₁ x (hR₂ (hR₃ hx))
  have hPD:P⊆D.P:= hP₁'.trans (hP₁.trans hP₀)
  have hFinalLoss:D.R.card≤ G*R.card:= by
    have hL₃:rwRefinementLoss R₃.card≤ L:=(rwRefinementLoss_mono (Finset.card_le_card hRsub₃)).trans hLoss
    have hLoss₄':R₃.card≤ U*R.card:= hLoss₄.trans (Nat.mul_le_mul_right _ (rwUniformLoss_le hL₃))
    have H:= hTotal.trans (Nat.mul_le_mul_left _ (hLoss₂.trans (Nat.mul_le_mul_left _ (hLoss₃.trans (Nat.mul_le_mul_left _ hLoss₄')))))
    refine H.trans_eq ?_
    dsimp[G,J,U]
    rw [show 4*n+5=(3*n+3)+(n+2) by omega,pow_add]
    ring
  have hPoint:∀x∈R,x.1∈P:= fun x hx=> hPimg ▸ Finset.mem_image_of_mem Prod.fst hx
  have hPne:P.Nonempty:= hPimg ▸ hRne.image _
  have hPfinal:D.P.card≤ G*P.card:= rwPoint_subset_lower D P R G hPD hRsub hPoint hFinalLoss
  have hP₀final:(P₀.card:ℝ)≤(G:ℝ)*P.card:= by exact_mod_cast (Finset.card_le_card hP₀).trans hPfinal
  have hSep':rwCoarseSeparated P Δ V:= by
    intro p hp q hq hn x hx y hy
    exact hSep p (Finset.image_subset_image hP hp) q (Finset.image_subset_image hP hq) hn x hx y hy
  refine ⟨P,hPD,R,hRsub,hRne,hPimg,hFinalLoss,hSep',hUniform,?_,?_⟩
  · intro q t'
    have hCount:((R.filter (fun x=>x.2=t'∧rwParent V x.1=q)).card:ℝ)≤
        (R₂.filter (fun x=>x.2=t'∧rwParent V x.1=q)).card:=by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (hR.trans hR₃))
    exact hCount.trans (hCap₂ t' q)
  · intro k hk t' ht'
    have hRich:= hRich₁ k hk t' (Finset.image_subset_image (hR.trans (hR₃.trans hR₂)) ht')
    let F:= A^(n+1)*C₀^2*(S:ℝ)*(L:ℝ)^(6*n+4)
    have hF:0≤ F:= by dsimp[F];positivity
    have hGr:0≤(G:ℝ):= Nat.cast_nonneg _
    have H:= rwUniform_transfer_from_lift P₀ P₁ P (V*S^k) hP₁ hP₁' hPne (hU₀ k hk) hGr hF
      (show 0≤((S^k:ℕ):ℝ)*Δ by positivity) hP₀final (rwParent (V*S^k) t') hRich
    refine H.trans_eq ?_
    dsimp[G,F,C₀,U,Δ,δ]
    push_cast
    rw [mul_pow,←pow_mul,show (n+2)*2=2*n+4 by omega,show 12*n+13=(4*n+5)+(2*n+4)+(6*n+4) by omega,pow_add,pow_add]
    ring

end
end R532
