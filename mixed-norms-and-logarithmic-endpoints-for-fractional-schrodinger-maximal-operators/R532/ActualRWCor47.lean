module
public import R532.ActualRWCor47Algebra

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 8000000

/-- Actual original Corollary 4.7, with fixed cardinal and spacing
comparability A and fixed degree comparability B, lower representative
of M. All original exponents, true dyadic parent counts and true
physical incidence and relative tube ball condition. -/
theorem rw_actual_cor47_lower_degree (ε:ℝ)(hε:0<ε){A:ℝ}(hA:1≤ A)(B:ℕ)(hB:1≤ B):
    ∃c:ℝ,0< c∧∀N:ℕ,∀s t:ℝ,0< s→ s≤1→ s≤ t→ t≤2-s→∀P:Finset (ℤ×ℤ),P.Nonempty→
    ∀R:Finset ((ℤ×ℤ)×(ℤ×ℤ)),∀m:ℕ,0< m→
    let δ:= rwScale 2 N
    let K:=δ^(-ε^2/1225)
    (1/A)*δ^(-t)≤(P.card:ℝ)→(P.card:ℝ)≤ A*δ^(-t)→
    (∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)→
    (∀x∈R,x.1∈P∧ rwIncident δ x.1 x.2)→
    (∀u∈R.image Prod.snd,-1≤δ*u.1∧δ*((u.1:ℝ)+1)≤1)→
    (∀p∈P,m≤(rwTubeRow R p).card∧(rwTubeRow R p).card≤ B*m)→
    (∀p∈P,rwBallDensity (rwTubeRow R p) δ s K)→
    (∀j≤ N,∀q:ℤ×ℤ,
      ((P.filter (fun p=> rwParent (2^(N-j)) p= q)).card:ℝ)≤ A*K*max ((rwScale 2 j)^(2-s)*P.card) ((rwScale 2 j/δ)^s))→
    c*δ^(-(s+t)/2+ε)*(m:ℝ)≤(R.image Prod.snd).card:= by
  by_cases hBig:1≤ε
  · refine ⟨1,by norm_num,?_⟩
    intro N s t hs hs1 hst ht P hP R m hm δ K hMass₁ hMass₂ hPu hInc hSlope hRow hTG hMax
    have hδ:0<δ:= rwScale_pos (by norm_num) N
    have hδ1:δ≤1:= rwScale_le_one (by norm_num) N
    have hPow:δ^(-(s+t)/2+ε)≤1:= Real.rpow_le_one hδ.le hδ1 (by linarith)
    have H₁:1*δ^(-(s+t)/2+ε)*(m:ℝ)≤(m:ℝ):=by
      rw [one_mul];simpa only [one_mul] using mul_le_mul_of_nonneg_right hPow (Nat.cast_nonneg m)
    exact H₁.trans (by exact_mod_cast rwProp46_row_card_lower P hP R m (fun p hp=>(hRow p hp).1))
  have hSmall:ε<1:= lt_of_not_ge hBig
  let e:=⌊35/ε⌋₊
  have he:32≤ e:= Nat.le_floor (a:=35/ε) (by apply (le_div_iff₀ hε).2;norm_num;linarith)
  have he0:0< e:= by omega
  let η:ℝ:=1/(e:ℝ)
  have heR:0<(e:ℝ):= by exact_mod_cast he0
  have hη:0<η:= by dsimp[η];positivity
  have hFloor:(e:ℝ)≤35/ε:= Nat.floor_le (by positivity)
  have hFloor':35/ε<(e:ℝ)+1:= Nat.lt_floor_add_one _
  have hηlo:ε/35≤η:= by
    apply (le_div_iff₀ heR).2
    have HH: (e:ℝ)*ε≤35:=(le_div_iff₀ hε).1 hFloor
    nlinarith only [HH]
  have hηhi:η≤2*ε/35:= by
    apply (div_le_iff₀ heR).2
    have HH:35<((e:ℝ)+1)*ε:=(div_lt_iff₀ hε).1 hFloor'
    nlinarith only [HH,hSmall]
  let C₀:ℝ:=(400*A+4*B+1)*A
  have hBR:1≤(B:ℝ):= by exact_mod_cast hB
  have hA0:0< A:= zero_lt_one.trans_le hA
  have hC₀:1≤ C₀:= one_le_mul_of_one_le_of_one_le (by linarith) hA
  have hC₀p:0< C₀:= zero_lt_one.trans_le hC₀
  obtain ⟨c,hc,N₀,H⟩:= rw_actual_prop46_dyadic e he hC₀ hC₀
  let cmin:ℝ:=(1/A)*(1/C₀)
  have hcmin:0< cmin:= by dsimp[cmin];positivity
  have hCinv:1/C₀≤1:=(div_le_iff₀ hC₀p).2 (by simpa only [one_mul] using hC₀)
  have hAinv:1/A≤1:=(div_le_iff₀ hA0).2 (by simpa only [one_mul] using hA)
  have hcmin₁:cmin≤1/A:=by
    dsimp[cmin]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hCinv (by positivity : 0≤1/A)
  have hcmin₃:cmin≤1:=hcmin₁.trans hAinv
  have hcmin₂:cmin≤ Real.sqrt (1/A)*Real.sqrt (1/C₀):= by
    exact mul_le_mul (Real.le_sqrt_of_sq_le (by
      have H:1/A≤1:=(div_le_iff₀ hA0).2 (by simpa only [one_mul] using hA)
      nlinarith only [mul_le_mul_of_nonneg_right H (show 0≤1/A by positivity)]))
      (Real.le_sqrt_of_sq_le (by
        have H:1/C₀≤1:=(div_le_iff₀ hC₀p).2 (by simpa only [one_mul] using hC₀)
        nlinarith only [mul_le_mul_of_nonneg_right H (show 0≤1/C₀ by positivity)]))
      (by positivity) (Real.sqrt_nonneg _)
  let c':= min (c*cmin) (rwScale 2 N₀)
  have hc':0< c':= lt_min (mul_pos hc hcmin) (rwScale_pos (by norm_num) N₀)
  refine ⟨c',hc',?_⟩
  intro N s t hs hs1 hst ht P hP R m hm δ K hMass₁ hMass₂ hPu hInc hSlope hRow hTG hMax
  have hδ:0<δ:= rwScale_pos (by norm_num) N
  have hδ1:δ≤1:= rwScale_le_one (by norm_num) N
  have hM:(m:ℝ)≤(R.image Prod.snd).card:= by exact_mod_cast rwProp46_row_card_lower P hP R m (fun p hp=>(hRow p hp).1)
  by_cases hN:N₀≤ N
  · let W:= A*δ^(-η^2)
    have hK:1≤ K:= by dsimp[K];rw [←Real.rpow_zero δ];exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by nlinarith [sq_nonneg ε])
    have hW:1≤ W:= by dsimp[W];apply one_le_mul_of_one_le_of_one_le hA;rw [←Real.rpow_zero δ];exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_nonpos.mpr (sq_nonneg _))
    have hKη:K≤δ^(-η^2):= Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by
      have H:= mul_le_mul hηlo hηlo (show 0≤ε/35 by positivity) hη.le
      change -η^2≤ -ε^2/1225
      nlinarith)
    have hKW:A*K≤ W:= mul_le_mul_of_nonneg_left hKη (zero_le_one.trans hA)
    have hKW':K≤ W:=by
      have H₁:K≤A*K:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right hA (zero_le_one.trans hK)
      exact H₁.trans hKW
    have hTG':∀p∈P,rwBallDensity (rwTubeRow R p) δ s W:= by
      intro p hp z r hr hr1
      exact (hTG p hp z r hr hr1).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKW' (Real.rpow_nonneg (hδ.le.trans hr) _)) (Nat.cast_nonneg _))
    have hPG₀:rwBallDensity P δ 0 W:= by
      intro z r hr hr1
      rw [Real.rpow_zero,mul_one]
      exact (by exact_mod_cast Finset.card_filter_le (s:= P) (fun p=>(rwComplexPoint '' rwCell δ p∩Metric.ball z r).Nonempty): (_:ℝ)≤(P.card:ℝ)).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg P.card))
    obtain ⟨D₀,hDP,hDR,hDM,hTrim⟩:= rwBallNice_to_exact hδ hs.le (hs1.trans (by norm_num)) (by norm_num)
      (by norm_num) hW P hP R m B hm hB hPu hInc hSlope hRow hPG₀ hTG'
    let C:=(400*A+4*B+1)*W
    have hC:1≤ C:= one_le_mul_of_one_le_of_one_le (by linarith) hW
    have hCeq:C= C₀*δ^(-η^2):= by dsimp[C,C₀,W];ring
    let D:= rwNice_mono D₀ hδ (show 4*W*(B:ℝ)≤ C by dsimp[C];nlinarith only [show 0≤400*A*W by positivity,hW])
    have hDPe:D.P= P:= hDP
    have hDRe:D.R⊆R:= hDR
    have hDMe:D.M= m:= hDM
    have hMax':∀j≤ N,∀q:ℤ×ℤ,((P.filter (fun p=> rwParent (2^(N-j)) p= q)).card:ℝ)≤
        W*max ((rwScale 2 j)^(2-s)*P.card) ((rwScale 2 j/δ)^s):= by
      intro j hj q
      exact (hMax j hj q).trans (mul_le_mul_of_nonneg_right hKW ((Real.rpow_nonneg (div_nonneg (rwScale_pos (by norm_num) j).le hδ.le) s).trans (le_max_right _ _)))
    have hMaxBall:= rwActual_max_ball N hs.le hs1 (zero_le_one.trans hW) P hMax'
    obtain ⟨j,hj,hLarge,hLocal⟩:= rwActual_max_split N hs.le hs1 ht hA
      (show 1≤100*W by linarith) P hMass₂ hMaxBall
    have hCC:4*A*(100*W)≤ C:= by dsimp[C];nlinarith only [show 0≤4*(B:ℝ)*W by positivity,hW]
    have hLarge':rwLargeBallGrowth D.P δ (rwScale 2 j) (2-s) C:= by
      rw [hDPe]
      intro z r hr hr1
      exact (hLarge z r hr hr1).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC
        (Real.rpow_nonneg (le_trans (rwScale_pos (by norm_num) j).le hr) _)) (Nat.cast_nonneg _))
    have hLocal':rwLocalKatzTaoCount D.P δ (rwScale 2 j) s C:= by
      rw [hDPe]
      intro z r hr hr1
      exact (hLocal z r hr hr1).trans (mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg (div_nonneg (hδ.le.trans hr) hδ.le) _))
    have hTG'':∀p∈D.P,rwBallDensity (rwTubeRow D.R p) δ s C:= by
      intro p hp z r hr hr1
      have hpP:p∈P:= hDPe ▸ hp
      have hSub:rwTubeRow D.R p⊆rwTubeRow R p:= by
        intro u hu
        exact (rwTubeRow_mem_iff _ _ _).2 (hDRe ((rwTubeRow_mem_iff _ _ _).1 hu))
      have hMeet:rwMeetingCells (rwTubeRow D.R p) δ r z⊆rwMeetingCells (rwTubeRow R p) δ r z:= Finset.filter_subset_filter _ hSub
      have hCard':((rwTubeRow R p).card:ℝ)≤(B:ℝ)*m:= by exact_mod_cast (hRow p hpP).2
      have hDr:(rwTubeRow D.R p).card= m:= by rw [rwTubeRow_card,D.degree p hp,hDMe]
      have hKBound:W*(B:ℝ)≤ C:= by dsimp[C];nlinarith only [show 0≤400*A*W by positivity,hW,show 0≤(B:ℝ)*W by positivity]
      rw [hDr]
      exact (by exact_mod_cast Finset.card_le_card hMeet : (_:ℝ)≤ _).trans ((hTG' p hpP z r hr hr1).trans
        (((mul_le_mul_of_nonneg_left hCard' (mul_nonneg (zero_le_one.trans hW) (Real.rpow_nonneg (hδ.le.trans hr) s))).trans_eq (by ring :
          W*r^s*((B:ℝ)*m)= W*B*r^s*m)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKBound
          (Real.rpow_nonneg (hδ.le.trans hr) s)) (Nat.cast_nonneg _))))
    have HH:= H N hN j hj s C C hs.le hs1 hC hC hCeq.le hCeq.le D hLarge' hLocal' hTG''
    have hRowMass:1≤ C*δ^s*(m:ℝ):= by
      have HH:1≤ C*δ^s*D.M:=(rwNice_mass_lower D hδ hδ1).2
      rwa [hDMe] at HH
    have hMmass:= rwCor47_rowmass hδ (zero_le_one.trans hC) (Nat.cast_nonneg m) hC₀p hCeq.le hRowMass
    have hMin:= rwCor47_minimum hδ hδ1 hs.le hst ht hA hC₀ (Nat.cast_nonneg P.card) (Nat.cast_nonneg m) hcmin.le
      hcmin₁ hcmin₂ hcmin₃ hMass₁ hMmass
    rw [hDPe,hDMe] at HH
    have hηexp:9*η+η^2/2≤ε:= by
      have HH:= mul_le_mul hηhi hηhi hη.le (show 0≤2*ε/35 by positivity)
      have HH':ε^2≤ε:= by nlinarith [mul_le_mul_of_nonneg_right hSmall.le hε.le]
      nlinarith only [HH,HH',hηhi]
    have hT:(D.R.image Prod.snd).card≤(R.image Prod.snd).card:= Finset.card_le_card (Finset.image_subset_image hDRe)
    calc
      _≤(c*cmin)*δ^(-(s+t)/2+9*η+η^2/2)*(m:ℝ):= mul_le_mul_of_nonneg_right
        (mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
          (Real.rpow_nonneg hδ.le _) (by positivity)) (Nat.cast_nonneg _)
      _= c*δ^(9*η)*(cmin*δ^(-(s+t)/2+η^2/2)*m):= by rw [show -(s+t)/2+9*η+η^2/2=9*η+(-(s+t)/2+η^2/2) by ring,Real.rpow_add hδ];ring
      _≤ c*δ^(9*η)*rwProp46Minimum P.card m δ:= mul_le_mul_of_nonneg_left hMin (by positivity)
      _≤(D.R.image Prod.snd).card:= HH
      _≤ _:= by exact_mod_cast hT
  · have hcδ:c'≤δ:=(min_le_right _ _).trans (by
      change rwScale 2 N₀≤ rwScale 2 N
      exact rwScale_decreasing (le_of_lt (lt_of_not_ge hN)))
    have hPow:δ^(-(s+t)/2+ε)≤δ^(-1:ℝ):= Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
    calc
      _≤δ*δ^(-1:ℝ)*(m:ℝ):= mul_le_mul_of_nonneg_right
        (mul_le_mul hcδ hPow (Real.rpow_nonneg hδ.le _) hδ.le) (Nat.cast_nonneg _)
      _=(m:ℝ):= by rw [Real.rpow_neg_one,mul_inv_cancel₀ hδ.ne',one_mul]
      _≤ _:= hM

end
end R532
