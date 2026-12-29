module
public import R532.ActualRWProp46Endpoints

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 8000000

theorem rwProp46_minimum_trivial {P M δ:ℝ}(hP:0≤ P)(hM:0≤ M)(hδ:0<δ):
    0≤ rwProp46Minimum P M δ ∧ rwProp46Minimum P M δ≤ M/δ:=
  ⟨rwProp46_minimum_nonnegative hP hM hδ.le,(min_le_right _ _).trans (min_le_right _ _)⟩

theorem rwProp46_row_card_lower (P:Finset (ℤ×ℤ))(hP:P.Nonempty)
    (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(M:ℕ)(hRow:∀p∈P,M≤(rwTubeRow R p).card):
    M≤(R.image Prod.snd).card:= by
  obtain ⟨p,hp⟩:= hP
  exact (hRow p hp).trans (Finset.card_le_card (fun _ ht=> rwTubeRow_subset R p ht))

/-- Literal RW Proposition 4.6 with original open spacing ranges, all
positive real epsilon, all dyadic scales, original comparable assigned
degrees (M is the lower representative), and actual geometric tube
intersections. The original exponent 35 epsilon is retained. -/
theorem rw_actual_prop46_original_lower_degree (ε:ℝ)(hε:0<ε)(B:ℕ)(hB:1≤ B):
    ∃c:ℝ,0< c∧∀N M:ℕ,M≤ N→∀s:ℝ,0< s→ s≤1→∀P:Finset (ℤ×ℤ),P.Nonempty→
      ∀R:Finset ((ℤ×ℤ)×(ℤ×ℤ)),∀m:ℕ,0< m→
      let δ:= rwScale 2 N
      let Δ:= rwScale 2 M
      let K:=δ^(-ε^2)
      (∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)→
      (∀x∈R,x.1∈P∧ rwIncident δ x.1 x.2)→
      (∀t∈R.image Prod.snd,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)→
      (∀p∈P,m≤(rwTubeRow R p).card∧(rwTubeRow R p).card≤ B*m)→
      (∀p∈P,rwBallDensity (rwTubeRow R p) δ s K)→
      (∀z:ℂ,∀r:ℝ,Δ< r→ r<1→((rwMeetingCells P δ r z).card:ℝ)≤ K*r^(2-s)*P.card)→
      (∀z:ℂ,∀r:ℝ,δ< r→ r<Δ→((rwMeetingCells P δ r z).card:ℝ)≤ K*(r/δ)^s)→
      c*δ^(35*ε)*rwProp46Minimum P.card m δ≤(R.image Prod.snd).card:= by
  by_cases hBig:1≤35*ε
  · refine ⟨1,by norm_num,?_⟩
    intro N M hMN s hs hs1 P hP R m hm δ Δ K hp hi ht hRow hTG hLarge hLocal
    have hδ:0<δ:= rwScale_pos (by norm_num) N
    have hδ1:δ≤1:= rwScale_le_one (by norm_num) N
    have hM: (m:ℝ)≤(R.image Prod.snd).card:= by exact_mod_cast rwProp46_row_card_lower P hP R m (fun p hp=>(hRow p hp).1)
    have hMin:= rwProp46_minimum_trivial (Nat.cast_nonneg P.card) (Nat.cast_nonneg m) hδ
    have hPow:δ^(35*ε)≤δ:= by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hBig
    calc
      _≤δ*((m:ℝ)/δ):= by rw [one_mul];exact mul_le_mul hPow hMin.2 hMin.1 hδ.le
      _=(m:ℝ):= by field_simp
      _≤ _:= hM
  have hSmall:ε<1/35:= by linarith [lt_of_not_ge hBig]
  let e:=⌊1/ε⌋₊
  have he:32≤ e:=Nat.le_floor (a:=1/ε) (by
    apply (le_div_iff₀ hε).2;norm_num;linarith)
  have he0:0< e:= by omega
  let η:ℝ:=1/(e:ℝ)
  have heR:0<(e:ℝ):= by exact_mod_cast he0
  have hη:0<η:= by dsimp[η];positivity
  have hFloor:(e:ℝ)≤1/ε:= Nat.floor_le (by positivity)
  have hηlo:ε≤η:= by
    apply (le_div_iff₀ heR).2
    have HH: (e:ℝ)*ε≤1:=(le_div_iff₀ hε).1 hFloor
    linarith
  have hFloor':1/ε<(e:ℝ)+1:= Nat.lt_floor_add_one _
  have hηhi:η≤2*ε:= by
    apply (div_le_iff₀ heR).2
    have HH:1<((e:ℝ)+1)*ε:=(div_lt_iff₀ hε).1 hFloor'
    nlinarith only [HH,hSmall]
  let C₀:ℝ:=4*B
  let K₀:ℝ:=25+B
  have hBR:1≤(B:ℝ):= by exact_mod_cast hB
  have hC₀:1≤ C₀:= by dsimp[C₀];linarith
  have hK₀:1≤ K₀:= by dsimp[K₀];linarith
  obtain ⟨c,hc,N₀,H⟩:= rw_actual_prop46_dyadic e he hC₀ hK₀
  let c':= min c (rwScale 2 N₀)
  have hc':0< c':= lt_min hc (rwScale_pos (by norm_num) _)
  refine ⟨c',hc',?_⟩
  intro N M hMN s hs hs1 P hP R m hm δ Δ K hp hi ht hRow hTG hLarge hLocal
  have hδ:0<δ:= rwScale_pos (by norm_num) N
  have hδ1:δ≤1:= rwScale_le_one (by norm_num) N
  have hD:0<Δ:= rwScale_pos (by norm_num) M
  have hδD:δ≤Δ:= by
    change rwScale 2 N≤rwScale 2 M
    rw [←rwScale_two_coarse_factor hMN]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show 1≤((2^(N-M):ℕ):ℝ) by exact_mod_cast (Nat.succ_le_of_lt (show 0<2^(N-M) by positivity))) hδ.le
  have hM:(m:ℝ)≤(R.image Prod.snd).card:= by exact_mod_cast rwProp46_row_card_lower P hP R m (fun p hp=>(hRow p hp).1)
  have hMin:= rwProp46_minimum_trivial (Nat.cast_nonneg P.card) (Nat.cast_nonneg m) hδ
  by_cases hN:N₀≤ N
  · let W:=δ^(-η^2)
    have hW:1≤ W:= by
      dsimp[W];rw [←Real.rpow_zero δ]
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_nonpos.mpr (sq_nonneg _))
    have hKW:K≤ W:= Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by have H:= mul_le_mul hηlo hηlo hε.le hη.le;nlinarith)
    have hTG':∀p∈P,rwBallDensity (rwTubeRow R p) δ s W:= by
      intro p hp z r hr hr1
      exact (hTG p hp z r hr hr1).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKW (Real.rpow_nonneg (hδ.le.trans hr) _)) (Nat.cast_nonneg _))
    have hPG₀:rwBallDensity P δ 0 W:= by
      intro z r hr hr1
      rw [Real.rpow_zero,mul_one]
      exact (by exact_mod_cast Finset.card_filter_le (s:= P) (fun p=>(rwComplexPoint '' rwCell δ p∩Metric.ball z r).Nonempty): (_:ℝ)≤(P.card:ℝ)).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg P.card))
    obtain ⟨D,hDP,hDR,hDM,hTrim⟩:= rwBallNice_to_exact hδ hs.le (hs1.trans (by norm_num)) (by norm_num)
      (by norm_num) hW P hP R m B hm hB hp hi ht hRow hPG₀ hTG'
    let C:=4*W*B
    let K':= K₀*W
    have hC:1≤ C:= one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hW) hBR
    have hK':1≤ K':= one_le_mul_of_one_le_of_one_le hK₀ hW
    have hCeq:C= C₀*δ^(-η^2):= by dsimp[C,C₀,W];ring
    have hLarge':rwLargeBallGrowth D.P δ Δ (2-s) C:= by
      rw [hDP]
      apply rwLargeBallGrowth_close hD hC P
      intro z r hr hr1
      have hKC:K≤ C:= hKW.trans (by dsimp[C];nlinarith only [mul_le_mul_of_nonneg_right hBR (show 0≤4*W by positivity),hW])
      exact (hLarge z r hr hr1).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC
        (Real.rpow_nonneg (hD.le.trans hr.le) _)) (Nat.cast_nonneg _))
    have hLocal':rwLocalKatzTaoCount D.P δ Δ s K':= by
      rw [hDP]
      have hK1:1≤ K:= by dsimp[K];rw [←Real.rpow_zero δ];exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_nonpos.mpr (sq_nonneg _))
      have HH:= rwLocalKatzTao_close hδ hδD hs.le hK1 P hLocal
      intro z r hr hr1
      have hKK:25*K≤ K':= by
        have H:= mul_le_mul_of_nonneg_left hKW (by norm_num : (0:ℝ)≤25)
        dsimp[K',K₀];nlinarith only [H,show 0≤(B:ℝ)*W by positivity]
      exact (HH z r hr hr1).trans (mul_le_mul_of_nonneg_right hKK (Real.rpow_nonneg (div_nonneg (hδ.le.trans hr) hδ.le) s))
    have hTG'':∀p∈D.P,rwBallDensity (rwTubeRow D.R p) δ s K':= by
      intro p hp z r hr hr1
      have hpP:p∈P:= hDP ▸ hp
      have hSub:rwTubeRow D.R p⊆rwTubeRow R p:= by
        intro u hu
        exact (rwTubeRow_mem_iff _ _ _).2 (hDR ((rwTubeRow_mem_iff _ _ _).1 hu))
      have hMeet:rwMeetingCells (rwTubeRow D.R p) δ r z⊆rwMeetingCells (rwTubeRow R p) δ r z:= Finset.filter_subset_filter _ hSub
      have hCard:(rwTubeRow R p).card≤ B*m:=(hRow p hpP).2
      have hCard':((rwTubeRow R p).card:ℝ)≤(B:ℝ)*m:= by exact_mod_cast hCard
      have hDr:(rwTubeRow D.R p).card= m:= by rw [rwTubeRow_card,D.degree p hp,hDM]
      have hKBound:W*(B:ℝ)≤ K':= by dsimp[K',K₀];nlinarith only [show 0≤25*W by positivity]
      rw [hDr]
      exact (by exact_mod_cast Finset.card_le_card hMeet : (_:ℝ)≤ _).trans ((hTG' p hpP z r hr hr1).trans
        (((mul_le_mul_of_nonneg_left hCard' (mul_nonneg (zero_le_one.trans hW) (Real.rpow_nonneg (hδ.le.trans hr) s))).trans_eq (by ring :
          W*r^s*((B:ℝ)*m)= W*B*r^s*m)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKBound
          (Real.rpow_nonneg (hδ.le.trans hr) s)) (Nat.cast_nonneg _))))
    have HH:= H N hN M hMN s C K' hs.le hs1 hC hK' hCeq.le (by rfl) D hLarge' hLocal' hTG''
    rw [hDP,hDM] at HH
    have hT:(D.R.image Prod.snd).card≤(R.image Prod.snd).card:= Finset.card_le_card (Finset.image_subset_image hDR)
    have hExp:9*η≤35*ε:= by linarith
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (min_le_left _ _)
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hExp) (Real.rpow_nonneg hδ.le _) hc.le) hMin.1).trans
      (HH.trans (by exact_mod_cast hT))
  · have hPow:δ^(35*ε)≤1:= Real.rpow_le_one (hδ.le) hδ1 (by positivity)
    have hcδ:c'≤δ:=(min_le_right _ _).trans (by
      change rwScale 2 N₀≤rwScale 2 N
      rw [rwScale_as_rpow,rwScale_as_rpow]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have H:(N:ℝ)≤ N₀:= by exact_mod_cast (le_of_lt (lt_of_not_ge hN))
      exact neg_le_neg H)
    calc
      _≤δ*1*((m:ℝ)/δ):= by exact mul_le_mul (mul_le_mul hcδ hPow (Real.rpow_nonneg hδ.le _) hδ.le) hMin.2 hMin.1 (by positivity)
      _=(m:ℝ):= by rw [mul_one,mul_comm,div_mul_cancel₀ _ hδ.ne']
      _≤ _:= hM

end
end R532
