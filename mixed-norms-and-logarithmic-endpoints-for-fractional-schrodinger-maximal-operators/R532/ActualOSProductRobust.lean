module
public import R532.ActualSPRescaleGrid
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 7000000

/-- Exact A.7 robust projection reduction, with all scale losses exposed
as explicit finite numerical inequalities.  The output is one actual
physical grid and a nonempty unit-interval slope set, never a different
subset for each tested slope. -/
theorem osProduct_robust_actual {s τ ε κ L M d r:ℝ}{n:ℕ}
    (hs:0 < s)(hs1:s ≤ 1)(hκ:0 < κ)(hκs:κ ≤ s)(hκτ:κ ≤ τ)
    (hε:0 ≤ ε)(hL:1000 ≤ L)(hM:0 < M)(hd:0 < d)(hd1:d ≤ 1)
    (hr:0 < r)(hr1:r ≤ 1)(hrL:1/L ≤ r)
    (D:OSProductConfig s τ ε n)
    (hδloss:(spPowDelta n)^(-ε) ≤ L)
    (hDense:∀y∈D.Y,d*(D.tubes.card:ℝ) ≤ (D.row y).card)
    (hBad:∀y∈D.Y,(((D.Y).filter (fun z:ℕ=>|spPowDelta n*(y:ℝ)-spPowDelta n*(z:ℝ)| < r)).card:ℝ) ≤ (d^6/256)*D.Y.card)
    (hMass:M^2 ≤ L*((d^5/64)*(D.tubes.card:ℝ)))
    (hDirections:1 ≤ L^2*(d^6/64))
    (hRowUpper:∀y∈D.Y,49*(spPowDelta n)^(-ε)*((D.X y).card:ℝ) ≤ L*M)
    (hProj:∀y∈D.Y,spN (spPowDelta n) ((D.row y).image (osProductProj (spPowDelta n) y)) ≤ L*M):
    ∃A C:Finset ℝ,A.Nonempty∧C.Nonempty∧spIsGrid (spPowDelta n) A∧
      (∀x∈A,x∈Icc (-3:ℝ) 7)∧(∀c∈C,c∈Icc (0:ℝ) 1)∧
      (A.card:ℝ) ≤ L*M∧spRelNC (spPowDelta n) (L^151) κ A∧
      spRelNC (spPowDelta n) (L^1358) κ C∧
      spN (spPowDelta n) (A+A) ≤ L^180010*spN (spPowDelta n) A∧
      ∀c∈C,spGood (spPowDelta n) (L^180010) A c:=by
  let δ:=spPowDelta n
  let K:=L^150
  let Bad:(ℕ→ℕ→Prop):=fun y z=>|δ*(y:ℝ)-δ*(z:ℝ)| < r
  have hδ:=spPowDelta_pos n
  have hδ1:δ ≤ 1:=by unfold δ spPowDelta;exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hL0:0 < L:=by linarith
  have hL1:1 ≤ L:=by linarith
  have hK:2 ≤ K:=by
    have H:=pow_le_pow_right₀ hL1 (show (1:ℕ) ≤ 150 by norm_num)
    rw [pow_one] at H
    linarith
  have hK0:0 < K:=by linarith
  have hLK:L ≤ K:=by dsimp[K];exact (pow_one L).symm.le.trans (pow_le_pow_right₀ hL1 (by norm_num))
  have hY:D.Y.Nonempty:=by
    apply Finset.card_pos.mp
    have H:0 < (δ^(-τ+ε)):=Real.rpow_pos_of_pos hδ _
    exact_mod_cast H.trans_le D.Y_pos
  have hT:D.tubes.Nonempty:=by
    apply Finset.card_pos.mp
    have H:0 < (D.tubes.card:ℝ):=by
      by_contra! h
      have H0:=mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ d^5/64 by positivity) h
      have H1:=mul_nonpos_of_nonneg_of_nonpos hL0.le H0
      nlinarith only [H1,hMass,sq_pos_of_pos hM]
    exact_mod_cast H
  obtain ⟨u,hu,v,hv,huv,W,hWY,hWmass,hMeet⟩:=osProduct_triple_actual D.tubes D.Y D.row Bad hT hY hd hd1
    (fun y hy=>osProduct_row_subset D hy) hDense hBad
  let X:=osAxisSet δ u (D.row u)
  let Y:=osAxisSet δ v (D.row v)
  have hDir(y:ℕ)(hy:y∈D.Y):δ*(y:ℝ) ≤ 1:=by
    have H:y < 2^n:=Finset.mem_range.mp (D.Y_box hy)
    have HH:(y:ℝ) < (2:ℝ)^n:=by exact_mod_cast H
    have H0:=mul_lt_mul_of_pos_left HH hδ
    have H1:δ*(2:ℝ)^n=1:=by dsimp[δ,spPowDelta];field_simp
    exact (H0.trans_eq H1).le
  have hUV:r ≤ |δ*(u:ℝ)-δ*(v:ℝ)|:=le_of_not_gt huv
  have hWne:W.Nonempty:=by
    apply Finset.card_pos.mp
    have H:(0:ℝ) < D.Y.card:=by exact_mod_cast hY.card_pos
    exact_mod_cast ((by positivity:0 < d^6/64*(D.Y.card:ℝ)).trans_le hWmass)
  have hWcount:(D.Y.card:ℝ) ≤ L^2*W.card:=by
    calc
      _=1*(D.Y.card:ℝ):=by ring
      _ ≤ (L^2*(d^6/64))*(D.Y.card:ℝ):=mul_le_mul_of_nonneg_right hDirections (by positivity)
      _=L^2*((d^6/64)*(D.Y.card:ℝ)):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_left hWmass (by positivity)
  have hXu:spN δ X ≤ L*M:=by
    dsimp[X,osAxisSet];rw [spLift_count hδ]
    have H:=hProj u hu
    unfold spN spGrid at H
    rw [Finset.image_image] at H
    exact H
  have hYu:spN δ Y ≤ L*M:=by
    dsimp[Y,osAxisSet];rw [spLift_count hδ]
    have H:=hProj v hv
    unfold spN spGrid at H
    rw [Finset.image_image] at H
    exact H
  have hRat(w:ℕ)(hw:w∈W):v≠w∧osSlopeRatio u v w≠0∧ |osSlopeRatio u v w| ≤ L∧
    |(osSlopeRatio u v w)⁻¹| ≤ L∧|osSlopeFactor u v w| ≤ L:=by
    obtain ⟨h1,h2,_⟩:=hMeet w hw
    exact osProduct_slope_bounds hδ hL1 hr hrL u v w (hDir u hu) (hDir v hv) (hDir w (hWY hw)) (le_of_not_gt h1) (le_of_not_gt h2)
  have hBSG(w:ℕ)(hw:w∈W):∃A⊆X,∃B⊆Y,M ≤ K*spN δ A∧M ≤ K*spN δ B∧
      spN δ (A+ spDil (osSlopeRatio u v w) B) ≤ K*M:=by
    classical
    let S:=D.row u∩D.row v∩D.row w
    obtain ⟨h1,h2,h3,h4,h5⟩:=hRat w hw
    have hS : d^5/64*(D.tubes.card:ℝ)≤S.card:=by
      have H:=(hMeet w hw).2.2
      convert H using 2
      congr 1
      ext p
      simp only [S,Finset.mem_inter]
    have hM':M^2 ≤ L*(S.card:ℝ):=hMass.trans (mul_le_mul_of_nonneg_left hS hL0.le)
    exact osProduct_BSG_actual hδ hL hM hr hr1 u v w (hDir u hu) hUV hrL h1 h2 h3 h4 h5
      (D.row u) (D.row v) (D.row w) S
      (Finset.inter_subset_left.trans Finset.inter_subset_left)
      (Finset.inter_subset_left.trans Finset.inter_subset_right) Finset.inter_subset_right
      hM' hXu hYu (hProj w (hWY hw))
  have hChoose:∀w:ℕ,∃A⊆X,∃B⊆Y,w∈W→M ≤ K*spN δ A∧M ≤ K*spN δ B∧spN δ (A+ spDil (osSlopeRatio u v w) B) ≤ K*M:=by
    intro w
    by_cases hw:w∈W
    · obtain ⟨A,hA,B,hB,h1,h2,h3⟩:=hBSG w hw
      exact ⟨A,hA,B,hB,fun _=>⟨h1,h2,h3⟩⟩
    · exact ⟨∅,Finset.empty_subset _,∅,Finset.empty_subset _,fun h=>(hw h).elim⟩
  choose A hAX B hBY hBud using hChoose
  obtain ⟨w₀,hw₀,V,hVW,hVmass,hVM⟩:=osProduct_common_BSG hδ hK hM W hWne X Y A B
    (spIsGrid_axis δ u _) (spIsGrid_axis δ v _)
    (hXu.trans (mul_le_mul_of_nonneg_right hLK hM.le)) (hYu.trans (mul_le_mul_of_nonneg_right hLK hM.le))
    (fun w _=>hAX w) (fun w _=>hBY w) (fun w hw=>(hBud w hw).1) (fun w hw=>(hBud w hw).2.1)
  let P:=A w₀
  have hVne:V.Nonempty:=by
    apply Finset.card_pos.mp
    have H:0 < (W.card:ℝ):=by exact_mod_cast hWne.card_pos
    by_contra! hn
    rw [show V.card=0 by omega,Nat.cast_zero,mul_zero] at hVmass
    linarith
  have hVC:(D.Y.card:ℝ) ≤ L^1352*V.card:=by
    calc
      _ ≤ L^2*(W.card:ℝ):=hWcount
      _ ≤ L^2*(K^9*(V.card:ℝ)):=mul_le_mul_of_nonneg_left hVmass (by positivity)
      _=_:=by dsimp[K];rw [←pow_mul,show 150*9=1350 by norm_num,←mul_assoc,←pow_add]
  have hP:P.Nonempty:=by
    by_contra! hn
    have H: M ≤ K*spN δ P:=(hBud w₀ hw₀).1
    rw [hn] at H
    simp [spN,spGrid] at H
    linarith
  have hPG:spIsGrid δ P:=spIsGrid_mono (spIsGrid_axis δ u _) (hAX w₀)
  have hPC: (P.card:ℝ) ≤ L*M:=by rw [←spIsGrid_card hδ hPG];exact (spN_mono δ (hAX w₀)).trans hXu
  have hPNC:spRelNC δ (L^151) κ P:=by
    apply spRelNC_weaken_exponent hδ (one_le_pow₀ hL1) hκ.le hκs
    intro t ht z hz
    have H:=osAxisSet_local_count D hs hs1 hu (hAX w₀) hz ht
    have H1:49*δ^(-ε)*(D.X u).card*t^s ≤ L*M*t^s:=mul_le_mul_of_nonneg_right (hRowUpper u hu) (Real.rpow_nonneg (hδ.trans_le ht).le _)
    have H2:M ≤ K*(P.card:ℝ):=by rw [←spIsGrid_card hδ hPG];exact (hBud w₀ hw₀).1
    calc
      _ ≤ 49*δ^(-ε)*t^s*(D.X u).card:=H
      _=49*δ^(-ε)*(D.X u).card*t^s:=by ring
      _ ≤ L*M*t^s:=H1
      _ ≤ L*(K*(P.card:ℝ))*t^s:=by gcongr <;> exact Real.rpow_nonneg (hδ.trans_le ht).le _
      _=L^151*t^s*P.card:=by dsimp[K];ring
  let q:=osProductNormSlope u v w₀
  let C:=V.image q
  have hC:C.Nonempty:=hVne.image q
  have hCL(c:ℝ)(hc:c∈C):|c| ≤ L^2:=by
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hc
    unfold q osProductNormSlope
    rw [abs_div,abs_neg,div_eq_mul_inv,←abs_inv,pow_two]
    exact mul_le_mul (hRat w (hVW hw)).2.2.1 (hRat w₀ hw₀).2.2.2.1 (abs_nonneg _) hL0.le
  have hLip:∀a∈V,∀b∈V,|δ*(a:ℝ)-δ*(b:ℝ)| ≤ L^2*|q a-q b|:=by
    intro a ha b hb
    exact osProduct_slope_inverseLip hδ hL1 hr hrL u v w₀ a b (hDir u hu) (hDir v hv)
      (hDir a (hWY (hVW ha))) (hDir b (hWY (hVW hb))) hUV
      (hRat a (hVW ha)).1 (hRat b (hVW hb)).1 (hRat w₀ hw₀).2.1 (hRat w₀ hw₀).2.2.1
  have hκ1:κ ≤ 1:=hκs.trans hs1
  have hYNC:=spDiscreteNC_weaken_exponent hδ hδ1 hε hκ.le hκτ D.Y_nc
  obtain ⟨hCcard,hCnc⟩:=osProduct_slope_NC hδ hκ.le hκ1 hL1 D.Y V (hVW.trans hWY) q hLip hYNC hVC
  have hCnc':spRelNC δ (L^1355) κ C:=by
    apply spRelNC_mono_factor hδ _ hCnc
    calc
      _ ≤ L*L^2*L^1352:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδloss (by positivity)) (by positivity)
      _=_:=by rw [←pow_succ',←pow_add]
  have hTransfer(w:ℕ)(hw:w∈V):
      spN δ (P+P) ≤ K^100*spN δ P∧spGood δ (K^100) P (q w):=by
    obtain ⟨r0,r1,r2,r3,r4⟩:=hRat w₀ hw₀
    obtain ⟨t0,t1,t2,t3,t4⟩:=hRat w (hVW hw)
    exact osProduct_Ruzsa_transfer hδ hK hM P (B w₀) (A w) (B w)
      r1 t1 (r3.trans hLK) (t3.trans hLK) (t2.trans hLK) (hBud w₀ hw₀).1 (hBud w₀ hw₀).2.1 (hBud w (hVW hw)).1 (hBud w (hVW hw)).2.1
      (hBud w₀ hw₀).2.2 (hBud w (hVW hw)).2.2 (hVM w hw).1 (hVM w hw).2
  obtain ⟨w,hw⟩:=hVne
  have hDub:spN δ (P+P) ≤ K^100*spN δ P:=(hTransfer w hw).1
  have hGood(c:ℝ)(hc:c∈C):spGood δ (K^100) P c:=by
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hc
    exact (hTransfer v hv).2
  obtain ⟨C',hC',hCB,hNC,hG⟩:=osProduct_unit_slopes hδ hL (one_le_pow₀ (by linarith:1 ≤ K)) (by positivity)
    P C hP hC hCL hCnc' hDub hGood
  have hPower:1026*(2*K^100)^12 ≤ L^180010:=by
    dsimp[K]
    rw [mul_pow,←pow_mul,←pow_mul,show 150*100*12=180000 by norm_num,←mul_assoc]
    have H:(1026:ℝ)*2^12 ≤ L^10:=by
      have H':(1000:ℝ)^10 ≤ L^10:=pow_le_pow_left₀ (by norm_num) hL _
      exact (by norm_num:(1026:ℝ)*2^12 ≤ 1000^10).trans H'
    exact (mul_le_mul_of_nonneg_right H (by positivity)).trans_eq (by rw [←pow_add] <;> norm_num)
  have hDubP:K^100 ≤ L^180010:=by dsimp[K];rw [←pow_mul];exact pow_le_pow_right₀ hL1 (by norm_num)
  refine ⟨P,C',hP,hC',hPG,fun x hx=>osAxisSet_bounded D hu x (hAX w₀ hx),hCB,hPC,hPNC,?_,?_,?_⟩
  · simpa only [←pow_add] using hNC
  · exact hDub.trans (mul_le_mul_of_nonneg_right hDubP (spN_nonneg _ _))
  · intro c hc
    exact (hG c hc).trans (mul_le_mul_of_nonneg_right hPower (spN_nonneg _ _))

end
end R532
