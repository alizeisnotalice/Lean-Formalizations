module
public import R532.ActualOSProductScaleLedger
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 7000000

/-- Original OS29 Appendix A.7 finite product incidence improvement,
proved directly via actual rank-one sum-product and metric BSG.
The admitted horizontal interval [0,4) contains the source [0,3].
No planar projection theorem is assumed. -/
theorem osProduct_original_A7 {s τ:ℝ}(hs:0 < s)(hs1:s < 1)(hτ:0 < τ):
    ∃ε>0,∃n₀:ℕ,∀n≥n₀,∀D:OSProductConfig s τ ε n,
      (spPowDelta n)^(-2*s-ε) < (D.tubes.card:ℝ):=by
  let σ:ℝ:=(s+1)/2
  let κ:ℝ:=min s (min τ 1)
  have hσ0:0 ≤ σ:=by dsimp[σ];linarith
  have hσ:σ < 1:=by dsimp[σ];linarith
  have hκ:0 < κ:=by dsimp[κ];positivity
  have hκs:κ ≤ s:=min_le_left _ _
  have hκτ:κ ≤ τ:=(min_le_right _ _).trans (min_le_left _ _)
  have hκ1:κ ≤ 1:=(min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η,hη,N₀,hSP⟩:=spAllDyadic_actual hσ0 hσ hκ
  let B:ℝ:=100+100/τ
  have hB:100 ≤ B:=by
    dsimp[B]
    have H:0 < 100/τ:=by positivity
    linarith
  have hB0:0 < B:=by linarith
  have hBr:30/τ ≤ B:=by
    have H:0 ≤ 70/τ:=by positivity
    dsimp[B]
    linarith only [H,show (100:ℝ)/τ=30/τ+70/τ by ring]
  let ε:=min (τ/60) (min ((σ-s)/(2*B)) (η/(400000*B)))
  have hε:0 < ε:=by
    have H:0 < σ-s:=by dsimp[σ];linarith
    dsimp[ε];positivity
  have hεr:ε ≤ τ/60:=min_le_left _ _
  have hεs:ε ≤ (σ-s)/(2*B):=(min_le_right _ _).trans (min_le_left _ _)
  have hεη:ε ≤ η/(400000*B):=(min_le_right _ _).trans (min_le_right _ _)
  have hSmallS:B*ε+s ≤ σ:=by
    have H:ε*(2*B) ≤ σ-s:=(le_div_iff₀ (by positivity)).1 hεs
    linarith only [H,show 0 ≤ B*ε by positivity]
  have hSmallη:400000*(B*ε) ≤ η:=by
    have H:ε*(400000*B) ≤ η:=(le_div_iff₀ (by positivity)).1 hεη
    linarith
  have hRe:30*ε/τ ≤ 1:=by
    apply (div_le_iff₀ hτ).2
    linarith
  obtain ⟨j,hj⟩:=exists_nat_gt (10/ε+2/η)
  refine ⟨ε,hε,N₀+j+1,?_⟩
  intro n hn D
  by_contra! hContra
  let δ:=spPowDelta n
  let Y:ℝ:=δ^(-ε)
  let L:ℝ:=δ^(-(B*ε))
  let M:ℝ:=δ^(-s)
  let d:ℝ:=(Y^4)⁻¹
  let r:ℝ:=δ^(30*ε/τ)
  have hδ:=spPowDelta_pos n
  have hδ1:δ ≤ 1:=by unfold δ spPowDelta;exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hn0:0 < n:=by omega
  have hδlt:δ < 1:=spPowDelta_lt_one hn0
  have hY0:0 < Y:=Real.rpow_pos_of_pos hδ _
  have hM:0 < M:=Real.rpow_pos_of_pos hδ _
  have hL0:0 < L:=Real.rpow_pos_of_pos hδ _
  have hY:1000 ≤ Y:=by
    have hN:(10/ε+2/η) < (n:ℝ):=hj.trans_le (by exact_mod_cast (show j ≤ n by omega))
    have H:10/ε < (n:ℝ):=by linarith only [hN,show 0 < 2/η by positivity]
    have H':10 < (n:ℝ)*ε:=(div_lt_iff₀ hε).1 H
    calc
      _ ≤ (2:ℝ)^(10:ℝ):=by norm_num
      _ ≤ (2:ℝ)^((n:ℝ)*ε):=Real.rpow_le_rpow_of_exponent_le (by norm_num) H'.le
      _=Y:=by dsimp[Y,δ];rw [spPowDelta_rpow];congr 1;ring
  have hYP(k:ℕ)(hk:(k:ℝ) ≤ B):Y^k ≤ L:=by
    dsimp[Y,L]
    rw [←Real.rpow_natCast,←Real.rpow_mul hδ.le]
    apply Real.rpow_le_rpow_of_exponent_ge hδ hδ1
    have H:=mul_le_mul_of_nonneg_right hk hε.le
    linarith
  have hL25:Y^25≤L:=hYP 25 (by norm_num;linarith only [hB])
  have hY1:1≤Y:=by linarith
  have hY25:Y≤Y^25:=(pow_one Y).symm.le.trans (pow_le_pow_right₀ hY1 (show (1:ℕ)≤25 by norm_num))
  have hL:1000≤L:=hY.trans (hY25.trans hL25)
  have hδloss:Y ≤ L:=by simpa using hYP 1 (by norm_num;linarith only [hB])
  have hr:0 < r:=Real.rpow_pos_of_pos hδ _
  have hr1:r ≤ 1:=by
    dsimp[r]
    rw [←Real.rpow_zero δ]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by positivity)
  have hrδ:δ ≤ r:=by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hRe
  have hrL:1/L ≤ r:=by
    dsimp[L,r]
    rw [one_div,←Real.rpow_neg hδ.le,neg_neg]
    apply Real.rpow_le_rpow_of_exponent_ge hδ hδ1
    rw [show 30*ε/τ=(30/τ)*ε by ring]
    exact mul_le_mul_of_nonneg_right hBr hε.le
  have hRowPow:δ^(-s+ε)=M/Y:=by
    dsimp[M,Y]
    rw [Real.rpow_add hδ,show δ^(-ε)=(δ^ε)⁻¹ from Real.rpow_neg hδ.le ε,div_inv_eq_mul]
  have hUpperPow:δ^(-s-ε)=M*Y:=by
    dsimp[M,Y]
    rw [show -s-ε=-s+(-ε) by ring,Real.rpow_add hδ]
  have hTPow:δ^(-2*s-ε)=M^2*Y:=by
    dsimp[M,Y]
    rw [show -2*s-ε=(-s)*(2:ℝ)+(-ε) by ring,Real.rpow_add hδ,Real.rpow_mul hδ.le]
    rw [Real.rpow_two]
  have hBadPow:r^τ=(Y^30)⁻¹:=by
    dsimp[r,Y]
    rw [←Real.rpow_mul hδ.le,←Real.rpow_natCast,←Real.rpow_mul hδ.le,←Real.rpow_neg hδ.le]
    congr 1
    field_simp <;> norm_num
  have hTUpper:(D.tubes.card:ℝ) ≤ M^2*Y:=by rw [←hTPow];exact hContra
  have hRowLower(y:ℕ)(hy:y∈D.Y):M^2/(5*Y^2) ≤ ((D.row y).card:ℝ):=by
    have H:=osProduct_row_lower D hy
    rw [hRowPow] at H
    convert H using 1
    field_simp <;> ring
  have hYne:D.Y.Nonempty:=Finset.card_pos.mp (by
    have H:0 < (δ^(-τ+ε)):=Real.rpow_pos_of_pos hδ _
    exact_mod_cast H.trans_le D.Y_pos)
  obtain ⟨y,hy⟩:=hYne
  have hTLower:M^2/(5*Y^2) ≤ (D.tubes.card:ℝ):=(hRowLower y hy).trans
    (by exact_mod_cast Finset.card_le_card (osProduct_row_subset D hy))
  have hRowUpper(y:ℕ)(hy:y∈D.Y):((D.X y).card:ℝ) ≤ M*Y:=by rw [←hUpperPow];exact D.X_upper y hy
  obtain ⟨hd,hd1,hDt,hMass,hDirs,_,_,hBadScalar⟩:=
    osProduct_scale_scalar hY hL25 hM hTLower hTUpper (hRowUpper y hy)
  have hDense(y:ℕ)(hy:y∈D.Y):d*(D.tubes.card:ℝ) ≤ (D.row y).card:=hDt.trans (hRowLower y hy)
  have hBad(y:ℕ)(hy:y∈D.Y):(((D.Y).filter (fun z:ℕ=>|δ*(y:ℝ)-δ*(z:ℝ)| < r)).card:ℝ) ≤ (d^6/256)*D.Y.card:=by
    have hSub:D.Y.filter (fun z:ℕ=>|δ*(y:ℝ)-δ*(z:ℝ)| < r)⊆D.Y.filter (fun z:ℕ=>|δ*(y:ℝ)-δ*(z:ℝ)| ≤ r):=
      fun z hz=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.le⟩
    have H:(((D.Y).filter (fun z:ℕ=>|δ*(y:ℝ)-δ*(z:ℝ)| < r)).card:ℝ) ≤ ((D.Y.filter (fun z:ℕ=>|δ*(y:ℝ)-δ*(z:ℝ)| ≤ r)).card:ℝ):=
      by exact_mod_cast Finset.card_le_card hSub
    apply H.trans
    apply (D.Y_nc r hrδ y hy).trans
    rw [hBadPow]
    exact mul_le_mul_of_nonneg_right hBadScalar (by positivity)
  have hRow(y:ℕ)(hy:y∈D.Y):49*Y*((D.X y).card:ℝ) ≤ L*M:=
    (osProduct_scale_scalar hY hL25 hM hTLower hTUpper (hRowUpper y hy)).2.2.2.2.2.1
  have hProj(y:ℕ)(hy:y∈D.Y):spN δ ((D.row y).image (osProductProj δ y)) ≤ L*M:=
    (osProduct_row_projection_count D hy).trans
      (osProduct_scale_scalar hY hL25 hM hTLower hTUpper (hRowUpper y hy)).2.2.2.2.2.2.1
  obtain ⟨A,C,hA,hC,hGrid,hABox,hCBox,hCard,hAnc,hCnc,hADub,hGood⟩:=osProduct_robust_actual
    hs hs1.le hκ hκs hκτ hε.le hL hM hd hd1 hr hr1 hrL D hδloss hDense hBad hMass hDirs hRow hProj
  have hSize:L*M ≤ (2:ℝ)^(σ*((n+4:ℕ):ℝ)):=by
    dsimp[L,M,δ]
    rw [spPowDelta_rpow,spPowDelta_rpow,←Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    have H:=mul_le_mul_of_nonneg_right hSmallS (show 0 ≤ (n:ℝ) by positivity)
    nlinarith only [H,hσ0]
  have hBudget:2*L^180010 ≤ (2:ℝ)^(η*((n+4:ℕ):ℝ)):=by
    dsimp[L,δ]
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity:0 ≤ spPowDelta n),spPowDelta_rpow]
    push_cast
    have H := Real.rpow_add (by norm_num:0<(2:ℝ)) (1:ℝ) (-(n:ℝ)*(-(B*ε)*180010))
    rw [Real.rpow_one] at H
    rw [←H]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hN:(10/ε+2/η) < (n:ℝ):=hj.trans_le (by exact_mod_cast (show j ≤ n by omega))
    have H1:2 < (n:ℝ)*η:=(div_lt_iff₀ hη).1 (by linarith only [hN,show 0 < 10/ε by positivity])
    have H2:=mul_le_mul_of_nonneg_right hSmallη (show 0 ≤ (n:ℝ) by positivity)
    have H3:0 ≤ (n:ℝ)*(B*ε):=by positivity
    push_cast
    nlinarith only [H1,H2,H3,hη]
  exact osProduct_rankone_bridge hκ hκ1 hη hL hM (by omega) hSP hSize hBudget A C hA hC hGrid hABox hCBox hCard hAnc hCnc hADub hGood

end
end R532
