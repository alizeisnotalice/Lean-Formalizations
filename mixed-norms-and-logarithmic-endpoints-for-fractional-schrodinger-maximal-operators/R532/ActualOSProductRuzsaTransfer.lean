module
public import R532.ActualOSProductRuzsaBudget
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

theorem osProduct_cross_diff {δ K M:ℝ}(hK:2 ≤ K)(hM:0 < M)
    (A B:Finset ℝ)(p q:ℕ)(hA:spN δ (A-A) ≤ K^p*M)(hB:spN δ (B-B) ≤ K^p*M)
    (hI:M ≤ K^q*spN δ (A∩B)):
    spN δ (A-B) ≤ K^(q+p+p+3)*M:=by
  have h1:spN δ (A-(A∩B)) ≤ K^p*M:=
    (spN_mono δ (by gcongr; exact Finset.inter_subset_left)).trans hA
  have h2:spN δ (B-(A∩B)) ≤ K^p*M:=
    (spN_mono δ (by gcongr; exact Finset.inter_subset_right)).trans hB
  exact osProduct_ratio_budget hK hM (spN_nonneg _ _) (spN_nonneg _ _) (spN_nonneg _ _) (spN_nonneg _ _) q p p hI h1 h2
    (spN_triangle_sub δ A (A∩B) B)

theorem osProduct_negSum (A B:Finset ℝ):(-B)-A= -(A+B):=by rw [sub_eq_add_neg,neg_add,add_comm]

theorem osProduct_doubleNegSub (A B:Finset ℝ):(-A)-(-B)=B-A:=by rw [sub_eq_add_neg,neg_neg,add_comm,sub_eq_add_neg]

/-- The exact robust Ruzsa transfer associated with a shared large
BSG rectangle. The scalar is a genuine ratio to the *same* fixed
reference direction. -/
theorem osProduct_Ruzsa_transfer {δ K M l₀ l:ℝ}(hδ:0 < δ)(hK:2 ≤ K)(hM:0 < M)
    (A B X Y:Finset ℝ)
    (h₀:l₀≠0)(hl:l≠0)(hInv₀:|l₀⁻¹| ≤ K)(hInv:|l⁻¹| ≤ K)(hL:|l| ≤ K)
    (hA:M ≤ K*spN δ A)(hB:M ≤ K*spN δ B)(hX:M ≤ K*spN δ X)(hY:M ≤ K*spN δ Y)
    (hAB:spN δ (A+ spDil l₀ B) ≤ K*M)(hXY:spN δ (X+ spDil l Y) ≤ K*M)
    (hI:M ≤ K^13*spN δ (A∩X))(hJ:M ≤ K^13*spN δ (B∩Y)):
    spN δ (A+A) ≤ K^100*spN δ A ∧
    spGood δ (K^100) A (-l/l₀):=by
  have hK0:0 < K:=by linarith
  have hK1:1 ≤ K:=by linarith
  obtain ⟨hAA,hBB,hAd⟩:=osProduct_difference_control hδ hK hM A B h₀ hInv₀ hA hB hAB
  obtain ⟨hXX,hYY,hXd⟩:=osProduct_difference_control hδ hK hM X Y hl hInv hX hY hXY
  have hAX:spN δ (A-X) ≤ K^34*M:=osProduct_cross_diff hK hM A X 9 13 hAA hXX hI
  have hYB:spN δ (Y-B) ≤ K^36*M:=by
    apply osProduct_cross_diff hK hM Y B 10 13 hYY hBB
    simpa only [Finset.inter_comm] using hJ
  let U:=spDil l Y
  let V:=spDil l B
  have hNU:M ≤ K^4*spN δ (-U):=by
    have H:=osProduct_dil_lower_budget (a:=-l) hδ hK hM Y 1 (neg_ne_zero.mpr hl) (by simpa using hInv) (by simpa using hY)
    rwa [spDil_neg] at H
  have hNV:M ≤ K^4*spN δ (-V):=by
    have H:=osProduct_dil_lower_budget (a:=-l) hδ hK hM B 1 (neg_ne_zero.mpr hl) (by simpa using hInv) (by simpa using hB)
    rwa [spDil_neg] at H
  have hUX:spN δ ((-U)-X) ≤ K^2*M:=by
    rw [osProduct_negSum]
    calc
      _ ≤ 2*spN δ (X+U):=spN_neg_upper δ _
      _ ≤ 2*(K*M):=mul_le_mul_of_nonneg_left hXY (by norm_num)
      _ ≤ K*(K*M):=by gcongr
      _=_:=by ring
  have hAU:spN δ (A+U) ≤ K^40*M:=by
    have H:=osProduct_ratio_budget hK hM (spN_nonneg δ (A-(-U))) (spN_nonneg δ X)
      (spN_nonneg δ (A-X)) (spN_nonneg δ ((-U)-X)) 1 34 2
      (by simpa using hX) hAX hUX (spN_triangle_sub δ A X (-U))
    rwa [sub_neg_eq_add] at H
  have hVU:spN δ ((-V)-(-U)) ≤ K^39*M:=by
    rw [osProduct_doubleNegSub,←spDil_sub]
    exact osProduct_dil_budget hδ hK hM (Y-B) 36 hL hYB
  have hAV:spN δ (A+V) ≤ K^86*M:=by
    have H:=osProduct_ratio_budget hK hM (spN_nonneg δ (A-(-V))) (spN_nonneg δ (-U))
      (spN_nonneg δ (A-(-U))) (spN_nonneg δ ((-V)-(-U))) 4 40 39
      hNU (by simpa only [sub_neg_eq_add] using hAU) hVU (spN_triangle_sub δ A (-U) (-V))
    rwa [sub_neg_eq_add] at H
  let a:=l/l₀
  have ha:|a| ≤ K^2:=by
    dsimp[a]
    rw [div_eq_mul_inv,abs_mul,pow_two]
    exact mul_le_mul hL hInv₀ (abs_nonneg _) hK0.le
  have hScale:spDil a (A+ spDil l₀ B)=spDil a A+V:=by
    rw [spDil_add,spDil_comp,show a*l₀=l by dsimp[a];field_simp]
  have hD:spN δ (spDil a A+V) ≤ K^6*M:=by
    rw [←hScale]
    calc
      _ ≤ (2*|a|+3)*spN δ (A+ spDil l₀ B):=spN_dil_upper hδ _ _
      _ ≤ K^5*(K*M):=mul_le_mul (osProduct_dil_factor2 hK ha) hAB (spN_nonneg _ _) (by positivity)
      _=_:=by ring
  have hFinal:spN δ (A- spDil a A) ≤ K^99*M:=
    osProduct_ratio_budget hK hM (spN_nonneg _ _) (spN_nonneg _ _) (spN_nonneg _ _) (spN_nonneg _ _)
      4 86 6 hNV (by simpa only [sub_neg_eq_add] using hAV)
      (by simpa only [sub_neg_eq_add] using hD) (spN_triangle_sub δ A (-V) (spDil a A))
  have hRel:K^99*M ≤ K^100*spN δ A:=by
    calc
      _ ≤ K^99*(K*spN δ A):=mul_le_mul_of_nonneg_left hA (by positivity)
      _=_:=by ring
  constructor
  · apply hAd.trans
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 (by norm_num:22 ≤ 99)) hM.le).trans hRel
  · unfold spGood
    rw [show -l/l₀=-a by dsimp[a];ring,spDil_neg,←sub_eq_add_neg]
    exact hFinal.trans hRel

end
end R532
