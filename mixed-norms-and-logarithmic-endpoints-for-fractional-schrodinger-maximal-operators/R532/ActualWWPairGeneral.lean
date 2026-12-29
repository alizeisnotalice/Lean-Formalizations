module
public import R532.ActualCFJLZSmallRowFinal
public import R532.ActualWWGridArea

@[expose] public section
namespace R532
open Set Finset MeasureTheory Filter
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 5000000

theorem ww_actual_good_pair_fiber {A:Type*}[DecidableEq A]
    {δ d F V ρ K:ℝ}(hδ:0 < δ)(hd:0 < d)(hK:0 ≤ K)(hF:1 ≤ F)(hV:0 ≤ V)(hρ:0 < ρ)(hρ1:ρ ≤ 1)
    (P:Finset (ℝ×ℝ))(L:ℝ×ℝ → Finset A)(v b:A → ℝ)
    (hCount:∀q:ℝ×ℝ,∀r:ℝ,δ ≤ r → ((P.filter (fun z=> z∈cfjlzEuclideanBall q r)).card:ℝ) ≤ K*(r/δ)^d)
    (hVb:∀z∈P,∀a∈L z,|v a| ≤ V)
    (hInc:∀z∈P,∀a∈L z,|z.1-z.2*v a-b a| ≤ F*δ)(ab:A×A):
    ((P.filter (fun z=> ab∈cfjlzGoodPairs (L z) v ρ)).card:ℝ) ≤ K*((10+4*V)*F/ρ)^d:=by
  let Q:=P.filter (fun z=> ab∈cfjlzGoodPairs (L z) v ρ)
  let R:ℝ:=(10+4*V)*F*δ/ρ
  have hR:δ ≤ R:=by
    have H:δ*ρ ≤ (10+4*V)*F*δ:=by
      have h1:δ*ρ ≤ δ*1:=mul_le_mul_of_nonneg_left hρ1 hδ.le
      have h2:1 ≤ (10+4*V)*F:=by nlinarith [mul_nonneg hV (sub_nonneg.mpr hF)]
      exact h1.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right h2 hδ.le)
    exact (le_div_iff₀ hρ).2 H
  by_cases hQ:Q.Nonempty
  · obtain ⟨z,hz⟩:=hQ
    have hzP: z∈P:=(Finset.mem_filter.mp hz).1
    obtain ⟨hzL,hzSep⟩:=Finset.mem_filter.mp (Finset.mem_filter.mp hz).2
    obtain ⟨hz₁,hz₂⟩:=Finset.mem_product.mp hzL
    have hSub:Q⊆P.filter (fun w=> w∈cfjlzEuclideanBall z R):=by
      intro w hw
      obtain ⟨hwP,hwG⟩:=Finset.mem_filter.mp hw
      obtain ⟨hwL,hwSep⟩:=Finset.mem_filter.mp hwG
      obtain ⟨hw₁,hw₂⟩:=Finset.mem_product.mp hwL
      exact Finset.mem_filter.mpr ⟨hwP,cfjlz_pair_common_ball hδ hF hV hρ hρ1
        (hVb z hzP ab.1 hz₁) hzSep (hInc z hzP ab.1 hz₁) (hInc z hzP ab.2 hz₂)
        (hInc w hwP ab.1 hw₁) (hInc w hwP ab.2 hw₂)⟩
    change (Q.card:ℝ) ≤ _
    have H:= (by exact_mod_cast Finset.card_le_card hSub : (Q.card:ℝ) ≤ (P.filter (fun w=> w∈cfjlzEuclideanBall z R)).card).trans (hCount z R hR)
    rw [show R/δ=(10+4*V)*F/ρ by dsimp[R];field_simp [hδ.ne',hρ.ne']] at H
    exact H
  · have hQ0:Q=∅:=Finset.not_nonempty_iff_eq_empty.mp hQ
    change (Q.card:ℝ) ≤ _
    rw [hQ0,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg hK (Real.rpow_nonneg (by positivity) _)

/-- The original CFJLZ same-label family pair counting bound for any
genuine finite geometric reference and exact relative two-ends row
condition at a separated pair scale rho. -/
theorem ww_actual_pair_count {A:Type*}[DecidableEq A]
    {δ d F V ρ u K:ℝ}(hδ:0 < δ)(hd:0 < d)(hK:0 ≤ K)(hF:1 ≤ F)(hV:0 ≤ V)(hρ:0 < ρ)(hρ1:ρ ≤ 1)(hu:0 < u)
    (P:Finset (ℝ×ℝ))(L:ℝ×ℝ → Finset A)(v b:A → ℝ)
    (hCount:∀q:ℝ×ℝ,∀r:ℝ,δ ≤ r → ((P.filter (fun z=> z∈cfjlzEuclideanBall q r)).card:ℝ) ≤ K*(r/δ)^d)
    (hU:∀z∈P,u ≤ (L z).card)(hVb:∀z∈P,∀a∈L z,|v a| ≤ V)
    (hInc:∀z∈P,∀a∈L z,|z.1-z.2*v a-b a| ≤ F*δ)
    (hPair:∀z∈P,∀a∈L z,(((L z).filter (fun b=> |v a-v b| ≤ ρ)).card:ℝ) ≤ ((L z).card:ℝ)/2):
    (P.card:ℝ)*u^2/2 ≤ K*((10+4*V)*F/ρ)^d*((P.biUnion L).card:ℝ)^2:=by
  calc
    _=∑z∈P,u^2/2:=by simp [nsmul_eq_mul];ring
    _ ≤ ∑z∈P,((cfjlzGoodPairs (L z) v ρ).card:ℝ):=Finset.sum_le_sum (fun z hz=> (div_le_div_of_nonneg_right (pow_le_pow_left₀ hu.le (hU z hz) 2) (by norm_num)).trans (cfjlz_good_pairs_lower _ _ (hPair z hz)))
    _=∑ab∈(P.biUnion L).product (P.biUnion L),
        ((P.filter (fun z=> ab∈cfjlzGoodPairs (L z) v ρ)).card:ℝ):=cfjlz_good_pairs_sum P L v ρ
    _ ≤ ∑ab∈(P.biUnion L).product (P.biUnion L),K*((10+4*V)*F/ρ)^d:=
      Finset.sum_le_sum (fun ab _=> ww_actual_good_pair_fiber hδ hd hK hF hV hρ hρ1 P L v b hCount hVb hInc ab)
    _=_:=by simp [Finset.card_product,nsmul_eq_mul];ring

theorem ww_pair_count_large {δ d K:ℝ}(hδ:0 < δ)(hδ1:δ ≤ 1)(hd:0 < d)(hK:0 ≤ K)
    (P:Finset (ℝ×ℝ))(hBox:(↑P:Set (ℝ×ℝ))⊆Set.Icc (0:ℝ) 1 ×ˢ Set.Icc 0 1)
    (hCount:∀q : ℝ × ℝ, ∀r : ℝ, δ ≤ r → r ≤ 1 → ((P.filter (fun z=> z∈cfjlzEuclideanBall q r)).card:ℝ) ≤ K*(r/δ)^d):
    (P.card:ℝ) ≤ K*(1/δ)^d∧
    ∀q : ℝ × ℝ, ∀r : ℝ, δ ≤ r → ((P.filter (fun z=> z∈cfjlzEuclideanBall q r)).card:ℝ) ≤ K*(r/δ)^d:=by
  have hP:(P.card:ℝ) ≤ K*(1/δ)^d:=by
    have H:=hCount (1/2,1/2) 1 hδ1 le_rfl
    have he:P.filter (fun z=> z∈cfjlzEuclideanBall (1/2,1/2) 1)=P:=Finset.filter_true_of_mem (fun z hz=> cfjlzClosedSquare_ball (hBox hz))
    rwa [he] at H
  refine ⟨hP,?_⟩
  intro q r hr
  by_cases h:r ≤ 1
  · exact hCount q r hr h
  · exact (by exact_mod_cast Finset.card_filter_le P _ : (_:ℝ) ≤ P.card).trans
      (hP.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
        (le_of_not_ge h) hδ.le) hd.le) hK))

end
end R532
