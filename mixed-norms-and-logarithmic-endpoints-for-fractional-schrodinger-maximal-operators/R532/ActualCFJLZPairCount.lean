module
public import R532.ActualCFJLZPairGeometry

@[expose] public section
namespace R532
open Set Finset MeasureTheory Filter
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 5000000

def cfjlzGoodPairs {A:Type*}[DecidableEq A](L:Finset A)(v:A → ℝ)(ρ:ℝ):Finset (A×A):=
  (L.product L).filter (fun ab=> ρ < |v ab.1-v ab.2|)

theorem cfjlz_good_pairs_lower {A:Type*}[DecidableEq A] {ρ:ℝ}(L:Finset A)(v:A → ℝ)
    (h:∀a∈L,((L.filter (fun b=> |v a-v b| ≤ ρ)).card:ℝ) ≤ (L.card:ℝ)/2):
    (L.card:ℝ)^2/2 ≤ ((cfjlzGoodPairs L v ρ).card:ℝ):=by
  unfold cfjlzGoodPairs
  rw [Finset.natCast_card_filter]
  change (L.card:ℝ)^2/2 ≤ ∑ab∈L×ˢL,if ρ < |v ab.1-v ab.2| then (1:ℝ) else 0
  rw [Finset.sum_product]
  have hRow:∀a∈L,(L.card:ℝ)/2 ≤ ∑b∈L,if ρ < |v a-v b| then (1:ℝ) else 0:=by
    intro a ha
    rw [Finset.sum_boole]
    have H:=Finset.card_filter_add_card_filter_not (s:=L) (p:=fun b=> |v a-v b| ≤ ρ)
    simp only [not_le] at H
    have HR:((L.filter (fun b=> |v a-v b| ≤ ρ)).card:ℝ)+((L.filter (fun b=> ρ < |v a-v b|)).card:ℝ)=L.card:=by exact_mod_cast H
    linarith [h a ha]
  calc
    _=∑a∈L,(L.card:ℝ)/2:=by simp [nsmul_eq_mul];ring
    _ ≤ _:=Finset.sum_le_sum hRow

/-- Exact pair double count. All pairs and their joint incidence sets
are formed from the same label families, with no assumption of uniform
row cardinality or pair selection. -/
theorem cfjlz_good_pairs_sum {A:Type*}[DecidableEq A] (P:Finset (ℝ×ℝ))
    (L:ℝ×ℝ → Finset A)(v:A → ℝ)(ρ:ℝ):
    ∑z∈P,((cfjlzGoodPairs (L z) v ρ).card:ℝ)=
      ∑ab∈(P.biUnion L).product (P.biUnion L),
        ((P.filter (fun z=> ab∈cfjlzGoodPairs (L z) v ρ)).card:ℝ):=by
  let U:=P.biUnion L
  have hSub:∀z∈P,cfjlzGoodPairs (L z) v ρ⊆U.product U:=by
    intro z hz ab hab
    obtain ⟨h,_⟩:=Finset.mem_filter.mp hab
    obtain ⟨ha,hb⟩:=Finset.mem_product.mp h
    exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨z,hz,ha⟩,Finset.mem_biUnion.mpr ⟨z,hz,hb⟩⟩
  have hZ:∀z∈P,((cfjlzGoodPairs (L z) v ρ).card:ℝ)=
      ∑ab∈U.product U,if ab∈cfjlzGoodPairs (L z) v ρ then (1:ℝ) else 0:=by
    intro z hz
    exact_mod_cast Finset.card_eq_sum_ite (hSub z hz)
  calc
    _=∑z∈P,∑ab∈U.product U,if ab∈cfjlzGoodPairs (L z) v ρ then (1:ℝ) else 0:=Finset.sum_congr rfl hZ
    _=∑ab∈U.product U,∑z∈P,if ab∈cfjlzGoodPairs (L z) v ρ then (1:ℝ) else 0:=Finset.sum_comm
    _=_:=by simp only [Finset.sum_boole,U]

theorem cfjlz_actual_good_pair_fiber {A:Type*}[DecidableEq A]
    {δ d F V ρ:ℝ}(hδ:0 < δ)(hd:0 < d)(hF:1 ≤ F)(hV:0 ≤ V)(hρ:0 < ρ)(hρ1:ρ ≤ 1)
    (P:Finset (ℝ×ℝ))(L:ℝ×ℝ → Finset A)(v b:A → ℝ)
    (hCount:∀q:ℝ×ℝ,∀r:ℝ,δ ≤ r → ((P.filter (fun z=> z∈cfjlzEuclideanBall q r)).card:ℝ) ≤ 35*(r/δ)^d)
    (hVb:∀z∈P,∀a∈L z,|v a| ≤ V)
    (hInc:∀z∈P,∀a∈L z,|z.1-z.2*v a-b a| ≤ F*δ)(ab:A×A):
    ((P.filter (fun z=> ab∈cfjlzGoodPairs (L z) v ρ)).card:ℝ) ≤ 35*((10+4*V)*F/ρ)^d:=by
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
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)

/-- The original CFJLZ same-label family pair counting bound for any
genuine finite geometric reference and exact relative two-ends row
condition at a separated pair scale rho. -/
theorem cfjlz_actual_pair_count_bound {A:Type*}[DecidableEq A]
    {δ d F V ρ u:ℝ}(hδ:0 < δ)(hd:0 < d)(hF:1 ≤ F)(hV:0 ≤ V)(hρ:0 < ρ)(hρ1:ρ ≤ 1)(hu:0 < u)
    (P:Finset (ℝ×ℝ))(L:ℝ×ℝ → Finset A)(v b:A → ℝ)
    (hCount:∀q:ℝ×ℝ,∀r:ℝ,δ ≤ r → ((P.filter (fun z=> z∈cfjlzEuclideanBall q r)).card:ℝ) ≤ 35*(r/δ)^d)
    (hU:∀z∈P,u ≤ (L z).card)(hVb:∀z∈P,∀a∈L z,|v a| ≤ V)
    (hInc:∀z∈P,∀a∈L z,|z.1-z.2*v a-b a| ≤ F*δ)
    (hPair:∀z∈P,∀a∈L z,(((L z).filter (fun b=> |v a-v b| ≤ ρ)).card:ℝ) ≤ ((L z).card:ℝ)/2):
    (P.card:ℝ)*u^2/2 ≤ 35*((10+4*V)*F/ρ)^d*((P.biUnion L).card:ℝ)^2:=by
  calc
    _=∑z∈P,u^2/2:=by simp [nsmul_eq_mul];ring
    _ ≤ ∑z∈P,((cfjlzGoodPairs (L z) v ρ).card:ℝ):=Finset.sum_le_sum (fun z hz=> (div_le_div_of_nonneg_right (pow_le_pow_left₀ hu.le (hU z hz) 2) (by norm_num)).trans (cfjlz_good_pairs_lower _ _ (hPair z hz)))
    _=∑ab∈(P.biUnion L).product (P.biUnion L),
        ((P.filter (fun z=> ab∈cfjlzGoodPairs (L z) v ρ)).card:ℝ):=cfjlz_good_pairs_sum P L v ρ
    _ ≤ ∑ab∈(P.biUnion L).product (P.biUnion L),35*((10+4*V)*F/ρ)^d:=
      Finset.sum_le_sum (fun ab _=> cfjlz_actual_good_pair_fiber hδ hd hF hV hρ hρ1 P L v b hCount hVb hInc ab)
    _=_:=by simp [Finset.card_product,nsmul_eq_mul];ring

end
end R532
