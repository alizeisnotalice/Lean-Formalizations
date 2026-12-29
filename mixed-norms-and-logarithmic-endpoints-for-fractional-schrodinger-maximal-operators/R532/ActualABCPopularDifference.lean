module
public import R532.ActualABCDifference
public import R532.ActualABCMetricPlunnecke

@[expose] public section
namespace R532
open Finset
open scoped Classical Pointwise BigOperators
noncomputable section
set_option maxHeartbeats 1000000

theorem abc_difference_popular {d K:ℝ}(hd:0<d)(hK:0<K)(A X B C:Finset ℝ)
    (hX:X⊆A)(hA:A.Nonempty)(hB:B.Nonempty)(hC:C.Nonempty)(hhalf:(A.card:ℝ)/2≤X.card)
    (hSep:∀a∈X,∀b∈X,a≠b→d≤|a-b|)
    (hSmall:∀c∈C,spN d (A+abcDil c B)≤K*A.card)
    (E:Finset (ℝ×ℝ))(hE:(E.card:ℝ)≤(B.card:ℝ)^2/(8*K)):
    ∃b∈B,∃b'∈B,(b,b')∉E∧∃a∈X,(C.card:ℝ)/(8*K)≤(abcGoodC d X C a b b').card := by
  let D:=B×ˢB
  let F(q:ℝ×ℝ):=∑a∈X,((abcGoodC d X C a q.1 q.2).card:ℝ)
  have ha:0<(A.card:ℝ):=by exact_mod_cast hA.card_pos
  have hx:0<(X.card:ℝ):=by linarith
  have hb:0<(B.card:ℝ):=by exact_mod_cast hB.card_pos
  have hc:0<(C.card:ℝ):=by exact_mod_cast hC.card_pos
  have hTot:=abc_difference_total hd hK A X B C hX hA hhalf hSep hSmall
  have hTot':((X.card:ℝ)*(B.card:ℝ)^2*C.card)/(2*K)≤∑q∈D,F q:=by
    simpa only [D,Finset.sum_product,F] using hTot
  by_contra hNo
  push_neg at hNo
  have hBound(q:ℝ×ℝ):F q≤(X.card:ℝ)*C.card:=by
    calc
      _≤∑a∈X,(C.card:ℝ):=Finset.sum_le_sum (fun a ha=>by exact_mod_cast Finset.card_filter_le _ _)
      _=_:=by simp [nsmul_eq_mul]
  have hGood(q:ℝ×ℝ)(hq:q∈D)(hn:q∉E):F q≤(X.card:ℝ)*(C.card/(8*K)):=by
    obtain ⟨h1,h2⟩:=Finset.mem_product.mp hq
    calc
      _≤∑a∈X,(C.card:ℝ)/(8*K):=Finset.sum_le_sum (fun a ha=>(hNo q.1 h1 q.2 h2 hn a ha).le)
      _=_:=by simp [nsmul_eq_mul]
  let bad:=D.filter (fun q=>q∈E)
  let good:=D.filter (fun q=>q∉E)
  have hbad:(bad.card:ℝ)≤(B.card:ℝ)^2/(8*K):=by
    have h : (bad.card:ℝ)≤E.card := by exact_mod_cast (Finset.card_le_card (show bad⊆E from fun q hq=>(Finset.mem_filter.mp hq).2))
    exact h.trans hE
  have hgood:(good.card:ℝ)≤(B.card:ℝ)^2:=by
    have HH:good.card≤D.card:=Finset.card_filter_le _ _
    have H:(good.card:ℝ)≤D.card:=by exact_mod_cast HH
    simpa [D,Finset.card_product,Nat.cast_mul,pow_two] using H
  have hBadSum:∑q∈bad,F q≤(B.card:ℝ)^2/(8*K)*((X.card:ℝ)*C.card):=by
    calc
      _≤∑q∈bad,(X.card:ℝ)*C.card:=Finset.sum_le_sum fun q hq=>hBound q
      _=bad.card*((X.card:ℝ)*C.card):=by simp [nsmul_eq_mul]
      _≤_:=mul_le_mul_of_nonneg_right hbad (by positivity)
  have hGoodSum:∑q∈good,F q≤(B.card:ℝ)^2*((X.card:ℝ)*(C.card/(8*K))):=by
    calc
      _≤∑q∈good,(X.card:ℝ)*(C.card/(8*K)):=Finset.sum_le_sum (fun q hq=>hGood q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
      _=good.card*((X.card:ℝ)*(C.card/(8*K))):=by simp [nsmul_eq_mul]
      _≤_:=mul_le_mul_of_nonneg_right hgood (by positivity)
  have hEq:∑q∈bad,F q+∑q∈good,F q=∑q∈D,F q:=Finset.sum_filter_add_sum_filter_not D (fun q=>q∈E) F
  have hUpper:∑q∈D,F q≤((X.card:ℝ)*(B.card:ℝ)^2*C.card)/(4*K):=by
    rw [←hEq]
    exact (add_le_add hBadSum hGoodSum).trans_eq (by ring)
  have hPositive:0<((X.card:ℝ)*(B.card:ℝ)^2*C.card)/(4*K):=by positivity
  have hTwice:((X.card:ℝ)*(B.card:ℝ)^2*C.card)/(2*K)=2*(((X.card:ℝ)*(B.card:ℝ)^2*C.card)/(4*K)):=by ring
  linarith only [hTot',hUpper,hTwice,hPositive]

end
end R532
