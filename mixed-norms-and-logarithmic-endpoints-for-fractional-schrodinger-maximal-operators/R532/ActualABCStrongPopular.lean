module
public import R532.ActualABCStrongCollisions
public import R532.ActualABCMetricPlunnecke

@[expose] public section
namespace R532
open Finset
open scoped Classical Pointwise BigOperators
noncomputable section
set_option maxHeartbeats 1000000

theorem abc_strong_popular {d θ:ℝ}(hθ:0<θ)(X B C:Finset ℝ)
    (hX:X.Nonempty)(hB:B.Nonempty)(hC:C.Nonempty)
    (hTot:4*θ*(X.card:ℝ)*(B.card:ℝ)^2*C.card≤
      ∑b∈B,∑b'∈B,∑a∈X,((abcGoodC d X C a b b').card:ℝ))
    (E:Finset (ℝ×ℝ))(hE:(E.card:ℝ)≤θ*(B.card:ℝ)^2):
    ∃b∈B,∃b'∈B,(b,b')∉E∧∃a∈X,θ*(C.card:ℝ)≤(abcGoodC d X C a b b').card := by
  let D:=B×ˢB
  let F(w:ℝ×ℝ):=∑a∈X,((abcGoodC d X C a w.1 w.2).card:ℝ)
  have hx:0<(X.card:ℝ):=by exact_mod_cast hX.card_pos
  have hb:0<(B.card:ℝ):=by exact_mod_cast hB.card_pos
  have hc:0<(C.card:ℝ):=by exact_mod_cast hC.card_pos
  have hTot':4*θ*(X.card:ℝ)*(B.card:ℝ)^2*C.card≤∑w∈D,F w:=by
    simpa only[D,Finset.sum_product,F] using hTot
  by_contra hNo
  push_neg at hNo
  have hBound(q:ℝ×ℝ):F q≤(X.card:ℝ)*C.card:=by
    calc
      _≤∑a∈X,(C.card:ℝ):=Finset.sum_le_sum (fun a ha=>by exact_mod_cast Finset.card_filter_le _ _)
      _=_:=by simp [nsmul_eq_mul]
  have hGood(q:ℝ×ℝ)(hq:q∈D)(hn:q∉E):F q≤(X.card:ℝ)*(θ*(C.card:ℝ)):=by
    obtain ⟨h1,h2⟩:=Finset.mem_product.mp hq
    calc
      _≤∑a∈X,θ*(C.card:ℝ):=Finset.sum_le_sum (fun a ha=>(hNo q.1 h1 q.2 h2 hn a ha).le)
      _=_:=by simp [nsmul_eq_mul]
  let bad:=D.filter (fun q=>q∈E)
  let good:=D.filter (fun q=>q∉E)
  have hbad:(bad.card:ℝ)≤θ*(B.card:ℝ)^2:=by
    have h : (bad.card:ℝ)≤E.card := by exact_mod_cast (Finset.card_le_card (show bad⊆E from fun q hq=>(Finset.mem_filter.mp hq).2))
    exact h.trans hE
  have hgood:(good.card:ℝ)≤(B.card:ℝ)^2:=by
    have HH:good.card≤D.card:=Finset.card_filter_le _ _
    have H:(good.card:ℝ)≤D.card:=by exact_mod_cast HH
    simpa [D,Finset.card_product,Nat.cast_mul,pow_two] using H
  have hBadSum:∑q∈bad,F q≤θ*(B.card:ℝ)^2*((X.card:ℝ)*C.card):=by
    calc
      _≤∑q∈bad,(X.card:ℝ)*C.card:=Finset.sum_le_sum fun q hq=>hBound q
      _=bad.card*((X.card:ℝ)*C.card):=by simp [nsmul_eq_mul]
      _≤_:=mul_le_mul_of_nonneg_right hbad (by positivity)
  have hGoodSum:∑q∈good,F q≤(B.card:ℝ)^2*((X.card:ℝ)*(θ*(C.card:ℝ))):=by
    calc
      _≤∑q∈good,(X.card:ℝ)*(θ*(C.card:ℝ)):=Finset.sum_le_sum (fun q hq=>hGood q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
      _=good.card*((X.card:ℝ)*(θ*(C.card:ℝ))):=by simp [nsmul_eq_mul]
      _≤_:=mul_le_mul_of_nonneg_right hgood (by positivity)
  have hEq:∑q∈bad,F q+∑q∈good,F q=∑q∈D,F q:=Finset.sum_filter_add_sum_filter_not D (fun q=>q∈E) F
  have hUpper:∑w∈D,F w≤2*θ*(X.card:ℝ)*(B.card:ℝ)^2*C.card:=by
    rw[←hEq]
    exact (add_le_add hBadSum hGoodSum).trans_eq (by ring)
  have hPositive:0<θ*(X.card:ℝ)*(B.card:ℝ)^2*C.card:=by positivity
  linarith only[hTot',hUpper,hPositive]

end
end R532
