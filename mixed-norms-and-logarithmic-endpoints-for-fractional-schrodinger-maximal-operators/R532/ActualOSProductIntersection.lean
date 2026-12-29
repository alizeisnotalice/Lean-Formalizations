module
public import R532.ActualSPAllScales
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

variable {α β:Type*}

def osProductGoodPair (A:Finset α)(E:α→β→Prop)(Bad:β→β→Prop)(d:ℝ)(u v:β):Prop:=
  ¬ Bad u v ∧ d^2*(A.card:ℝ)/4  ≤  ((bsgCommonA A E u v).card:ℝ)

/-- True finite common-intersection selection, avoiding bad direction pairs.
Every member of the retained row yields a large intersection with the
same first direction. No common-projection subset assumed. -/
theorem osProduct_intersection_star (A:Finset α)(C:Finset β)(E:α→β→Prop)(Bad:β→β→Prop)
    (hA:A.Nonempty)(hC:C.Nonempty){d:ℝ}(hd:0 < d)(hd1:d ≤ 1)
    (hDense:∀c∈C,d*(A.card:ℝ) ≤ ((bsgNbrA A E c).card:ℝ))
    (hBad:∀c∈C,((C.filter (Bad c)).card:ℝ) ≤ (d^2/4)*(C.card:ℝ)):
    ∃u∈C,∃D⊆C,(d^2/2)*(C.card:ℝ) ≤ (D.card:ℝ)∧
      ∀v∈D,¬Bad u v∧d^2*(A.card:ℝ)/4  ≤  ((bsgCommonA A E u v).card:ℝ):=by
  let a:ℝ:=A.card
  let c:ℝ:=C.card
  let F(p:β × β):ℝ:=(bsgCommonA A E p.1 p.2).card
  let P:=C ×ˢ C
  let G:=P.filter (fun p=>osProductGoodPair A E Bad d p.1 p.2)
  let B:=P.filter (fun p=>Bad p.1 p.2)
  have ha:0 < a:=by dsimp[a];exact_mod_cast hA.card_pos
  have hc:0 < c:=by dsimp[c];exact_mod_cast hC.card_pos
  have hF(p:β × β):F p ≤ a:=by
    dsimp[F,a,bsgCommonA]
    exact_mod_cast Finset.card_filter_le _ _
  have hSum1:d*a*c ≤ bsgEdgeCount A C E:=by
    unfold bsgEdgeCount
    have hEq:(∑x∈A,((bsgNbrB C E x).card:ℝ))=∑y∈C,((bsgNbrA A E y).card:ℝ):=by
      simp_rw [bsgNbrA,bsgNbrB,bsgCard_filter_real]
      exact Finset.sum_comm
    rw [hEq]
    calc
      _=∑_y∈C,d*a:=by simp [c,mul_comm,mul_left_comm]
      _ ≤ _:=Finset.sum_le_sum hDense
  have hCS:(bsgEdgeCount A C E)^2 ≤  a*(∑p∈P,F p):=by
    dsimp[P,F,a]
    rw [bsgCommon_sum]
    exact sq_sum_le_card_mul_sum_sq
  have hSumLo:d^2*a*c^2 ≤ ∑p∈P,F p:=by
    have H:= (pow_le_pow_left₀ (by positivity:0 ≤ d*a*c) hSum1 2).trans hCS
    apply le_of_mul_le_mul_left _ ha
    nlinarith only [H]
  have hB:(B.card:ℝ) ≤ (d^2/4)*c^2:=by
    have hEq:(B.card:ℝ)=∑u∈C,((C.filter (Bad u)).card:ℝ):=by
      dsimp[B,P]
      rw [bsgCard_filter_real,Finset.sum_product]
      simp_rw [bsgCard_filter_real]
    rw [hEq]
    calc
      _ ≤ ∑_u∈C,(d^2/4)*c:=Finset.sum_le_sum hBad
      _=_:=by simp [c];ring
  have hPt(p:β × β)(hp:p∈P):F p  ≤  d^2*a/4+(if p∈B then a else 0)+(if p∈G then a else 0):=by
    by_cases hB':p∈B
    · simp [hB']
      split <;> linarith only [hF p,show 0 ≤ d^2*a/4 by positivity,ha]
    · by_cases hG':p∈G
      · simp [hB',hG'];linarith only [hF p,show 0 ≤ d^2*a/4 by positivity]
      · have hb':¬Bad p.1 p.2:=fun hh=>hB' (Finset.mem_filter.mpr ⟨hp,hh⟩)
        have hSmall:¬d^2*a/4 ≤ F p:= fun hh=>hG' (Finset.mem_filter.mpr ⟨hp,hb',hh⟩)
        simp [hB',hG']
        exact (lt_of_not_ge hSmall).le
  have hBP:B⊆P:=Finset.filter_subset _ _
  have hGP:G⊆P:=Finset.filter_subset _ _
  have hIndicator(S:Finset (β × β))(hSP:S⊆P):(∑p∈P,if p∈S then a else 0)=(S.card:ℝ)*a:=by
    rw [←Finset.sum_filter]
    have hEq:P.filter (fun p=>p∈S)=S:=by ext p;simp only [Finset.mem_filter];exact ⟨And.right,fun h=>⟨hSP h,h⟩⟩
    rw [hEq];simp
  have hUpper:(∑p∈P,F p) ≤ d^2*a*c^2/4+(B.card:ℝ)*a+(G.card:ℝ)*a:=by
    apply (Finset.sum_le_sum hPt).trans_eq
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hIndicator B hBP,hIndicator G hGP]
    dsimp[P,c]
    rw [Finset.sum_const,Finset.card_product,nsmul_eq_mul]
    push_cast;ring
  have hLarge:(d^2/2)*c^2 ≤ (G.card:ℝ):=by
    have H:=mul_le_mul_of_nonneg_right hB ha.le
    apply le_of_mul_le_mul_right _ ha
    nlinarith only [hSumLo,hUpper,H]
  let R(u:β):Finset β:=C.filter (osProductGoodPair A E Bad d u)
  have hRows:(G.card:ℝ)=∑u∈C,((R u).card:ℝ):=by
    dsimp[G,P,R]
    rw [bsgCard_filter_real,Finset.sum_product]
    simp_rw [bsgCard_filter_real]
  have hPick:∃u∈C,(d^2/2)*c ≤ (R u).card:=by
    by_contra! hn
    have H:(∑u∈C,((R u).card:ℝ)) < ∑_u∈C,(d^2/2)*c:=
      Finset.sum_lt_sum_of_nonempty hC (fun u hu=>hn u hu)
    rw [←hRows] at H
    have H2:(∑_u∈C,(d^2/2)*c)=(d^2/2)*c^2:=by simp [c];ring
    rw [H2] at H
    exact (not_lt_of_ge hLarge) H
  obtain ⟨u,hu,hR⟩:=hPick
  exact ⟨u,hu,R u,Finset.filter_subset _ _,hR,fun v hv=>(Finset.mem_filter.mp hv).2⟩

end
end R532
