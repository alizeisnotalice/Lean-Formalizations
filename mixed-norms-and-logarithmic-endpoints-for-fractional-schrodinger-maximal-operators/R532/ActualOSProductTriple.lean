module
public import R532.ActualOSProductIntersection
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

variable {α β:Type*}

theorem osProduct_common_eq (A:Finset α)(F:β→Finset α)(u v:β)(hu:F u⊆A)(hv:F v⊆A):
    bsgCommonA A (fun a b=>a∈F b) u v=F u∩F v:=by
  ext x
  simp only [bsgCommonA,Finset.mem_filter,Finset.mem_inter]
  exact ⟨fun h=>h.2,fun h=>⟨hu h.1,h⟩⟩

/-- Actual common triple selection for the Appendix A.7 row families:
two fixed mutually admissible axes, many third directions, and a large
genuine intersection of all three rows on each such third direction. -/
theorem osProduct_triple_actual (A:Finset α)(C:Finset β)(F:β→Finset α)(Bad:β→β→Prop)
    (hA:A.Nonempty)(hC:C.Nonempty){d:ℝ}(hd:0 < d)(hd1:d ≤ 1)
    (hSub:∀c∈C,F c⊆A)(hDense:∀c∈C,d*(A.card:ℝ) ≤ ((F c).card:ℝ))
    (hBad:∀c∈C,((C.filter (Bad c)).card:ℝ) ≤ (d^6/256)*(C.card:ℝ)):
    ∃u∈C,∃v∈C,¬Bad u v∧∃D⊆C,(d^6/64)*(C.card:ℝ) ≤ (D.card:ℝ)∧
      ∀w∈D,¬Bad u w∧¬Bad v w∧(d^5/64)*(A.card:ℝ) ≤ ((F u∩F v∩F w).card:ℝ):=by
  let c:ℝ:=C.card
  let a:ℝ:=A.card
  have ha:0 < a:=by dsimp[a];exact_mod_cast hA.card_pos
  have hc:0 < c:=by dsimp[c];exact_mod_cast hC.card_pos
  have hE(z:β)(hz:z∈C): bsgNbrA A (fun p b=>p∈F b) z=F z:=by
    ext p
    simp only [bsgNbrA,Finset.mem_filter]
    exact ⟨And.right,fun h=>⟨hSub z hz h,h⟩⟩
  have hDense' : ∀z∈C,d*a ≤ ((bsgNbrA A (fun p b=>p∈F b) z).card:ℝ):=by
    intro z hz;rw [hE z hz];exact hDense z hz
  have hdPow : d^6/256 ≤ d^2/4:=by
    have H:=pow_le_pow_left₀ hd.le hd1 4
    have H':=mul_le_mul_of_nonneg_right H (sq_nonneg d)
    norm_num at H'
    nlinarith only [H',sq_nonneg d]
  have hBad' : ∀z∈C,((C.filter (Bad z)).card:ℝ) ≤ (d^2/4)*c:=
    fun z hz=>(hBad z hz).trans (mul_le_mul_of_nonneg_right hdPow hc.le)
  obtain ⟨u,hu,C₁,hC₁,hCard,hGood⟩:=osProduct_intersection_star A C (fun p b=>p∈F b) Bad hA hC hd hd1 hDense' hBad'
  let A₁:=F u
  let d₁:=d^2/4
  have hd₁:0 < d₁:=by dsimp[d₁];positivity
  have hd₁1:d₁ ≤ 1:=by
    dsimp[d₁]
    have H:d^2≤1:=by nlinarith only [mul_le_mul_of_nonneg_left hd1 hd.le,hd1]
    linarith
  have hA₁:A₁.Nonempty:=by
    apply Finset.card_pos.mp
    have H:0 < (A₁.card:ℝ):=(by positivity:0 < d*a).trans_le (hDense u hu)
    exact_mod_cast H
  have hC₁ne:C₁.Nonempty:=by
    apply Finset.card_pos.mp
    have H:0 < (C₁.card:ℝ):=(by positivity:0 < (d^2/2)*c).trans_le hCard
    exact_mod_cast H
  have hCommon(z:β)(hz:z∈C₁):¬Bad u z∧d₁*a ≤ ((A₁∩F z).card:ℝ):=by
    have H:=hGood z hz
    rw [osProduct_common_eq A F u z (hSub u hu) (hSub z (hC₁ hz))] at H
    refine ⟨H.1,?_⟩
    dsimp[d₁,a,A₁]
    rw [show d^2/4*(A.card:ℝ)=d^2*(A.card:ℝ)/4 by ring]
    exact H.2
  have hA₁card:(A₁.card:ℝ) ≤ a:=by dsimp[A₁,a];exact_mod_cast Finset.card_le_card (hSub u hu)
  have hE₁(z:β): bsgNbrA A₁ (fun p b=>p∈F b) z=A₁∩F z:=by
    ext p;simp [bsgNbrA]
  have hDense₁:∀z∈C₁,d₁*(A₁.card:ℝ) ≤ ((bsgNbrA A₁ (fun p b=>p∈F b) z).card:ℝ):=by
    intro z hz
    rw [hE₁]
    exact (mul_le_mul_of_nonneg_left hA₁card hd₁.le).trans (hCommon z hz).2
  have hBad₁ : ∀z∈C₁,((C₁.filter (Bad z)).card:ℝ) ≤ (d₁^2/4)*(C₁.card:ℝ):=by
    intro z hz
    have hBsub:C₁.filter (Bad z)⊆C.filter (Bad z):=fun a ha=>Finset.mem_filter.mpr ⟨hC₁ (Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩
    have H:((C₁.filter (Bad z)).card:ℝ) ≤ ((C.filter (Bad z)).card:ℝ):=by exact_mod_cast Finset.card_le_card hBsub
    apply H.trans
    apply (hBad z (hC₁ hz)).trans
    dsimp[d₁]
    have H:=mul_le_mul_of_nonneg_left hCard (show 0 ≤ (d^2/4)^2/4 by positivity)
    have H0:0 ≤ d^6*c:=by positivity
    nlinarith only [H,H0]
  obtain ⟨v,hv,D,hDC,hDCard,hDgood⟩:=
    osProduct_intersection_star A₁ C₁ (fun p b=>p∈F b) Bad hA₁ hC₁ne hd₁ hd₁1 hDense₁ hBad₁
  refine ⟨u,hu,v,hC₁ hv,(hCommon v hv).1,D,hDC.trans hC₁,?_,?_⟩
  · have H:=mul_le_mul_of_nonneg_left hCard (show 0 ≤ d₁^2/2 by positivity)
    dsimp[d₁] at H hDCard
    nlinarith only [H,hDCard]
  · intro w hw
    have h:=hDgood w hw
    refine ⟨(hCommon w (hDC hw)).1,h.1,?_⟩
    have hEq:bsgCommonA A₁ (fun p b=>p∈F b) v w=F u∩F v∩F w:=by
      ext p
      simp only [bsgCommonA,Finset.mem_filter,Finset.mem_inter,A₁]
      tauto
    rw [hEq] at h
    have H:=mul_le_mul_of_nonneg_left (hDense u hu) (show 0 ≤ d₁^2/4 by positivity)
    dsimp[d₁] at H h
    nlinarith only [H,h.2]

end
end R532
