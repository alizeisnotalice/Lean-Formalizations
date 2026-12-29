module
public import R532.ActualBSGDependentChoice

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

variable {α β:Type*}

def bsgBadDegree (U:Finset α)(B:Finset β)(E:α → β → Prop)(τ:ℝ)(a:α):Finset α:=
  U.filter (fun z=>((bsgCommonB B E a z).card:ℝ)<τ*B.card)

theorem bsgBadDegree_sum (U:Finset α)(B:Finset β)(E:α → β → Prop)(τ:ℝ):
    (∑a∈U,((bsgBadDegree U B E τ a).card:ℝ))=((bsgBadPairs U B E τ).card:ℝ):=by
  have he(a:α):((bsgBadDegree U B E τ a).card:ℝ)=
      ∑z∈U,if ((bsgCommonB B E a z).card:ℝ)<τ*B.card then (1:ℝ) else 0:=
    bsgCard_filter_real U (fun z=>((bsgCommonB B E a z).card:ℝ)<τ*B.card)
  simp_rw [he]
  calc
    _ = ∑p∈U ×ˢ U,if ((bsgCommonB B E p.1 p.2).card:ℝ)<τ*B.card then (1:ℝ) else 0 := (Finset.sum_product U U _).symm
    _ = _ := (bsgCard_filter_real (U ×ˢ U) (fun p=>((bsgCommonB B E p.1 p.2).card:ℝ)<τ*B.card)).symm

theorem bsgReal_filtered_mass {ι:Type*}(I:Finset ι)(f:ι → ℝ)(h0:∀i∈I,0 ≤ f i){r:ℝ}:
    r*((I.filter (fun i=>r<f i)).card:ℝ) ≤ ∑i∈I,f i:=by
  calc
    _ = ∑ _i∈I.filter (fun i=>r<f i),r:=by simp [nsmul_eq_mul,mul_comm]
    _  ≤  ∑i∈I.filter (fun i=>r<f i),f i:=Finset.sum_le_sum (fun i hi=>(Finset.mem_filter.mp hi).2.le)
    _  ≤  _:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _=>h0 i hi)

theorem bsgReal_trim_complement {ι:Type*}(I:Finset ι)(p:ι → Prop):
    ((I.filter p).card:ℝ)+((I.filter (fun i=>¬p i)).card:ℝ)=I.card:=by
  exact_mod_cast Finset.card_filter_add_card_filter_not (s:=I) p

/-- True many good vertices and many right neighbors from the
dependent-choice bad-pair bound, with all finite cardinal
inequalities derived by explicit counting. -/
theorem bsgGoodSubsets (U:Finset α)(B:Finset β)(E:α → β → Prop)
    (hU:U.Nonempty)(hB:B.Nonempty){τ:ℝ}(hτ:0<τ)(hτ1:τ ≤ 1)
    (hBad:((bsgBadPairs U B E τ).card:ℝ) ≤ τ/32*(U.card:ℝ)^2):
    ∃A':Finset α,∃B':Finset β,A' ⊆ U∧B' ⊆ B∧(U.card:ℝ)/2 ≤ (A'.card:ℝ)∧
      τ*(B.card:ℝ)/4 ≤ (B'.card:ℝ)∧
      (∀a∈A',((bsgBadDegree U B E τ a).card:ℝ) ≤ τ*(U.card:ℝ)/8)∧
      (∀b∈B',τ*(U.card:ℝ)/4 ≤ ((bsgNbrA U E b).card:ℝ)):=by
  let u:ℝ:=U.card
  let b:ℝ:=B.card
  let A':=U.filter (fun a=>((bsgBadDegree U B E τ a).card:ℝ) ≤ τ*u/8)
  let Aprod:=U.filter (fun a=>τ*u/8<((bsgBadDegree U B E τ a).card:ℝ))
  let B':=B.filter (fun z=>τ*u/4 ≤ ((bsgNbrA U E z).card:ℝ))
  have hu:0<u:=by dsimp[u];exact_mod_cast Finset.card_pos.mpr hU
  have hb:0<b:=by dsimp[b];exact_mod_cast Finset.card_pos.mpr hB
  have hAprod:(τ*u/8)*(Aprod.card:ℝ) ≤ τ/32*u^2:=by
    have H:=bsgReal_filtered_mass U (fun a=>((bsgBadDegree U B E τ a).card:ℝ)) (fun _ _=>by positivity) (r:=τ*u/8)
    rw [bsgBadDegree_sum] at H
    exact H.trans hBad
  have hAprod':(Aprod.card:ℝ) ≤ u/4:=by
    apply le_of_mul_le_mul_left _ (show 0<τ*u/8 by positivity)
    nlinarith only [hAprod]
  have hAcard:((A'.card:ℝ)+(Aprod.card:ℝ))=u:=by
    have he:Aprod=U.filter (fun a=>¬((bsgBadDegree U B E τ a).card:ℝ) ≤ τ*u/8):=by ext a;simp [Aprod,not_le]
    rw [he]
    exact bsgReal_trim_complement U _
  have hAhalf:u/2 ≤ (A'.card:ℝ):=by linarith only [hAprod',hAcard,hu]
  let Good:=(U ×ˢ U).filter (fun p=>τ*b ≤ ((bsgCommonB B E p.1 p.2).card:ℝ))
  have hGoodCard:(Good.card:ℝ) ≥ u^2/2:=by
    have he:((Good.card:ℝ)+((bsgBadPairs U B E τ).card:ℝ))=u^2:=by
      have he:(bsgBadPairs U B E τ)=(U ×ˢ U).filter (fun p=>¬τ*b ≤ ((bsgCommonB B E p.1 p.2).card:ℝ)):=by ext p;simp [bsgBadPairs,b,not_le]
      rw [he]
      simpa only [u,Finset.card_product,Nat.cast_mul,pow_two] using bsgReal_trim_complement (U ×ˢ U) (fun p=>τ*b ≤ ((bsgCommonB B E p.1 p.2).card:ℝ))
    have hh:τ/32*u^2 ≤ u^2/2:=by nlinarith only [mul_le_mul_of_nonneg_right hτ1 (sq_nonneg u)]
    linarith only [he,hBad,hh]
  have hSumA:(∑a∈U ×ˢ U,((bsgCommonB B E a.1 a.2).card:ℝ)) ≥ τ*b*(u^2/2):=by
    calc
      _  ≥  ∑a∈Good,((bsgCommonB B E a.1 a.2).card:ℝ):=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>by positivity)
      _  ≥  ∑_a∈Good,τ*b:=Finset.sum_le_sum (fun a ha=>(Finset.mem_filter.mp ha).2)
      _ = τ*b*(Good.card:ℝ):=by simp [nsmul_eq_mul,mul_comm]
      _  ≥  _:=mul_le_mul_of_nonneg_left hGoodCard (by positivity)
  have hSumA':(∑z∈B,((bsgNbrA U E z).card:ℝ)^2) ≥ τ*b*(u^2/2):=by
    have H:=bsgCommon_sum B U (fun b a=>E a b)
    change (∑a∈U ×ˢ U,((bsgCommonB B E a.1 a.2).card:ℝ))=∑z∈B,((bsgNbrA U E z).card:ℝ)^2 at H
    exact H ▸ hSumA
  have hNbr(z:β):((bsgNbrA U E z).card:ℝ) ≤ u:=by dsimp[u,bsgNbrA];exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hSumB:(∑z∈B,((bsgNbrA U E z).card:ℝ)^2) ≤ u*(∑z∈B,((bsgNbrA U E z).card:ℝ)):=by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun z _=>by rw [pow_two];exact mul_le_mul_of_nonneg_right (hNbr z) (by positivity))
  have hLower:τ*b*u/2 ≤ ∑z∈B,((bsgNbrA U E z).card:ℝ):=by
    apply le_of_mul_le_mul_left _ hu
    nlinarith only [hSumA',hSumB]
  have hUpper:(∑z∈B,((bsgNbrA U E z).card:ℝ)) ≤ u*(B'.card:ℝ)+(τ*u/4)*b:=by
    let D:=B.filter (fun z=>¬τ*u/4 ≤ ((bsgNbrA U E z).card:ℝ))
    have he:∑z∈B,((bsgNbrA U E z).card:ℝ)=
      (∑z∈B',((bsgNbrA U E z).card:ℝ))+(∑z∈D,((bsgNbrA U E z).card:ℝ)):=by
      exact (Finset.sum_filter_add_sum_filter_not B (fun z=>τ*u/4 ≤ ((bsgNbrA U E z).card:ℝ)) _).symm
    rw [he]
    have hB1:∑z∈B',((bsgNbrA U E z).card:ℝ) ≤ u*(B'.card:ℝ):=by
      exact (Finset.sum_le_sum (fun z _=>hNbr z)).trans_eq (by simp [nsmul_eq_mul,mul_comm])
    have hB2:∑z∈D,((bsgNbrA U E z).card:ℝ) ≤ (τ*u/4)*b:=by
      refine (Finset.sum_le_sum (fun z hz=>(lt_of_not_ge (Finset.mem_filter.mp hz).2).le)).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm (D.card:ℝ)]
      exact mul_le_mul_of_nonneg_left (by dsimp[b];exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
    exact add_le_add hB1 hB2
  have hBhalf:τ*b/4 ≤ (B'.card:ℝ):=by
    apply le_of_mul_le_mul_left _ hu
    nlinarith only [hLower,hUpper]
  exact ⟨A',B',Finset.filter_subset _ _,Finset.filter_subset _ _,hAhalf,hBhalf,
    fun a ha=>(Finset.mem_filter.mp ha).2,fun z hz=>(Finset.mem_filter.mp hz).2⟩

end
end R532
