module
public import R532.ActualSPPlunnecke
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spGood (δ K:ℝ)(X:Finset ℝ)(a:ℝ):Prop:=spN δ (X+spDil a X) ≤ K*spN δ X

theorem spDil_sub_subset (a b:ℝ)(X:Finset ℝ):spDil (a-b) X⊆spDil a X+ -(spDil b X):=by
  intro z hz
  obtain ⟨x,hx,hxz⟩:=Finset.mem_image.mp hz
  refine Finset.mem_add.mpr ⟨a*x,Finset.mem_image_of_mem (fun u:ℝ=>a*u) hx,-(b*x),Finset.mem_neg.mpr ⟨b*x,Finset.mem_image_of_mem (fun u:ℝ=>b*u) hx,rfl⟩,?_⟩
  change (a-b)*x=z at hxz
  rw [←hxz];ring

theorem spN_translate_card (T U:Finset ℝ):((T+U).card:ℝ)≤ (T.card:ℝ)*U.card:=by
  exact_mod_cast Finset.card_add_le (s:=T) (t:=U)

/-- True four-slope upper estimate, the last additive step in
Bourgain's multiplicative-amplification proof. -/
theorem spFourSlope_upper {δ K:ℝ}(hδ:0<δ)(hK:0≤K)(X:Finset ℝ)(hX:X.Nonempty)
    (hD:spN δ (X+X)≤ K*spN δ X)(a b c d:ℝ)
    (ha:spGood δ K X a)(hb:spGood δ K X b)(hc:spGood δ K X c)(hd:spGood δ K X d):
    spN δ (spDil (a-b) X+spDil (c-d) X)≤ (1026:ℝ)*(2*K)^12*spN δ X:=by
  have hga (v:ℝ)(h:spGood δ K X v):spN δ (spDil v X+X)≤ K*spN δ X:=by
    unfold spGood at h
    rwa [add_comm]
  obtain ⟨A,hA,hNA⟩:=spRuzsa_cover hδ (spDil a X) X hX (hga a ha)
  obtain ⟨B,hB,hNB⟩:=spRuzsa_cover hδ (spDil b X) X hX (hga b hb)
  obtain ⟨C,hC,hNC⟩:=spRuzsa_cover hδ (spDil c X) X hX (hga c hc)
  obtain ⟨D,hD',hND⟩:=spRuzsa_cover hδ (spDil d X) X hX (hga d hd)
  let T:=A+(-B)+(C+(-D))
  have hT:(T.card:ℝ)≤ (2*K)^4:=by
    have hB':((-B).card:ℝ)≤ 2*K:=by simpa using hB
    have hD'':((-D).card:ℝ)≤ 2*K:=by simpa using hD'
    have H1:((A+(-B)).card:ℝ)≤ (2*K)^2:=(spN_translate_card _ _).trans (by rw [pow_two];gcongr)
    have H2:((C+(-D)).card:ℝ)≤ (2*K)^2:=(spN_translate_card _ _).trans (by rw [pow_two];gcongr)
    apply (spN_translate_card (A+(-B)) (C+(-D))).trans
    rw [show (2*K)^4=(2*K)^2*(2*K)^2 by ring]
    gcongr
  have hNeg (E:Finset ℝ):-(E+(X+(-X)))= (-E)+(X+(-X)):=by rw [neg_add,neg_add,neg_neg,add_comm (-X) X]
  have hN1:=spNear_add hNA (spNear_neg hNB)
  have hN2:=spNear_add hNC (spNear_neg hND)
  rw [hNeg] at hN1 hN2
  have hN:=spNear_add hN1 hN2
  change spNear δ (3+3+(3+3)) _ _ at hN
  have hC1:spDil (a-b) X+spDil (c-d) X ⊆ (spDil a X+ -(spDil b X))+(spDil c X+ -(spDil d X)):=by
    gcongr <;> apply spDil_sub_subset
  have hE:
      (A+(X+(-X))+(-B+(X+(-X))))+(C+(X+(-X))+(-D+(X+(-X))))=
        T+(4 • X+ -(4 • X)):=by
    dsimp[T]
    have hFour:(4:ℕ) • X=(X+X)+(X+X):=by
      rw [show (4:ℕ)=2+2 by norm_num,add_nsmul,two_nsmul]
    simp only [hFour,neg_add]
    ac_rfl
  rw [hE] at hN
  have hNear:spNear δ 12 (spDil (a-b) X+spDil (c-d) X) (T+(4 • X+ -(4 • X))):=
    spNear_of_subset hC1 (by rfl) (by convert hN using 1 <;> norm_num)
  have hGN:=spNear_grid_bound hδ (by norm_num:0≤(12:ℝ)) hNear
  have hP:=spPlunnecke_actual hδ hK X hX hD 4 4
  norm_num at hGN hP
  have hTop:=spN_translate_sum_upper δ T (4 • X+ -(4 • X))
  have hFin:spN δ (T+(4 • X+ -(4 • X))) ≤
      2*(2*K)^4*(19*(2*K)^8*spN δ X):=by
    apply hTop.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left hT (by norm_num)) hP (spN_nonneg _ _) (by positivity)
  calc
    _≤ 27*spN δ (T+(4 • X+ -(4 • X))):=hGN
    _≤ 27*(2*(2*K)^4*(19*(2*K)^8*spN δ X)):=mul_le_mul_of_nonneg_left hFin (by norm_num)
    _=_:=by ring

end
end R532
