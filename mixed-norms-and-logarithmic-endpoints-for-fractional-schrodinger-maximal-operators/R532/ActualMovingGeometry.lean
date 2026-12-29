module
public import R532.ActualMovingWeak
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def actualMovingOrder (α p q:ℝ):ℝ:=(1-α/2)/p-(1-α)/q

def actualMovingEdgeQ (p:ℝ):ℝ:=2*p/(max 1 (p-1))

def ActualMovingInterior (p q:ℝ):Prop:=1<p∧p<3∧p<q∧q<actualMovingEdgeQ p

def ActualMovingEndpointLaw (α:ℝ):Prop:=∀p:ℝ,1<p→p<3→
    ActualMovingStrong α (α/(2*p)) p p ∧ ActualMovingStrong α (actualMovingOrder α p (actualMovingEdgeQ p)) p (actualMovingEdgeQ p)

theorem actualMovingEdgeQ_eq_small {p:ℝ}(h: p≤2):actualMovingEdgeQ p=2*p:=by
  unfold actualMovingEdgeQ
  rw [max_eq_left (by linarith),div_one]

theorem actualMovingEdgeQ_eq_large {p:ℝ}(h:2≤p):actualMovingEdgeQ p=2*p/(p-1):=by
  unfold actualMovingEdgeQ
  rw [max_eq_right (by linarith)]

theorem actualMovingEdgeQ_reciprocal {p:ℝ}(hp:0<p):
    1/actualMovingEdgeQ p=max (1/p/2) ((1-1/p)/2):=by
  by_cases h:p≤2
  · rw [actualMovingEdgeQ_eq_small h,max_eq_left]
    · field_simp [hp.ne']
    · apply (le_div_iff₀ (by norm_num:0<(2:ℝ))).2
      field_simp [hp.ne']
      linarith
  · have hp2:2≤p:=le_of_not_ge h
    rw [actualMovingEdgeQ_eq_large hp2,max_eq_right]
    · field_simp [hp.ne',show p-1≠0 by linarith] <;> ring
    · apply (div_le_div_iff_of_pos_right (by norm_num:0<(2:ℝ))).2
      field_simp [hp.ne']
      linarith

theorem actualMoving_reciprocal_lt {a b:ℝ}(ha:0<a)(hb:0<b): a<b↔1/b<1/a:=by
  refine ⟨one_div_lt_one_div_of_lt ha,?_⟩
  intro H
  by_contra h
  exact (not_lt_of_ge (one_div_le_one_div_of_le hb (le_of_not_gt h))) H

theorem actualMovingInterior_reciprocal {p q:ℝ}(hp:0<p)(hq:0<q):
    ActualMovingInterior p q↔1/3<1/p∧1/p<1∧0<1/q∧1/q<1/p∧1/p/2<1/q∧(1-1/p)/2<1/q:=by
  have hE:0<actualMovingEdgeQ p:=by unfold actualMovingEdgeQ;positivity
  have hI: q<actualMovingEdgeQ p↔1/actualMovingEdgeQ p<1/q:=actualMoving_reciprocal_lt hq hE
  have h₁:1<p↔1/p<1:=by rw [div_lt_one hp]
  have h₂:p<3↔1/3<1/p:=actualMoving_reciprocal_lt hp (by norm_num)
  have h₃:p<q↔1/q<1/p:=actualMoving_reciprocal_lt hp hq
  unfold ActualMovingInterior
  rw [h₁,h₂,h₃,hI,actualMovingEdgeQ_reciprocal hp,max_lt_iff]
  exact ⟨fun H=>⟨H.2.1,H.1,by positivity,H.2.2.1,H.2.2.2.1,H.2.2.2.2⟩,fun H=>⟨H.2.1,H.1,H.2.2.2.1,H.2.2.2.2.1,H.2.2.2.2.2⟩⟩

theorem actualMovingOrder_diag (α:ℝ){p:ℝ}(hp:0<p):actualMovingOrder α p p=α/(2*p):=by
  unfold actualMovingOrder;field_simp [hp.ne'];ring

theorem actualMovingOrder_edge_small (α:ℝ){p:ℝ}(hp:0<p)(h:p≤2):
    actualMovingOrder α p (actualMovingEdgeQ p)=1/(2*p):=by
  rw [actualMovingEdgeQ_eq_small h]
  unfold actualMovingOrder;field_simp [hp.ne'];ring

theorem actualMovingOrder_edge_large (α:ℝ){p:ℝ}(hp:2≤p):
    actualMovingOrder α p (actualMovingEdgeQ p)=actualCrossingOrder α p:=by
  rw [actualMovingEdgeQ_eq_large hp]
  unfold actualMovingOrder actualCrossingOrder
  field_simp [show p≠0 by linarith,show p-1≠0 by linarith] <;> ring

theorem actualMovingOrder_strict {α p q:ℝ}(hα:0<α)(hα1:α<1)(H:ActualMovingInterior p q):
    0<α/(2*p)∧α/(2*p)<actualMovingOrder α p q∧actualMovingOrder α p q<actualMovingOrder α p (actualMovingEdgeQ p):=by
  obtain ⟨hp,hp3,hpq,hq⟩:=H
  have hp0:0<p:=by linarith
  have hq0:0<q:=hp0.trans hpq
  have hE0:0<actualMovingEdgeQ p:=hq0.trans hq
  refine ⟨by positivity,?_⟩
  rw [←actualMovingOrder_diag α hp0]
  unfold actualMovingOrder
  have H₀:=one_div_lt_one_div_of_lt hp0 hpq
  have H₁:=one_div_lt_one_div_of_lt hq0 hq
  have hK:0<1-α:=by linarith
  constructor
  · have HH:=mul_lt_mul_of_pos_left H₀ hK
    rw [show (1-α)/p=(1-α)*(1/p) by ring,show (1-α)/q=(1-α)*(1/q) by ring]
    linarith
  · have HH:=mul_lt_mul_of_pos_left H₁ hK
    rw [show (1-α)/actualMovingEdgeQ p=(1-α)*(1/actualMovingEdgeQ p) by ring,show (1-α)/q=(1-α)*(1/q) by ring]
    linarith

theorem actualMoving_weak_of_boundary {α:ℝ}(hα:0<α)(hα1:α<1)(H:ActualMovingEndpointLaw α)
    {p q:ℝ}(h:ActualMovingInterior p q):ActualMovingWeak α (actualMovingOrder α p q) p q:=by
  obtain ⟨hp,hp3,hpq,hq⟩:=h
  have ⟨hs₀,hs₀s,hss₁⟩:=actualMovingOrder_strict hα hα1 ⟨hp,hp3,hpq,hq⟩
  obtain ⟨H₀,H₁⟩:=H p hp hp3
  have hq1:1<q:=hp.trans hpq
  have hc:0<(1-α)⁻¹:=inv_pos.mpr (by linarith)
  apply actualMoving_weak_of_mass hα (hs₀.trans hs₀s) (by linarith) hq1
  refine actualMoving_restricted_of_endpoints hα hs₀ hs₀s hss₁ hp hq1 hp (hq1.trans hq) hc ?_ ?_ H₀ H₁
  · rw [←actualMovingOrder_diag α (by linarith)]
    unfold actualMovingOrder
    field_simp [show p≠0 by linarith,show q≠0 by linarith,show 1-α≠0 by linarith] <;> ring
  · unfold actualMovingOrder
    field_simp [show p≠0 by linarith,show q≠0 by linarith,show actualMovingEdgeQ p≠0 by linarith,show 1-α≠0 by linarith] <;> ring

/-- Actual neighboring points on the same affine moving-order line.
All inequalities are strict and retain the original interior. -/
theorem actualMoving_neighbours {α p q:ℝ}(hα:0<α)(hα1:α<1)(h:ActualMovingInterior p q):
    ∃p₀ p₁ q₀ q₁ ell:ℝ,ActualMovingInterior p₀ q₀∧ActualMovingInterior p₁ q₁∧
       p₀<p∧p<p₁∧q₀<q∧q<q₁∧0<ell∧
       actualMovingOrder α p₀ q₀=actualMovingOrder α p q∧
       actualMovingOrder α p₁ q₁=actualMovingOrder α p q∧
       q-q₀=ell*(p-p₀)*(q₀/p₀)∧q₁-q=ell*(p₁-p)*(q₁/p₁):=by
  have hp:0<p:=by linarith [h.1]
  have hq:0<q:=hp.trans h.2.2.1
  let u:=1/p
  let v:=1/q
  let k:ℝ:=(1-α/2)/(1-α)
  have hk:0<k:=div_pos (by linarith) (by linarith)
  have hk1:1<k:=(one_lt_div (by linarith)).mpr (by linarith)
  obtain ⟨hu0,hu1,hv0,hvu,hv1,hv2⟩:=
    (actualMovingInterior_reciprocal hp hq).mp h
  let d:=min (min (u-1/3) (1-u)) (min (min v (u-v)) (min (v-u/2) (v-(1-u)/2)))
  have hd:0<d:=by
    unfold d
    exact lt_min (lt_min (sub_pos.mpr hu0) (sub_pos.mpr hu1)) (lt_min (lt_min hv0 (sub_pos.mpr hvu)) (lt_min (sub_pos.mpr hv1) (sub_pos.mpr hv2)))
  let ε:=d/(4*(k+1))
  have hε:0<ε:=div_pos hd (by positivity)
  have hE: ε*(k+1)=d/4:=by unfold ε;field_simp [show k+1≠0 by positivity]
  have hEd:ε*(k+1)<d:=by rw [hE];linarith
  have hdu₀:d≤u-1/3:=(min_le_left _ _).trans (min_le_left _ _)
  have hdu₁:d≤1-u:=(min_le_left _ _).trans (min_le_right _ _)
  have hdv₀:d≤v:=(min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hdv₁:d≤u-v:=(min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hdv₂:d≤v-u/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdv₃:d≤v-(1-u)/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let u₀:=u+ε
  let u₁:=u-ε
  let v₀:=v+k*ε
  let v₁:=v-k*ε
  have hu₀:1/3<u₀∧u₀<1:=by unfold u₀;constructor <;> nlinarith [mul_nonneg hk.le hε.le]
  have hu₁:1/3<u₁∧u₁<1:=by unfold u₁;constructor <;> nlinarith [mul_nonneg hk.le hε.le]
  have hv₀:0<v₀∧v₀<u₀∧u₀/2<v₀∧(1-u₀)/2<v₀:=by
    unfold v₀ u₀;exact ⟨by nlinarith [mul_nonneg hk.le hε.le],by nlinarith,
      by nlinarith [mul_nonneg (show 0≤k-1 by linarith) hε.le],by nlinarith [mul_nonneg hk.le hε.le]⟩
  have hv₁:0<v₁∧v₁<u₁∧u₁/2<v₁∧(1-u₁)/2<v₁:=by
    unfold v₁ u₁;exact ⟨by nlinarith,by nlinarith [mul_nonneg (show 0≤k-1 by linarith) hε.le],by nlinarith,by nlinarith⟩
  let p₀:=1/u₀
  let p₁:=1/u₁
  let q₀:=1/v₀
  let q₁:=1/v₁
  let ell:= k*q/p
  have hu₀':0<u₀:=by linarith [hu₀.1]
  have hu₁':0<u₁:=by linarith [hu₁.1]
  have hp₀:0<p₀:=div_pos zero_lt_one hu₀'
  have hp₁:0<p₁:=div_pos zero_lt_one hu₁'
  have hq₀:0<q₀:=div_pos zero_lt_one hv₀.1
  have hq₁:0<q₁:=div_pos zero_lt_one hv₁.1
  have he₀:1/p₀=u₀:=by unfold p₀;field_simp
  have he₁:1/p₁=u₁:=by unfold p₁;field_simp
  have hf₀:1/q₀=v₀:=by unfold q₀;field_simp
  have hf₁:1/q₁=v₁:=by unfold q₁;field_simp
  have hP₀:ActualMovingInterior p₀ q₀:=by
    apply (actualMovingInterior_reciprocal hp₀ hq₀).mpr
    rw [he₀,hf₀]
    exact ⟨hu₀.1,hu₀.2,hv₀.1,hv₀.2.1,hv₀.2.2.1,hv₀.2.2.2⟩
  have hP₁:ActualMovingInterior p₁ q₁:=by
    apply (actualMovingInterior_reciprocal hp₁ hq₁).mpr
    rw [he₁,hf₁]
    exact ⟨hu₁.1,hu₁.2,hv₁.1,hv₁.2.1,hv₁.2.2.1,hv₁.2.2.2⟩
  have hpp₀:p₀<p:=by apply (actualMoving_reciprocal_lt hp₀ hp).mpr;rw [he₀];change u<u₀;unfold u₀;linarith
  have hpp₁:p<p₁:=by apply (actualMoving_reciprocal_lt hp hp₁).mpr;rw [he₁];change u₁<u;unfold u₁;linarith
  have hqq₀:q₀<q:=by apply (actualMoving_reciprocal_lt hq₀ hq).mpr;rw [hf₀];change v<v₀;unfold v₀;exact lt_add_of_pos_right _ (mul_pos hk hε)
  have hqq₁:q<q₁:=by apply (actualMoving_reciprocal_lt hq hq₁).mpr;rw [hf₁];change v₁<v;unfold v₁;exact sub_lt_self _ (mul_pos hk hε)
  have hell:0<ell:=by unfold ell;positivity
  have hAffine:k*(1-α)=1-α/2:=by unfold k;field_simp [show 1-α≠0 by linarith]
  have hO₀:actualMovingOrder α p₀ q₀=actualMovingOrder α p q:=by
    unfold actualMovingOrder
    rw [show (1-α/2)/p₀=(1-α/2)*(1/p₀) by ring,show (1-α)/q₀=(1-α)*(1/q₀) by ring,he₀,hf₀,show (1-α/2)/p=(1-α/2)*(1/p) by ring,show (1-α)/q=(1-α)*(1/q) by ring]
    change (1-α/2)*u₀-(1-α)*v₀=(1-α/2)*u-(1-α)*v
    unfold u₀ v₀
    nlinarith [congrArg (fun x:ℝ=>x*ε) hAffine]
  have hO₁:actualMovingOrder α p₁ q₁=actualMovingOrder α p q:=by
    unfold actualMovingOrder
    rw [show (1-α/2)/p₁=(1-α/2)*(1/p₁) by ring,show (1-α)/q₁=(1-α)*(1/q₁) by ring,he₁,hf₁,show (1-α/2)/p=(1-α/2)*(1/p) by ring,show (1-α)/q=(1-α)*(1/q) by ring]
    change (1-α/2)*u₁-(1-α)*v₁=(1-α/2)*u-(1-α)*v
    unfold u₁ v₁
    nlinarith [congrArg (fun x:ℝ=>x*ε) hAffine]
  have hI₀:1/q₀-1/q=k*(1/p₀-1/p):=by rw [he₀,hf₀];change v₀-v=k*(u₀-u);unfold v₀ u₀;ring
  have hI₁:1/q-1/q₁=k*(1/p-1/p₁):=by rw [he₁,hf₁];change v-v₁=k*(u-u₁);unfold v₁ u₁;ring
  refine ⟨p₀,p₁,q₀,q₁,ell,hP₀,hP₁,hpp₀,hpp₁,hqq₀,hqq₁,hell,hO₀,hO₁,?_ ,?_⟩
  · unfold ell
    field_simp [hp.ne',hq.ne',hp₀.ne',hq₀.ne'] at hI₀ ⊢
    nlinarith [hI₀]
  · unfold ell
    field_simp [hp.ne',hq.ne',hp₁.ne',hq₁.ne'] at hI₁ ⊢
    nlinarith [hI₁]

end
end R532
