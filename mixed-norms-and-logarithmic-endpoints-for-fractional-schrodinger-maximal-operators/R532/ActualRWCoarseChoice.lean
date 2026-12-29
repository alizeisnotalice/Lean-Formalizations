module
public import R532.ActualRWNiceData

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def rwPairParent (S:ℕ)(x:(ℤ×ℤ)×(ℤ×ℤ)):((ℤ×ℤ)×(ℤ×ℤ)):=
  (rwParent S x.1,rwParent S x.2)

def rwRefinementLoss (n:ℕ):ℕ:=(2*(Nat.log 2 n+1))^5

structure RWCoarseChoice {δ s t C:ℝ}(D:RWNiceData δ s t C)(S:ℕ) where
  Pf:Finset (ℤ×ℤ)
  Rf:Finset ((ℤ×ℤ)×(ℤ×ℤ))
  I:ℕ
  b:ℕ
  m:ℕ
  I_pos:0 < I
  b_pos:0 < b
  m_pos:0 < m
  Pf_sub:Pf⊆D.P
  Rf_sub:Rf⊆D.R
  loss:D.R.card≤rwRefinementLoss D.R.card*Rf.card
  uniform:∀q∈Pf.image (rwParent S),(Pf.filter (fun p=>rwParent S p=q)).card=I
  point:∀x∈Rf,x.1∈Pf
  fiber:∀w∈Rf.image (rwPairParent S),(Rf.filter (fun x=>rwPairParent S x=w)).card=b
  degree:∀q∈(Rf.image (rwPairParent S)).image Prod.fst,
    ((Rf.image (rwPairParent S)).filter (fun w=>w.1=q)).card=m
  lift:∀W'⊆Rf.image (rwPairParent S),(Rf.filter (fun x=>rwPairParent S x∈W')).card=b*W'.card

theorem rwCoarseChoice_exists {δ s t C:ℝ}(D:RWNiceData δ s t C)(S:ℕ):
    Nonempty (RWCoarseChoice D S):=by
  obtain ⟨R',hR',P',hP',I,b,m,hI,hb,hm,hLoss,hU,hPoint,hF,hD,hLift⟩:=
    rw_coarse_incidence_uniform D.R (rwParent S) (rwParent S)
  rw [rwNice_point_image D] at hP'
  exact ⟨⟨P',R',I,b,m,hI,hb,hm,hP',hR',hLoss,hU,hPoint,hF,hD,hLift⟩⟩

namespace RWCoarseChoice
variable {δ s t C:ℝ}{D:RWNiceData δ s t C}{S:ℕ}

def W (E:RWCoarseChoice D S):Finset ((ℤ×ℤ)×(ℤ×ℤ)):=E.Rf.image (rwPairParent S)
def Q (E:RWCoarseChoice D S):Finset (ℤ×ℤ):=E.W.image Prod.fst

def fineLift (E:RWCoarseChoice D S)(Q':Finset (ℤ×ℤ)):Finset (ℤ×ℤ):=
  E.Pf.filter (fun p=>rwParent S p∈Q')

theorem Rf_nonempty (E:RWCoarseChoice D S):E.Rf.Nonempty:=by
  by_contra h
  have hLoss:=E.loss
  rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,mul_zero] at hLoss
  exact (Nat.not_le_of_lt (Finset.card_pos.mpr (rwNice_R_nonempty D))) hLoss

theorem Q_nonempty (E:RWCoarseChoice D S):E.Q.Nonempty:=(E.Rf_nonempty.image _).image _

theorem Q_sub (E:RWCoarseChoice D S):E.Q⊆E.Pf.image (rwParent S):=by
  intro q hq
  obtain ⟨w,hw,hqw⟩:=Finset.mem_image.mp hq
  obtain ⟨r,hr,hrw⟩:=Finset.mem_image.mp hw
  exact Finset.mem_image.mpr ⟨r.1,E.point r hr,by rw [←hqw,←hrw,rwPairParent]⟩

theorem fineLift_card (E:RWCoarseChoice D S)(Q':Finset (ℤ×ℤ))(hQ':Q'⊆E.Q):
    (E.fineLift Q').card=Q'.card*E.I:=
  ww_fiber_pullback_card E.Pf (rwParent S) (hQ'.trans E.Q_sub)
    (fun q hq=>E.uniform q (E.Q_sub (hQ' hq)))

theorem fineLift_image (E:RWCoarseChoice D S)(Q':Finset (ℤ×ℤ))(hQ':Q'⊆E.Q):
    (E.fineLift Q').image (rwParent S)=Q':=by
  ext q
  constructor
  · rintro h
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hp).2
  · intro hq
    have hN:0<(E.Pf.filter (fun p=>rwParent S p=q)).card:=by
      rw [E.uniform q (E.Q_sub (hQ' hq))];exact E.I_pos
    obtain ⟨p,hp⟩:=Finset.card_pos.mp hN
    obtain ⟨hpP,hpq⟩:=Finset.mem_filter.mp hp
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hpP,hpq.symm ▸ hq⟩,hpq⟩

theorem W_card (E:RWCoarseChoice D S):E.W.card=E.Q.card*E.m:=by
  rw [Finset.card_eq_sum_card_image Prod.fst E.W]
  exact Finset.sum_const_nat E.degree

theorem Rf_card (E:RWCoarseChoice D S):E.Rf.card=E.W.card*E.b:=by
  rw [Finset.card_eq_sum_card_image (rwPairParent S) E.Rf]
  exact Finset.sum_const_nat E.fiber

theorem relation_point (E:RWCoarseChoice D S)(x:(ℤ×ℤ)×(ℤ×ℤ))(hx:x∈E.Rf):
    x.1∈E.fineLift E.Q:=by
  refine Finset.mem_filter.mpr ⟨E.point x hx,?_⟩
  exact Finset.mem_image_of_mem Prod.fst (Finset.mem_image_of_mem (rwPairParent S) hx)

theorem fine_relation_card_bound (E:RWCoarseChoice D S):
    E.Rf.card≤E.Q.card*E.I*D.M:=by
  have hMap:(↑E.Rf:Set ((ℤ×ℤ)×(ℤ×ℤ))).MapsTo Prod.fst (E.fineLift E.Q):=
    fun x hx=>E.relation_point x hx
  rw [Finset.card_eq_sum_card_fiberwise hMap]
  calc
    _≤∑p∈E.fineLift E.Q,D.M:=Finset.sum_le_sum (fun p hp=>by
      rw [←D.degree p (E.Pf_sub (Finset.mem_filter.mp hp).1)]
      exact Finset.card_le_card (Finset.filter_subset_filter _ E.Rf_sub))
    _=(E.fineLift E.Q).card*D.M:=by simp
    _=_:=by rw [E.fineLift_card E.Q (fun _ h=>h)]

theorem fine_points_bound (E:RWCoarseChoice D S):
    D.P.card≤rwRefinementLoss D.R.card*(E.Q.card*E.I):=by
  have h:=E.loss.trans (Nat.mul_le_mul_left _ E.fine_relation_card_bound)
  nth_rewrite 1 [rwNice_R_card D] at h
  have h':D.P.card*D.M≤(rwRefinementLoss D.R.card*(E.Q.card*E.I))*D.M:=by
    simpa only [Nat.mul_assoc] using h
  exact Nat.le_of_mul_le_mul_right h' D.M_pos

theorem fine_row_bound (E:RWCoarseChoice D S):
    E.I*D.M≤rwRefinementLoss D.R.card*(E.b*E.m):=by
  have hSub:E.fineLift E.Q⊆D.P:=fun p hp=>E.Pf_sub (Finset.mem_filter.mp hp).1
  have hCount:=Finset.card_le_card hSub
  rw [E.fineLift_card E.Q (fun _ h=>h)] at hCount
  have h1:E.Q.card*(E.I*D.M)≤D.R.card:=by
    rw [rwNice_R_card D,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hCount
  have h2:=h1.trans E.loss
  rw [E.Rf_card,E.W_card] at h2
  have h3:E.Q.card*(E.I*D.M)≤E.Q.card*(rwRefinementLoss D.R.card*(E.b*E.m)):=by
    convert h2 using 1 <;> ring
  exact Nat.le_of_mul_le_mul_left h3 (Finset.card_pos.mpr E.Q_nonempty)

end RWCoarseChoice
end
end R532
