module
public import R532.ActualRWCoarseGrowth

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def rwNice_mono {δ s t C C':ℝ}(D:RWNiceData δ s t C)(hδ:0<δ)(hC:C≤C'):
    RWNiceData δ s t C' where
  P:=D.P
  R:=D.R
  M:=D.M
  P_nonempty:=D.P_nonempty
  M_pos:=D.M_pos
  points_unit:=D.points_unit
  incidence:=D.incidence
  slope:=D.slope
  degree:=D.degree
  pointGrowth:=fun S hS hWidth q=>(D.pointGrowth S hS hWidth q).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by positivity) t)) (Nat.cast_nonneg _))
  tubeGrowth:=fun p hp S hS hWidth q=>(D.tubeGrowth p hp S hS hWidth q).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by positivity) s)) (Nat.cast_nonneg _))

theorem rwRefinementLoss_mono {m n:ℕ}(h:m≤n):rwRefinementLoss m≤rwRefinementLoss n:=by
  unfold rwRefinementLoss
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.log_mono_right h))) 5

theorem rwRefinementLoss_ge_log (n:ℕ):Nat.log 2 n+1≤rwRefinementLoss n:=by
  unfold rwRefinementLoss
  exact (by omega : Nat.log 2 n+1≤2*(Nat.log 2 n+1)).trans (Nat.le_self_pow (by norm_num) _)

namespace RWCoarseChoice
variable {δ s t C:ℝ}{D:RWNiceData δ s t C}{S:ℕ}

def relationLift (E:RWCoarseChoice D S)(W':Finset ((ℤ×ℤ)×(ℤ×ℤ))):Finset ((ℤ×ℤ)×(ℤ×ℤ)):=
  E.Rf.filter (fun x=>rwPairParent S x∈W')

theorem fineLift_sub (E:RWCoarseChoice D S)(Q':Finset (ℤ×ℤ)):E.fineLift Q'⊆D.P:=
  fun p hp=>E.Pf_sub (Finset.mem_filter.mp hp).1

theorem relationLift_sub (E:RWCoarseChoice D S)(W':Finset ((ℤ×ℤ)×(ℤ×ℤ))):E.relationLift W'⊆D.R:=
  fun x hx=>E.Rf_sub (Finset.mem_filter.mp hx).1

theorem relationLift_card (E:RWCoarseChoice D S)(W':Finset ((ℤ×ℤ)×(ℤ×ℤ)))(hW':W'⊆E.W):
    (E.relationLift W').card=E.b*W'.card:=E.lift W' hW'

theorem relationLift_nonempty (E:RWCoarseChoice D S)(W':Finset ((ℤ×ℤ)×(ℤ×ℤ)))(hW':W'⊆E.W)
    (hW'ne:W'.Nonempty):(E.relationLift W').Nonempty:=by
  apply Finset.card_pos.mp
  rw [E.relationLift_card W' hW']
  exact Nat.mul_pos E.b_pos (Finset.card_pos.mpr hW'ne)

theorem relationLift_point (E:RWCoarseChoice D S)(Q':Finset (ℤ×ℤ))(W':Finset ((ℤ×ℤ)×(ℤ×ℤ)))
    (hPoint:∀x∈W',x.1∈Q') :
    ∀x∈E.relationLift W',x.1∈E.fineLift Q':=by
  intro x hx
  obtain ⟨hxR,hxW⟩:=Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨E.point x hxR,hPoint _ hxW⟩

theorem relationLift_image (E:RWCoarseChoice D S)(W':Finset ((ℤ×ℤ)×(ℤ×ℤ)))(hW':W'⊆E.W):
    (E.relationLift W').image (rwPairParent S)=W':=by
  ext w
  constructor
  · intro hw
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hw
    exact (Finset.mem_filter.mp hx).2
  · intro hw
    have hN:0<(E.Rf.filter (fun x=>rwPairParent S x=w)).card:=by
      rw [E.fiber w (hW' hw)];exact E.b_pos
    obtain ⟨x,hx⟩:=Finset.card_pos.mp hN
    obtain ⟨hxR,hxw⟩:=Finset.mem_filter.mp hx
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hxR,hxw.symm ▸ hw⟩,hxw⟩

theorem relationLift_tube (E:RWCoarseChoice D S)(W':Finset ((ℤ×ℤ)×(ℤ×ℤ)))
    {t:ℤ×ℤ}(ht:t∈(E.relationLift W').image Prod.snd):
    rwParent S t∈W'.image Prod.snd:=by
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ht
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).2

theorem fineLift_coarser (E:RWCoarseChoice D S)(hS:0<S){U:ℕ}(hU:0<U)
    (Q':Finset (ℤ×ℤ))(hQ':Q'⊆E.Q):
    (E.fineLift Q').image (rwParent (S*U))=Q'.image (rwParent U):=by
  conv_rhs => rw [←E.fineLift_image Q' hQ',Finset.image_image]
  apply Finset.image_congr
  intro p hp
  exact (rwParent_compose hS hU p).symm

theorem relationLift_card_upper (E:RWCoarseChoice D S)(Q':Finset (ℤ×ℤ))(W':Finset ((ℤ×ℤ)×(ℤ×ℤ)))
    (hPoint:∀x∈W',x.1∈Q'):
    (E.relationLift W').card≤(E.fineLift Q').card*D.M:=by
  have hMap:(↑(E.relationLift W'):Set ((ℤ×ℤ)×(ℤ×ℤ))).MapsTo Prod.fst (E.fineLift Q'):=
    E.relationLift_point Q' W' hPoint
  rw [Finset.card_eq_sum_card_fiberwise hMap]
  calc
    _≤∑p∈E.fineLift Q',D.M:=Finset.sum_le_sum (fun p hp=>by
      rw [←D.degree p (E.fineLift_sub Q' hp)]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (E.relationLift_sub W')))
    _=_:=by simp

theorem lift_loss (E:RWCoarseChoice D S)(W':Finset ((ℤ×ℤ)×(ℤ×ℤ)))(hW':W'⊆E.W)(L:ℕ)
    (hL:E.W.card≤L*W'.card):
    D.R.card≤rwRefinementLoss D.R.card*L*(E.relationLift W').card:=by
  have H:=E.loss
  rw [E.Rf_card] at H
  rw [E.relationLift_card W' hW']
  exact H.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right E.b hL)).trans_eq (by ring))

end RWCoarseChoice
end
end R532
