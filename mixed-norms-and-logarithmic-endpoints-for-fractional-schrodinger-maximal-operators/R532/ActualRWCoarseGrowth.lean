module
public import R532.ActualRWCoarseChoice

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem rwCoarseChoice_point_growth {δ s t C:ℝ}{D:RWNiceData δ s t C}{S:ℕ}
    (E:RWCoarseChoice D S)(hδ:0<δ)(hS:0<S)(hC:0≤C){U:ℕ}(hU:0<U)
    (hWidth:(U:ℝ)*((S:ℝ)*δ)≤1)(q:ℤ×ℤ):
    ((E.Q.filter (fun x=>rwParent U x=q)).card:ℝ)≤
      (C*(rwRefinementLoss D.R.card:ℝ))*((U:ℝ)*((S:ℝ)*δ))^t*E.Q.card:=by
  let V:=E.Q.filter (fun x=>rwParent U x=q)
  have hV:V⊆E.Q:=Finset.filter_subset _ _
  have hSub:E.fineLift V⊆D.P.filter (fun p=>rwParent (S*U) p=q):=by
    intro p hp
    obtain ⟨hpP,hpV⟩:=Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨E.Pf_sub hpP,by
      rw [←rwParent_compose hS hU]
      exact (Finset.mem_filter.mp hpV).2⟩
  have hCount:((E.fineLift V).card:ℝ)≤(D.P.filter (fun p=>rwParent (S*U) p=q)).card:=by
    exact_mod_cast Finset.card_le_card hSub
  rw [E.fineLift_card V hV,Nat.cast_mul] at hCount
  have hScale:((S*U:ℕ):ℝ)*δ=(U:ℝ)*((S:ℝ)*δ):=by push_cast;ring
  have H:=D.pointGrowth (S*U) (Nat.mul_pos hS hU) (hScale ▸ hWidth) q
  rw [hScale] at H
  have hP:(D.P.card:ℝ)≤(rwRefinementLoss D.R.card:ℝ)*(E.Q.card*E.I):=by exact_mod_cast E.fine_points_bound
  have hBound:(V.card:ℝ)*E.I≤(C*(rwRefinementLoss D.R.card:ℝ)*
      ((U:ℝ)*((S:ℝ)*δ))^t*E.Q.card)*E.I:=hCount.trans (H.trans
    ((mul_le_mul_of_nonneg_left hP (mul_nonneg hC (Real.rpow_nonneg (show 0≤(U:ℝ)*((S:ℝ)*δ) by positivity) _))).trans_eq (by ring)))
  exact le_of_mul_le_mul_right hBound (by exact_mod_cast E.I_pos)

theorem rwCoarseChoice_tube_growth {δ s t C:ℝ}{D:RWNiceData δ s t C}{S:ℕ}
    (E:RWCoarseChoice D S)(hδ:0<δ)(hS:0<S)(hC:0≤C){U:ℕ}(hU:0<U)
    (hWidth:(U:ℝ)*((S:ℝ)*δ)≤1)(p q:ℤ×ℤ)(hp:p∈E.Q):
    ((E.W.filter (fun x=>x.1=p∧rwParent U x.2=q)).card:ℝ)≤
      (C*(rwRefinementLoss D.R.card:ℝ))*((U:ℝ)*((S:ℝ)*δ))^s*E.m:=by
  let V:=E.W.filter (fun x=>x.1=p∧rwParent U x.2=q)
  let A:=E.Pf.filter (fun x=>rwParent S x=p)
  let Z:=D.R.filter (fun x=>x.1∈A∧rwParent (S*U) x.2=q)
  let X:=E.Rf.filter (fun x=>rwPairParent S x∈V)
  have hSub:X⊆Z:=by
    intro x hx
    obtain ⟨hxR,hxV⟩:=Finset.mem_filter.mp hx
    obtain ⟨_,he₁,he₂⟩:=Finset.mem_filter.mp hxV
    exact Finset.mem_filter.mpr ⟨E.Rf_sub hxR,
      Finset.mem_filter.mpr ⟨E.point x hxR,he₁⟩,by rw [←rwParent_compose hS hU];exact he₂⟩
  have hX:X.card=E.b*V.card:=E.lift V (Finset.filter_subset _ _)
  have hCount:(X.card:ℝ)≤(Z.card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
  rw [hX,Nat.cast_mul] at hCount
  have hMap:(↑Z:Set ((ℤ×ℤ)×(ℤ×ℤ))).MapsTo Prod.fst A:=fun x hx=>(Finset.mem_filter.mp hx).2.1
  have hScale:((S*U:ℕ):ℝ)*δ=(U:ℝ)*((S:ℝ)*δ):=by push_cast;ring
  have hZ:(Z.card:ℝ)≤(E.I:ℝ)*C*((U:ℝ)*((S:ℝ)*δ))^s*D.M:=by
    rw [Finset.card_eq_sum_card_fiberwise hMap,Nat.cast_sum]
    have hA:A.card=E.I:=E.uniform p (E.Q_sub hp)
    calc
      _≤∑p'∈A,C*((U:ℝ)*((S:ℝ)*δ))^s*D.M:=by
        apply Finset.sum_le_sum
        intro p' hp'
        have hSub':Z.filter (fun x=>x.1=p')⊆
            D.R.filter (fun x=>x.1=p'∧rwParent (S*U) x.2=q):=by
          intro x hx
          obtain ⟨hxZ,hxp⟩:=Finset.mem_filter.mp hx
          obtain ⟨hxR,_,hxt⟩:=Finset.mem_filter.mp hxZ
          exact Finset.mem_filter.mpr ⟨hxR,hxp,hxt⟩
        have HH:=D.tubeGrowth p' (E.Pf_sub (Finset.mem_filter.mp hp').1)
          (S*U) (Nat.mul_pos hS hU) (hScale ▸ hWidth) q
        rw [hScale] at HH
        exact (by exact_mod_cast Finset.card_le_card hSub' : (_:ℝ)≤_).trans HH
      _=_:=by simp [hA,nsmul_eq_mul,mul_assoc]
  have hI:(E.I:ℝ)*D.M≤(rwRefinementLoss D.R.card:ℝ)*(E.b*E.m):=by exact_mod_cast E.fine_row_bound
  have hBound:(E.b:ℝ)*V.card≤
      (E.b:ℝ)*(C*(rwRefinementLoss D.R.card:ℝ)*((U:ℝ)*((S:ℝ)*δ))^s*E.m):=
    hCount.trans (hZ.trans (by
      have HH:=mul_le_mul_of_nonneg_left hI (mul_nonneg hC (Real.rpow_nonneg (show 0≤(U:ℝ)*((S:ℝ)*δ) by positivity) s))
      convert HH using 1 <;> ring))
  exact le_of_mul_le_mul_left hBound (by exact_mod_cast E.b_pos)

def rwCoarseChoice_nice {δ s t C:ℝ}{D:RWNiceData δ s t C}{S N:ℕ}
    (E:RWCoarseChoice D S)(hδ:0<δ)(hS:0<S)(hC:0≤C)(hScale:(S:ℝ)*δ*N=1):
    RWNiceData ((S:ℝ)*δ) s t (C*(rwRefinementLoss D.R.card:ℝ)) where
  P:=E.Q
  R:=E.W
  M:=E.m
  P_nonempty:=E.Q_nonempty
  M_pos:=E.m_pos
  points_unit:=by
    intro q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp (E.Q_sub hq)
    exact rwCell_unit_parent hδ hS hScale (D.points_unit _ (E.Pf_sub hp))
  incidence:=by
    intro x hx
    obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hx
    exact ⟨Finset.mem_image_of_mem Prod.fst hx,rwIncident_parent hδ hS (D.incidence r (E.Rf_sub hr)).2⟩
  slope:=by
    intro t ht
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp ht
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hw
    exact rwSlope_parent hδ hS hScale (D.slope _ (Finset.mem_image_of_mem _ (E.Rf_sub hx)))
  degree:=E.degree
  pointGrowth:=fun U hU hWidth q=>rwCoarseChoice_point_growth E hδ hS hC hU hWidth q
  tubeGrowth:=fun p hp U hU hWidth q=>rwCoarseChoice_tube_growth E hδ hS hC hU hWidth p q hp

end
end R532
