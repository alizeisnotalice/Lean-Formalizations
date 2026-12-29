module
public import R532.ActualRWParitySeparated

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- A real coarse configuration with the larger-scale point exponent:
only physical scales at and above the actual separation scale are
used to obtain this relative growth. -/
theorem rwCoarseChoice_point_large_growth {δ s t C:ℝ}{D:RWNiceData δ s 0 C}{S:ℕ}
    (E:RWCoarseChoice D S)(hδ:0<δ)(hS:0<S)(hC:0≤ C)
    (hPG:∀U:ℕ,0<U→((S:ℝ)*δ)*U≤1→∀q:ℤ×ℤ,
      ((D.P.filter (fun p=>rwParent (S*U) p=q)).card:ℝ)≤C*(((S:ℝ)*δ)*U)^t*D.P.card)
    {U:ℕ}(hU:0<U)(hWidth:(U:ℝ)*((S:ℝ)*δ)≤1)(q:ℤ×ℤ):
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
  have H:=hPG U hU (by simpa only [mul_comm ((S:ℝ)*δ)] using hWidth) q
  rw [mul_comm ((S:ℝ)*δ)] at H
  have hP:(D.P.card:ℝ)≤(rwRefinementLoss D.R.card:ℝ)*(E.Q.card*E.I):=by exact_mod_cast E.fine_points_bound
  have hBound:(V.card:ℝ)*E.I≤(C*(rwRefinementLoss D.R.card:ℝ))*
      ((U:ℝ)*((S:ℝ)*δ))^t*E.Q.card*E.I:=hCount.trans (H.trans
    ((mul_le_mul_of_nonneg_left hP (mul_nonneg hC (Real.rpow_nonneg (show 0≤(U:ℝ)*((S:ℝ)*δ) by positivity) _))).trans_eq (by ring)))
  exact le_of_mul_le_mul_right hBound (by exact_mod_cast E.I_pos)

def rwCoarseChoice_large_nice {δ s t C:ℝ}{D:RWNiceData δ s 0 C}{S N:ℕ}
    (E:RWCoarseChoice D S)(hδ:0<δ)(hS:0<S)(hC:0≤ C)(hScale:(S:ℝ)*δ*N=1)
    (hPG:∀U:ℕ,0<U→((S:ℝ)*δ)*U≤1→∀q:ℤ×ℤ,
      ((D.P.filter (fun p=>rwParent (S*U) p=q)).card:ℝ)≤C*(((S:ℝ)*δ)*U)^t*D.P.card):
    RWNiceData ((S:ℝ)*δ) s t (C*(rwRefinementLoss D.R.card:ℝ)) where
  P:=E.Q
  R:=E.W
  M:=E.m
  P_nonempty:=E.Q_nonempty
  M_pos:=E.m_pos
  points_unit:=(rwCoarseChoice_nice E hδ hS hC hScale).points_unit
  incidence:=(rwCoarseChoice_nice E hδ hS hC hScale).incidence
  slope:=(rwCoarseChoice_nice E hδ hS hC hScale).slope
  degree:=E.degree
  pointGrowth:=fun U hU hWidth q=>rwCoarseChoice_point_large_growth E hδ hS hC hPG hU hWidth q
  tubeGrowth:=fun p hp U hU hWidth q=>rwCoarseChoice_tube_growth E hδ hS hC hU hWidth p q hp

end
end R532
