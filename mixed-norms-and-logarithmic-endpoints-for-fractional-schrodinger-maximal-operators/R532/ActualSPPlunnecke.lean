module
public import R532.ActualSPRuzsa
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

/-- True metric Plünnecke after the actual integer grid lift, with
explicit fixed-scale error (no additive assumptions on real numbers). -/
theorem spPlunnecke_actual {δ K:ℝ}(hδ:0<δ)(hK:0≤K)(X:Finset ℝ)(hX:X.Nonempty)
    (hD:spN δ (X+X)≤ K*spN δ X)(m n:ℕ):
    spN δ (m • X + -(n • X))≤ (2*((m+n:ℕ):ℝ)+3)*(2*K)^(m+n)*spN δ X:=by
  let U:=spGrid δ X
  let V:=spLift δ U
  have hU:U.Nonempty:=hX.image (spFloor δ)
  have hu:(0:ℝ)<U.card:=by exact_mod_cast hU.card_pos
  have hSum:((U+U).card:ℝ)≤ (2*K)*U.card:=by
    have H:=spGrid_add_lower δ X X
    change ((U+U).card:ℝ)≤ 2*spN δ (X+X) at H
    change spN δ (X+X)≤ K*(U.card:ℝ) at hD
    linarith only [H,hD]
  have H:=Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hU U m n
  have HH:((m • U-n • U).card:ℝ) ≤ (((U+U).card:ℝ)/U.card)^(m+n)*U.card:=by
    have Hcast:= (NNRat.cast_le (K:=ℝ)).2 H
    simpa only [NNRat.cast_natCast,NNRat.cast_mul,NNRat.cast_div,NNRat.cast_pow] using Hcast
  have hPow:((m • U-n • U).card:ℝ)≤ (2*K)^(m+n)*U.card:=by
    apply HH.trans
    apply mul_le_mul_of_nonneg_right _ hu.le
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hu).2 hSum) _
  have hNear0 : spNear δ 1 X V:=spNear_grid_snap hδ X
  have hNear:=spNear_add (spNear_nsmul hNear0 m) (spNear_neg (spNear_nsmul hNear0 n))
  rw [mul_one,mul_one,←Nat.cast_add] at hNear
  have hN:=spNear_grid_bound hδ (by positivity:0≤ ((m+n:ℕ):ℝ)) hNear
  have hLift:spLift δ (m • U-n • U)=m • V+ -(n • V):=by
    rw [sub_eq_add_neg,spLift_add,spLift_neg,spLift_nsmul,spLift_nsmul]
  rw [←hLift] at hN
  have hV:spN δ (spLift δ (m • U-n • U))≤ ((m • U-n • U).card:ℝ):=by
    apply (spN_le_card _ _).trans
    unfold spLift
    exact_mod_cast (Finset.card_image_le (s:=m • U-n • U) (f:=fun z:ℤ=>δ*(z:ℝ)))
  calc
    _ ≤ (2*((m+n:ℕ):ℝ)+3)*((m • U-n • U).card:ℝ):=hN.trans (mul_le_mul_of_nonneg_left hV (by positivity))
    _ ≤ _ := by
      change _≤ (2*((m+n:ℕ):ℝ)+3)*(2*K)^(m+n)*(U.card:ℝ)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hPow (by positivity)

/-- A finite family of translates costs only the number of representatives
and an absolute factor at the original physical scale. -/
theorem spN_translate_sum_upper (δ:ℝ)(T X:Finset ℝ):
    spN δ (T+X)≤ 2*(T.card:ℝ)*spN δ X:=by
  have H:=spGrid_add_upper δ T X
  have hCard:((spGrid δ T+spGrid δ X).card:ℝ)≤ (spN δ T)*(spN δ X):=by
    unfold spN
    exact_mod_cast Finset.card_add_le (s:=spGrid δ T) (t:=spGrid δ X)
  apply H.trans
  calc
    _ ≤ 2*(spN δ T*spN δ X):=mul_le_mul_of_nonneg_left hCard (by norm_num)
    _ ≤ _:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (spN_le_card δ T) (by norm_num)) (spN_nonneg δ X)

end
end R532
