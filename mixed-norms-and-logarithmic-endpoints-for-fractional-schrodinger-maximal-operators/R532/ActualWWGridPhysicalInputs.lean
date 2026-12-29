module
public import R532.ActualWWPositiveGridReceiver
public import R532.ActualRWNiceUniform

@[expose] public section
namespace R532.OS29
open Set Finset MeasureTheory Metric
open scoped Classical Topology BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 4500000

/-- The parent occupancy required by the actual fill is a direct
consequence of literal physical Katz–Tao count of intersecting cells.
Every parent square fits into its actual radius-w ball. -/
theorem wwGrid_parent_of_KT (n:ℕ){t K:ℝ}(P:Finset GridPoint)
    (h:rwLocalKatzTaoCount P (delta n) 1 t K):
    ∀j ≤ n,∀q:GridPoint,((P∩wwGridBlock (2^(n-j)) q).card:ℝ) ≤ K*((((2:ℕ)^(n-j):ℕ):ℝ)^t):=by
  intro j hj q
  let W:ℕ:=2^(n-j)
  let d:=delta n
  let w:ℝ:=(W:ℝ)*d
  have hW:0 < W:=by dsimp[W];positivity
  have hd:0 < d:=delta_pos n
  have hw:0 < w:=by dsimp[w];positivity
  have hWw:w=rwScale 2 j:=by
    dsimp[w,W,d];rw [rwMulti_delta_rw];exact rwScale_two_coarse_factor hj
  have hw1:w ≤ 1:=by rw [hWw];exact rwScale_le_one (by norm_num) j
  have hdw:d ≤ w:=by
    have h1:1 ≤ (W:ℝ):=by exact_mod_cast hW
    simpa only [w,one_mul] using mul_le_mul_of_nonneg_right h1 hd.le
  let Q:=P∩wwGridBlock W q
  let z:=rwComplexPoint (w*q.1+w/2,w*q.2+w/2)
  have hSub:Q⊆rwMeetingCells P d w z:=by
    intro p hp
    obtain ⟨hpP,hpq⟩:=Finset.mem_inter.mp hp
    let x:ℝ×ℝ:=(d*p.1,d*p.2)
    have hx:x∈rwCell d p:=rwCell_lower_mem hd p
    have hxQ:x∈rwCell w q:=by rw [←(wwGridBlock_mem hW q p).1 hpq];exact rwCell_parent hd hW p hx
    have hX:x∈Set.Icc (w*q.1) (w*q.1+w) ×ˢ Set.Icc (w*q.2) (w*q.2+w):=by
      exact ⟨⟨hxQ.1.1,by linarith [hxQ.1.2]⟩,⟨hxQ.2.1,by linarith [hxQ.2.2]⟩⟩
    exact Finset.mem_filter.mpr ⟨hpP,rwComplexPoint x,⟨x,hx,rfl⟩,Metric.mem_ball.mpr (rwSquare_center_ball hw (w*q.1,w*q.2) x hX)⟩
  have H:=h z w hdw hw1
  have he:w/d=W:=by dsimp[w];field_simp [hd.ne']
  rw [he] at H
  exact (by exact_mod_cast Finset.card_le_card hSub : (Q.card:ℝ) ≤ (rwMeetingCells P d w z).card).trans H

/-- Actual row geometry yields nonconcentration of lower slope corners
from the physical disk-center coordinate (all radii). -/
theorem wwGrid_slopeNC_from_coordinates {d s A:ℝ}(hd:0 < d)(hd1:d ≤ 1)(hs:0 ≤ s)(hs1:s ≤ 1)(hA:1 ≤ A)
    (L:Finset TubeLabel)(w:TubeLabel → ℂ)(hCell:∀a∈L,wwPlaneCell d a (w a))
    (hNC:∀u r:ℝ,d ≤ r → r ≤ 1 → ((L.filter (fun a=>|(w a).re-u| ≤ r)).card:ℝ) ≤ A*r^s*L.card):
    slopeNC d s (2*A) L:=by
  intro u r hr
  let V:=L.filter (fun a=>|gridX d a-u| ≤ r)
  change (V.card:ℝ) ≤ 2*A*r^s*L.card
  have hr0:0 < r:=hd.trans_le hr
  have h2:(2:ℝ)^s ≤ 2:=by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hs1
  by_cases hsmall:2*r ≤ 1
  · have hSub:V⊆L.filter (fun a=>|(w a).re-u| ≤ 2*r):=by
      intro a ha
      obtain ⟨haL,hu⟩:=Finset.mem_filter.mp ha
      have hh:=hCell a haL
      have hR:|(w a).re-gridX d a| ≤ d:=by
        change |(w a).re-d*a.1| ≤ d
        rw [abs_of_nonneg (sub_nonneg.mpr hh.1)]
        linarith [hh.2.1]
      exact Finset.mem_filter.mpr ⟨haL,(abs_sub_le (w a).re (gridX d a) u).trans (by linarith)⟩
    have H:=hNC u (2*r) (by linarith) hsmall
    rw [Real.mul_rpow (by norm_num) hr0.le] at H
    calc
      (V.card:ℝ) ≤ ((L.filter (fun a=>|(w a).re-u| ≤ 2*r)).card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
      _ ≤ _:=H.trans (by
        calc
          _ ≤ A*(2*r^s)*L.card:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hr0.le _)) (zero_le_one.trans hA)) (Nat.cast_nonneg _)
          _=_:=by ring)
  · have hR:1 ≤ 2*r^s:=by
      by_cases hr1:r ≤ 1
      · have H:r ≤ r^s:=by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hs1
        linarith
      · have H:1 ≤ r^s:=Real.one_le_rpow (le_of_not_ge hr1) hs
        linarith
    have hU:1 ≤ 2*A*r^s:=by
      calc
        _ ≤ 2*r^s:=hR
        _ ≤ _:=by nlinarith [mul_nonneg (sub_nonneg.mpr hA) (Real.rpow_nonneg hr0.le s)]
    exact (by exact_mod_cast Finset.card_filter_le _ _ : (V.card:ℝ) ≤ L.card).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg (α:=ℝ) L.card))

theorem wwGrid_actual_row_ball {d s A:ℝ}(hd:0 < d)(hd1:d ≤ 1)(hs:0 ≤ s)(hs1:s ≤ 1)(hA:1 ≤ A)
    (L:Finset TubeLabel)(w:TubeLabel → ℂ)(hCell:∀a∈L,wwPlaneCell d a (w a))
    (hNC:∀u r:ℝ,d ≤ r → r ≤ 1 → ((L.filter (fun a=>|(w a).re-u| ≤ r)).card:ℝ) ≤ A*r^s*L.card):
    rwBallDensity L d s (4*A):=by
  have H:=rwMultiCorrected_row_ball hd hs hs1 (by positivity : 0 ≤ 2*A) (by norm_num : 0 ≤ (1:ℝ))
    L L (by exact Finset.Subset.rfl) (by simp) (wwGrid_slopeNC_from_coordinates hd hd1 hs hs1 hA L w hCell hNC) 0
  simpa only [add_zero,Finset.image_id',mul_one,←mul_assoc,show (2:ℝ)*2=4 by norm_num] using H

/-- Actual area of a disk row has lower and upper bounds with the
fixed nine-color factor. This supplies the genuine gamma scale
comparison and row cardinal bounds from real area data. -/
theorem wwGrid_actual_row_area_lower {d:ℝ}(hd:0 < d)(L:Finset TubeLabel)(w:TubeLabel → ℂ)
    (hCell:∀a∈L,wwPlaneCell d a (w a)):
    Real.pi*d^2*(L.card:ℝ)/9 ≤ (volume:Measure ℂ).real (wwGridRowShade d L w):=
  ww_actual_grid_area_lower hd L w hCell _ (wwGridRowShade_ne_top d L w)
    (fun a ha=>fun x hx=>Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨ha,hx⟩⟩)

theorem wwGrid_gamma_from_actual_area {d t G:ℝ}(hd:0 < d)(hG:0 ≤ G)
    (L:Finset TubeLabel)(w:TubeLabel → ℂ)(hCell:∀a∈L,wwPlaneCell d a (w a))
    (hArea:(volume:Measure ℂ).real (wwGridRowShade d L w) ≤ G*d^2*d^(-t)):
    (L.card:ℝ)*d^t ≤ 9*G/Real.pi:=by
  have H:Real.pi*d^2*(L.card:ℝ)/9 ≤ G*d^2*d^(-t):=(wwGrid_actual_row_area_lower hd L w hCell).trans hArea
  have HP:0 < Real.pi*d^2/9:=by positivity
  have Hd:0 < d^t:=Real.rpow_pos_of_pos hd _
  apply (mul_le_mul_iff_of_pos_right HP).1
  calc
    _=(Real.pi*d^2*L.card/9)*d^t:=by ring
    _ ≤ (G*d^2*d^(-t))*d^t:=mul_le_mul_of_nonneg_right H Hd.le
    _=_:=by
      rw [show G*d^2*d^(-t)*d^t=G*d^2*(d^(-t)*d^t) by ring,←Real.rpow_add hd,neg_add_cancel,Real.rpow_zero,mul_one]
      field_simp [Real.pi_ne_zero]

end
end R532.OS29
