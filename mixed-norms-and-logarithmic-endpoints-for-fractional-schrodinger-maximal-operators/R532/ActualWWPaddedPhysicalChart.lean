module
public import R532.ActualWWPhysicalCellChart

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4500000

def wwPaddedTubeChart (n w:ℕ)(T:TubeLabel):TubeLabel:=padLabel (w-3) (wwPhysicalTubeChart n T)
def wwPaddedPointChart (l n w:ℕ)(Q:TubeLabel)(p:GridPoint):GridPoint:=
    padLabel (w-3) (wwPhysicalPointChart l n Q p)

theorem ww_padded_delta (n w:ℕ):delta (n+w)=delta n/(2:ℝ)^w:=by
  apply (eq_div_iff (by positivity:(2:ℝ)^w≠0)).2
  rw[←gridBase_real,delta_mul_subscale_base]

theorem ww_paddedTube_x (l n w:ℕ)(hw:3 ≤ w)(Q T:TubeLabel)(hQ:coarseLabel n T=Q):
    gridX (delta (n+w)) (wwPaddedTubeChart n w T)=(gridX (delta (l+n)) T-gridX (delta l) Q)/delta l:=by
  rw[show n+w=n+3+(w-3) by omega]
  unfold wwPaddedTubeChart
  rw[padLabel_x]
  exact (ww_physicalTubeChart_xy l n Q T hQ).1

theorem ww_paddedTube_y (l n w:ℕ)(hw:3 ≤ w)(Q T:TubeLabel)(hQ:coarseLabel n T=Q):
    gridY (delta (n+w)) (wwPaddedTubeChart n w T)=(gridY (delta (l+n)) T-gridY (delta l) Q)/(8*delta l)+1/2:=by
  rw[show n+w=n+3+(w-3) by omega]
  unfold wwPaddedTubeChart
  rw[padLabel_y]
  exact (ww_physicalTubeChart_xy l n Q T hQ).2

theorem ww_paddedTube_inj (n w:ℕ){Q T S:TubeLabel}(hT:coarseLabel n T=Q)(hS:coarseLabel n S=Q)
    (he:wwPaddedTubeChart n w T=wwPaddedTubeChart n w S):T=S:=
  ww_physicalTubeChart_inj n (hT.trans hS.symm) (padLabel_injective (w-3) he)

theorem ww_paddedPoint_box (l n w:ℕ)(hw:3 ≤ w)(Q T:TubeLabel)(p:GridPoint)(hQ:coarseLabel n T=Q)
    {C:ℝ}(hC:C*delta n ≤ 1)(hp:inBox (l+n) p)(hI:incidence (delta (l+n)) C p T):
    inBox (n+w) (wwPaddedPointChart l n w Q p):=by
  rw[show n+w=n+3+(w-3) by omega]
  exact padLabel_box (ww_physicalCell_point_box l n Q T p hQ hC hp hI)

theorem ww_grid_box_of_coordinates {n:ℕ}{T:TubeLabel}
    (hX:0 ≤ gridX (delta n) T)(hX1:gridX (delta n) T<1)
    (hY:0 ≤ gridY (delta n) T)(hY1:gridY (delta n) T<1):inBox n T:=by
  have hD:=delta_pos n
  have hB:=delta_mul_base n
  have h1:0 ≤ (T.1:ℝ):=(mul_nonneg_iff_of_pos_left hD).mp hX
  have h3:0 ≤ (T.2:ℝ):=(mul_nonneg_iff_of_pos_left hD).mp hY
  have h2:(T.1:ℝ)<gridBase n:=by
    apply (mul_lt_mul_iff_of_pos_left hD).mp
    rw[hB];exact hX1
  have h4:(T.2:ℝ)<gridBase n:=by
    apply (mul_lt_mul_iff_of_pos_left hD).mp
    rw[hB];exact hY1
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2,by exact_mod_cast h3,by exact_mod_cast h4⟩

theorem ww_paddedTube_box (n w:ℕ)(hw:3 ≤ w)(T:TubeLabel):inBox (n+w) (wwPaddedTubeChart n w T):=by
  have H:=ww_physicalTubeChart_box n T
  have hBox:=ww_grid_box_of_coordinates H.1 H.2.1 (by linarith [H.2.2.1]) (by linarith [H.2.2.2])
  rw[show n+w=n+3+(w-3) by omega]
  exact padLabel_box hBox

theorem ww_padded_incidence (l n w:ℕ)(hw:3 ≤ w)(Q T:TubeLabel)(p:GridPoint)(hQ:coarseLabel n T=Q)
    {C:ℝ}(hC:0 ≤ C)(hI:incidence (delta (l+n)) C p T):
    incidence (delta (n+w)) ((C+2)*(2:ℝ)^w) (wwPaddedPointChart l n w Q p) (wwPaddedTubeChart n w T):=by
  have H:=ww_physicalCell_incidence l n Q T p hQ hI
  unfold incidence at H ⊢
  rw[show n+w=n+3+(w-3) by omega]
  simp only [wwPaddedPointChart,wwPaddedTubeChart,padLabel_x,padLabel_y]
  have hD:delta (n+3) ≤ (2:ℝ)^w*delta (n+3+(w-3)):=
    (le_max_left _ _).trans (pad_radius_bound (show w-3 ≤ w by omega) le_rfl)
  exact H.trans (by rw[mul_assoc];exact mul_le_mul_of_nonneg_left hD (by linarith))

theorem ww_padded_broad_angle (l n w:ℕ)(hw:3 ≤ w)(Q:TubeLabel)(p q:GridPoint){α:ℝ}
    (hα:16*delta (n+3) ≤ α)(hSep:α ≤ |gridY (delta (l+n)) p-gridY (delta (l+n)) q|):
    α/16 ≤ |gridY (delta (n+w)) (wwPaddedPointChart l n w Q p)-
      gridY (delta (n+w)) (wwPaddedPointChart l n w Q q)|:=by
  have hP:=ww_physicalPointChart_round l n Q p
  have hQ':=ww_physicalPointChart_round l n Q q
  rw[show n+w=n+3+(w-3) by omega]
  simp only [wwPaddedPointChart,padLabel_y]
  let x:=gridY (delta (n+3)) (wwPhysicalPointChart l n Q p)
  let y:=gridY (delta (n+3)) (wwPhysicalPointChart l n Q q)
  let X:=wwPhysicalPointY l n p
  let Y:=wwPhysicalPointY l n q
  have hErr:|(X-x)-(Y-y)| ≤ delta (n+3):=abs_le.mpr
    ⟨by linarith [hP.2.2.1,hP.2.2.2,hQ'.2.2.1,hQ'.2.2.2],by linarith [hP.2.2.1,hP.2.2.2,hQ'.2.2.1,hQ'.2.2.2]⟩
  have hSep':α/8 ≤ |X-Y|:=by
    dsimp[X,Y,wwPhysicalPointY]
    rw[←sub_div,abs_div,show |(8:ℝ)|=8 by norm_num]
    exact div_le_div_of_nonneg_right hSep (by norm_num)
  have hA:=abs_add_le (x-y) ((X-x)-(Y-y))
  rw[show x-y+(X-x-(Y-y))=X-Y by ring] at hA
  change α/16 ≤ |x-y|
  linarith only [hErr,hSep',hA,hα]

end
end R532.OS29
