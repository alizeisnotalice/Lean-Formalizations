module
public import R532.ActualWWGlobalCFJLZCell

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5500000

def wwCFJLZLocalTube (m:ℕ)(T:TubeLabel):TubeLabel:=
  (8*(localLabel m T).1,(localLabel m T).2+4*gridBase m)

theorem wwCFJLZ_delta_eighth (m:ℕ):delta (m+3)=delta m/8:=by
  rw[delta_add];norm_num [delta];ring

theorem wwCFJLZ_physicalTubeChart_xy (n m:ℕ)(Q T:TubeLabel)(hQ:coarseLabel m T=Q):
    gridX (delta (m+3)) (wwCFJLZLocalTube m T)=(gridX (delta (n+m)) T-gridX (delta n) Q)/delta n ∧
    gridY (delta (m+3)) (wwCFJLZLocalTube m T)=(gridY (delta (n+m)) T-gridY (delta n) Q)/(8*delta n)+1/2:=by
  have hD:=delta_pos n
  rw[gridX_general n m T,gridY_general n m T,hQ,wwCFJLZ_delta_eighth]
  have hB:=delta_mul_base m
  have hX:gridX (delta m/8) (wwCFJLZLocalTube m T)=gridX (delta m) (localLabel m T):=by
    simp only[gridX,wwCFJLZLocalTube,Int.cast_mul,Int.cast_ofNat]
    ring
  have hY:gridY (delta m/8) (wwCFJLZLocalTube m T)=gridY (delta m) (localLabel m T)/8+1/2:=by
    simp only[gridY,wwCFJLZLocalTube,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    nlinarith only[hB]
  rw[hX,hY]
  constructor <;> field_simp [hD.ne'] <;> ring

theorem wwCFJLZ_physicalTubeChart_inj (m:ℕ){T S:TubeLabel}(hQ:coarseLabel m T=coarseLabel m S)
    (h:wwCFJLZLocalTube m T=wwCFJLZLocalTube m S):T=S:=by
  have hX:=congrArg Prod.fst h
  have hY:=congrArg Prod.snd h
  simp only [wwCFJLZLocalTube] at hX hY
  exact localLabel_injective hQ (Prod.ext (by omega) (by omega))

theorem wwCFJLZ_physicalTubeChart_box (m:ℕ)(T:TubeLabel):
    0 ≤ gridX (delta (m+3)) (wwCFJLZLocalTube m T) ∧ gridX (delta (m+3)) (wwCFJLZLocalTube m T)<1 ∧
    1/2 ≤ gridY (delta (m+3)) (wwCFJLZLocalTube m T) ∧ gridY (delta (m+3)) (wwCFJLZLocalTube m T)<5/8:=by
  have H:=wwCFJLZ_physicalTubeChart_xy 0 m (coarseLabel m T) T rfl
  rw [gridX_general 0 m T,gridY_general 0 m T] at H
  have hD:delta 0=1:=by norm_num[delta]
  rw [hD] at H
  have hx:=H.1
  have hy:=H.2
  obtain ⟨h1,h2,h3,h4⟩:=box_coordinates (localLabel_box m T)
  rw[hx,hy]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem wwCFJLZ_physicalPointChart_round (n m:ℕ)(Q:TubeLabel)(p:GridPoint):
    0 ≤ wwGlobalChartLineX n m Q p-gridX (delta (m+3)) (wwGlobalUnpaddedLine n m Q p) ∧
    wwGlobalChartLineX n m Q p-gridX (delta (m+3)) (wwGlobalUnpaddedLine n m Q p)<delta (m+3) ∧
    0 ≤ wwGlobalChartLineY n m p-gridY (delta (m+3)) (wwGlobalUnpaddedLine n m Q p) ∧
    wwGlobalChartLineY n m p-gridY (delta (m+3)) (wwGlobalUnpaddedLine n m Q p)<delta (m+3):=by
  let h:=delta (m+3)
  have hh:0 < h:=delta_pos _
  have H:∀x:ℝ,0 ≤ x-h*(⌊x/h⌋:ℤ) ∧ x-h*(⌊x/h⌋:ℤ)<h:=by
    intro x
    have h1:((⌊x/h⌋:ℤ):ℝ)*h ≤ x:=(le_div_iff₀ hh).1 (Int.floor_le _)
    have h2:x<(((⌊x/h⌋:ℤ):ℝ)+1)*h:=(div_lt_iff₀ hh).1 (Int.lt_floor_add_one _)
    exact ⟨by linarith,by linarith⟩
  exact ⟨(H _).1,(H _).2,(H _).1,(H _).2⟩

theorem wwCFJLZ_physicalCell_unrounded (n m:ℕ)(Q T:TubeLabel)(p:GridPoint)(hQ:coarseLabel m T=Q)
    {C:ℝ}(hI:incidence (delta (n+m)) C p T):
    |gridX (delta (m+3)) (wwCFJLZLocalTube m T)*wwGlobalChartLineY n m p+
      gridY (delta (m+3)) (wwCFJLZLocalTube m T)-wwGlobalChartLineX n m Q p| ≤ C*delta (m+3):=by
  obtain ⟨hx,hy⟩:=wwCFJLZ_physicalTubeChart_xy n m Q T hQ
  let d:=delta (n+m)
  let D:=delta n
  have hD:0 < D:=delta_pos n
  have he: gridX (delta (m+3)) (wwCFJLZLocalTube m T)*wwGlobalChartLineY n m p+
      gridY (delta (m+3)) (wwCFJLZLocalTube m T)-wwGlobalChartLineX n m Q p=
      (gridX d T*gridY d p+gridY d T-gridX d p)/(8*D):=by
    rw[hx,hy];dsimp[wwGlobalChartLineX,wwGlobalChartLineY,d,D]
    field_simp [(delta_pos n).ne'] <;> ring
  rw [he,abs_div,abs_of_pos (show 0 < 8*D by positivity)]
  have H:=div_le_div_of_nonneg_right hI (show 0 ≤ 8*D by positivity)
  refine H.trans_eq ?_
  rw[wwCFJLZ_delta_eighth,delta_add]
  dsimp[D,d]
  field_simp [(delta_pos n).ne'] <;> ring

theorem wwCFJLZ_physicalCell_incidence (n m:ℕ)(Q T:TubeLabel)(p:GridPoint)(hQ:coarseLabel m T=Q)
    {C:ℝ}(hI:incidence (delta (n+m)) C p T):
    incidence (delta (m+3)) (C+2) (wwGlobalUnpaddedLine n m Q p) (wwCFJLZLocalTube m T):=by
  let h:=delta (m+3)
  let u:=gridX h (wwCFJLZLocalTube m T)
  let v:=gridY h (wwCFJLZLocalTube m T)
  let x:=wwGlobalChartLineX n m Q p
  let y:=wwGlobalChartLineY n m p
  let x':=gridX h (wwGlobalUnpaddedLine n m Q p)
  let y':=gridY h (wwGlobalUnpaddedLine n m Q p)
  have H:|u*y+v-x| ≤ C*h:=wwCFJLZ_physicalCell_unrounded n m Q T p hQ hI
  have hxy:0 ≤ x-x' ∧ x-x'<h ∧ 0 ≤ y-y' ∧ y-y'<h:=wwCFJLZ_physicalPointChart_round n m Q p
  have hu:0 ≤ u ∧ u<1:=⟨(wwCFJLZ_physicalTubeChart_box m T).1,(wwCFJLZ_physicalTubeChart_box m T).2.1⟩
  have hE:|u*(y'-y)| ≤ h:=by
    rw[abs_mul,abs_of_nonneg hu.1,abs_sub_comm y' y,abs_of_nonneg hxy.2.2.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.2.le) hxy.2.2.1]
  change |u*y'+v-x'| ≤ (C+2)*h
  rw[show u*y'+v-x'= (u*y+v-x)+u*(y'-y)+(x-x') by ring]
  linarith [abs_add_le (u*y+v-x+u*(y'-y)) (x-x'),abs_add_le (u*y+v-x) (u*(y'-y)),
    show |x-x'| ≤ h by rw [abs_of_nonneg hxy.1];exact hxy.2.1.le]

theorem wwCFJLZ_physicalCell_point_box (n m:ℕ)(Q T:TubeLabel)(p:GridPoint)(hQ:coarseLabel m T=Q)
    {C:ℝ}(hC:C*delta m ≤ 1)(hp:inBox (n+m) p)(hI:incidence (delta (n+m)) C p T):
    inBox (m+3) (wwGlobalUnpaddedLine n m Q p):=by
  have hpY:=box_coordinates hp
  have hY:0 ≤ wwGlobalChartLineY n m p ∧ wwGlobalChartLineY n m p<1/8:=by
    dsimp[wwGlobalChartLineY];constructor <;> linarith [hpY.2.2.1,hpY.2.2.2]
  let h:=delta (m+3)
  let u:=gridX h (wwCFJLZLocalTube m T)
  let v:=gridY h (wwCFJLZLocalTube m T)
  let x:=wwGlobalChartLineX n m Q p
  let y:=wwGlobalChartLineY n m p
  have H:|u*y+v-x| ≤ C*h:=wwCFJLZ_physicalCell_unrounded n m Q T p hQ hI
  have hB:=wwCFJLZ_physicalTubeChart_box m T
  change 0 ≤ u ∧ u<1 ∧ 1/2 ≤ v ∧ v<5/8 at hB
  have hh:0 < h:=delta_pos _
  have hCh:C*h ≤ 1/8:=by dsimp[h];rw[wwCFJLZ_delta_eighth];linarith [hC]
  have hMin:0 ≤ u*y:=mul_nonneg hB.1 hY.1
  have hMax:u*y<1/8:=(mul_le_of_le_one_left hY.1 hB.2.1.le).trans_lt hY.2
  have hx:0 ≤ x ∧ x<1:=by
    obtain ⟨h₁,h₂⟩:=abs_le.mp H
    exact ⟨by linarith [hB.2.2.1,hMin],by linarith [hB.2.2.2,hMax]⟩
  have hFloor:∀z:ℝ,0 ≤ z → z<1 → 0 ≤ ⌊z/h⌋ ∧ ⌊z/h⌋<gridBase (m+3):=by
    intro z hz hz'
    have hEq:(gridBase (m+3):ℝ)*h=1:=by rw[mul_comm];exact delta_mul_base _
    refine ⟨Int.floor_nonneg.mpr (div_nonneg hz hh.le),?_⟩
    apply Int.floor_lt.mpr
    exact (div_lt_iff₀ hh).2 (by linarith)
  exact ⟨(hFloor x hx.1 hx.2).1,(hFloor x hx.1 hx.2).2,
    (hFloor y hY.1 (by linarith [hY.2])).1,(hFloor y hY.1 (by linarith [hY.2])).2⟩

end
end R532.OS29
