module
public import R532.ActualWWAnisotropicQuantity

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5500000

/-- The true chart around a physical shade cell at scale δ_n.
The physical horizontal coordinate is dilated by 1/δ_n; the vertical
coordinate is additionally divided by 8 and translated by 1/2.
The auxiliary grid δ_(m+3) is finer by 8, preserving injectivity. -/
def wwPhysicalTubeChart (m:ℕ)(T:TubeLabel):TubeLabel:=
  (8*(localLabel m T).1,(localLabel m T).2+4*gridBase m)

def wwPhysicalPointX (n m:ℕ)(Q:TubeLabel)(p:GridPoint):ℝ:=
  (gridX (delta (n+m)) p-gridX (delta n) Q*gridY (delta (n+m)) p-gridY (delta n) Q)/(8*delta n)+1/2

def wwPhysicalPointY (n m:ℕ)(p:GridPoint):ℝ:=gridY (delta (n+m)) p/8

def wwPhysicalPointChart (n m:ℕ)(Q:TubeLabel)(p:GridPoint):GridPoint:=
  (⌊wwPhysicalPointX n m Q p/delta (m+3)⌋,⌊wwPhysicalPointY n m p/delta (m+3)⌋)

theorem ww_delta_eighth (m:ℕ):delta (m+3)=delta m/8:=by
  rw[delta_add];norm_num [delta];ring

theorem ww_physicalTubeChart_xy (n m:ℕ)(Q T:TubeLabel)(hQ:coarseLabel m T=Q):
    gridX (delta (m+3)) (wwPhysicalTubeChart m T)=(gridX (delta (n+m)) T-gridX (delta n) Q)/delta n ∧
    gridY (delta (m+3)) (wwPhysicalTubeChart m T)=(gridY (delta (n+m)) T-gridY (delta n) Q)/(8*delta n)+1/2:=by
  have hD:=delta_pos n
  rw[gridX_general n m T,gridY_general n m T,hQ,ww_delta_eighth]
  have hB:=delta_mul_base m
  have hX:gridX (delta m/8) (wwPhysicalTubeChart m T)=gridX (delta m) (localLabel m T):=by
    simp only[gridX,wwPhysicalTubeChart,Int.cast_mul,Int.cast_ofNat]
    ring
  have hY:gridY (delta m/8) (wwPhysicalTubeChart m T)=gridY (delta m) (localLabel m T)/8+1/2:=by
    simp only[gridY,wwPhysicalTubeChart,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    nlinarith only[hB]
  rw[hX,hY]
  constructor <;> field_simp [hD.ne'] <;> ring

theorem ww_physicalTubeChart_inj (m:ℕ){T S:TubeLabel}(hQ:coarseLabel m T=coarseLabel m S)
    (h:wwPhysicalTubeChart m T=wwPhysicalTubeChart m S):T=S:=by
  have hX:=congrArg Prod.fst h
  have hY:=congrArg Prod.snd h
  simp only [wwPhysicalTubeChart] at hX hY
  exact localLabel_injective hQ (Prod.ext (by omega) (by omega))

theorem ww_physicalTubeChart_box (m:ℕ)(T:TubeLabel):
    0 ≤ gridX (delta (m+3)) (wwPhysicalTubeChart m T) ∧ gridX (delta (m+3)) (wwPhysicalTubeChart m T)<1 ∧
    1/2 ≤ gridY (delta (m+3)) (wwPhysicalTubeChart m T) ∧ gridY (delta (m+3)) (wwPhysicalTubeChart m T)<5/8:=by
  have H:=ww_physicalTubeChart_xy 0 m (coarseLabel m T) T rfl
  rw [gridX_general 0 m T,gridY_general 0 m T] at H
  have hD:delta 0=1:=by norm_num[delta]
  rw [hD] at H
  have hx:=H.1
  have hy:=H.2
  obtain ⟨h1,h2,h3,h4⟩:=box_coordinates (localLabel_box m T)
  rw[hx,hy]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem ww_physicalPointChart_round (n m:ℕ)(Q:TubeLabel)(p:GridPoint):
    0 ≤ wwPhysicalPointX n m Q p-gridX (delta (m+3)) (wwPhysicalPointChart n m Q p) ∧
    wwPhysicalPointX n m Q p-gridX (delta (m+3)) (wwPhysicalPointChart n m Q p)<delta (m+3) ∧
    0 ≤ wwPhysicalPointY n m p-gridY (delta (m+3)) (wwPhysicalPointChart n m Q p) ∧
    wwPhysicalPointY n m p-gridY (delta (m+3)) (wwPhysicalPointChart n m Q p)<delta (m+3):=by
  let h:=delta (m+3)
  have hh:0 < h:=delta_pos _
  have H:∀x:ℝ,0 ≤ x-h*(⌊x/h⌋:ℤ) ∧ x-h*(⌊x/h⌋:ℤ)<h:=by
    intro x
    have h1:((⌊x/h⌋:ℤ):ℝ)*h ≤ x:=(le_div_iff₀ hh).1 (Int.floor_le _)
    have h2:x<(((⌊x/h⌋:ℤ):ℝ)+1)*h:=(div_lt_iff₀ hh).1 (Int.lt_floor_add_one _)
    exact ⟨by linarith,by linarith⟩
  exact ⟨(H _).1,(H _).2,(H _).1,(H _).2⟩

theorem ww_physicalCell_unrounded (n m:ℕ)(Q T:TubeLabel)(p:GridPoint)(hQ:coarseLabel m T=Q)
    {C:ℝ}(hI:incidence (delta (n+m)) C p T):
    |gridX (delta (m+3)) (wwPhysicalTubeChart m T)*wwPhysicalPointY n m p+
      gridY (delta (m+3)) (wwPhysicalTubeChart m T)-wwPhysicalPointX n m Q p| ≤ C*delta (m+3):=by
  obtain ⟨hx,hy⟩:=ww_physicalTubeChart_xy n m Q T hQ
  let d:=delta (n+m)
  let D:=delta n
  have hD:0 < D:=delta_pos n
  have he: gridX (delta (m+3)) (wwPhysicalTubeChart m T)*wwPhysicalPointY n m p+
      gridY (delta (m+3)) (wwPhysicalTubeChart m T)-wwPhysicalPointX n m Q p=
      (gridX d T*gridY d p+gridY d T-gridX d p)/(8*D):=by
    rw[hx,hy];dsimp[wwPhysicalPointX,wwPhysicalPointY,d,D]
    field_simp [(delta_pos n).ne'] <;> ring
  rw [he,abs_div,abs_of_pos (show 0 < 8*D by positivity)]
  have H:=div_le_div_of_nonneg_right hI (show 0 ≤ 8*D by positivity)
  refine H.trans_eq ?_
  rw[ww_delta_eighth,delta_add]
  dsimp[D,d]
  field_simp [(delta_pos n).ne'] <;> ring

theorem ww_physicalCell_incidence (n m:ℕ)(Q T:TubeLabel)(p:GridPoint)(hQ:coarseLabel m T=Q)
    {C:ℝ}(hI:incidence (delta (n+m)) C p T):
    incidence (delta (m+3)) (C+2) (wwPhysicalPointChart n m Q p) (wwPhysicalTubeChart m T):=by
  let h:=delta (m+3)
  let u:=gridX h (wwPhysicalTubeChart m T)
  let v:=gridY h (wwPhysicalTubeChart m T)
  let x:=wwPhysicalPointX n m Q p
  let y:=wwPhysicalPointY n m p
  let x':=gridX h (wwPhysicalPointChart n m Q p)
  let y':=gridY h (wwPhysicalPointChart n m Q p)
  have H:|u*y+v-x| ≤ C*h:=ww_physicalCell_unrounded n m Q T p hQ hI
  have hxy:0 ≤ x-x' ∧ x-x'<h ∧ 0 ≤ y-y' ∧ y-y'<h:=ww_physicalPointChart_round n m Q p
  have hu:0 ≤ u ∧ u<1:=⟨(ww_physicalTubeChart_box m T).1,(ww_physicalTubeChart_box m T).2.1⟩
  have hE:|u*(y'-y)| ≤ h:=by
    rw[abs_mul,abs_of_nonneg hu.1,abs_sub_comm y' y,abs_of_nonneg hxy.2.2.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.2.le) hxy.2.2.1]
  change |u*y'+v-x'| ≤ (C+2)*h
  rw[show u*y'+v-x'= (u*y+v-x)+u*(y'-y)+(x-x') by ring]
  linarith [abs_add_le (u*y+v-x+u*(y'-y)) (x-x'),abs_add_le (u*y+v-x) (u*(y'-y)),
    show |x-x'| ≤ h by rw [abs_of_nonneg hxy.1];exact hxy.2.1.le]

theorem ww_physicalCell_point_box (n m:ℕ)(Q T:TubeLabel)(p:GridPoint)(hQ:coarseLabel m T=Q)
    {C:ℝ}(hC:C*delta m ≤ 1)(hp:inBox (n+m) p)(hI:incidence (delta (n+m)) C p T):
    inBox (m+3) (wwPhysicalPointChart n m Q p):=by
  have hpY:=box_coordinates hp
  have hY:0 ≤ wwPhysicalPointY n m p ∧ wwPhysicalPointY n m p<1/8:=by
    dsimp[wwPhysicalPointY];constructor <;> linarith [hpY.2.2.1,hpY.2.2.2]
  let h:=delta (m+3)
  let u:=gridX h (wwPhysicalTubeChart m T)
  let v:=gridY h (wwPhysicalTubeChart m T)
  let x:=wwPhysicalPointX n m Q p
  let y:=wwPhysicalPointY n m p
  have H:|u*y+v-x| ≤ C*h:=ww_physicalCell_unrounded n m Q T p hQ hI
  have hB:=ww_physicalTubeChart_box m T
  change 0 ≤ u ∧ u<1 ∧ 1/2 ≤ v ∧ v<5/8 at hB
  have hh:0 < h:=delta_pos _
  have hCh:C*h ≤ 1/8:=by dsimp[h];rw[ww_delta_eighth];linarith [hC]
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
