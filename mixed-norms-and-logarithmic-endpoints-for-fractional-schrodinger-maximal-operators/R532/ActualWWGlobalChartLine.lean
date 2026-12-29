module
public import R532.ActualWWGlobalChartNear

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 4500000

def wwGlobalUnpaddedLine (n m:ℕ)(Q:TubeLabel)(p:GridPoint):GridPoint:=
  (⌊wwGlobalChartLineX n m Q p/delta (m+3)⌋,⌊wwGlobalChartLineY n m p/delta (m+3)⌋)

def wwGlobalPaddedLine (n m a:ℕ)(Q:TubeLabel)(p:GridPoint):GridPoint:=
  (gridBase a*(wwGlobalUnpaddedLine n m Q p).1,gridBase a*(wwGlobalUnpaddedLine n m Q p).2)

theorem wwGlobal_chart_line_parent (n m a k:ℕ)(Q:TubeLabel)(p:GridPoint):
    coarseLabel (k+a) (wwGlobalPaddedLine n m a Q p)=coarseLabel k (wwGlobalUnpaddedLine n m Q p):=by
  -- work on the two actual integer quotients
  ext <;> simp only [coarseLabel,wwGlobalPaddedLine,gridBase_add] <;>
    rw [mul_comm (gridBase k) (gridBase a),wwGlobal_int_div_scale (gridBase_pos a) (gridBase_pos k)]

theorem wwGlobal_chart_line_error (n m a k:ℕ)(hk:k≤ m)(Q:TubeLabel)(p:GridPoint):
    let pc:=coarseLabel (k+a) (wwGlobalPaddedLine n m a Q p)
    let h:=delta (m+3-k)
    |gridX h pc-wwGlobalChartLineX n m Q p|≤2*h ∧
    |gridY h pc-wwGlobalChartLineY n m p|≤2*h:=by
  intro pc h
  change |gridX h (coarseLabel (k+a) (wwGlobalPaddedLine n m a Q p))-wwGlobalChartLineX n m Q p|≤2*h ∧
    |gridY h (coarseLabel (k+a) (wwGlobalPaddedLine n m a Q p))-wwGlobalChartLineY n m p|≤2*h
  rw [wwGlobal_chart_line_parent]
  let p₀:=wwGlobalUnpaddedLine n m Q p
  have hf:0<delta (m+3):=delta_pos _
  have hf' : delta (m+3)≤h:=by
    change delta (m+3)≤delta (m+3-k)
    conv_lhs=>rw [show m+3=m+3-k+k by omega]
    exact delta_add_le_left _ _
  have H:=offsets_general (m+3-k) k p₀
  rw [show m+3-k+k=m+3 by omega] at H
  have hX:=wwGlobal_grid_floor_error hf (wwGlobalChartLineX n m Q p)
  have hY:=wwGlobal_grid_floor_error hf (wwGlobalChartLineY n m p)
  change 0≤wwGlobalChartLineX n m Q p-gridX (delta (m+3)) p₀ ∧
    wwGlobalChartLineX n m Q p-gridX (delta (m+3)) p₀<delta (m+3) at hX
  change 0≤wwGlobalChartLineY n m p-gridY (delta (m+3)) p₀ ∧
    wwGlobalChartLineY n m p-gridY (delta (m+3)) p₀<delta (m+3) at hY
  exact ⟨abs_le.mpr ⟨by linarith [H.2.1,hX.2],by linarith [H.1,hX.1,delta_pos (m+3-k)]⟩,
    abs_le.mpr ⟨by linarith [H.2.2.2,hY.2],by linarith [H.2.2.1,hY.1,delta_pos (m+3-k)]⟩⟩

theorem wwGlobal_chart_fine_box (m a:ℕ)(T:TubeLabel):inBox (m+3+a) (wwGlobalChartFine m a T):=by
  have hB:gridBase (m+3+a)=gridBase a*(8*gridBase m):=by
    rw [gridBase_add,gridBase_add]
    have H:gridBase 3=8:=by norm_num [gridBase]
    rw [H]
    ring
  have hA:=gridBase_pos a
  have hM:=gridBase_pos m
  obtain ⟨h1,h2,h3,h4⟩:=localLabel_box m T
  dsimp [inBox,wwGlobalChartFine]
  rw [hB]
  exact ⟨by positivity, mul_lt_mul_of_pos_left (by omega) hA,by positivity,mul_lt_mul_of_pos_left (by omega) hA⟩

theorem wwGlobal_chart_square_parent (m a k:ℕ)(hk:k≤ m){Q v:TubeLabel}{U E:Finset TubeLabel}
    (hE:E⊆(tubeFiber m U Q).image (wwGlobalChartFine m a))
    (hv:v∈E.image (coarseLabel (k+a))):
    coarseLabel (m-k) (wwGlobalChartSquare m k Q v)=Q:=by
  obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hv
  obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp (hE ht)
  obtain ⟨hTU,hTQ⟩:=Finset.mem_filter.mp hT
  rw [←hTQ,wwGlobal_chart_parent_square m a k hk]
  have H:∀x:ℤ,x/gridBase k/gridBase (m-k)=x/gridBase m:=by
    intro x
    rw [Int.ediv_ediv,if_neg (fun h=> (not_lt_of_ge (gridBase_pos k).le) h.1),sub_zero,←gridBase_add,show k+(m-k)=m by omega]
  exact Prod.ext (H T.1) (H T.2)

theorem wwGlobal_chart_parent_box (m a k:ℕ)(hk:k≤ m){v:TubeLabel}{E:Finset TubeLabel}
    (hE:∀T∈E,∃U:TubeLabel,T=wwGlobalChartFine m a U)
    (hv:v∈E.image (coarseLabel (k+a))):
    inBox (m+3-k) v:=by
  obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hv
  obtain ⟨T,rfl⟩:=hE t ht
  apply coarseLabel_box_general (m+3-k) (k+a)
  rw [show m+3-k+(k+a)=m+3+a by omega]
  exact wwGlobal_chart_fine_box _ _ _

theorem wwGlobal_chart_parent_physical_slope (n m a k:ℕ)(hk:k≤ m)
    (Q v:TubeLabel)(U E:Finset TubeLabel)
    (hSlope:∀T∈U,|gridX (delta (n+m)) T|≤1)
    (hE:E⊆(tubeFiber m U Q).image (wwGlobalChartFine m a))
    (hv:v∈E.image (coarseLabel (k+a))):
    |gridX (delta (n+(m-k))) (wwGlobalChartSquare m k Q v)|≤1:=by
  obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hv
  obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp (hE ht)
  obtain ⟨hTU,hTQ⟩:=Finset.mem_filter.mp hT
  rw [←hTQ,wwGlobal_chart_parent_square m a k hk]
  apply coarse_slope_general (n+(m-k)) k
  rw [show n+(m-k)+k=n+m by omega]
  exact hSlope T hTU

end
end R532.OS29
