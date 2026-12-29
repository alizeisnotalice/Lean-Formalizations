module
public import R532.ActualOSWWeakCounterexample
public import R532.OS29.ScaleProduct
public import R532.ActualRWMultiTubeCorrection

@[expose] public section
namespace R532.OS29
open Set Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 4200000

/-- Actual unit-box chart. Scale d/8 (not d/4) ensures injectivity
on the original d-separated physical points. -/
def oswNiceChartPoint (n:ℕ) (v:Bool) (z:ℂ):GridPoint:=
    (⌊((R532.oswCoord v z).2+1)/(4*delta (n+3))⌋,
     ⌊((R532.oswCoord v z).1+1)/(4*delta (n+3))⌋)

def oswNiceChartTube (n:ℕ) (q:TubeLabel):TubeLabel:=
    (8*q.1,2*(q.2+gridBase n-q.1))

theorem oswNiceChart_delta (n:ℕ):delta (n+3)=delta n/8:=by
  rw [delta_add]
  norm_num [delta] <;> ring

theorem oswNiceChart_affine_floor (n:ℕ) (v:Bool) (z:ℂ):
    let d:=delta (n+3)
    let X:=((R532.oswCoord v z).2+1)/4
    let Y:=((R532.oswCoord v z).1+1)/4
    let p:=oswNiceChartPoint n v z
    0 ≤ X-gridX d p ∧ X-gridX d p < d ∧ 
    0 ≤ Y-gridY d p ∧ Y-gridY d p < d:=by
  intro d X Y p
  have hd:0 < d:=delta_pos _
  have hP:p=(⌊X/d⌋,⌊Y/d⌋):=by
    dsimp only [p,oswNiceChartPoint,X,Y,d]
    congr 1 <;> ring
  rw [hP]
  have hfloor (u:ℝ):0 ≤ u-d*((⌊u/d⌋:ℤ):ℝ) ∧ u-d*((⌊u/d⌋:ℤ):ℝ)<d:=by
    have h1:((⌊u/d⌋:ℤ):ℝ) ≤ u/d:=Int.floor_le _
    have h2:u/d<((⌊u/d⌋:ℤ):ℝ)+1:=Int.lt_floor_add_one _
    have H1:((⌊u/d⌋:ℤ):ℝ)*d ≤ u:=(le_div_iff₀ hd).1 h1
    have H2:u<(((⌊u/d⌋:ℤ):ℝ)+1)*d:=(div_lt_iff₀ hd).1 h2
    exact ⟨by nlinarith,by nlinarith⟩
  exact ⟨(hfloor X).1,(hfloor X).2,(hfloor Y).1,(hfloor Y).2⟩

theorem oswNiceChart_box {n:ℕ}{v:Bool}{z:ℂ}(hz:z∈R532.oswBox):
    inBox (n+3) (oswNiceChartPoint n v z):=by
  let d:=delta (n+3)
  let p:=oswNiceChartPoint n v z
  have hd:0 < d:=delta_pos _
  have hG:=delta_mul_base (n+3)
  obtain ⟨h1,h2⟩:=R532.oswCoord_box (v:=v) hz
  have hX:0 ≤ ((R532.oswCoord v z).2+1)/4 ∧ ((R532.oswCoord v z).2+1)/4 ≤ 1/2:=by
    exact ⟨by linarith [(abs_le.mp h2).1],by linarith [(abs_le.mp h2).2]⟩
  have hY:0 ≤ ((R532.oswCoord v z).1+1)/4 ∧ ((R532.oswCoord v z).1+1)/4 ≤ 1/2:=by
    exact ⟨by linarith [(abs_le.mp h1).1],by linarith [(abs_le.mp h1).2]⟩
  have hP:p=(⌊(((R532.oswCoord v z).2+1)/4)/d⌋,⌊(((R532.oswCoord v z).1+1)/4)/d⌋):=by
    dsimp only [p,oswNiceChartPoint,d];congr 1 <;> ring
  have hBounds (u:ℝ) (hu:0 ≤ u) (hu1:u ≤ 1/2):
      0 ≤ ⌊u/d⌋ ∧ ⌊u/d⌋<gridBase (n+3):=by
    refine ⟨Int.floor_nonneg.mpr (div_nonneg hu hd.le),?_⟩
    apply (Int.floor_lt).2
    have H:u < 1:=by linarith
    apply (div_lt_iff₀ hd).2
    nlinarith [hG]
  rw [show oswNiceChartPoint n v z=p by rfl,hP]
  exact ⟨(hBounds _ hX.1 hX.2).1,(hBounds _ hX.1 hX.2).2,
    (hBounds _ hY.1 hY.2).1,(hBounds _ hY.1 hY.2).2⟩

theorem oswNiceChart_injOn {n:ℕ}{v:Bool}(P:Finset ℂ)
    (hSep:∀x∈P,∀y∈P,x≠y → delta n ≤ dist x y):
    Set.InjOn (oswNiceChartPoint n v) P:=by
  intro x hx y hy he
  by_contra! hne
  have h1:=oswNiceChart_affine_floor n v x
  have h2:=oswNiceChart_affine_floor n v y
  dsimp only at h1 h2
  rw [he] at h1
  have hX:|(R532.oswCoord v x).2-(R532.oswCoord v y).2|<4*delta (n+3):=abs_lt.mpr ⟨by linarith [h1.1,h1.2.1,h2.1,h2.2.1],by linarith [h1.1,h1.2.1,h2.1,h2.2.1]⟩
  have hY:|(R532.oswCoord v x).1-(R532.oswCoord v y).1|<4*delta (n+3):=abs_lt.mpr ⟨by linarith [h1.2.2.1,h1.2.2.2,h2.2.2.1,h2.2.2.2],by linarith [h1.2.2.1,h1.2.2.2,h2.2.2.1,h2.2.2.2]⟩
  have h:=R532.oswCoordinate_separation v x y (hSep x hx y hy hne)
  rw [abs_sub_comm (R532.oswCoord v y).1,
    abs_sub_comm (R532.oswCoord v y).2] at h
  have hmax:=max_lt hY hX
  rw [oswNiceChart_delta] at hmax
  linarith

theorem oswNiceChart_tube_inj (n:ℕ):Function.Injective (oswNiceChartTube n):=by
  intro a b h
  have h1:=congrArg Prod.fst h
  have h2:=congrArg Prod.snd h
  change 8*a.1=8*b.1 at h1
  change 2*(a.2+gridBase n-a.1)=2*(b.2+gridBase n-b.1) at h2
  exact Prod.ext (by omega) (by omega)

theorem oswNiceChart_tube_coords (n:ℕ) (q:TubeLabel):
    gridX (delta (n+3)) (oswNiceChartTube n q)=gridX (delta n) q ∧ 
    gridY (delta (n+3)) (oswNiceChartTube n q)=(gridY (delta n) q+1-gridX (delta n) q)/4:=by
  unfold gridX gridY oswNiceChartTube
  simp only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  rw [oswNiceChart_delta]
  constructor
  · ring
  · have H:=delta_mul_base n
    nlinarith

theorem oswNiceChart_tube_slope {n:ℕ}{q:TubeLabel}(hq:q∈R532.oswStripLabels n):
    |gridX (delta (n+3)) (oswNiceChartTube n q)| ≤ 1:=by
  rw [(oswNiceChart_tube_coords n q).1]
  obtain ⟨h1,h2⟩:=Finset.mem_Icc.mp (Finset.mem_product.mp hq).1
  have hd:=delta_pos n
  have hG:=delta_mul_base n
  have h1':-(gridBase n:ℝ) ≤ (q.1:ℝ):=by exact_mod_cast h1
  have h2':(q.1:ℝ) ≤ gridBase n:=by exact_mod_cast h2
  unfold gridX
  exact abs_le.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_left h1' hd.le],by nlinarith [mul_le_mul_of_nonneg_left h2' hd.le]⟩

theorem oswNiceChart_incidence {n:ℕ}{v:Bool}{z:ℂ}{q:TubeLabel}
    (hq:q∈R532.oswStripLabels n) (hz:z∈R532.oswGridStrip n v q):
    incidence (delta (n+3)) 8 (oswNiceChartPoint n v z) (oswNiceChartTube n q):=by
  let d:=delta (n+3)
  let X:=((R532.oswCoord v z).2+1)/4
  let Y:=((R532.oswCoord v z).1+1)/4
  let p:=oswNiceChartPoint n v z
  let T:=oswNiceChartTube n q
  let a:=gridX d T
  let b:=gridY d T
  have hd:=delta_pos (n+3)
  have ha:|a| ≤ 1:=oswNiceChart_tube_slope hq
  have hxy:=oswNiceChart_affine_floor n v z
  change 0 ≤ X-gridX d p ∧ X-gridX d p < d ∧ 0 ≤ Y-gridY d p ∧ Y-gridY d p < d at hxy
  have hres:|a*Y+b-X| ≤ 6*d:=by
    have he:a*Y+b-X=-( (R532.oswCoord v z).2-gridX (delta n) q*(R532.oswCoord v z).1-gridY (delta n) q)/4:=by
      dsimp[a,b,d,T,X,Y]
      rw [(oswNiceChart_tube_coords n q).1,(oswNiceChart_tube_coords n q).2]
      ring
    rw [he,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4)]
    have hz':|(R532.oswCoord v z).2-gridX (delta n) q*(R532.oswCoord v z).1-gridY (delta n) q| ≤ 3*delta n:=by
      simpa [R532.oswGridStrip,R532.oswStrip,gridX,gridY,rwMulti_delta_rw] using hz
    dsimp[d];rw [oswNiceChart_delta]
    linarith
  have h1:|a*(gridY d p-Y)| ≤ d:=by
    rw [abs_mul,abs_sub_comm,abs_of_nonneg hxy.2.2.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) hxy.2.2.1]
  have h2:|X-gridX d p| ≤ d:=by rw [abs_of_nonneg hxy.1];exact hxy.2.1.le
  change |a*gridY d p+b-gridX d p| ≤ 8*d
  rw [show a*gridY d p+b-gridX d p=(a*Y+b-X)+a*(gridY d p-Y)+(X-gridX d p) by ring]
  linarith [abs_add_le (a*Y+b-X) (a*(gridY d p-Y)),
    abs_add_le (a*Y+b-X+a*(gridY d p-Y)) (X-gridX d p)]

end
end R532.OS29
