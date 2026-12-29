module
public import R532.ActualWWGlobalChartCells

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 5000000

def wwGlobalChartLineX (n m:ℕ)(Q:TubeLabel)(p:GridPoint):ℝ:=
  (gridX (delta (n+m)) p-gridX (delta n) Q*gridY (delta (n+m)) p-gridY (delta n) Q)/(8*delta n)+1/2
def wwGlobalChartLineY (n m:ℕ)(p:GridPoint):ℝ:=gridY (delta (n+m)) p/8

theorem wwGlobal_chart_scale (n m k:ℕ)(hk:k≤ m):
    8*delta n*delta (m+3-k)=delta (n+(m-k)):=by
  rw [show m+3-k=m-k+3 by omega,delta_add (m-k),delta_add n]
  have h:delta 3=1/8:=by norm_num [delta]
  rw [h]
  ring

theorem wwGlobal_chart_square_coords (n m k:ℕ)(hk:k≤ m)(Q v:TubeLabel):
    let R:=delta n
    let h:=delta (m+3-k)
    let D:=delta (n+(m-k))
    let w:=wwGlobalChartSquare m k Q v
    0≤gridX R Q+R*gridX h v-gridX D w ∧
    gridX R Q+R*gridX h v-gridX D w<D ∧
    gridY D w=gridY R Q+8*R*gridY h v-4*R:=by
  intro R h D w
  have hScale:8*R*h=D:=wwGlobal_chart_scale n m k hk
  have hB:D*(gridBase (m-k):ℝ)=R:=delta_mul_subscale_base n (m-k)
  have hx:gridX D w=gridX R Q+D*((v.1/8:ℤ):ℝ):=by
    unfold gridX w wwGlobalChartSquare
    push_cast
    linear_combination (Q.1:ℝ)*hB
  have hy:gridY D w=gridY R Q+D*(v.2:ℝ)-4*R:=by
    unfold gridY w wwGlobalChartSquare
    push_cast
    linear_combination ((Q.2:ℝ)-4)*hB
  have hRem:0≤(v.1:ℝ)-8*((v.1/8:ℤ):ℝ)∧(v.1:ℝ)-8*((v.1/8:ℤ):ℝ)<8:=by
    have h1:0≤v.1-8*(v.1/8):=by omega
    have h2:v.1-8*(v.1/8)<8:=by omega
    exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  have hDiff:gridX R Q+R*gridX h v-gridX D w=(R*h)*((v.1:ℝ)-8*((v.1/8:ℤ):ℝ)):=by
    rw [hx]
    unfold gridX
    rw [←hScale]
    ring
  rw [hDiff]
  refine ⟨mul_nonneg (by positivity [delta_pos n,delta_pos (m+3-k)]) hRem.1,?_,?_⟩
  · rw [←hScale]
    have H:=mul_lt_mul_of_pos_left hRem.2 (show 0<R*h by exact mul_pos (delta_pos _) (delta_pos _))
    linarith
  · rw [hy,←hScale]
    unfold gridY
    ring

/-- True lifted near-line property. The local parent point is at
distance at most two coarse chart mesh lengths in each coordinate
from the unrounded physical line parameter. The horizontal chart
rectangle is rounded to its genuine containing physical square.
This adds a fixed tolerance, not a scale-dependent hypothesis. -/
theorem wwGlobal_chart_square_near (n m k:ℕ)(hk:k≤ m){C:ℝ}(hC:0≤C)(Q v p pc:GridPoint)
    (hp:inBox (n+m) p)
    (hv:|gridX (delta (m+3-k)) v|≤1)
    (hI:incidence (delta (m+3-k)) C pc v)
    (hx:|gridX (delta (m+3-k)) pc-wwGlobalChartLineX n m Q p|≤2*delta (m+3-k))
    (hy:|gridY (delta (m+3-k)) pc-wwGlobalChartLineY n m p|≤2*delta (m+3-k))
    (hSlope:|gridX (delta (n+(m-k))) (wwGlobalChartSquare m k Q v)|≤1):
    incidence (delta (n+(m-k))) (C+7) (coarseLabel k p) (wwGlobalChartSquare m k Q v):=by
  let R:=delta n
  let h:=delta (m+3-k)
  let D:=delta (n+(m-k))
  let d:=delta (n+m)
  let w:=wwGlobalChartSquare m k Q v
  have hScale:8*R*h=D:=wwGlobal_chart_scale n m k hk
  have hR:0<R:=delta_pos _
  have hD:0<D:=delta_pos _
  have hh:0<h:=delta_pos _
  let X:=wwGlobalChartLineX n m Q p
  let Y:=wwGlobalChartLineY n m p
  let x:=gridX h pc
  let y:=gridY h pc
  let a:=gridX h v
  let b:=gridY h v
  change |a*y+b-x|≤C*h at hI
  change |x-X|≤2*h at hx
  change |y-Y|≤2*h at hy
  have h1:|a*(Y-y)|≤2*h:=by
    rw [abs_mul,abs_sub_comm Y y];exact (mul_le_mul hv hy (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hUn:|a*Y+b-X|≤(C+4)*h:=by
    rw [show a*Y+b-X=(a*y+b-x)+a*(Y-y)+(x-X) by ring]
    linarith [abs_add_le (a*y+b-x+a*(Y-y)) (x-X),abs_add_le (a*y+b-x) (a*(Y-y))]
  let x₀:=gridX d p;let y₀:=gridY d p
  let ac:=gridX R Q+R*a
  let bc:=gridY R Q+8*R*b-4*R
  have hExact:ac*y₀+bc-x₀=8*R*(a*Y+b-X):=by
    unfold ac bc x₀ y₀ X Y wwGlobalChartLineX wwGlobalChartLineY
    dsimp [d,R]
    field_simp [(delta_pos n).ne'] <;> ring
  have hPhys:|ac*y₀+bc-x₀|≤(C+4)*D:=by
    rw [hExact,abs_mul,abs_of_pos (by positivity :0<8*R),←hScale]
    exact (mul_le_mul_of_nonneg_left hUn (by positivity)).trans_eq (by ring)
  obtain ⟨hX,hX',hY⟩:=wwGlobal_chart_square_coords n m k hk Q v
  change 0≤ac-gridX D w at hX
  change ac-gridX D w<D at hX'
  change gridY D w=bc at hY
  have hy0:0≤y₀∧y₀≤1:=⟨(box_coordinates hp).2.2.1,(box_coordinates hp).2.2.2.le⟩
  have hDiff:|(gridX D w-ac)*y₀|≤D:=by
    rw [abs_mul,abs_sub_comm (gridX D w) ac,abs_of_nonneg hX,abs_of_nonneg hy0.1]
    exact (mul_le_mul_of_nonneg_right hX'.le hy0.1).trans (mul_le_of_le_one_right hD.le hy0.2)
  have hFin:|gridX D w*y₀+gridY D w-x₀|≤(C+5)*D:=by
    rw [hY,show gridX D w*y₀+bc-x₀=(ac*y₀+bc-x₀)+(gridX D w-ac)*y₀ by ring]
    linarith [abs_add_le (ac*y₀+bc-x₀) ((gridX D w-ac)*y₀)]
  have hOff:=offsets_general (n+(m-k)) k p
  rw [show n+(m-k)+k=n+m by omega] at hOff
  change 0≤x₀-gridX D (coarseLabel k p) ∧ x₀-gridX D (coarseLabel k p)<D ∧
    0≤y₀-gridY D (coarseLabel k p) ∧ y₀-gridY D (coarseLabel k p)<D at hOff
  have hE1:|gridX D w*(gridY D (coarseLabel k p)-y₀)|≤D:=by
    rw [abs_mul,abs_sub_comm _ y₀,abs_of_nonneg hOff.2.2.1]
    exact (mul_le_mul_of_nonneg_right hSlope hOff.2.2.1).trans (by simpa using hOff.2.2.2.le)
  have hE2:|x₀-gridX D (coarseLabel k p)|≤D:=by rw [abs_of_nonneg hOff.1];exact hOff.2.1.le
  change |gridX D w*gridY D (coarseLabel k p)+gridY D w-gridX D (coarseLabel k p)|≤(C+7)*D
  rw [show gridX D w*gridY D (coarseLabel k p)+gridY D w-gridX D (coarseLabel k p)=
      (gridX D w*y₀+gridY D w-x₀)+gridX D w*(gridY D (coarseLabel k p)-y₀)+(x₀-gridX D (coarseLabel k p)) by ring]
  linarith [abs_add_le (gridX D w*y₀+gridY D w-x₀+gridX D w*(gridY D (coarseLabel k p)-y₀)) (x₀-gridX D (coarseLabel k p)),
    abs_add_le (gridX D w*y₀+gridY D w-x₀) (gridX D w*(gridY D (coarseLabel k p)-y₀))]

end
end R532.OS29
