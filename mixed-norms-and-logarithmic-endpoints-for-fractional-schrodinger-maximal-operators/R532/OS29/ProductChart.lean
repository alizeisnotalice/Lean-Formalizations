module
public import R532.OS29.SlopeThin

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2400000

def shearX (n:ℕ)(T₀:TubeLabel)(p:GridPoint):ℝ:=
    (project (delta (2*n)) (gridX (delta n) T₀) p-gridY (delta n) T₀)/delta n+1

def shearXIndex (n:ℕ)(T₀:TubeLabel)(p:GridPoint):ℤ:=⌊shearX n T₀ p/delta n⌋
def rowPoint (n:ℕ)(T₀:TubeLabel)(p:GridPoint):GridPoint:=
    (shearXIndex n T₀ p,(coarseLabel n p).2)

def rawRowTube (n:ℕ)(T:TubeLabel):TubeLabel:=
    ((localLabel n T).1,(localLabel n T).2+gridBase n)

def rowResidual (n:ℕ)(T₀:TubeLabel)(p:GridPoint)(T:TubeLabel):ℝ:=
    gridX (delta n) (rawRowTube n T)*gridY (delta n) (rowPoint n T₀ p)+
      gridY (delta n) (rawRowTube n T)-gridX (delta n) (rowPoint n T₀ p)

def rowInterceptShift (n:ℕ)(T₀:TubeLabel)(p:GridPoint)(T:TubeLabel):ℤ:=
    ⌊-rowResidual n T₀ p T/delta n⌋

def rowTube (n:ℕ)(T₀:TubeLabel)(p:GridPoint)(T:TubeLabel):TubeLabel:=
    ((rawRowTube n T).1,(rawRowTube n T).2+rowInterceptShift n T₀ p T)

theorem shearX_round (n:ℕ)(T₀:TubeLabel)(p:GridPoint):
    0≤shearX n T₀ p-gridX (delta n) (rowPoint n T₀ p) ∧
      shearX n T₀ p-gridX (delta n) (rowPoint n T₀ p)<delta n:=by
  have hd:=delta_pos n
  have h₁:=Int.floor_le (shearX n T₀ p/delta n)
  have h₂:=Int.lt_floor_add_one (shearX n T₀ p/delta n)
  have h₃:((shearXIndex n T₀ p:ℤ):ℝ)*delta n≤shearX n T₀ p:=(le_div_iff₀ hd).1 h₁
  have h₄:shearX n T₀ p<(((shearXIndex n T₀ p:ℤ):ℝ)+1)*delta n:=(div_lt_iff₀ hd).1 h₂
  change 0≤shearX n T₀ p-delta n*(shearXIndex n T₀ p:ℝ)∧shearX n T₀ p-delta n*(shearXIndex n T₀ p:ℝ) < delta n
  constructor <;> nlinarith

theorem rawRowTube_coordinates (n:ℕ)(T:TubeLabel):
    gridX (delta n) (rawRowTube n T)=gridX (delta n) (localLabel n T)∧
    gridY (delta n) (rawRowTube n T)=gridY (delta n) (localLabel n T)+1:=by
  refine ⟨rfl,?_⟩
  unfold gridY rawRowTube
  simp only [Int.cast_add]
  rw [mul_add,delta_mul_base]

theorem actual_shear_incidence (n:ℕ){C:ℝ}(hC:0≤C){T₀ T:TubeLabel}(hT:coarseLabel n T=T₀)
    {p:GridPoint}(hp:inBox (2*n) p)(hi:incidence (delta (2*n)) C p T):
    |gridX (delta n) (rawRowTube n T)*gridY (delta (2*n)) p+
      gridY (delta n) (rawRowTube n T)-shearX n T₀ p|≤C*delta n:=by
  let D:=delta n; let d:=delta (2*n)
  have hD:=delta_pos n
  have he: D*(gridX D (rawRowTube n T)*gridY d p+gridY D (rawRowTube n T)-shearX n T₀ p)=
      gridX d T*gridY d p+gridY d T-gridX d p:=by
    have hx:=gridX_coarse_local n T
    have hy:=gridY_coarse_local n T
    rw [hT] at hx hy
    rw [rawRowTube_coordinates n T |>.1,rawRowTube_coordinates n T |>.2]
    unfold shearX project
    change D*(gridX D (localLabel n T)*gridY d p+(gridY D (localLabel n T)+1)-
      ((gridX d p-gridX D T₀*gridY d p-gridY D T₀)/D+1))=_
    rw [hx,hy]
    dsimp [D,d]
    field_simp [ne_of_gt (delta_pos n)]
    <;> ring
  have h:=hi
  unfold incidence at h
  rw [←he,abs_mul,abs_of_pos hD,delta_double] at h
  change |gridX D (rawRowTube n T)*gridY d p+gridY D (rawRowTube n T)-shearX n T₀ p|≤C*D
  apply (mul_le_mul_iff_right₀ hD).mp
  calc
    _ ≤ C*(D^2):=by simpa [d,D] using h
    _ = _:=by ring

theorem rawRow_bounds (n:ℕ){C:ℝ}(hC:0≤C)(hSmall:C*delta n≤1/2)
    {T₀ T:TubeLabel}(hT:coarseLabel n T=T₀){p:GridPoint}(hp:inBox (2*n) p)
    (hi:incidence (delta (2*n)) C p T):
    0≤shearXIndex n T₀ p∧shearXIndex n T₀ p<4*gridBase n ∧
      |rowResidual n T₀ p T|≤(C+2)*delta n:=by
  let D:=delta n; let d:=delta (2*n)
  let a:=gridX D (rawRowTube n T); let b:=gridY D (rawRowTube n T)
  let y:=gridY d p; let Y:=gridY D (rowPoint n T₀ p); let x:=shearX n T₀ p
  let X:=gridX D (rowPoint n T₀ p)
  have hD:=delta_pos n
  have ⟨ha,ha1,hb,hb1⟩:=box_coordinates (localLabel_box n T)
  rw [←(rawRowTube_coordinates n T).1] at ha ha1
  have hb':1≤b∧b<2:=by dsimp [b,D]; rw [(rawRowTube_coordinates n T).2]; constructor <;> linarith
  have hy:0≤y ∧ y<1:=⟨(box_coordinates hp).2.2.1,(box_coordinates hp).2.2.2⟩
  have hxy:=actual_shear_incidence n hC hT hp hi
  change |a*y+b-x|≤C*D at hxy
  change 0≤a at ha
  change a<1 at ha1
  change C*D≤1/2 at hSmall
  have hNear:1/2≤x∧x≤(7/2:ℝ):=by
    constructor
    · nlinarith [(abs_le.mp hxy).2,mul_nonneg ha hy.1]
    · nlinarith [(abs_le.mp hxy).1, mul_nonneg (sub_nonneg.mpr ha1.le) hy.1]
  have hround:=shearX_round n T₀ p
  change 0≤x-X∧x-X<D at hround
  have hidx0:0≤shearXIndex n T₀ p:=Int.floor_nonneg.mpr (div_nonneg (by linarith [hNear.1]) hD.le)
  have hidx1:shearXIndex n T₀ p<4*gridBase n:=by
    have hc:(shearXIndex n T₀ p:ℝ)<(4:ℝ)*gridBase n:=by
      apply (mul_lt_mul_iff_right₀ hD).mp
      have he: D*(4*(gridBase n:ℝ))=4:=by rw [mul_left_comm,delta_mul_base]; ring
      change X< D*(4*(gridBase n:ℝ))
      rw [he]
      linarith [hround.1,hNear.2]
    exact_mod_cast hc
  refine ⟨hidx0,hidx1,?_⟩
  have hY:0≤y-Y∧y-Y<D:=⟨(coarse_offsets n p).2.2.1,(coarse_offsets n p).2.2.2⟩
  have hs:|a*(Y-y)|≤D:=by
    rw [abs_mul,abs_of_nonneg ha,abs_sub_comm Y y,abs_of_nonneg hY.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1.le) hY.1]
  have hx:|x-X|≤D:=by rw [abs_of_nonneg hround.1]; exact hround.2.le
  change |a*Y+b-X|≤(C+2)*D
  rw [show a*Y+b-X=(a*y+b-x)+a*(Y-y)+(x-X) by ring]
  linarith [abs_add_le (a*y+b-x+a*(Y-y)) (x-X),abs_add_le (a*y+b-x) (a*(Y-y))]

theorem rowTube_residual (n:ℕ)(T₀:TubeLabel)(p:GridPoint)(T:TubeLabel):
    incidence (delta n) 2 (rowPoint n T₀ p) (rowTube n T₀ p T):=by
  let D:=delta n
  let u:=rowResidual n T₀ p T
  let j:=rowInterceptShift n T₀ p T
  have hD:=delta_pos n
  have h1:=Int.floor_le (-u/D)
  have h2:=Int.lt_floor_add_one (-u/D)
  have hj₁:(j:ℝ)*D≤ -u:=(le_div_iff₀ hD).1 h1
  have hj₂: -u<((j:ℝ)+1)*D:=(div_lt_iff₀ hD).1 h2
  unfold incidence
  have he: gridX D (rowTube n T₀ p T)*gridY D (rowPoint n T₀ p)+gridY D (rowTube n T₀ p T)-gridX D (rowPoint n T₀ p)=u+D*j:=by
    dsimp only [D,u,j,rowTube,rowResidual,gridX,gridY]
    push_cast
    ring
  rw [he]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem rowInterceptShift_bound (n:ℕ){C:ℝ}{T₀ T:TubeLabel}{p:GridPoint}
    (h:|rowResidual n T₀ p T|≤(C+2)*delta n):
    |(rowInterceptShift n T₀ p T:ℝ)|≤C+3:=by
  let D:=delta n
  let u:=rowResidual n T₀ p T
  let j:=rowInterceptShift n T₀ p T
  have hD:=delta_pos n
  have hfloor:=Int.floor_le (-u/D)
  have hfloor':=Int.lt_floor_add_one (-u/D)
  change (j:ℝ)≤ -u/D at hfloor
  change -u/D<(j:ℝ)+1 at hfloor'
  have hU:-(C+2)≤ -u/D∧ -u/D≤C+2:=by
    constructor
    · apply (le_div_iff₀ hD).2; linarith [(abs_le.mp h).2]
    · apply (div_le_iff₀ hD).2; linarith [(abs_le.mp h).1]
  exact abs_le.mpr ⟨by linarith [hU.1],by linarith [hU.2]⟩

theorem rowTube_slope (n:ℕ){T₀ T:TubeLabel}(hT:coarseLabel n T=T₀)(p:GridPoint):
    gridX (delta n) (rowTube n T₀ p T)=
      (gridX (delta (2*n)) T-gridX (delta n) T₀)/delta n:=by
  rw [gridX_coarse_local n T,hT]
  change gridX (delta n) (localLabel n T)=
      (gridX (delta n) T₀+delta n*gridX (delta n) (localLabel n T)-gridX (delta n) T₀)/delta n
  field_simp [ne_of_gt (delta_pos n)]
  <;> ring

theorem rowTube_label_bounds (n J:ℕ){T₀ T:TubeLabel}{p:GridPoint}
    (hj:|(rowInterceptShift n T₀ p T:ℝ)|≤J)(hJ:(J:ℤ)≤gridBase n):
    |(rowTube n T₀ p T).1|≤gridBase n ∧ |(rowTube n T₀ p T).2|≤6*gridBase n:=by
  obtain ⟨ha,ha',hb,hb'⟩:=localLabel_box n T
  have hj':|(rowInterceptShift n T₀ p T:ℤ)|≤(J:ℤ):=by exact_mod_cast hj
  change |(localLabel n T).1|≤gridBase n ∧
    |(localLabel n T).2+gridBase n+rowInterceptShift n T₀ p T|≤6*gridBase n
  rw [abs_of_nonneg ha]
  have hh₁:-(J:ℤ)≤rowInterceptShift n T₀ p T:=(abs_le.mp hj').1
  have hh₂:rowInterceptShift n T₀ p T≤(J:ℤ):=(abs_le.mp hj').2
  exact ⟨ha'.le,abs_le.mpr ⟨by omega,by omega⟩⟩

/-- Exact local chart offset, used for the rounded A.6 projection. -/
def chartOffset (n:ℕ)(T₀:TubeLabel)(Q:GridPoint):ℝ:=
    (project (delta n) (gridX (delta n) T₀) Q-gridY (delta n) T₀)/delta n+1

theorem shearX_local (n:ℕ)(T₀:TubeLabel)(p:GridPoint):
    shearX n T₀ p=chartOffset n T₀ (coarseLabel n p)+project (delta n) (gridX (delta n) T₀) (localLabel n p):=by
  unfold shearX chartOffset project
  rw [gridX_coarse_local n p,gridY_coarse_local n p]
  field_simp [ne_of_gt (delta_pos n)]
  <;> ring

def chartRoundedLocal (n:ℕ)(T₀:TubeLabel)(Q:GridPoint)(p:GridPoint):ℝ:=
    delta n*(⌊(chartOffset n T₀ Q+project (delta n) (gridX (delta n) T₀) p)/delta n⌋:ℤ)-chartOffset n T₀ Q

theorem chartRoundedLocal_error (n:ℕ)(T₀:TubeLabel)(Q p:GridPoint):
    |chartRoundedLocal n T₀ Q p-project (delta n) (gridX (delta n) T₀) p|≤delta n:=by
  let D:=delta n
  let c:=chartOffset n T₀ Q
  let z:=project D (gridX D T₀) p
  let j:=⌊(c+z)/D⌋
  have hD:=delta_pos n
  have h1:(j:ℝ)*D≤c+z:=(le_div_iff₀ hD).1 (Int.floor_le _)
  have h2:c+z<((j:ℝ)+1)*D:=(div_lt_iff₀ hD).1 (Int.lt_floor_add_one _)
  change |D*(j:ℝ)-c-z|≤D
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem chartRoundedLocal_actual (n:ℕ)(T₀:TubeLabel){Q p:GridPoint}(h:coarseLabel n p=Q):
    chartRoundedLocal n T₀ Q (localLabel n p)+chartOffset n T₀ Q=
      gridX (delta n) (rowPoint n T₀ p):=by
  change delta n*(⌊(chartOffset n T₀ Q+project (delta n) (gridX (delta n) T₀) (localLabel n p))/delta n⌋:ℤ)-chartOffset n T₀ Q+
    chartOffset n T₀ Q=delta n*(⌊shearX n T₀ p/delta n⌋:ℤ)
  rw [shearX_local n T₀ p,h]
  ring

end
end R532.OS29
