module
public import R532.OS29.ProjectionThin

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1800000

def gridBase (n:ℕ):ℤ:=2^n
def coarseLabel (n:ℕ)(p:GridPoint):GridPoint:=(p.1/gridBase n,p.2/gridBase n)
def localLabel (n:ℕ)(p:GridPoint):GridPoint:=(p.1%gridBase n,p.2%gridBase n)
def inBox (n:ℕ)(p:GridPoint):Prop:=0≤p.1∧p.1<gridBase n∧0≤p.2∧p.2<gridBase n

theorem gridBase_pos (n:ℕ):0<gridBase n:=by unfold gridBase; positivity
theorem gridBase_real (n:ℕ): (gridBase n:ℝ)=(2:ℝ)^n:=by simp [gridBase]
theorem delta_mul_base (n:ℕ):delta n*(gridBase n:ℝ)=1:=by rw [gridBase_real,delta_mul_pow]
theorem gridBase_double (n:ℕ):gridBase (2*n)=gridBase n*gridBase n:=by unfold gridBase; rw [show 2*n=n+n by omega,pow_add]
theorem delta_fine_mul_base (n:ℕ):delta (2*n)*(gridBase n:ℝ)=delta n:=by
  rw [delta_double,pow_two,mul_assoc,delta_mul_base,mul_one]
theorem localLabel_box (n:ℕ)(p:GridPoint):inBox n (localLabel n p):=
  ⟨Int.emod_nonneg _ (ne_of_gt (gridBase_pos n)),Int.emod_lt_of_pos _ (gridBase_pos n),
    Int.emod_nonneg _ (ne_of_gt (gridBase_pos n)),Int.emod_lt_of_pos _ (gridBase_pos n)⟩

theorem coarseLabel_box (n:ℕ){p:GridPoint}(hp:inBox (2*n) p):inBox n (coarseLabel n p):=by
  obtain ⟨h1,h2,h3,h4⟩:=hp
  rw [gridBase_double] at h2 h4
  exact ⟨Int.ediv_nonneg h1 (gridBase_pos n).le,
    (Int.ediv_lt_iff_lt_mul (gridBase_pos n)).2 h2,
    Int.ediv_nonneg h3 (gridBase_pos n).le,
    (Int.ediv_lt_iff_lt_mul (gridBase_pos n)).2 h4⟩

theorem box_coordinates {n:ℕ}{p:GridPoint}(hp:inBox n p):
    0≤gridX (delta n) p ∧ gridX (delta n) p<1 ∧
    0≤gridY (delta n) p ∧ gridY (delta n) p<1:=by
  obtain ⟨h1,h2,h3,h4⟩:=hp
  unfold gridX gridY
  have hx:(p.1:ℝ)<gridBase n:=by exact_mod_cast h2
  have hy:(p.2:ℝ)<gridBase n:=by exact_mod_cast h4
  exact ⟨mul_nonneg (delta_pos n).le (by exact_mod_cast h1),
    (mul_lt_mul_of_pos_left hx (delta_pos n)).trans_eq (delta_mul_base n),
    mul_nonneg (delta_pos n).le (by exact_mod_cast h3),
    (mul_lt_mul_of_pos_left hy (delta_pos n)).trans_eq (delta_mul_base n)⟩

theorem box_dist_le_one {n:ℕ}{p q:GridPoint}(hp:inBox n p)(hq:inBox n q):
    gridDist (delta n) p q≤1:=by
  obtain ⟨hx,hx1,hy,hy1⟩:=box_coordinates hp
  obtain ⟨hx',hx1',hy',hy1'⟩:=box_coordinates hq
  unfold gridDist
  exact max_le (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem gridX_coarse_local (n:ℕ)(p:GridPoint):
    gridX (delta (2*n)) p=gridX (delta n) (coarseLabel n p)+delta n*gridX (delta n) (localLabel n p):=by
  have h:=Int.emod_add_mul_ediv p.1 (gridBase n)
  have he:(p.1:ℝ)=((p.1%gridBase n:ℤ):ℝ)+(gridBase n:ℝ)*((p.1/gridBase n:ℤ):ℝ):=by exact_mod_cast h.symm
  unfold gridX coarseLabel localLabel
  simp only
  conv_lhs => rw [he,mul_add,←mul_assoc,delta_fine_mul_base,delta_double]
  ring

theorem gridY_coarse_local (n:ℕ)(p:GridPoint):
    gridY (delta (2*n)) p=gridY (delta n) (coarseLabel n p)+delta n*gridY (delta n) (localLabel n p):=by
  have h:=Int.emod_add_mul_ediv p.2 (gridBase n)
  have he:(p.2:ℝ)=((p.2%gridBase n:ℤ):ℝ)+(gridBase n:ℝ)*((p.2/gridBase n:ℤ):ℝ):=by exact_mod_cast h.symm
  unfold gridY coarseLabel localLabel
  simp only
  conv_lhs => rw [he,mul_add,←mul_assoc,delta_fine_mul_base,delta_double]
  ring

theorem coarse_offsets (n:ℕ)(p:GridPoint):
    0≤gridX (delta (2*n)) p-gridX (delta n) (coarseLabel n p) ∧
    gridX (delta (2*n)) p-gridX (delta n) (coarseLabel n p)<delta n ∧
    0≤gridY (delta (2*n)) p-gridY (delta n) (coarseLabel n p) ∧
    gridY (delta (2*n)) p-gridY (delta n) (coarseLabel n p)<delta n:=by
  obtain ⟨hx,hx1,hy,hy1⟩:=box_coordinates (localLabel_box n p)
  rw [gridX_coarse_local n,gridY_coarse_local n]
  have h1:=mul_lt_mul_of_pos_left hx1 (delta_pos n)
  have h2:=mul_lt_mul_of_pos_left hy1 (delta_pos n)
  have h3:=mul_nonneg (delta_pos n).le hx
  have h4:=mul_nonneg (delta_pos n).le hy
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem coarse_gridDist (n:ℕ)(p q:GridPoint):
    gridDist (delta n) (coarseLabel n p) (coarseLabel n q)≤gridDist (delta (2*n)) p q+delta n ∧
    gridDist (delta (2*n)) p q≤gridDist (delta n) (coarseLabel n p) (coarseLabel n q)+delta n:=by
  obtain ⟨hp,hp',hp₂,hp₂'⟩:=coarse_offsets n p
  obtain ⟨hq,hq',hq₂,hq₂'⟩:=coarse_offsets n q
  have hx:|gridX (delta (2*n)) p-gridX (delta (2*n)) q -
    (gridX (delta n) (coarseLabel n p)-gridX (delta n) (coarseLabel n q))|≤delta n:=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have hy:|gridY (delta (2*n)) p-gridY (delta (2*n)) q -
    (gridY (delta n) (coarseLabel n p)-gridY (delta n) (coarseLabel n q))|≤delta n:=
    abs_le.mpr ⟨by linarith,by linarith⟩
  unfold gridDist
  constructor <;> apply max_le
  · have h:=abs_sub_le (gridX (delta n) (coarseLabel n p)-gridX (delta n) (coarseLabel n q)) 
        (gridX (delta (2*n)) p-gridX (delta (2*n)) q) 0
    rw [abs_sub_comm (gridX (delta n) (coarseLabel n p)-gridX (delta n) (coarseLabel n q))
      (gridX (delta (2*n)) p-gridX (delta (2*n)) q),sub_zero] at h
    simp only [sub_zero] at h
    exact h.trans (by linarith [le_max_left |gridX (delta (2*n)) p-gridX (delta (2*n)) q| |gridY (delta (2*n)) p-gridY (delta (2*n)) q|])
  · have h:=abs_sub_le (gridY (delta n) (coarseLabel n p)-gridY (delta n) (coarseLabel n q))
        (gridY (delta (2*n)) p-gridY (delta (2*n)) q) 0
    rw [abs_sub_comm (gridY (delta n) (coarseLabel n p)-gridY (delta n) (coarseLabel n q))
      (gridY (delta (2*n)) p-gridY (delta (2*n)) q),sub_zero] at h
    simp only [sub_zero] at h
    exact h.trans (by linarith [le_max_right |gridX (delta (2*n)) p-gridX (delta (2*n)) q| |gridY (delta (2*n)) p-gridY (delta (2*n)) q|])
  · have h:=abs_sub_le (gridX (delta (2*n)) p-gridX (delta (2*n)) q) 
        (gridX (delta n) (coarseLabel n p)-gridX (delta n) (coarseLabel n q)) 0
    simp only [sub_zero] at h
    exact h.trans (by linarith [le_max_left |gridX (delta n) (coarseLabel n p)-gridX (delta n) (coarseLabel n q)| |gridY (delta n) (coarseLabel n p)-gridY (delta n) (coarseLabel n q)|])
  · have h:=abs_sub_le (gridY (delta (2*n)) p-gridY (delta (2*n)) q) 
        (gridY (delta n) (coarseLabel n p)-gridY (delta n) (coarseLabel n q)) 0
    simp only [sub_zero] at h
    exact h.trans (by linarith [le_max_right |gridX (delta n) (coarseLabel n p)-gridX (delta n) (coarseLabel n q)| |gridY (delta n) (coarseLabel n p)-gridY (delta n) (coarseLabel n q)|])

theorem local_gridDist_same_coarse (n:ℕ){p q:GridPoint}(h:coarseLabel n p=coarseLabel n q):
    gridDist (delta (2*n)) p q=delta n*gridDist (delta n) (localLabel n p) (localLabel n q):=by
  unfold gridDist
  rw [gridX_coarse_local n p,gridX_coarse_local n q,gridY_coarse_local n p,gridY_coarse_local n q,h]
  rw [show gridX (delta n) (coarseLabel n q)+delta n*gridX (delta n) (localLabel n p)-
    (gridX (delta n) (coarseLabel n q)+delta n*gridX (delta n) (localLabel n q))=
    delta n*(gridX (delta n) (localLabel n p)-gridX (delta n) (localLabel n q)) by ring,
    show gridY (delta n) (coarseLabel n q)+delta n*gridY (delta n) (localLabel n p)-
    (gridY (delta n) (coarseLabel n q)+delta n*gridY (delta n) (localLabel n q))=
    delta n*(gridY (delta n) (localLabel n p)-gridY (delta n) (localLabel n q)) by ring,
    abs_mul,abs_mul,abs_of_pos (delta_pos n),mul_max_of_nonneg _ _ (delta_pos n).le]

theorem localLabel_injective {n:ℕ}{p q:GridPoint}(h:coarseLabel n p=coarseLabel n q)
    (h':localLabel n p=localLabel n q):p=q:=by
  have h1:=congrArg Prod.fst h
  have h2:=congrArg Prod.snd h
  have h3:=congrArg Prod.fst h'
  have h4:=congrArg Prod.snd h'
  change p.1/gridBase n=q.1/gridBase n at h1
  change p.2/gridBase n=q.2/gridBase n at h2
  change p.1%gridBase n=q.1%gridBase n at h3
  change p.2%gridBase n=q.2%gridBase n at h4
  apply Prod.ext
  · calc
      p.1 = p.1%gridBase n+gridBase n*(p.1/gridBase n):=(Int.emod_add_mul_ediv _ _).symm
      _ = q.1:=by rw [h1,h3,Int.emod_add_mul_ediv]
  · calc
      p.2 = p.2%gridBase n+gridBase n*(p.2/gridBase n):=(Int.emod_add_mul_ediv _ _).symm
      _ = q.2:=by rw [h2,h4,Int.emod_add_mul_ediv]

end
end R532.OS29
