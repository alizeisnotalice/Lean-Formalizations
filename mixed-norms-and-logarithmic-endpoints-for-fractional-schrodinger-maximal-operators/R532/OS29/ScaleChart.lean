module
public import R532.OS29.A1Eventual

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2500000

theorem gridBase_add (n m:ℕ):gridBase (n+m)=gridBase n*gridBase m:=by unfold gridBase; rw [pow_add]

theorem delta_mul_subscale_base (n m:ℕ):delta (n+m)*(gridBase m:ℝ)=delta n:=by rw [delta_add,mul_assoc,delta_mul_base,mul_one]

theorem delta_add_le_left (n m:ℕ):delta (n+m)≤delta n:=by rw [delta_add]; exact mul_le_of_le_one_right (delta_pos n).le (delta_le_one m)

theorem delta_add_le_right (n m:ℕ):delta (n+m)≤delta m:=by rw [delta_add]; exact mul_le_of_le_one_left (delta_pos m).le (delta_le_one n)

theorem coarseLabel_box_general (n m:ℕ){p:GridPoint}(hp:inBox (n+m) p):inBox n (coarseLabel m p):=by
  obtain ⟨h1,h2,h3,h4⟩:=hp
  rw [gridBase_add] at h2 h4
  exact ⟨Int.ediv_nonneg h1 (gridBase_pos m).le,(Int.ediv_lt_iff_lt_mul (gridBase_pos m)).2 h2,
    Int.ediv_nonneg h3 (gridBase_pos m).le,(Int.ediv_lt_iff_lt_mul (gridBase_pos m)).2 h4⟩

theorem gridX_general (n m:ℕ)(p:GridPoint):
    gridX (delta (n+m)) p=gridX (delta n) (coarseLabel m p)+delta n*gridX (delta m) (localLabel m p):=by
  have he:(p.1:ℝ)=((p.1%gridBase m:ℤ):ℝ)+(gridBase m:ℝ)*((p.1/gridBase m:ℤ):ℝ):=by
    exact_mod_cast (Int.emod_add_mul_ediv p.1 (gridBase m)).symm
  unfold gridX coarseLabel localLabel
  simp only
  conv_lhs => rw [he,mul_add,←mul_assoc,delta_mul_subscale_base,delta_add]
  ring

theorem gridY_general (n m:ℕ)(p:GridPoint):
    gridY (delta (n+m)) p=gridY (delta n) (coarseLabel m p)+delta n*gridY (delta m) (localLabel m p):=by
  have he:(p.2:ℝ)=((p.2%gridBase m:ℤ):ℝ)+(gridBase m:ℝ)*((p.2/gridBase m:ℤ):ℝ):=by
    exact_mod_cast (Int.emod_add_mul_ediv p.2 (gridBase m)).symm
  unfold gridY coarseLabel localLabel
  simp only
  conv_lhs => rw [he,mul_add,←mul_assoc,delta_mul_subscale_base,delta_add]
  ring

theorem offsets_general (n m:ℕ)(p:GridPoint):
    0≤gridX (delta (n+m)) p-gridX (delta n) (coarseLabel m p) ∧
    gridX (delta (n+m)) p-gridX (delta n) (coarseLabel m p)<delta n ∧
    0≤gridY (delta (n+m)) p-gridY (delta n) (coarseLabel m p) ∧
    gridY (delta (n+m)) p-gridY (delta n) (coarseLabel m p)<delta n:=by
  obtain ⟨hx,hx1,hy,hy1⟩:=box_coordinates (localLabel_box m p)
  rw [gridX_general n m,gridY_general n m]
  have h1:=mul_lt_mul_of_pos_left hx1 (delta_pos n)
  have h2:=mul_lt_mul_of_pos_left hy1 (delta_pos n)
  have h3:=mul_nonneg (delta_pos n).le hx
  have h4:=mul_nonneg (delta_pos n).le hy
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem coarse_slope_general (n m:ℕ){T:TubeLabel}(hT:|gridX (delta (n+m)) T|≤1):
    |gridX (delta n) (coarseLabel m T)|≤1:=by
  have hB:=gridBase_pos m
  have hD:=delta_pos n
  have hD' :=delta_pos (n+m)
  have hmul:=delta_mul_base (n+m)
  have hlo:-(gridBase (n+m))≤T.1:=by
    have hh:-(gridBase (n+m):ℝ)≤(T.1:ℝ):=by
      apply (mul_le_mul_iff_right₀ hD').mp
      have ha:-(1:ℝ)≤gridX (delta (n+m)) T:=(abs_le.mp hT).1
      unfold gridX at ha
      linarith
    exact_mod_cast hh
  have hlo':-(gridBase n)≤T.1/gridBase m:=by
    apply (Int.le_ediv_iff_mul_le hB).2
    rw [neg_mul,←gridBase_add]; exact hlo
  have hu: gridX (delta n) (coarseLabel m T)≤1:=by
    have h:=(offsets_general n m T).1
    linarith [(abs_le.mp hT).2]
  apply abs_le.mpr
  refine ⟨?_,hu⟩
  have hc:-(gridBase n:ℝ)≤((T.1/gridBase m:ℤ):ℝ):=by exact_mod_cast hlo'
  have hm:=mul_le_mul_of_nonneg_left hc hD.le
  change -1≤delta n*((T.1/gridBase m:ℤ):ℝ)
  linarith [delta_mul_base n]

theorem coarse_incidence_general (n m:ℕ){C:ℝ}(hC:0≤C){p:GridPoint}{T:TubeLabel}
    (hp:inBox (n+m) p)(hT:|gridX (delta (n+m)) T|≤1)(hinc:incidence (delta (n+m)) C p T):
    incidence (delta n) (C+4) (coarseLabel m p) (coarseLabel m T):=by
  let d:=delta (n+m); let D:=delta n
  let x:=gridX d p; let y:=gridY d p; let a:=gridX d T; let b:=gridY d T
  let X:=gridX D (coarseLabel m p); let Y:=gridY D (coarseLabel m p)
  let A:=gridX D (coarseLabel m T); let B:=gridY D (coarseLabel m T)
  have hxy:=offsets_general n m p
  have hab:=offsets_general n m T
  change 0≤x-X ∧ x-X<D ∧ 0≤y-Y ∧ y-Y<D at hxy
  change 0≤a-A ∧ a-A<D ∧ 0≤b-B ∧ b-B<D at hab
  have hA:|A|≤1:=coarse_slope_general n m hT
  have hy:0≤y ∧ y≤1:=⟨(box_coordinates hp).2.2.1,(box_coordinates hp).2.2.2.le⟩
  have hdD:d≤D:=delta_add_le_left n m
  have hdiff:|A*Y+B-X-(a*y+b-x)|≤4*D:=by
    rw [show A*Y+B-X-(a*y+b-x)=A*(Y-y)+(A-a)*y+(B-b)+(x-X) by ring]
    have h1:|A*(Y-y)|≤D:=by rw [abs_mul,abs_sub_comm Y y,abs_of_nonneg hxy.2.2.1]; nlinarith [mul_nonneg (sub_nonneg.mpr hA) hxy.2.2.1]
    have h2:|(A-a)*y|≤D:=by rw [abs_mul,abs_sub_comm A a,abs_of_nonneg hab.1,abs_of_nonneg hy.1]; nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) hab.1]
    have h3:|B-b|≤D:=by rw [abs_sub_comm B b,abs_of_nonneg hab.2.2.1]; exact hab.2.2.2.le
    have h4:|x-X|≤D:=by rw [abs_of_nonneg hxy.1]; exact hxy.2.1.le
    linarith [abs_add_le (A*(Y-y)+(A-a)*y+(B-b)) (x-X),
      abs_add_le (A*(Y-y)+(A-a)*y) (B-b),abs_add_le (A*(Y-y)) ((A-a)*y)]
  change |A*Y+B-X|≤(C+4)*D
  change |a*y+b-x|≤C*d at hinc
  have h:=abs_sub_le (A*Y+B-X) (a*y+b-x) 0
  simp only [sub_zero] at h
  nlinarith [mul_le_mul_of_nonneg_left hdD hC]

/-- The local tube label at scale δ/Δ is assigned to the actual fine
tube by a fixed map depending on Q, but not on p. Its slope is exactly
the δ/Δ ancestor slope and its intercept is rounded after the true
affine chart. This makes all packets actual disjoint preimages. -/
def localTubeIntercept (n m:ℕ)(Q:GridPoint)(T:TubeLabel):ℝ:=
    (gridX (delta (n+m)) T*gridY (delta n) Q+gridY (delta (n+m)) T-gridX (delta n) Q)/delta n

def localTube (n m:ℕ)(Q:GridPoint)(T:TubeLabel):TubeLabel:=
    ((coarseLabel n T).1,⌊localTubeIntercept n m Q T/delta m⌋)

theorem localTube_slope (n m:ℕ)(Q:GridPoint)(T:TubeLabel):
    gridX (delta m) (localTube n m Q T)=gridX (delta m) (coarseLabel n T):=rfl

theorem localTube_slope_round (n m:ℕ)(Q:GridPoint)(T:TubeLabel):
    0≤gridX (delta (n+m)) T-gridX (delta m) (localTube n m Q T) ∧
      gridX (delta (n+m)) T-gridX (delta m) (localTube n m Q T)<delta m:=by
  rw [localTube_slope]
  have h:=offsets_general m n T
  rw [Nat.add_comm m n] at h
  exact ⟨h.1,h.2.1⟩

theorem localTube_intercept_round (n m:ℕ)(Q:GridPoint)(T:TubeLabel):
    0≤localTubeIntercept n m Q T-gridY (delta m) (localTube n m Q T)∧
      localTubeIntercept n m Q T-gridY (delta m) (localTube n m Q T)<delta m:=by
  let u:=localTubeIntercept n m Q T
  let d:=delta m
  let j:=⌊u/d⌋
  have hd:=delta_pos m
  have h₁:((j:ℤ):ℝ)*d≤u:=(le_div_iff₀ hd).1 (Int.floor_le _)
  have h₂:u<((j:ℝ)+1)*d:=(div_lt_iff₀ hd).1 (Int.lt_floor_add_one _)
  change 0≤u-d*(j:ℝ)∧u-d*(j:ℝ)<d
  exact ⟨by linarith,by linarith⟩

theorem localTube_incidence (n m:ℕ){C:ℝ}{p:GridPoint}{T:TubeLabel}
    (h:incidence (delta (n+m)) C p T):
    incidence (delta m) (C+2) (localLabel m p) (localTube n m (coarseLabel m p) T):=by
  let d:=delta (n+m); let D:=delta n; let r:=delta m
  let Q:=coarseLabel m p
  let a:=gridX d T; let A:=gridX r (localTube n m Q T)
  let b:=localTubeIntercept n m Q T; let B:=gridY r (localTube n m Q T)
  let x:=gridX r (localLabel m p); let y:=gridY r (localLabel m p)
  have hD:=delta_pos n
  have hr:=delta_pos m
  have he: D*(a*y+b-x)=gridX d T*gridY d p+gridY d T-gridX d p:=by
    unfold b localTubeIntercept
    rw [gridX_general n m p,gridY_general n m p]
    dsimp [d,D,a,x,y,Q,r]
    field_simp [ne_of_gt hD]
    <;> ring
  have hInc:|a*y+b-x|≤C*r:=by
    unfold incidence at h
    rw [←he,abs_mul,abs_of_pos hD,delta_add] at h
    apply (mul_le_mul_iff_right₀ hD).mp
    linarith
  have ha:=localTube_slope_round n m Q T
  have hb:=localTube_intercept_round n m Q T
  change 0≤a-A∧a-A<r at ha
  change 0≤b-B∧b-B<r at hb
  have hy:0≤y∧y≤1:=⟨(box_coordinates (localLabel_box m p)).2.2.1,(box_coordinates (localLabel_box m p)).2.2.2.le⟩
  have h1:|A*y-a*y|≤r:=by
    rw [←sub_mul,abs_mul,abs_sub_comm A a,abs_of_nonneg ha.1,abs_of_nonneg hy.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) ha.1]
  have h2:|B-b|≤r:=by rw [abs_sub_comm B b,abs_of_nonneg hb.1]; exact hb.2.le
  change |A*y+B-x|≤(C+2)*r
  rw [show A*y+B-x=(a*y+b-x)+(A*y-a*y)+(B-b) by ring]
  linarith [abs_add_le (a*y+b-x+(A*y-a*y)) (B-b),abs_add_le (a*y+b-x) (A*y-a*y)]

theorem localTube_slope_bound (n m:ℕ)(Q:GridPoint){T:TubeLabel}(hT:|gridX (delta (n+m)) T|≤1):
    |gridX (delta m) (localTube n m Q T)|≤1:=by
  rw [localTube_slope]
  apply coarse_slope_general m n
  simpa [Nat.add_comm] using hT

end
end R532.OS29
