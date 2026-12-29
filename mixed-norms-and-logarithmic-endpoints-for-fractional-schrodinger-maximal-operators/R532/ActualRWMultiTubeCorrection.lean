module
public import R532.ActualRWMultiScaleFinal
public import R532.ActualRWCor47Literal

@[expose] public section
namespace R532.OS29
open Set Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 3600000

def rwMultiSwap (p:GridPoint):GridPoint:=(p.2,p.1)
theorem rwMultiSwap_inj : Function.Injective rwMultiSwap:=by
  intro p q h
  exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

theorem rwMulti_delta_rw (n:ℕ):delta n=R532.rwScale 2 n:=by
  unfold delta R532.rwScale
  rw [zpow_neg,zpow_natCast]
  norm_num [one_div,pow_succ]

theorem rwMulti_box_cell {n:ℕ}{p:GridPoint}(hp:inBox n p):
    R532.rwCell (delta n) p⊆Set.Ico (0:ℝ) 1 ×ˢ Set.Ico 0 1:=by
  obtain ⟨h1,h2,h3,h4⟩:=hp
  have hd:=delta_pos n
  have H:=delta_mul_base n
  have hx:(p.1:ℝ)+1≤gridBase n:=by exact_mod_cast (show p.1+1≤gridBase n by omega)
  have hy:(p.2:ℝ)+1≤gridBase n:=by exact_mod_cast (show p.2+1≤gridBase n by omega)
  intro z hz
  change (delta n*(p.1:ℝ)≤z.1∧z.1<delta n*((p.1:ℝ)+1))∧
    delta n*(p.2:ℝ)≤z.2∧z.2<delta n*((p.2:ℝ)+1) at hz
  have hx0:0≤(p.1:ℝ):=by exact_mod_cast h1
  have hy0:0≤(p.2:ℝ):=by exact_mod_cast h3
  exact ⟨⟨(mul_nonneg hd.le hx0).trans hz.1.1,
    hz.1.2.trans_le ((mul_le_mul_of_nonneg_left hx hd.le).trans_eq H)⟩,
    ⟨(mul_nonneg hd.le hy0).trans hz.2.1,hz.2.2.trans_le ((mul_le_mul_of_nonneg_left hy hd.le).trans_eq H)⟩⟩

theorem rwMulti_swap_box {n:ℕ}{p:GridPoint}(hp:inBox n p):inBox n (rwMultiSwap p):=
  ⟨hp.2.2.1,hp.2.2.2,hp.1,hp.2.1⟩

def rwMultiCorrectedSlope (n:ℕ)(T:TubeLabel):ℤ:=
    min T.1 (gridBase n-1)

def rwMultiCorrectedTube (n:ℕ)(p:GridPoint)(T:TubeLabel):TubeLabel:=
    (rwMultiCorrectedSlope n T,
      ⌊(gridX (delta n) p-(delta n*(rwMultiCorrectedSlope n T:ℝ))*gridY (delta n) p)/delta n⌋)

theorem rwMultiCorrected_slope {n:ℕ}{T:TubeLabel}(ha:|gridX (delta n) T|≤1):
    -(gridBase n)≤rwMultiCorrectedSlope n T ∧
    rwMultiCorrectedSlope n T<gridBase n ∧
    (rwMultiCorrectedSlope n T=T.1∨rwMultiCorrectedSlope n T=T.1-1):=by
  have hd:=delta_pos n
  have hG:=delta_mul_base n
  have hGp:=gridBase_pos n
  have heL:-(gridBase n)≤T.1:=by
    have h:(-(gridBase n:ℝ))≤(T.1:ℝ):=by
      apply (mul_le_mul_iff_right₀ hd).mp
      have h':-1≤gridX (delta n) T:=(abs_le.mp ha).1
      unfold gridX at h'
      nlinarith
    exact_mod_cast h
  have heU:T.1≤gridBase n:=by
    have h:(T.1:ℝ)≤gridBase n:=by
      apply (mul_le_mul_iff_right₀ hd).mp
      have h':gridX (delta n) T≤1:=(abs_le.mp ha).2
      unfold gridX at h'
      nlinarith
    exact_mod_cast h
  unfold rwMultiCorrectedSlope
  have h1:-(gridBase n)≤gridBase n-1:=by omega
  have h2:min T.1 (gridBase n-1)<gridBase n:=(min_le_right _ _).trans_lt (by omega)
  refine ⟨le_min heL h1,h2,?_⟩
  by_cases h:T.1≤gridBase n-1
  · exact Or.inl (min_eq_left h)
  · right
    rw [min_eq_right (by omega)]
    omega

theorem rwMultiCorrected_slope_physical {n:ℕ}{p:GridPoint}{T:TubeLabel}
    (ha:|gridX (delta n) T|≤1):
    -1≤delta n*(rwMultiCorrectedTube n p T).1∧
    delta n*(((rwMultiCorrectedTube n p T).1:ℝ)+1)≤1 ∧
    |gridX (delta n) (rwMultiCorrectedTube n p T)-gridX (delta n) T|≤delta n:=by
  obtain ⟨hlo,hhi,hshift⟩:=rwMultiCorrected_slope ha
  have hd:=delta_pos n
  have hG:=delta_mul_base n
  have hlo':-(gridBase n:ℝ)≤(rwMultiCorrectedSlope n T:ℝ):=by exact_mod_cast hlo
  have hhi':(rwMultiCorrectedSlope n T:ℝ)+1≤gridBase n:=by exact_mod_cast (show rwMultiCorrectedSlope n T+1≤gridBase n by omega)
  change -1≤delta n*(rwMultiCorrectedSlope n T:ℝ)∧
    delta n*((rwMultiCorrectedSlope n T:ℝ)+1)≤1∧
    |delta n*(rwMultiCorrectedSlope n T:ℝ)-delta n*(T.1:ℝ)|≤delta n
  refine ⟨?_,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hlo' hd.le]
  · nlinarith [mul_le_mul_of_nonneg_left hhi' hd.le]
  · rcases hshift with H|H
    · rw [H,sub_self,abs_zero]
      exact hd.le
    · rw [H,Int.cast_sub,Int.cast_one,show delta n*((T.1:ℝ)-1)-delta n*(T.1:ℝ)=-(delta n) by ring,abs_neg,abs_of_pos hd]

/-- Every corrected tube genuinely intersects the original physical grid
cell in the swapped chart, using an explicit line and its floor intercept. -/
theorem rwMultiCorrected_incident (n:ℕ)(p:GridPoint)(T:TubeLabel):
    R532.rwIncident (delta n) (rwMultiSwap p) (rwMultiCorrectedTube n p T):=by
  let d:=delta n
  let a:=rwMultiCorrectedSlope n T
  let b:=gridX d p-d*(a:ℝ)*gridY d p
  let t:=rwMultiCorrectedTube n p T
  let z:ℝ×ℝ:=(gridY d p,gridX d p)
  have hd:=delta_pos n
  have hfloor:((⌊b/d⌋:ℤ):ℝ)≤b/d:=Int.floor_le _
  have hfloor':b/d<((⌊b/d⌋:ℤ):ℝ)+1:=Int.lt_floor_add_one _
  have hB:d*((⌊b/d⌋:ℤ):ℝ)≤b∧b<d*(((⌊b/d⌋:ℤ):ℝ)+1):=by
    constructor
    · simpa [mul_comm] using (le_div_iff₀ hd).1 hfloor
    · simpa [mul_comm] using (div_lt_iff₀ hd).1 hfloor'
  have hZ:z∈R532.rwCell d (rwMultiSwap p):=R532.rwCell_lower_mem hd _
  refine ⟨R532.rwComplexPoint z,⟨z,hZ,rfl⟩,⟨(d*(a:ℝ),b),?_,?_⟩⟩
  · change (d*(a:ℝ)≤d*(a:ℝ)∧d*(a:ℝ)<d*((a:ℝ)+1))∧
      d*((⌊b/d⌋:ℤ):ℝ)≤b∧b<d*(((⌊b/d⌋:ℤ):ℝ)+1)
    exact ⟨⟨le_rfl,by nlinarith⟩,hB⟩
  · change gridX d p=d*(a:ℝ)*gridY d p+b
    dsimp [b]
    ring

/-- Correcting the intercept changes the original integer label by a
bounded amount determined only by actual incidence tolerance. -/
theorem rwMultiCorrected_intercept_shift {n:ℕ}{p:GridPoint}{T:TubeLabel}{C:ℝ}
    (hp:inBox n p)(ha:|gridX (delta n) T|≤1)
    (hI:incidence (delta n) C p T):
    |(((rwMultiCorrectedTube n p T).2:ℝ)-(T.2:ℝ))|≤C+2:=by
  let d:=delta n
  let a:=rwMultiCorrectedSlope n T
  let b:=gridX d p-d*(a:ℝ)*gridY d p
  let t:=rwMultiCorrectedTube n p T
  have hd:=delta_pos n
  have hY:|gridY d p|≤1:=abs_le.mpr ⟨by linarith [(box_coordinates hp).2.2.1],(box_coordinates hp).2.2.2.le⟩
  have hA:|d*(a:ℝ)-gridX d T|≤d:=(rwMultiCorrected_slope_physical (p:=p) ha).2.2
  have h1:|b-gridY d T|≤(C+1)*d:=by
    have hEq:b-gridY d T=-(gridX d T*gridY d p+gridY d T-gridX d p)+(gridX d T-d*(a:ℝ))*gridY d p:=by dsimp[b];ring
    rw [hEq]
    have h2:|(gridX d T-d*(a:ℝ))*gridY d p|≤d:=by
      rw [abs_mul,abs_sub_comm]
      exact (mul_le_mul hA hY (abs_nonneg _) hd.le).trans_eq (by ring)
    have H:=abs_add_le (-(gridX d T*gridY d p+gridY d T-gridX d p)) ((gridX d T-d*(a:ℝ))*gridY d p)
    rw [abs_neg] at H
    exact H.trans (by unfold incidence at hI;linarith)
  have hfloor:0≤b/d-((⌊b/d⌋:ℤ):ℝ)∧b/d-((⌊b/d⌋:ℤ):ℝ)<1:=
    ⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one (b/d)]⟩
  have h2:|d*((⌊b/d⌋:ℤ):ℝ)-b|≤d:=by
    rw [abs_sub_comm]
    have he:b-d*((⌊b/d⌋:ℤ):ℝ)=d*(b/d-((⌊b/d⌋:ℤ):ℝ)) :=by field_simp [show d≠0 from hd.ne']
    rw [he,abs_mul,abs_of_pos hd,abs_of_nonneg hfloor.1]
    exact (mul_le_mul_of_nonneg_left hfloor.2.le hd.le).trans_eq (mul_one _)
  have H:|d*((⌊b/d⌋:ℤ):ℝ)-gridY d T|≤(C+2)*d:=
    (abs_sub_le _ b _).trans (by linarith)
  unfold gridY at H
  rw [←mul_sub,abs_mul,abs_of_pos hd] at H
  change |((⌊b/d⌋:ℤ):ℝ)-(T.2:ℝ)|≤C+2
  exact (mul_le_mul_iff_right₀ hd).mp (by simpa [mul_comm] using H)

end
end R532.OS29
