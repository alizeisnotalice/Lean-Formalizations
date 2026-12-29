module
public import R532.ActualWWLocalPackets
public import R532.ActualWWBroadNarrowMass

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 3500000

/-- Actual absolute point count in the dual parameter grid. -/
def wwPointKT (d t K:ℝ)(P:Finset GridPoint):Prop:=
  ∀q:GridPoint,∀r:ℝ,d ≤ r → ((P.filter (fun p=>gridDist d q p ≤ r)).card:ℝ) ≤ K*(r/d)^t

/-- Actual absolute shade count (in horizontal coordinate along the
line). This is the discrete gamma normalization. -/
def wwRowKT (d β Γ:ℝ)(V:Finset TubeLabel):Prop:=
  ∀a r:ℝ,d ≤ r → ((V.filter (fun T=>|gridX d T-a| ≤ r)).card:ℝ) ≤ Γ*(r/d)^β

/-- Actual coarse two-ends relative interval mass, only at radii
above the given threshold, not an artificial full relative exponent. -/
def wwRowCoarse (ρ d β C:ℝ)(V:Finset TubeLabel):Prop:=
  ∀a r:ℝ,ρ ≤ r → ((V.filter (fun T=>|gridX d T-a| ≤ r)).card:ℝ) ≤ C*r^β*V.card

theorem wwPointKT_subset {d t K:ℝ}{P Q:Finset GridPoint}(h:wwPointKT d t K P)(hQ:Q⊆P):
    wwPointKT d t K Q:=fun q r hr=>(by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hQ) :
      (_:ℝ) ≤ _).trans (h q r hr)

/-- Exact affine change of the full dual parameter square; this is
the Katz–Tao crosswalk for the anisotropic physical map. -/
theorem wwPointKT_local (n m:ℕ)(q:GridPoint){t K:ℝ}(P:Finset GridPoint)
    (hP:∀p∈P,coarseLabel m p=q)(hKT:wwPointKT (delta (n+m)) t K P):
    wwPointKT (delta m) t K (P.image (localLabel m)):=by
  let d:=delta (n+m)
  let D:=delta n
  let h:=delta m
  have hD:0 < D:=delta_pos n
  have hh:0 < h:=delta_pos m
  intro z r hr
  let p₀:GridPoint:=((gridBase m)*q.1+z.1,(gridBase m)*q.2+z.2)
  let U:=P.filter (fun p=>gridDist d p₀ p ≤ D*r)
  have hX:gridX d p₀=gridX D q+D*gridX h z:=by
    simp only [gridX,p₀,Int.cast_add,Int.cast_mul]
    rw [mul_add,←mul_assoc,delta_mul_subscale_base]
    dsimp[d,D,h];rw [delta_add];ring
  have hY:gridY d p₀=gridY D q+D*gridY h z:=by
    simp only [gridY,p₀,Int.cast_add,Int.cast_mul]
    rw [mul_add,←mul_assoc,delta_mul_subscale_base]
    dsimp[d,D,h];rw [delta_add];ring
  have hDist:∀p∈P,gridDist d p₀ p=D*gridDist h z (localLabel m p):=by
    intro p hp
    unfold gridDist
    rw [hX,hY,gridX_general n m p,gridY_general n m p,hP p hp]
    rw [show gridX D q+D*gridX h z-(gridX D q+D*gridX h (localLabel m p))=
          D*(gridX h z-gridX h (localLabel m p)) by ring,
        show gridY D q+D*gridY h z-(gridY D q+D*gridY h (localLabel m p))=
          D*(gridY h z-gridY h (localLabel m p)) by ring,
        abs_mul,abs_mul,abs_of_pos hD,←mul_max_of_nonneg _ _ hD.le]
  have hSub:(P.image (localLabel m)).filter (fun p=>gridDist h z p ≤ r)⊆U.image (localLabel m):=by
    intro p hp
    obtain ⟨hpP,hpr⟩:=Finset.mem_filter.mp hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hpP
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,by rw [hDist x hx];exact mul_le_mul_of_nonneg_left hpr hD.le⟩,rfl⟩
  have hr':d ≤ D*r:=by dsimp[d,D,h] at *;rw [delta_add];exact mul_le_mul_of_nonneg_left hr hD.le
  have hEq:D*r/d=r/h:=by dsimp[d,D,h];rw [delta_add];field_simp [(delta_pos n).ne',(delta_pos m).ne']
  have H:=hKT p₀ (D*r) hr'
  rw [hEq] at H
  exact (by exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le : (_:ℝ) ≤ _).trans H

end
end R532.OS29
