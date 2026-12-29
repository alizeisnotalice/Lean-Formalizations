module
public import R532.ActualWWGlobalCFJLZLocalKT

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 6000000

theorem wwCFJLZ_local_row_filter (n m:ℕ)(Q:TubeLabel)(V:Finset TubeLabel)
    (hV:∀T ∈ V,coarseLabel m T=Q)(a r:ℝ)(hr:delta (m+3) ≤ r):
    ((wwGlobalHorizontalWindow (delta (m+3)) (V.image (wwCFJLZLocalTube m)) a r).card:ℝ) ≤
      (wwGlobalHorizontalWindow (delta (n+m)) V (gridX (delta n) Q+delta n*a) (8*delta n*r)).card:=by
  let d:=delta (n+m)
  let h:=delta (m+3)
  let R:=delta n
  have hR:0<R:=delta_pos _
  have hr0:0<r:=(delta_pos _).trans_le hr
  let U:=wwGlobalHorizontalWindow h (V.image (wwCFJLZLocalTube m)) a r
  let W:=wwGlobalHorizontalWindow d V (gridX R Q+R*a) (8*R*r)
  have hSub:U⊆W.image (wwCFJLZLocalTube m):=by
    intro T hT
    obtain ⟨hTV,hTa⟩:=Finset.mem_filter.mp hT
    obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp hTV
    have hEq: gridX d S-(gridX R Q+R*a)=R*(gridX h (wwCFJLZLocalTube m S)-a):=by
      rw [(wwCFJLZ_physicalTubeChart_xy n m Q S (hV S hS)).1]
      dsimp [d,R]
      field_simp [(delta_pos n).ne']
      ring
    refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hS,?_⟩)
    rw [hEq,abs_mul,abs_of_nonneg hR.le]
    exact (mul_le_mul_of_nonneg_left hTa hR.le).trans (by nlinarith [mul_nonneg hR.le hr0.le])
  exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le

theorem wwCFJLZ_local_row_card (m:ℕ)(Q:TubeLabel)(V:Finset TubeLabel)
    (hV:∀T ∈ V,coarseLabel m T=Q):
    (V.image (wwCFJLZLocalTube m)).card=V.card:=
  Finset.card_image_of_injOn (fun T hT S hS he=>wwCFJLZ_physicalTubeChart_inj m ((hV T hT).trans (hV S hS).symm) he)

theorem wwCFJLZ_local_row_bounds (n m:ℕ)(Q:TubeLabel)(V:Finset TubeLabel)
    (hV:∀T ∈ V,coarseLabel m T=Q){β γ Γ B:ℝ}
    (hβ:0 ≤ β)(hγ:0 ≤ γ)(hγ1:γ ≤ 1)(hΓ:0 ≤ Γ)(hB:0 ≤ B)
    (hAbs:∀a r:ℝ,delta (n+m) ≤ r → ((wwGlobalHorizontalWindow (delta (n+m)) V a r).card:ℝ) ≤ Γ*(r/delta (n+m))^β)
    (hRel:∀a r:ℝ,delta (n+m) ≤ r → ((wwGlobalHorizontalWindow (delta (n+m)) V a r).card:ℝ) ≤
      B*(r/delta n)^γ*V.card):
    (∀a r:ℝ,delta (m+3) ≤ r → ((wwGlobalHorizontalWindow (delta (m+3)) (V.image (wwCFJLZLocalTube m)) a r).card:ℝ)
      ≤ Γ*(r/delta (m+3))^β) ∧
    (∀a r:ℝ,delta (m+3) ≤ r → ((wwGlobalHorizontalWindow (delta (m+3)) (V.image (wwCFJLZLocalTube m)) a r).card:ℝ)
      ≤ 8*B*r^γ*(V.image (wwCFJLZLocalTube m)).card):=by
  let d:=delta (n+m)
  let h:=delta (m+3)
  let R:=delta n
  have hR:0<R:=delta_pos _
  have hh:0<h:=delta_pos _
  have hd:0<d:=delta_pos _
  have hScale:8*R*h=d:=by simpa using wwGlobal_chart_scale n m 0 (Nat.zero_le m)
  have hWindow:∀r:ℝ,h ≤ r → d ≤ 8*R*r:=fun r hr=>by rw [←hScale];exact mul_le_mul_of_nonneg_left hr (by positivity)
  constructor
  · intro a r hr
    have H:=wwCFJLZ_local_row_filter n m Q V hV a r hr
    have HB:=hAbs (gridX R Q+R*a) (8*R*r) (hWindow r hr)
    exact H.trans (HB.trans_eq (by rw [show 8*R*r/d=r/h by rw [←hScale];field_simp [hR.ne',hh.ne']]))
  · intro a r hr
    have hr0:0<r:=hh.trans_le hr
    have H:=wwCFJLZ_local_row_filter n m Q V hV a r hr
    have HB:=hRel (gridX R Q+R*a) (8*R*r) (hWindow r hr)
    rw [wwCFJLZ_local_row_card m Q V hV]
    have hPow:(8*R*r/R)^γ ≤ 8*r^γ:=by
      rw [show 8*R*r/R=8*r by field_simp [hR.ne'],Real.mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1).trans_eq (Real.rpow_one _)) (Real.rpow_nonneg (by positivity) _)
    exact H.trans (HB.trans (by
      calc
        _ ≤ B*(8*r^γ)*V.card:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hB) (Nat.cast_nonneg _)
        _=_:=by ring))

end
end R532.OS29
