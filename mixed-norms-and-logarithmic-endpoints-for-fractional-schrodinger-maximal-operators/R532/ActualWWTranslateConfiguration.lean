module
public import R532.ActualWWTranslateRow

@[expose] public section
namespace R532.OS29
open Set Finset Metric
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4500000

theorem wwDelta_succ_half (n:ℕ):delta (n+1)=delta n/2:=by
  rw [←rwMulti_rwScale_delta,←rwMulti_rwScale_delta]
  simp only [rwScale,pow_succ];ring

/-- Actual point and row filling in the physical Furstenberg
configuration, with genuine half-open cells and incidences at the
new dyadic scale. -/
theorem ww_actual_translate_configuration (n:ℕ){s t K C:ℝ}
    (hs:0 ≤ s)(hs1:s ≤ 1)(ht:0 ≤ t)(ht2:t ≤ 2)(hK:0 ≤ K)(hC:1 ≤ C)
    (P:Finset GridPoint)(hP:P.Nonempty)(hBox:P⊆wwGridBlock (2^n) 0)
    (hKT:∀j ≤ n,∀q:GridPoint,((P∩wwGridBlock (2^(n-j)) q).card:ℝ) ≤ K*((((2:ℕ)^(n-j):ℕ):ℝ)^t))
    (R:Finset (GridPoint×TubeLabel)){M:ℕ}(hM:0 < M)
    (hInc:∀x∈R,x.1∈P ∧ rwIncident (delta n) x.1 x.2)
    (hSlope:∀u∈R.image Prod.snd,-1 ≤ delta n*u.1 ∧ delta n*((u.1:ℝ)+1) ≤ 1)
    (hDeg:∀p∈P,(rwTubeRow R p).card=M)
    (hNC:∀p∈P,rwBallDensity (rwTubeRow R p) (delta n) s C):
    ∃U:Finset GridPoint,∃R':Finset (GridPoint×TubeLabel),U.Nonempty ∧ 
      (∀p∈U,rwCell (delta (n+1)) p⊆Set.Ico (0:ℝ) 1 ×ˢ Set.Ico 0 1) ∧ 
      (∀x∈R',x.1∈U ∧ rwIncident (delta (n+1)) x.1 x.2) ∧ 
      (∀v∈R'.image Prod.snd,-1 ≤ delta (n+1)*v.1 ∧ delta (n+1)*((v.1:ℝ)+1) ≤ 1) ∧ 
      (∀p∈U,(rwTubeRow R' p).card=wwShiftDegree M) ∧ 
      rwBallDensity U (delta (n+1)) t (3200*((n:ℝ)+1+4*K)) ∧ 
      (∀p∈U,rwBallDensity (rwTubeRow R' p) (delta (n+1)) s (588*C)) ∧ 
      ((R'.image Prod.snd).card:ℝ)  ≤  121*(((2:ℝ)^n)^t/(4*(P.card:ℝ))+1)*(R.image Prod.snd).card:=by
  obtain ⟨A,hAS,U,hAC,hAU,hUN,hUB,hUM,hUNc⟩:=ww_actual_relative_translate_fill n ht ht2 hK P hP hBox hKT
  let δ:=delta n
  have hδ:0 < δ:=delta_pos n
  have hδ1:δ ≤ 1:=delta_le_one n
  let T:=R.image Prod.snd
  have hRows:∀u∈U,∃W:Finset TubeLabel,W.card=wwShiftDegree M ∧ 
      (∀v∈W,rwIncident (δ/2) u v) ∧ 
      (∀v∈W,-1 ≤ (δ/2)*v.1 ∧ (δ/2)*((v.1:ℝ)+1) ≤ 1) ∧ 
      rwBallDensity W (δ/2) s (588*C) ∧ W⊆wwShiftTubeFamily δ A T:=by
    intro u hu
    obtain ⟨q,hq,huq⟩:=Finset.mem_biUnion.mp (hAU hu)
    simp only [wwShift,Finset.mem_image] at huq
    obtain ⟨p,hp,rfl⟩:=huq
    have hqB:=wwGridBlock_unit_cell (hAS hq) (rwCell_lower_mem hδ q)
    have hqAbs:|δ*q.1| ≤ 1:=abs_le.mpr ⟨by linarith [hqB.1.1],hqB.1.2.le⟩
    let V:=rwTubeRow R p
    have hM0:∀v∈V,(p,v)∈R:=fun v hv=>(rwTubeRow_mem_iff R p v).1 hv
    have hVT:V⊆T:=fun v hv=>Finset.mem_image.mpr ⟨(p,v),hM0 v hv,rfl⟩
    obtain ⟨W,hWM,hWI,hWS,hWN,hWV⟩:=ww_actual_shift_row hδ hδ1 hs hs1 hC hqAbs V hM (hDeg p hp)
      (fun v hv=>(hInc _ (hM0 v hv)).2) (fun v hv=>hSlope _ (hVT hv)) (hNC p hp)
    refine ⟨W,hWM,hWI,hWS,hWN,?_⟩
    intro v hv
    obtain ⟨a,ha,hva⟩:=Finset.mem_biUnion.mp (hWV hv)
    exact Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_biUnion.mpr ⟨a,hVT ha,hva⟩⟩
  let W:GridPoint→Finset TubeLabel:=fun u=>if h:u∈U then (hRows u h).choose else ∅
  have hW:∀u∈U,(W u).card=wwShiftDegree M ∧ 
      (∀v∈W u,rwIncident (δ/2) u v) ∧ 
      (∀v∈W u,-1 ≤ (δ/2)*v.1 ∧ (δ/2)*((v.1:ℝ)+1) ≤ 1) ∧ 
      rwBallDensity (W u) (δ/2) s (588*C) ∧ W u⊆wwShiftTubeFamily δ A T:=by
    intro u hu
    dsimp[W];rw[dif_pos hu];exact (hRows u hu).choose_spec
  let R':=U.biUnion (fun u=>(W u).image (Prod.mk u))
  have hR':∀u v:GridPoint,(u,v)∈R'↔u∈U ∧ v∈W u:=by
    intro u v
    simp only [R',Finset.mem_biUnion,Finset.mem_image]
    constructor
    · rintro ⟨p,hp,w,hw,he⟩
      have h1:p=u:=congrArg Prod.fst he
      have h2:w=v:=congrArg Prod.snd he
      subst p; subst w
      exact ⟨hp,hw⟩
    · rintro ⟨hu,hv⟩
      exact ⟨u,hu,v,hv,rfl⟩
  have hRow:∀p∈U,rwTubeRow R' p=W p:=by
    intro p hp
    ext v
    rw [rwTubeRow_mem_iff,hR']
    exact and_iff_right hp
  have hTSub:R'.image Prod.snd⊆wwShiftTubeFamily δ A T:=by
    intro v hv
    obtain ⟨⟨u,w⟩,huw,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨hu,hw⟩:=(hR' u w).1 huw
    exact (hW u hu).2.2.2.2 hw
  refine ⟨U,R',hUN,hUB,?_,?_,(fun p hp=>by rw [hRow p hp];exact (hW p hp).1),hUNc,?_,?_⟩
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩:=(hR' u v).1 h
    exact ⟨hu,by rw [wwDelta_succ_half];exact (hW u hu).2.1 v hv⟩
  · intro v hv
    obtain ⟨⟨u,w⟩,huw,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨hu,hw⟩:=(hR' u w).1 huw
    rw [wwDelta_succ_half]
    exact (hW u hu).2.2.1 w hw
  · intro p hp
    rw [hRow p hp,wwDelta_succ_half]
    exact (hW p hp).2.2.2.1
  · have H:((R'.image Prod.snd).card:ℝ) ≤ 121*(A.card:ℝ)*T.card:=by
      exact_mod_cast (Finset.card_le_card hTSub).trans (wwShiftTubeFamily_card δ A T)
    exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAC (by norm_num)) (Nat.cast_nonneg _))

end
end R532.OS29
