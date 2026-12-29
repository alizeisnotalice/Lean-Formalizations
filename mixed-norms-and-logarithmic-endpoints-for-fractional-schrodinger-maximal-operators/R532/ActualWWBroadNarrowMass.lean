module
public import R532.ActualWWBroadNarrow

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000

/-- True occupied shade subset on which either all fibers are narrow
or every original incident line has an angle-separated partner. At
least half the actual original incidence mass is preserved. -/
theorem ww_actual_broad_narrow_mass {n M:ℕ}{s A C:ℝ}(D:NiceConfig n s A C M)(θ:ℝ):
    ∃U⊆D.used,(M:ℝ)*D.P.card/2 ≤ ∑v∈U,((fiber D.P D.rows v).card:ℝ) ∧ 
      ((∀v∈U,wwNarrowFiber (delta n) θ D.P D.rows v) ∨ 
      ∀v∈U,∀p∈fiber D.P D.rows v,∃q∈fiber D.P D.rows v,θ/2 < |gridY (delta n) p-gridY (delta n) q|):=by
  let U:=D.used
  let N:=U.filter (wwNarrowFiber (delta n) θ D.P D.rows)
  let B:=U.filter (fun v=>¬wwNarrowFiber (delta n) θ D.P D.rows v)
  let w:=fun v=>((fiber D.P D.rows v).card:ℝ)
  have H:∑v∈U,w v=(M:ℝ)*D.P.card:=by
    rw [fiber_card_sum D.P U D.rows (fun p hp v hv=>Finset.mem_biUnion.mpr ⟨p,hp,hv⟩)]
    rw [Finset.sum_congr rfl (fun p hp=>show ((D.rows p).card:ℝ)=(M:ℝ) by rw [D.row_card p hp])]
    simp [nsmul_eq_mul,mul_comm]
  have hUnion:N∪B=U:=by
    ext v
    simp only [N,B,Finset.mem_union,Finset.mem_filter]
    tauto
  have hDisj:Disjoint N B:=by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact (Finset.mem_filter.mp hv').2 (Finset.mem_filter.mp hv).2
  have hNB:(∑v∈N,w v)+(∑v∈B,w v)=∑v∈U,w v:=by rw [←Finset.sum_union hDisj,hUnion]
  rw [H] at hNB
  by_cases hN:(M:ℝ)*D.P.card/2 ≤ ∑v∈N,w v
  · exact ⟨N,Finset.filter_subset _ _,hN,Or.inl (fun v hv=>(Finset.mem_filter.mp hv).2)⟩
  · refine ⟨B,Finset.filter_subset _ _,by linarith,Or.inr ?_⟩
    intro v hv
    exact ww_actual_broad_partner D.P D.rows v (Finset.mem_filter.mp hv).2

/-- Actual narrow shade groups overlap by only the fixed coarse cell
count. This is the finite measure summation prerequisite of the
anisotropic induction; no disjointness of different line groups is
assumed. -/
theorem ww_actual_narrow_group_sum (n m J:ℕ){s A C:ℝ}{M:ℕ}(hC:0 ≤ C)(hJ:2*C+3 ≤ J)
    (D:NiceConfig (n+m) s A C M)(U:Finset TubeLabel)(hU:U⊆D.used)
    (hN:∀v∈U,wwNarrowFiber (delta (n+m)) (delta n) D.P D.rows v):
    ∑q∈D.P.image (coarseLabel m),(((pointFiber m D.P q).biUnion (fun p=>D.rows p∩U)).card:ℝ) ≤ 
      ((2*J+1:ℕ)^2:ℝ)*U.card:=by
  let Q:=D.P.image (coarseLabel m)
  let W:=fun q=>(pointFiber m D.P q).biUnion (fun p=>D.rows p∩U)
  have hW:∀q∈Q,W q⊆U:=by
    intro q hq v hv
    obtain ⟨p,hp,hvP⟩:=Finset.mem_biUnion.mp hv
    exact (Finset.mem_inter.mp hvP).2
  have hFiber:∀v∈U,fiber Q W v=(fiber D.P D.rows v).image (coarseLabel m):=by
    intro v hv
    ext q
    simp only [fiber,Finset.mem_filter,Finset.mem_image]
    constructor
    · intro hq
      obtain ⟨hqQ,hqW⟩:=hq
      obtain ⟨p,hp,hvP⟩:=Finset.mem_biUnion.mp hqW
      obtain ⟨hpP,hpq⟩:=Finset.mem_filter.mp hp
      exact ⟨p,⟨hpP,(Finset.mem_inter.mp hvP).1⟩,hpq⟩
    · rintro ⟨p,⟨hpP,hvP⟩,hpq⟩
      exact ⟨Finset.mem_image.mpr ⟨p,hpP,hpq⟩,Finset.mem_biUnion.mpr
        ⟨p,Finset.mem_filter.mpr ⟨hpP,hpq⟩,Finset.mem_inter.mpr ⟨hvP,hv⟩⟩⟩
  change ∑q∈Q,((W q).card:ℝ) ≤ _
  rw [←fiber_card_sum Q U W hW]
  calc
    _ ≤ ∑v∈U,(((2*J+1:ℕ)^2:ℕ):ℝ):=Finset.sum_le_sum (fun v hv=>by
      rw [hFiber v hv];exact_mod_cast ww_actual_narrow_coarse_count n m J hC hJ D v (hN v hv))
    _=_:=by simp [nsmul_eq_mul,mul_comm]

end
end R532.OS29
