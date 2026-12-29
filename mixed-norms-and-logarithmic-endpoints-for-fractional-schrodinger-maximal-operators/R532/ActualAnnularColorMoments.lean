module
public import R532.ActualAnnularColorBroad

@[expose] public section
namespace R532.AnnularPhase
open Set MeasureTheory Filter Function R532.CFJLZSelection
open scoped ENNReal NNReal BigOperators Classical
noncomputable section
variable {E:Set ℝ}

theorem color_localized_moments (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(hE:MeasurableSet E)(hVol:volume E≠⊤)
    (Cphase Ctest:ℕ→ℝ)(hC:∀n,0<Ctest n)(hφ:Measurable P.phi)
    (D γ b Cb c ζ:ℝ)(hD:0≤D)(hCb:0<Cb)(hζ:0<ζ)(hγ:0<γ)(hγζ:γ<ζ)
    (hγ1:γ≤1)(hb:0<b)(hb1:b<1)(hPhase:ActualCFJLZPhaseClass Cphase c P.phi)
    (hBroad:ActualBroadBound (9/8) D γ b Cb Cphase Ctest c):
    ∃K₀≥2,∀K≥K₀,∀χ:ℝ→ℂ,∀B≥0,Measurable χ→(∀ξ,‖χ ξ‖≤B)→
      (∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)→
      ∀ιColor:ℤ×ℤ,∀L:List (AnnularProjectionPiece (G.positiveColorCell (K^2) ιColor)
        (AnnularL2 (volume.restrict (Ioc (-2:ℝ) 2)))),∀H≥0,
        (∑i∈(L.map AnnularProjectionPiece.label).toFinset,‖annularGroupedValue L i‖^2)≤H→
        let A:=2*Real.pi*(2*G.W*((Cb*K^D)^(3/2:ℝ)+8*K^(-13:ℝ)))^(1/3:ℝ)*B
        let m:=volume.real E
        let s:=G.positiveColorCell (K^2) ιColor
        let F(i:s)(u:ℝ):=‖P.fullForward G χ (annularGroupedValue L i) u‖
        let U(i:s):=P.cellBroadSet G χ (annularGroupedValue L i) K (b/2) ζ i
        (Summable (fun i:s=>∫u in U i,F i u) ∧ (∑'i:s,∫u in U i,F i u)≤A*m^(2/3:ℝ)*Real.sqrt H)∧
        (Summable (fun i:s=>∫u in U i,(F i u)^2) ∧ (∑'i:s,∫u in U i,(F i u)^2)≤A^2*m^(1/3:ℝ)*H):=by
  classical
  obtain ⟨K₀,hK₀,hLarge⟩:=P.localized_broad_moments G Cphase Ctest hC hφ D γ b Cb c ζ hD hCb hζ hγ hγζ hγ1 hb hb1 hPhase hBroad
  refine ⟨K₀,hK₀,?_⟩
  intro K hK χ B hB hχ hχB hχSupp ιColor L H hH hEnerg
  let A:=2*Real.pi*(2*G.W*((Cb*K^D)^(3/2:ℝ)+8*K^(-13:ℝ)))^(1/3:ℝ)*B
  let m:=volume.real E
  let s:=G.positiveColorCell (K^2) ιColor
  let F(i:s)(u:ℝ):=‖P.fullForward G χ (annularGroupedValue L i) u‖
  let U(i:s):=P.cellBroadSet G χ (annularGroupedValue L i) K (b/2) ζ i
  let S:Finset s:=(L.map AnnularProjectionPiece.label).toFinset
  let x(i:s):=volume.real (U i)
  let e(i:s):=‖annularGroupedValue L i‖
  have hKpos:0<K:=by linarith[hK₀.trans hK]
  have hW:0<G.W:=by linarith[G.hW]
  have hA:0≤A:=by dsimp[A];positivity
  have hSub(i:s):U i⊆G.gridCell (K^2) i:=inter_subset_left
  have hSubE(i:s):U i⊆E:=(hSub i).trans (G.gridCell_subset _ _)
  have hUv(i:s):volume (U i)≠⊤:=ne_top_of_le_ne_top hVol (measure_mono (hSubE i))
  have hM(i:s):MeasurableSet (U i):=P.cellBroadSet_measurable G hE χ B hB hχ hφ hχB hχSupp _ _ _ _ _
  have hLoc(i:s): (∫u in U i,F i u)≤A*x i^(2/3:ℝ)*e i ∧
      (∫u in U i,(F i u)^2)≤A^2*x i^(1/3:ℝ)*(e i)^2:=
    hLarge K hK (gridCellOrigin (K^2) i) χ B hB hχ hχB hχSupp (annularGroupedValue L i)
      (U i) (hM i) (hSubE i) (hUv i) (fun u hu=>hu.2)
  obtain ⟨hSM,hTot⟩:=G.positiveColor_mass_sum (K^2) (by positivity) ιColor hE hVol
  have hMass:∑i∈S,x i≤m:=
    (Finset.sum_le_sum fun i _=>measureReal_mono (hSub i) (G.gridCell_finite _ _ hVol)).trans
      ((hSM.sum_le_tsum S (fun _ _=>measureReal_nonneg)).trans hTot)
  obtain ⟨hL1,hL2⟩:=annular_broad_mass_sum S x x e (fun i=>∫u in U i,F i u)
    (fun i=>∫u in U i,(F i u)^2) m H A measureReal_nonneg hH hA
    (fun _ _=>measureReal_nonneg) (fun _ _=>norm_nonneg _) hMass hEnerg (fun i _=>(hLoc i).1) (fun i _=>(hLoc i).2)
  have hZero:∀i∉S,∀u,F i u=0:=by
    intro i hi u
    unfold F
    rw[groupedValue_zero_off L i hi,P.fullForward_zero G χ,norm_zero]
  have h1:∀i∉S,∫u in U i,F i u=0:=by
    intro i hi
    simp_rw[hZero i hi]
    simp
  have h2:∀i∉S,∫u in U i,(F i u)^2=0:=by
    intro i hi
    simp_rw[hZero i hi];simp
  exact ⟨⟨summable_of_ne_finset_zero h1,(tsum_eq_sum h1).trans_le hL1⟩,
    ⟨summable_of_ne_finset_zero h2,(tsum_eq_sum h2).trans_le hL2⟩⟩
end
end R532.AnnularPhase
