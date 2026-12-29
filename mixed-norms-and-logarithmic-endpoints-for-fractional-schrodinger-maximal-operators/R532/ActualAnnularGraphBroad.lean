module
public import R532.ActualAnnularGraphBroadMeasure

@[expose] public section
namespace R532.AnnularGraph
open MeasureTheory Set Filter R532.CFJLZSelection
open scoped ENNReal NNReal
noncomputable section
variable {E:Set ℝ}

/-- Broad integral on any actual graph subset, with exact normalized
output measure. External input is only the literal cited broad theorem. -/
theorem graph_broad_cube (G:AnnularGraph E)
    (Cphase Ctest:ℕ→ℝ)(hC:∀n,0<Ctest n)
    (D γ b Cb c ζ:ℝ)(hD:0≤D)(hCb:0<Cb)(hζ:0<ζ)(hγ:0<γ)(hγζ:γ<ζ)
    (hγ1:γ≤1)(hb:0<b)(hb1:b<1)
    (hBroad:ActualBroadBound (9/8) D γ b Cb Cphase Ctest c):
    ∃K₀≥2,∀K≥K₀,∀o:Plane,∀φ h (hφ:Measurable φ),
      ActualCFJLZPhaseClass Cphase c φ→
      Measurable h→MemLp h 2 volume→(∀ᵐ ξ∂volume,ξ∈Icc (-9/8:ℝ) (9/8)∨h ξ=0)→
      ∀U:Set ℝ,MeasurableSet U→U⊆E→volume U≠⊤→
      (∀u∈U,G.planeMap u∈annularSharpBroad φ h (halfOpenSquare o (K^2)) K (b/2) ζ)→
      (∫u in U,‖actualPhaseEvolution φ h (fun _=>1) (G.planeMap u)‖^3)≤
      2*G.W*((Cb*K^D*(∫ξ,‖h ξ‖^2))^(3/2:ℝ)+8*K^(-13:ℝ)*(∫ξ,‖h ξ‖^2)^(3/2:ℝ)):=by
  obtain ⟨K₀,hK₀,hLarge⟩:=annularSharpBroad_of_smooth Cphase Ctest hC D γ b Cb c ζ
    hD hCb hζ hγ hγζ hγ1 hb hb1 hBroad
  refine ⟨K₀,hK₀,?_⟩
  intro K hK o φ h hφ hPhase hh hL hSup U hUM hU hVol hGood
  let μ:=G.normalizedPlaneMeasure U
  let F:=actualPhaseEvolution φ h (fun _=>1)
  let S:=annularSharpBroad φ h (halfOpenSquare o (K^2)) K (b/2) ζ
  have hSup':∀ᵐ ξ∂volume,ξ∈Icc (-(9/8:ℝ)) (9/8)∨h ξ=0:=by simpa [neg_div] using hSup
  have hI:=compact_frequency_integrable h hL hSup'
  have hF:=actualPhaseEvolution_continuous φ h hφ hh hI (fun _=>1) measurable_const
    (D:=1) (by norm_num) (by simp)
  have hSM:MeasurableSet S:=annularSharpBroad_measurable φ h hφ hh hI _ (halfOpenSquare_measurable _ _) _ _ _
  have hEst:=hLarge K hK o μ (G.normalizedPlaneMeasure_finite U hVol)
    (fun x s hs=>G.normalizedPlaneMeasure_growth_real U hU x s (by linarith))
    φ h hφ hPhase hh hL hSup
  change (∫z in S,‖F z‖^3∂μ)≤_ at hEst
  rw[←integral_indicator hSM] at hEst
  have hMeas:Measurable (S.indicator (fun z=>‖F z‖^3)):=(hF.norm.pow 3).measurable.indicator hSM
  rw[G.normalizedPlaneMeasure_integral U _ hMeas] at hEst
  have he:(∫u in U,S.indicator (fun z=>‖F z‖^3) (G.planeMap u))=
      ∫u in U,‖F (G.planeMap u)‖^3:=by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hUM] with u hu
    exact Set.indicator_of_mem (hGood u hu) _
  rw[he] at hEst
  have hW:0<2*G.W:=by linarith[G.hW]
  have H:= (div_le_iff₀ hW).mp (by simpa only [div_eq_mul_inv,mul_comm] using hEst : (∫u in U,‖F (G.planeMap u)‖^3)/(2*G.W)≤_)
  exact H.trans_eq (by rw [show (2:ℝ)⁻¹*3=3/2 by norm_num]; exact mul_comm _ _)
end
end R532.AnnularGraph
