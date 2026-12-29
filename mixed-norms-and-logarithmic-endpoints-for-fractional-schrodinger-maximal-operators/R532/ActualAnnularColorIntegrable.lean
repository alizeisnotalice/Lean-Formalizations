module
public import R532.ActualAnnularColorBroad
@[expose] public section
namespace R532.AnnularPhase
open Set MeasureTheory Filter Function R532.CFJLZSelection
open scoped ENNReal NNReal BigOperators Classical
noncomputable section
variable {E:Set ℝ}
/-- A single color gives a finite energy budget, a simultaneous
countably summable true residual, and an explicit broad/narrow
pointwise decomposition. No finite cardinality assumption on E. -/
theorem color_broad_decomposition_integrable (P:AnnularPhase (-2) 2)(G:AnnularGraph E)
    (hE:MeasurableSet E)(hVol:volume E≠⊤)
    (χ dA:ℝ→ℂ)(hχ:Measurable χ)(hφ:Measurable P.phi)
    (hA:ContinuousOn (cutoffSquare χ) (Icc (-2:ℝ) 2))(hdA:ContinuousOn dA (Icc (-2:ℝ) 2))
    (hDA:∀x∈Icc (-2:ℝ) 2,HasDerivAt (cutoffSquare χ) (dA x) x)
    (B D K β ζ:ℝ)(hB:0≤B)(hD:0<D)(hK:1≤K)(hζ:0≤ζ)(hm:0<volume.real E)(hχD:∀ξ,‖χ ξ‖≤D)
    (hSup:∀x∈Icc (-2:ℝ) 2,‖cutoffSquare χ x‖≤B∧‖dA x‖≤B)
    (c:ℤ×ℤ)(g:AnnularL2 (volume.restrict (Ioc (-2:ℝ) 2)))(hg:‖g‖≤1)
    (N:ℕ)(hN:∀j k:ℕ,k<2^j→K^(-100:ℝ)≤annularFreqWidth j→annularFreqWidth j≤K^(-β)→
      (j,k)∈broadAdmissibleMenu K β N):
    let ν:=volume.restrict (Ioc (-2:ℝ) 2)
    let m:=volume.real E
    let C:ℝ:=((16+10*Real.sqrt ((2*P.M+1)/P.c))*5*B/K)
    let ι:=G.positiveColorCell (K^2) c
    ∃L:List (AnnularProjectionPiece ι (AnnularL2 ν)),∃err:ι→ℝ→ℝ,
      (∑i∈(L.map AnnularProjectionPiece.label).toFinset,‖annularGroupedValue L i‖^2)≤4+C*m^2 ∧
      (∀i,Measurable (err i))∧(∀i u,0≤err i u)∧
      (∀i:ι,IntegrableOn (err i) (G.gridCell (K^2) i))∧
      Summable (fun i:ι=>∫u in G.gridCell (K^2) i,err i u)∧
      (∑'i:ι,∫u in G.gridCell (K^2) i,err i u)≤1+C*m^2 ∧
      (∀(i:ι) u,u∈G.gridCell (K^2) i→
        ‖P.fullForward G χ g u‖≤
          (P.cellBroadSet G χ (annularGroupedValue L i) K β ζ i).indicator
            (fun u=>‖P.fullForward G χ (annularGroupedValue L i) u‖) u+
          P.broadNarrowSum G χ g K β ζ N u+(1+K^(100*ζ))*err i u):=by
  classical
  let ν:=volume.restrict (Ioc (-2:ℝ) 2)
  let ι:=G.positiveColorCell (K^2) c
  obtain ⟨L,hL,hErr⟩:=P.gridColor_localization G hE hVol χ dA (by norm_num) (by norm_num) hχ hφ hA hdA hDA
    B D K hB hD hK hm hχD hSup c g hg
  have H(i:ι):=P.actual_broad_decomposition G χ hχ hφ g (annularGroupedValue L i) K β ζ hK hζ N hN
  choose lo hi hlo hhi hBounds hPoint using H
  let err(i:ι)(u:ℝ):ℝ:=‖annularFiniteForward ν (P.intervalTest G χ (lo i) (hi i)) g u-
        annularFiniteForward ν (P.intervalTest G χ (lo i) (hi i)) ((annularGroupedValue L i:AnnularL2 ν):ℝ→ℂ) u‖
  have hS:=hErr lo hi hlo hhi hBounds
  refine ⟨L,err,hL,?_,fun _ _=>norm_nonneg _,?_,hS.1,hS.2,?_⟩
  · intro i
    exact ((P.intervalLpForward_measurable G χ hχ hφ _ _ (hlo i) (hhi i) g).sub
      (P.intervalLpForward_measurable G χ hχ hφ _ _ (hlo i) (hhi i) (annularGroupedValue L i))).norm
  · intro i
    haveI:IsFiniteMeasure ν:=by dsimp[ν];infer_instance
    let μ:=volume.restrict (G.gridCell (K^2) i)
    haveI:IsFiniteMeasure μ:=⟨by dsimp[μ];rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr (G.gridCell_finite _ i hVol)⟩
    have hM:Measurable (err i):=((P.intervalLpForward_measurable G χ hχ hφ _ _ (hlo i) (hhi i) g).sub
      (P.intervalLpForward_measurable G χ hχ hφ _ _ (hlo i) (hhi i) (annularGroupedValue L i))).norm
    let B0:=D*((∫ξ,‖g ξ‖∂ν)+(∫ξ,‖(annularGroupedValue L i:AnnularL2 ν) ξ‖∂ν))
    have hBd(q:AnnularL2 ν)(u:ℝ):‖annularFiniteForward ν (P.intervalTest G χ (lo i) (hi i)) q u‖≤D*(∫ξ,‖q ξ‖∂ν):=
      annularForward_bound ν _ _ D hD.le (P.intervalTest_bound G χ _ _ D hD.le hχD)
        (fun u=>(P.intervalTest_measurable G χ _ _ hχ hφ (hlo i) (hhi i)).comp (measurable_const.prodMk measurable_id))
        ((Lp.memLp q).integrable (by norm_num)) u
    apply Integrable.of_bound hM.aestronglyMeasurable B0
    exact ae_of_all _ fun u=>by
      rw[Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (by dsimp[B0];linarith[hBd g u,hBd (annularGroupedValue L i) u])
  · intro i u hu
    have H:=hPoint i (halfOpenSquare (gridCellOrigin (K^2) i) (K^2)) u
      (gridCell_plane G _ i u hu) (P.broadNarrowSum G χ g K β ζ N u)
      (P.broadNarrowSum_nonneg G χ g K β ζ N u) (fun j hj=>P.broadNarrowSum_ge G χ g K β ζ N u j hj)
    simpa [err,cellBroadSet,Set.indicator,hu] using H
end
end R532.AnnularPhase
