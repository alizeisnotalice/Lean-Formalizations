module
public import R532.ActualAnnularBroadCell

@[expose] public section
namespace R532.AnnularPhase
open Set MeasureTheory Filter Function R532.CFJLZSelection
open scoped ENNReal NNReal BigOperators Classical
noncomputable section
variable {E:Set ℝ}

theorem groupedValue_zero_off {ι H:Type*}[DecidableEq ι][NormedAddCommGroup H][InnerProductSpace ℝ H]
    (L:List (AnnularProjectionPiece ι H))(i:ι)(hi:i∉(L.map AnnularProjectionPiece.label).toFinset):
    annularGroupedValue L i=0:=by
  induction L with
  | nil=>simp[annularGroupedValue]
  | cons p L ih=>
    have hpi:p.label≠i:=by intro h;apply hi;simp[h]
    have hi':i∉(L.map AnnularProjectionPiece.label).toFinset:=fun h=>hi (by simp[h])
    have H:=ih hi'
    simp [annularGroupedValue] at H ⊢
    simpa [hpi,H]

theorem fullForward_zero (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)(u:ℝ):
    P.fullForward G χ 0 u=0:=by
  unfold fullForward annularFiniteForward
  calc
    _=∫ξ,(0:ℂ)∂volume.restrict (Ioc (-2:ℝ) 2):=by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=volume.restrict (Ioc (-2:ℝ) 2))] with ξ h
      change P.intervalTest G χ (fun _=> -2) (fun _=>2) u ξ*((0:AnnularL2 (volume.restrict (Ioc (-2:ℝ) 2))):ℝ→ℂ) ξ=0
      rw[h];simp
    _=0:=integral_zero _ _

/-- A single color gives a finite energy budget, a simultaneous
countably summable true residual, and an explicit broad/narrow
pointwise decomposition. No finite cardinality assumption on E. -/
theorem color_broad_decomposition (P:AnnularPhase (-2) 2)(G:AnnularGraph E)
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
  refine ⟨L,err,hL,?_,fun _ _=>norm_nonneg _,hS.1,hS.2,?_⟩
  · intro i
    exact ((P.intervalLpForward_measurable G χ hχ hφ _ _ (hlo i) (hhi i) g).sub
      (P.intervalLpForward_measurable G χ hχ hφ _ _ (hlo i) (hhi i) (annularGroupedValue L i))).norm
  · intro i u hu
    have H:=hPoint i (halfOpenSquare (gridCellOrigin (K^2) i) (K^2)) u
      (gridCell_plane G _ i u hu) (P.broadNarrowSum G χ g K β ζ N u)
      (P.broadNarrowSum_nonneg G χ g K β ζ N u) (fun j hj=>P.broadNarrowSum_ge G χ g K β ζ N u j hj)
    simpa [err,cellBroadSet,Set.indicator,hu] using H
end
end R532.AnnularPhase
