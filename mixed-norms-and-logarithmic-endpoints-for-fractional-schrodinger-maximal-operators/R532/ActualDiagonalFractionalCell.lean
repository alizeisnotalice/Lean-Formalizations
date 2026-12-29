module
public import R532.ActualDiagonalGraphGlobal
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff FourierTransform
noncomputable section
set_option maxHeartbeats 3000000

theorem diagonal_fractional_cell_power (α p q:ℝ)(hα:0<α)(hα1:α<1)(hExp:AnnularExponent p q)(hBroad:FullAnnularBroadLaw)
    (k:ℕ)(hk:fractionalCellActive k)(hk64:k<64):
    ∃J≥0,∀(E:Set ℝ),MeasurableSet E→volume E≠⊤→∀T:ℝ→ℝ,Measurable T→∀R≥1,
      (∀x∈E,|T x|≤R)→∀χ:ℝ→ℂ,∀hχ:Measurable χ,∀D≥0,∀hχD:∀ξ,‖χ ξ‖≤D,∀f:LineL2,
      Integrable (fun y=>‖cubicProjection f χ 6 k y‖^p)→
      (∫x in E,(physicalIntervalAmplitude (fractionalPhase α) (physicalFrequencyCutoff f χ) (x,T x)
        (annularFreqLeft 6 k) (annularFreqLeft 6 (k+1)))^p)≤
      J*R^(p/2-p/q)*mixedDyadicMass p f χ 6 k:=by
  let ν:=annularFreqCenter 6 k
  obtain ⟨C,c,hc,hC,hC₀,hC₁,hφ⟩:=fractionalChart_class α ν hα hα1 (fractionalCell_center k hk hk64)
  let W:=max 1 (C 1)
  have hW:1≤W:=le_max_left _ _
  have hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),localFrequencyCutoff ξ=0:=by
    intro ξ hξ
    by_contra h
    have H:=localFrequencyCutoff_support h
    exact hξ ⟨by linarith[H.1],by linarith[H.2]⟩
  obtain ⟨J,hJ,hMass⟩:=diagonal_graph_of_broad C c W p q hc hW hExp hC hC₀ hC₁ (hBroad C c hc hC hC₀ hC₁) localFrequencyCutoff localFrequencyCutoff_smooth hBand
  refine ⟨J,hJ,?_⟩
  intro E hE hVol T hT R hR hTime χ hχ D hD hχD f hI
  let F:=fractionalChartSet E
  let G:=fractionalGraph E T hT R W hR hW hTime
  let g:=mixedScaledInput f χ hχ D hD hχD (annularFreqLeft 6 k) (annularFreqLeft 6 (k+1)) ν 8 (by norm_num)
  have hp:= (annularExponent_bounds hExp).1
  have hg:=mixedScaledInput_memLp f χ hχ D hD hχD (annularFreqLeft 6 k) (annularFreqLeft 6 (k+1)) ν 8 (by norm_num) p (by linarith) hI
  have hFm:MeasurableSet F:=(measurable_const.mul measurable_id) hE
  have hFv:volume F≠⊤:=by change volume (fractionalChartSet E)≠⊤;rw[fractionalChartSet_mass E hE];exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVol
  have hφM:Measurable (fractionalChart α ν):=by unfold fractionalChart;exact (continuous_const.add (continuous_id.div_const 8)).abs.measurable.pow_const _
  have HH:=hMass F hFm hFv G le_rfl _ hφ hφM (fractionalGraph_compatible E T hT R W hR hW hTime C c _ hφ (le_max_right _ _)) g hg
  let U:=fun x=>(physicalIntervalAmplitude (fractionalPhase α) (physicalFrequencyCutoff f χ) (x,T x) (annularFreqLeft 6 k) (annularFreqLeft 6 (k+1)))^p
  have hOne:∀ξ∈Icc (8*(annularFreqLeft 6 k-ν)) (8*(annularFreqLeft 6 (k+1)-ν)),localFrequencyCutoff ξ=1:=by
    intro ξ hξ
    have H:=mixedScale_center 6 k
    have hS:mixedScale 6=8:=by norm_num[mixedScale]
    rw[hS] at H
    rw[H.1,H.2] at hξ
    unfold localFrequencyCutoff
    rw[actualLocalCutoff_one (by constructor <;> linarith[hξ.1,hξ.2])]
    norm_num
  have hAmp:∀u,‖physicalForward (fractionalChart α ν) G localFrequencyCutoff g u‖^p=U (8*u):=by
    intro u
    have H:=fractional_chart_input α f χ hχ D hD hχD _ _ ν hOne (8*u,T (8*u))
    change ‖actualPhaseEvolution _ _ _ (8*u/8,T (8*u))‖=_ at H
    rw[show 8*u/8=u by ring] at H
    exact congrArg (fun z:ℝ=>z^p) H
  simp_rw[hAmp] at HH
  rw[fractionalChartSet_integral E hE U] at HH
  have hgM:physicalPMass p g=(1/8)*mixedDyadicMass p f χ 6 k:=by
    unfold g mixedDyadicMass mixedIntervalMass
    rw[mixedScaledInput_power];norm_num
  rw[hgM] at HH
  change (1/8)*(∫u in E,U u)≤_ at HH
  have HR:=mul_le_mul_of_nonneg_left HH (by norm_num:0≤(8:ℝ))
  have he:8*((1/8)*(∫u in E,U u))=∫u in E,U u:=by ring
  rw[he] at HR
  exact HR.trans_eq (by rw[show G.R=R from rfl];ring)
end
end R532
