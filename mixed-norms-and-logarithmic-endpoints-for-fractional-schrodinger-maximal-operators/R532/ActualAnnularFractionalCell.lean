module
public import R532.ActualAnnularFractionalProjection
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff FourierTransform
noncomputable section
set_option maxHeartbeats 3000000

def FullAnnularBroadLaw:Prop:=∀C:ℕ→ℝ,∀c>0,(∀j,0≤C j)→9*C 2/2≤C 0→3*C 2≤C 1→AnnularBroadLaw C c

def fractionalCellActive (k:ℕ):Prop:=k<24∨40≤k

theorem fractionalCell_center (k:ℕ)(hk:fractionalCellActive k)(hk64:k<64):1/2 < |annularFreqCenter 6 k|:=by
  have H:annularFreqCenter 6 k= -2+(k:ℝ)/16+1/32:=by unfold annularFreqCenter annularFreqLeft annularFreqWidth;push_cast;norm_num;ring
  rw[H]
  rcases hk with hk|hk
  · have Hk:(k:ℝ)≤23:=by exact_mod_cast (show k≤23 by omega)
    rw[abs_of_neg (by linarith)]
    linarith
  · have Hk:40≤(k:ℝ):=by exact_mod_cast hk
    rw[abs_of_pos (by linarith)]
    linarith

def fractionalChartSet (E:Set ℝ):Set ℝ:={u|8*u∈E}

def fractionalGraph (E:Set ℝ)(T:ℝ→ℝ)(hT:Measurable T)(R W:ℝ)(hR:1≤R)(hW:1≤W)
    (hTime:∀x∈E,|T x|≤R):AnnularGraph (fractionalChartSet E) where
  X:=id
  T:=fun u=>T (8*u)
  a:=1
  b:=0
  W:=W
  R:=R
  hX:=measurable_id
  hT:=hT.comp (measurable_const.mul measurable_id)
  hW:=hW
  ha:=by simpa using hW
  hb:=by simp;linarith
  hR:=hR
  hTime:=fun u hu=>hTime (8*u) hu
  hGraph:=fun u _=>by simp

theorem fractionalGraph_compatible (E:Set ℝ)(T:ℝ→ℝ)(hT:Measurable T)(R W:ℝ)(hR:1≤R)(hW:1≤W)
    (hTime:∀x∈E,|T x|≤R)(C:ℕ→ℝ)(c:ℝ)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hCW:C 1≤W):
    (fractionalGraph E T hT R W hR hW hTime).phaseCompatible φ:=by
  constructor
  · norm_num[fractionalGraph]
  · intro ξ hξ
    have H:=hφ.bounds 1 ξ hξ
    simpa[fractionalGraph,iteratedDeriv_one] using H.trans hCW

theorem fractionalChartSet_mass (E:Set ℝ)(hE:MeasurableSet E):volume (fractionalChartSet E)=ENNReal.ofReal (1/8:ℝ)*volume E:=by
  have he:fractionalChartSet E=(fun u:ℝ=>8*u)⁻¹'E:=rfl
  have H:=Measure.map_apply (μ:=volume) (f:=fun u:ℝ=>8*u) (measurable_const.mul measurable_id) hE
  rw[he,←H,Real.map_volume_mul_left (by norm_num: (8:ℝ)≠0)]
  simp[Measure.smul_apply]

theorem fractionalChartSet_integral (E:Set ℝ)(hE:MeasurableSet E)(F:ℝ→ℝ):
    ∫u in fractionalChartSet E,F (8*u)=(1/8)*(∫u in E,F u):=by
  have hS:MeasurableSet (fractionalChartSet E):=(measurable_const.mul measurable_id) hE
  rw[←integral_indicator hS]
  have he:(fractionalChartSet E).indicator (fun u=>F (8*u))=fun u=>E.indicator F (8*u):=by
    funext u
    by_cases h:8*u∈E <;> simp[fractionalChartSet,h]
  rw[he,Measure.integral_comp_mul_left,abs_of_pos (by norm_num:0<(8:ℝ)⁻¹),smul_eq_mul,integral_indicator hE]
  norm_num

theorem fractional_cell_mass (α p q:ℝ)(hα:0<α)(hα1:α<1)(hExp:AnnularExponent p q)(hBroad:FullAnnularBroadLaw)
    (k:ℕ)(hk:fractionalCellActive k)(hk64:k<64):
    ∃J≥0,∀(E:Set ℝ),MeasurableSet E→volume E≠⊤→∀T:ℝ→ℝ,Measurable T→∀R≥1,
      (∀x∈E,|T x|≤R)→∀χ:ℝ→ℂ,∀hχ:Measurable χ,∀D≥0,∀hχD:∀ξ,‖χ ξ‖≤D,∀f:LineL2,
      Integrable (fun y=>‖cubicProjection f χ 6 k y‖^p)→
      (∫x in E,physicalIntervalAmplitude (fractionalPhase α) (physicalFrequencyCutoff f χ) (x,T x)
        (annularFreqLeft 6 k) (annularFreqLeft 6 (k+1)))≤
      J*R^(1/2-1/p)*(volume.real E)^(1-1/q)*(mixedDyadicMass p f χ 6 k)^(1/p):=by
  let ν:=annularFreqCenter 6 k
  obtain ⟨C,c,hc,hC,hC₀,hC₁,hφ⟩:=fractionalChart_class α ν hα hα1 (fractionalCell_center k hk hk64)
  let W:=max 1 (C 1)
  have hW:1≤W:=le_max_left _ _
  have hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),localFrequencyCutoff ξ=0:=by
    intro ξ hξ
    by_contra h
    have H:=localFrequencyCutoff_support h
    exact hξ ⟨by linarith[H.1],by linarith[H.2]⟩
  obtain ⟨J,hJ,hMass⟩:=chart_mass_of_broad C c W p q hc hW hExp hC hC₀ hC₁ (hBroad C c hc hC hC₀ hC₁) localFrequencyCutoff localFrequencyCutoff_smooth hBand
  refine ⟨8*J*(1/8:ℝ)^(1-1/q)*(1/8:ℝ)^(1/p),by positivity,?_⟩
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
  let U:=fun x=>physicalIntervalAmplitude (fractionalPhase α) (physicalFrequencyCutoff f χ) (x,T x) (annularFreqLeft 6 k) (annularFreqLeft 6 (k+1))
  have hOne:∀ξ∈Icc (8*(annularFreqLeft 6 k-ν)) (8*(annularFreqLeft 6 (k+1)-ν)),localFrequencyCutoff ξ=1:=by
    intro ξ hξ
    have H:=mixedScale_center 6 k
    have hS:mixedScale 6=8:=by norm_num[mixedScale]
    rw[hS] at H
    rw[H.1,H.2] at hξ
    unfold localFrequencyCutoff
    rw[actualLocalCutoff_one (by constructor <;> linarith[hξ.1,hξ.2])]
    norm_num
  have hAmp:∀u,‖physicalForward (fractionalChart α ν) G localFrequencyCutoff g u‖=U (8*u):=by
    intro u
    have H:=fractional_chart_input α f χ hχ D hD hχD _ _ ν hOne (8*u,T (8*u))
    change ‖actualPhaseEvolution _ _ _ (8*u/8,T (8*u))‖=_ at H
    rw[show 8*u/8=u by ring] at H
    exact H
  simp_rw[hAmp] at HH
  rw[fractionalChartSet_integral E hE U] at HH
  have hM:volume.real F=(1/8)*volume.real E:=by
    unfold Measure.real F
    rw[fractionalChartSet_mass E hE,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)]
  have hgM:physicalPMass p g=(1/8)*mixedDyadicMass p f χ 6 k:=by
    unfold g mixedDyadicMass mixedIntervalMass
    rw[mixedScaledInput_power];norm_num
  unfold physicalPNorm at HH
  rw[hM,hgM,Real.mul_rpow (by norm_num:0≤(1/8:ℝ)) measureReal_nonneg,
    Real.mul_rpow (by norm_num:0≤(1/8:ℝ)) (mixedDyadicMass_nonneg _ _ _ _ _)] at HH
  change (1/8)*(∫u in E,U u)≤_ at HH
  have HR:=mul_le_mul_of_nonneg_left HH (by norm_num:0≤(8:ℝ))
  change (∫u in E,U u)≤_
  have he:8*((1/8)*(∫u in E,U u))=∫u in E,U u:=by ring
  rw[he] at HR
  exact HR.trans_eq (by
    change _=8*J*(1/8:ℝ)^(1-1/q)*(1/8:ℝ)^(1/p)*R^(1/2-1/p)*(volume.real E)^(1-1/q)*(mixedDyadicMass p f χ 6 k)^(1/p)
    rw[show G.R=R from rfl]
    ring)
end
end R532
