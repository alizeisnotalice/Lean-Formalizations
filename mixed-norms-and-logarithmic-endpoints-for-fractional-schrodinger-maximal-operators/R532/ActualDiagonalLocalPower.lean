module
public import R532.ActualDiagonalMassPower
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section

theorem diagonal_graph_power_local (C:ℕ→ℝ)(c W p q:ℝ)(hc:0<c)(hp:1<p)(hq:p<q)
    (D B H:ℝ)(hD:0≤D)(χ:CubicCutoff D B H)(J:ℝ)(hJ:0≤J)
    (hMass:ChartMassBound C c W p q χ.χ J)
    (E:Set ℝ)(hE:MeasurableSet E)(hVol:volume E≠⊤)
    (G:AnnularGraph E)(hW:G.W≤W)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hφM:Measurable φ)
    (hComp:G.phaseCompatible φ)(f:LineL2)(hf:MemLp (f:ℝ→ℂ) (ENNReal.ofReal p)):
    (∫u in E,‖physicalForward φ G χ.χ f u‖^p)≤
      (1+p/(q-p))*J^p*G.R^(p/2-1)*(volume.real E)^(1-p/q)*physicalPMass p f:=by
  let P:=annularPhaseOfClass C c φ hc hφ
  let μ:=volume.restrict E
  haveI:IsFiniteMeasure μ:=⟨by unfold μ;rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
  let g:=physicalForward φ G χ.χ f
  have hMeas:Measurable g:=physicalForward_measurable P G χ.χ f χ.band χ.smooth.continuous.measurable hφM
  have hI:Integrable (fun u=>‖g u‖) μ:=cubicForward_norm_integrable hVol P G D B H hD χ hφM f
  have hIp:∀a:ℝ,0<a→Integrable (fun u=>‖g u‖^a) μ:=by
    intro a ha
    apply (integrable_const ((D*‖f‖)^a)).mono'
    · exact (hMeas.norm.pow_const _).aestronglyMeasurable
    · exact ae_of_all _ fun u=>by
        rw[Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (physicalForward_sup P G χ.χ f χ.band χ.smooth.continuous.measurable hφM D hD χ.normBound u) ha.le
  let K:=J*G.R^(1/2-1/p)*physicalPNorm p f
  have hR:0≤G.R:=by linarith[G.hR]
  have hK:0≤K:=by unfold K;positivity[physicalPNorm_nonneg p f]
  have hRestr:∀S:Set ℝ,MeasurableSet S→(∫u in S,‖g u‖∂μ)≤K*(μ.real S)^(1-1/q):=by
    intro S hS
    let E':=S∩E
    have hE':MeasurableSet E':=hS.inter hE
    have hs:E'⊆E:=inter_subset_right
    let G':=G.restrictGraph hs
    have hVol':volume E'≠⊤:=ne_top_of_le_ne_top hVol (measure_mono hs)
    have HH:=hMass E' hE' hVol' G' hW φ hφ hφM hComp f hf
    unfold μ
    rw[Measure.restrict_restrict hS,Measure.real,Measure.restrict_apply hS]
    exact HH.trans_eq (by unfold K Measure.real E';rw[show G'.R=G.R from rfl];ring)
  have HH:=diagonal_power_of_tail μ g hMeas hI hIp p q K (by linarith) hq hK (by linarith) hRestr
  have hμ:μ.real univ=volume.real E:=by unfold μ Measure.real;rw[Measure.restrict_apply_univ]
  rw[hμ] at HH
  refine HH.trans_eq ?_
  unfold K physicalPNorm
  rw[Real.mul_rpow (by positivity) (Real.rpow_nonneg (physicalPMass_nonneg p f) _),
    Real.mul_rpow hJ (Real.rpow_nonneg hR _),←Real.rpow_mul hR,←Real.rpow_mul (physicalPMass_nonneg p f),
    show (1/2-1/p)*p=p/2-1 by
      have hp0:0<p:=by linarith
      field_simp <;> ring,
    show (1/p)*p=1 by field_simp,Real.rpow_one]
  ring
end
end R532
