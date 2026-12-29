module
public import R532.ActualAnnularMassToSquare

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section

theorem cubic_global_square_of_mass (C:ℕ→ℝ)(c W ε:ℝ)(hc:0<c)(hε:0<ε)(hε1:ε<1/20)
    (D B H:ℝ)(hD:0≤D)(χ:CubicCutoff D B H)(J:ℝ)(hJ:0≤J)
    (hMass:CubicGlobalMassBound C c W ε χ.χ J)
    (E:Set ℝ)(hE:MeasurableSet E)(hVol:volume E≠⊤)
    (G:AnnularGraph E)(hW:G.W≤W)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hφM:Measurable φ)
    (hComp:G.phaseCompatible φ)(f:LineL2)(hf:MemLp (f:ℝ→ℂ) 3):
    (∫u in E,‖physicalForward φ G χ.χ f u‖^2)≤
      3*J^2*(volume.real E)^(1/3+2*ε)*G.R^(1/3:ℝ)*(cubicInputMass f)^(2/3:ℝ):=by
  let P:=annularPhaseOfClass C c φ hc hφ
  let μ:=volume.restrict E
  haveI:IsFiniteMeasure μ:=⟨by unfold μ;rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
  let g:=physicalForward φ G χ.χ f
  have hMeas:Measurable g:=physicalForward_measurable P G χ.χ f χ.band χ.smooth.continuous.measurable hφM
  have hI:Integrable (fun u=>‖g u‖) μ:=cubicForward_norm_integrable hVol P G D B H hD χ hφM f
  have hI2:Integrable (fun u=>‖g u‖^2) μ:=by
    apply (integrable_const ((D*‖f‖)^2)).mono'
    · exact (hMeas.norm.pow_const _).aestronglyMeasurable
    · filter_upwards [] with u
      rw[Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (physicalForward_sup P G χ.χ f χ.band χ.smooth.continuous.measurable hφM D hD χ.normBound u) 2
  let M:=J*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ)
  have hM:0≤M:=by
    unfold M
    have hR:0≤G.R:=by linarith[G.hR]
    positivity[cubicInputMass_nonneg f]
  have hRestr:∀S:Set ℝ,MeasurableSet S→(∫u in S,‖g u‖∂μ)≤M*(μ.real S)^(2/3+ε):=by
    intro S hS
    let E':=S∩E
    have hE':MeasurableSet E':=hS.inter hE
    have hs:E'⊆E:=inter_subset_right
    let G':=G.restrictGraph hs
    have hVol':volume E'≠⊤:=ne_top_of_le_ne_top hVol (measure_mono hs)
    have H1:=hMass E' hE' hVol' G' hW φ hφ hφM hComp f hf
    change (∫u in E',‖g u‖)≤J*(volume.real E')^(2/3+ε)*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ) at H1
    unfold μ
    rw[Measure.restrict_restrict hS,Measure.real,Measure.restrict_apply hS]
    exact H1.trans_eq (by unfold M Measure.real;ring)
  have HH:=restricted_mass_square μ g hMeas hI hI2 M ε hM hε.le (by linarith) hRestr
  have hμ:μ.real univ=volume.real E:=by unfold μ Measure.real;rw[Measure.restrict_apply_univ]
  rw[hμ] at HH
  apply HH.trans_eq
  unfold M
  rw[mul_pow,mul_pow,←Real.rpow_mul_natCast (show 0≤G.R by linarith[G.hR]),←Real.rpow_mul_natCast (cubicInputMass_nonneg f)]
  norm_num
  ring

end
end R532
