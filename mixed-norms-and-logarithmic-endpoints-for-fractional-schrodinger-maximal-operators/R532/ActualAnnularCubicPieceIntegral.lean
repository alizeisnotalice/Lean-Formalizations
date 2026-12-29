module
public import R532.ActualAnnularCubicPieceUniform

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal FourierTransform ContDiff
noncomputable section
variable {E:Set ℝ}

theorem localCutoff_cubicBand :∀ξ∉Icc (-9/8:ℝ) (9/8),localFrequencyCutoff ξ=0:=by
  intro ξ hx
  by_contra h
  exact hx (Icc_subset_Icc (by norm_num) (by norm_num) (localFrequencyCutoff_support h))

theorem cubic_piece_integral (C:ℕ→ℝ)(c:ℝ)(hC:∀j,0≤C j)(hC₀:9*C 2/2≤C 0)(hC₁:3*C 2≤C 1)(hc0:0<c):
    ∃M≥0,∀(E:Set ℝ)(hE:MeasurableSet E)(hVol:volume E≠⊤)
      (G:AnnularGraph E)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hφM:Measurable φ)
      (f:LineL2)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
      (hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)(j k:ℕ)(hk:k<2^j)
      (S:ℝ)(hS:8≤S)(hW:S*annularFreqWidth j≤1)(hc:G.phaseCompatible φ)(hR:1≤G.R/S^2)
      (X:ℝ)(hX:∀u∈E,|G.X u+G.T u*deriv φ (annularFreqCenter j k)-X|≤G.R/S),
      let ν:=annularFreqCenter j k
      let G':=G.parabolicScale φ ν S hS (annularFreqCenter_bounds j k hk) hc hR
      let F:=cubicRetainedInput C f χ hχ D hD hχD j k S (by linarith) X G.R
      (∫u in E,physicalIntervalAmplitude φ (physicalFrequencyCutoff f χ) (G.planeMap u)
        (annularFreqLeft j k) (annularFreqLeft j (k+1)))≤
      S^2*(∫u in AnnularGraph.rescaledSet E S,‖physicalForward (scaledPhaseReal φ ν S) G' localFrequencyCutoff F u‖)+
      M*(G.R/S^2)^(-20:ℝ)*S^(-1/2:ℝ)*D*‖f‖*volume.real E:=by
  obtain ⟨M,hM,hPoint⟩:=cubic_piece_pointwise_uniform C c hC hC₀ hC₁
  refine ⟨M,hM,?_⟩
  intro E hE hVol G φ hφ hφM f χ hχ D hD hχD hBand j k hk S hS hW hc hR X hX
  let ν:=annularFreqCenter j k
  let G':=G.parabolicScale φ ν S hS (annularFreqCenter_bounds j k hk) hc hR
  let F:=cubicRetainedInput C f χ hχ D hD hχD j k S (by linarith) X G.R
  let A:=fun u=>physicalIntervalAmplitude φ (physicalFrequencyCutoff f χ) (G.planeMap u)
    (annularFreqLeft j k) (annularFreqLeft j (k+1))
  let B:=fun u=>‖physicalForward (scaledPhaseReal φ ν S) G' localFrequencyCutoff F (u/S^2)‖
  let δ:=M*(G.R/S^2)^(-20:ℝ)*S^(-1/2:ℝ)*D*‖f‖
  have hφ':ActualCFJLZPhaseClass C c (scaledPhaseReal φ ν S):=
    scaled_phase_class hφ hC hC₀ hC₁ hS (annularFreqCenter_bounds j k hk)
  let P:=annularPhaseOfClass C c φ hc0 hφ
  let P':=annularPhaseOfClass C c (scaledPhaseReal φ ν S) hc0 hφ'
  have hφ'M:Measurable (scaledPhaseReal φ ν S):=(scaledPhaseReal_smooth hφ.smooth ν S).continuous.measurable
  have hA:∀u,A u=‖P.dyadicForward G χ (annularPhysicalInput f) j k u‖/(2*Real.pi):=
    physicalForward_dyadic P G χ f hBand j k
  have hAmeas:Measurable A:=by
    rw[show A=(fun u=>‖P.dyadicForward G χ (annularPhysicalInput f) j k u‖/(2*Real.pi)) from funext hA]
    exact (P.intervalLpForward_measurable G χ hχ hφM _ _ measurable_const measurable_const _).norm.div_const _
  have hBmeas:Measurable B:=
    (physicalForward_measurable P' G' localFrequencyCutoff F localCutoff_cubicBand
      localFrequencyCutoff_smooth.continuous.measurable hφ'M).norm.comp (measurable_id.div_const _)
  have hA0:∀u,0≤A u:=by intro u;rw[hA u];positivity
  have hB0:∀u,0≤B u:=fun _=>norm_nonneg _
  have hAb:∀u,A u≤D*(∫ξ in Ioc (-2:ℝ) 2,‖annularPhysicalInput f ξ‖)/(2*Real.pi):=by
    intro u
    rw[hA u]
    exact div_le_div_of_nonneg_right (P.fixedForward_bound G χ hχ hφM D hD hχD _ _ _ u) Real.two_pi_pos.le
  have hBb:∀u,B u≤‖F‖:=by
    intro u
    exact (physicalForward_sup P' G' localFrequencyCutoff F localCutoff_cubicBand
      localFrequencyCutoff_smooth.continuous.measurable hφ'M 1 (by norm_num) localFrequencyCutoff_norm _).trans_eq (one_mul _)
  haveI:IsFiniteMeasure (volume.restrict E):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
  have hAI:IntegrableOn A E:=(integrable_const (μ:=volume.restrict E) (D*(∫ξ in Ioc (-2:ℝ) 2,‖annularPhysicalInput f ξ‖)/(2*Real.pi))).mono' hAmeas.aestronglyMeasurable
    (ae_of_all _ fun u=>by rw[Real.norm_eq_abs,abs_of_nonneg (hA0 u)];exact hAb u)
  have hBI:IntegrableOn B E:=(integrable_const (μ:=volume.restrict E) ‖F‖).mono' hBmeas.aestronglyMeasurable
    (ae_of_all _ fun u=>by rw[Real.norm_eq_abs,abs_of_nonneg (hB0 u)];exact hBb u)
  have hAB:∀ᵐu∂volume.restrict E,A u≤B u+δ:=by
    filter_upwards [ae_restrict_mem hE] with u hu
    exact hPoint E G φ hφ f χ hχ D hD hχD j k hk S hS hW hc hR X u hu (hX u hu)
  have H:=integral_mono_ae hAI (hBI.add (integrable_const δ)) hAB
  have hInt:(∫u in E,B u+δ)=(∫u in E,B u)+δ*volume.real E:=by
    rw[integral_add hBI (integrable_const δ),integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,←Measure.real,mul_comm (volume.real E)]
  change (∫u in E,A u)≤_
  have H':(∫u in E,A u)≤(∫u in E,B u)+δ*volume.real E:=H.trans_eq hInt
  have hScale:=AnnularGraph.rescaledSet_integral E hE S (by linarith) B
  have he:∀u, B (S^2*u)=‖physicalForward (scaledPhaseReal φ ν S) G' localFrequencyCutoff F u‖:=by
    intro u
    change ‖physicalForward _ _ _ _ (S^2*u/S^2)‖=_
    rw[mul_div_cancel_left₀ _ (pow_ne_zero _ (show S≠0 by linarith))]
  simp_rw[he] at hScale
  have hScale':(∫u in E,B u)=S^2*(∫u in AnnularGraph.rescaledSet E S,‖physicalForward (scaledPhaseReal φ ν S) G' localFrequencyCutoff F u‖):=by
    rw[hScale];field_simp [show S≠0 by linarith]
  rw[hScale'] at H'
  exact H'


end
end R532
