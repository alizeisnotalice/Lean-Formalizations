module
public import R532.ActualAnnularCubicPiecePointwise

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal FourierTransform ContDiff
noncomputable section

/-- Actual single-cell localization in the cubic proof. The bound is
uniform in all original phase/graph/input parameters and the actual
retained physical input is exactly the one receiving the recursion. -/
theorem cubic_piece_pointwise_uniform (C:ℕ→ℝ)(c:ℝ)(hC:∀j,0≤C j)(hC₀:9*C 2/2≤C 0)(hC₁:3*C 2≤C 1):
    ∃M≥0,∀E:Set ℝ,∀G:AnnularGraph E,∀φ:ℝ→ℝ,∀hφ:ActualCFJLZPhaseClass C c φ,
      ∀f:LineL2,∀χ:ℝ→ℂ,∀hχ:Measurable χ,∀D:ℝ,∀hD:0≤D,∀hχD:(∀ξ,‖χ ξ‖≤D),
      ∀j k:ℕ,∀hk:k<2^j,∀S:ℝ,∀hS:8≤S,∀hW:S*annularFreqWidth j≤1,
      ∀hc:G.phaseCompatible φ,∀hR:1≤G.R/S^2,∀X u:ℝ,u∈E→
      |G.X u+G.T u*deriv φ (annularFreqCenter j k)-X|≤G.R/S→
      let ν:=annularFreqCenter j k
      let G':=G.parabolicScale φ ν S hS (annularFreqCenter_bounds j k hk) hc hR
      let F:=cubicRetainedInput C f χ hχ D hD hχD j k S (by linarith) X G.R
      physicalIntervalAmplitude φ (physicalFrequencyCutoff f χ) (G.planeMap u)
        (annularFreqLeft j k) (annularFreqLeft j (k+1))≤
      ‖physicalForward (scaledPhaseReal φ ν S) G' localFrequencyCutoff F (u/S^2)‖+
        M*(G.R/S^2)^(-20:ℝ)*S^(-1/2:ℝ)*D*‖f‖:=by
  obtain ⟨M,hM,hFar⟩:=annular_localization_far_error C c hC
  refine ⟨M,hM,?_⟩
  intro E G φ hφ f χ hχ D hD hχD j k hk S hS hW hc hR X u hu hX
  let ν:=annularFreqCenter j k
  let G':=G.parabolicScale φ ν S hS (annularFreqCenter_bounds j k hk) hc hR
  let h:=physicalScaledVector f χ hχ D hD hχD j k S (by linarith)
  let F:=cubicRetainedInput C f χ hχ D hD hχD j k S (by linarith) X G.R
  have hS0:0<S:=by linarith
  have hφ':ActualCFJLZPhaseClass C c (scaledPhaseReal φ ν S):=
    scaled_phase_class hφ hC hC₀ hC₁ hS (annularFreqCenter_bounds j k hk)
  have hu':u/S^2∈AnnularGraph.rescaledSet E S:=by
    change S^2*(u/S^2)∈E
    rw[mul_div_cancel₀ _ (pow_ne_zero _ hS0.ne')];exact hu
  have hX':|(G'.planeMap (u/S^2)).1-X/S|≤G.R/S^2:=by
    change |(G.X (S^2*(u/S^2))+G.T (S^2*(u/S^2))*deriv φ ν)/S-X/S|≤_
    rw[mul_div_cancel₀ _ (pow_ne_zero _ hS0.ne'),←sub_div,abs_div,abs_of_pos hS0]
    apply (div_le_iff₀ hS0).mpr
    have H: G.R/S^2*S=G.R/S:=by field_simp[hS0.ne']
    rwa[H]
  have hT':|(G'.planeMap (u/S^2)).2|≤G.R/S^2:=G'.hTime _ hu'
  have H:=hFar (scaledPhaseReal φ ν S) (scaledPhaseReal_smooth hφ.smooth ν S) hφ'
    (G.R/S^2) hR (G'.planeMap (u/S^2)) (X/S) hX' hT' h
    (physicalScaledVector_support f χ hχ D hD hχD j k S hS0 hW)
  have Hamp:=physicalScaled_amplitude G φ f χ hχ D hD hχD j k hk S hS hW hc hR (u/S^2)
  dsimp only at Hamp
  rw[mul_div_cancel₀ _ (pow_ne_zero _ hS0.ne')] at Hamp
  have Hnorm:=physicalScaledVector_norm f χ hχ D hD hχD j k S hS0
  have Hret:physicalForward (scaledPhaseReal φ ν S) G' localFrequencyCutoff F (u/S^2)=
      actualPhaseEvolution (scaledPhaseReal φ ν S)
        (actualLocalizedFrequency h (X/S) ((2+2*max 1 (C 1))*(G.R/S^2))) (fun _=>1)
        (G'.planeMap (u/S^2)):=rfl
  change _≤‖physicalForward (scaledPhaseReal φ ν S) G' localFrequencyCutoff F (u/S^2)‖+_
  rw[Hret,←Hamp]
  let A:=actualPhaseEvolution (scaledPhaseReal φ ν S) h (fun _=>1) (G'.planeMap (u/S^2))
  let B:=actualPhaseEvolution (scaledPhaseReal φ ν S)
    (actualLocalizedFrequency h (X/S) ((2+2*max 1 (C 1))*(G.R/S^2))) (fun _=>1) (G'.planeMap (u/S^2))
  change ‖A‖≤‖B‖+_
  have H' := H.trans (mul_le_mul_of_nonneg_left Hnorm (by positivity:0≤M*(G.R/S^2)^(-20:ℝ)))
  change ‖A-B‖≤_ at H'
  calc
    ‖A‖=‖B+(A-B)‖:=by congr 1;ring
    _≤‖B‖+‖A-B‖:=norm_add_le _ _
    _≤_:=by
      apply add_le_add_right _ _
      refine H'.trans_eq ?_
      ring

end
end R532
