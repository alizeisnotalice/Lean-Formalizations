module
public import R532.ActualAnnularMixedScaledPair

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem mixed_scaled_single (C:ℕ→ℝ)(c W p J:ℝ)(hp:2≤p)(hJ:0≤J)
    (hC:∀j,0≤C j)(hC₀:9*C 2/2≤C 0)(hC₁:3*C 2≤C 1)
    (ψ:ℝ→ℂ)(hTerm:MixedTerminalMassBound C c W p ψ J)
    {E:Set ℝ}(hE:MeasurableSet E)(hVol:volume E≠⊤)
    (G:AnnularGraph E)(hGW:G.W≤W)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hComp:G.phaseCompatible φ)
    (χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)(f:LineL2)
    (a b ν S:ℝ)(hS:8≤S)(hν:|ν|≤2)(hR:1≤G.R/S^2)(hRmax:G.R/S^2≤64)
    (ha:-3≤S*(a-ν))(hb:S*(b-ν)≤3)(hOne:∀ξ∈Icc (S*(a-ν)) (S*(b-ν)),ψ ξ=1)
    (hI:Integrable (fun y=>‖𝓕⁻ ((Ico a b).indicator (physicalFrequencyCutoff f χ)) y‖^p)):
      (∫u in E,physicalIntervalAmplitude φ (physicalFrequencyCutoff f χ) (G.planeMap u) a b)≤
      J*G.R^(1/2-1/p)*(volume.real E)^((1+1/p)/2)*(mixedIntervalMass p f χ a b)^(1/p):=by
  have hS0:0<S:=by linarith
  let F:=AnnularGraph.rescaledSet E S
  let G':=G.parabolicScale φ ν S hS hν hComp hR
  let g:=mixedScaledInput f χ hχ D hD hχD a b ν S hS0
  have hg:=mixedScaledInput_memLp f χ hχ D hD hχD a b ν S hS0 p (by linarith) hI
  have hφ':ActualCFJLZPhaseClass C c (scaledPhaseReal φ ν S):=scaled_phase_class hφ hC hC₀ hC₁ hS hν
  have hφ'M:Measurable (scaledPhaseReal φ ν S):=(scaledPhaseReal_smooth hφ.smooth ν S).continuous.measurable
  have HH:=hTerm F (AnnularGraph.rescaledSet_measurable E hE S) (mixedScale_finite E hE hVol S hS0)
    G' hGW _ hφ' hφ'M (G.parabolicScale_compatible C c φ hφ ν S hS hν hComp hR) hRmax g hg
  let U:=fun u=>physicalIntervalAmplitude φ (physicalFrequencyCutoff f χ) (G.planeMap u) a b
  have he:∀u,‖physicalForward (scaledPhaseReal φ ν S) G' ψ g u‖=U (S^2*u):=
    mixedScaledInput_amplitude G φ f χ hχ D hD hχD a b ν S hS hν (by linarith) hb hComp hR ψ hOne
  simp_rw[he] at HH
  have hInt:=AnnularGraph.rescaledSet_integral E hE S hS0 U
  change (∫u in F,U (S^2*u))=_ at hInt
  rw[hInt,←div_eq_inv_mul] at HH
  have H':(∫u in E,U u)≤S^2*(J*(volume.real F)^((1+1/p)/2)*G'.R^(1/2-1/p)*physicalPNorm p g):=by
    have H:=(div_le_iff₀ (pow_pos hS0 2)).mp HH
    simpa only [mul_comm] using H
  have hgM:physicalPMass p g=mixedIntervalMass p f χ a b/S:=by unfold g mixedIntervalMass;rw[mixedScaledInput_power];ring
  have hR0:0≤G.R:=by linarith[G.hR]
  unfold physicalPNorm at H'
  rw[hgM,show G'.R=G.R/S^2 from rfl,show volume.real F=volume.real E/S^2 from mixedScale_real_mass E hE S hS0] at H'
  refine H'.trans_eq ?_
  calc
    _=J*(S^2*(volume.real E/S^2)^((1+1/p)/2)*(G.R/S^2)^(1/2-1/p)*(mixedIntervalMass p f χ a b/S)^(1/p)):=by ring
    _=_:=by
      rw[mixed_parabolic_power S G.R _ _ p _ hS0 hR0 measureReal_nonneg (mixedIntervalMass_nonneg _ _ _ _ _),
        show 1+1/p-2*((1+1/p)/2)=0 by ring,Real.rpow_zero]
      ring
end
end R532
