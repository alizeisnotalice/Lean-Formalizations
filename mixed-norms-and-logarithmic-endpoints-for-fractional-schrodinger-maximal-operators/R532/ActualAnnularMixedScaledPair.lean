module
public import R532.ActualAnnularMixedScalePower

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def mixedIntervalMass (p:ℝ)(f:LineL2)(χ:ℝ→ℂ)(a b:ℝ):ℝ:=
  ∫y,‖𝓕⁻ ((Ico a b).indicator (physicalFrequencyCutoff f χ)) y‖^p

theorem mixedIntervalMass_nonneg (p:ℝ)(f:LineL2)(χ:ℝ→ℂ)(a b:ℝ):0≤mixedIntervalMass p f χ a b:=
  integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _

theorem mixed_scaled_pair (C:ℕ→ℝ)(c W p η J:ℝ)(hp:2≤p)(hc:0<c)(hη:0<η)(hJ:0≤J)
    (hC:∀j,0≤C j)(hC₀:9*C 2/2≤C 0)(hC₁:3*C 2≤C 1)
    (χ₁ χ₂:ℝ→ℂ)(hPair:MixedPairBound C c W p η J χ₁ χ₂)
    {E:Set ℝ}(hE:MeasurableSet E)(hVol:volume E≠⊤)
    (G:AnnularGraph E)(hGW:G.W≤W)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hComp:G.phaseCompatible φ)
    (χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)(f:LineL2)
    (a b a' b' ν S:ℝ)(hS:8≤S)(hν:|ν|≤2)(hR:1≤G.R/S^2)
    (ha:-3≤S*(a-ν))(hb:S*(b-ν)≤3)(ha':-3≤S*(a'-ν))(hb':S*(b'-ν)≤3)
    (hOne:∀ξ∈Icc (S*(a-ν)) (S*(b-ν)),χ₁ ξ=1)
    (hOne':∀ξ∈Icc (S*(a'-ν)) (S*(b'-ν)),χ₂ ξ=1)
    (hI:Integrable (fun y=>‖𝓕⁻ ((Ico a b).indicator (physicalFrequencyCutoff f χ)) y‖^p))
    (hI':Integrable (fun y=>‖𝓕⁻ ((Ico a' b').indicator (physicalFrequencyCutoff f χ)) y‖^p)):
    ∀A∈({1,(1+1/p)/2-η}:Set ℝ),
      (∫u in E,min (physicalIntervalAmplitude φ (physicalFrequencyCutoff f χ) (G.planeMap u) a b)
         (physicalIntervalAmplitude φ (physicalFrequencyCutoff f χ) (G.planeMap u) a' b'))≤
      J*S^(1+1/p-2*A)*G.R^(1/2-1/p)*(volume.real E)^A*
        ((mixedIntervalMass p f χ a b)^(1/p)+(mixedIntervalMass p f χ a' b')^(1/p)):=by
  intro A hA
  have hS0:0<S:=by linarith
  let F:=AnnularGraph.rescaledSet E S
  let G':=G.parabolicScale φ ν S hS hν hComp hR
  let g:=mixedScaledInput f χ hχ D hD hχD a b ν S hS0
  let g':=mixedScaledInput f χ hχ D hD hχD a' b' ν S hS0
  have hg:=mixedScaledInput_memLp f χ hχ D hD hχD a b ν S hS0 p (by linarith) hI
  have hg':=mixedScaledInput_memLp f χ hχ D hD hχD a' b' ν S hS0 p (by linarith) hI'
  have hφ':ActualCFJLZPhaseClass C c (scaledPhaseReal φ ν S):=scaled_phase_class hφ hC hC₀ hC₁ hS hν
  have hφ'M:Measurable (scaledPhaseReal φ ν S):=(scaledPhaseReal_smooth hφ.smooth ν S).continuous.measurable
  have HH:=hPair F (AnnularGraph.rescaledSet_measurable E hE S) (mixedScale_finite E hE hVol S hS0)
    G' hGW _ hφ' hφ'M (G.parabolicScale_compatible C c φ hφ ν S hS hν hComp hR) g g' hg hg'
  let U:=fun u=>min (physicalIntervalAmplitude φ (physicalFrequencyCutoff f χ) (G.planeMap u) a b)
        (physicalIntervalAmplitude φ (physicalFrequencyCutoff f χ) (G.planeMap u) a' b')
  have he:∀u,min ‖physicalForward (scaledPhaseReal φ ν S) G' χ₁ g u‖ ‖physicalForward (scaledPhaseReal φ ν S) G' χ₂ g' u‖=U (S^2*u):=by
    intro u
    rw[mixedScaledInput_amplitude G φ f χ hχ D hD hχD a b ν S hS hν (by linarith) hb hComp hR χ₁ hOne,
      mixedScaledInput_amplitude G φ f χ hχ D hD hχD a' b' ν S hS hν (by linarith) hb' hComp hR χ₂ hOne']
  simp_rw[he] at HH
  have hInt:=AnnularGraph.rescaledSet_integral E hE S hS0 U
  change (∫u in F,U (S^2*u))=_ at hInt
  rw[hInt] at HH
  have hMin:min (volume.real F) ((volume.real F)^((1+1/p)/2-η))≤(volume.real F)^A:=by
    rcases hA with hA|hA
    · rw[hA,Real.rpow_one];exact min_le_left _ _
    · rw[show A=(1+1/p)/2-η from hA];exact min_le_right _ _
  have hr:0≤G'.R:=by linarith[G'.hR]
  have H:=HH.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMin (by positivity)) (add_nonneg (physicalPNorm_nonneg _ _) (physicalPNorm_nonneg _ _)))
  have H':(∫u in E,U u)≤S^2*(J*G'.R^(1/2-1/p)*(volume.real F)^A*(physicalPNorm p g+physicalPNorm p g')):=by
    rw[←div_eq_inv_mul] at H
    apply (div_le_iff₀ (pow_pos hS0 2)).mp at H
    simpa only [mul_comm] using H
  have hgM:physicalPMass p g=mixedIntervalMass p f χ a b/S:=by unfold g mixedIntervalMass;rw[mixedScaledInput_power];ring
  have hgM':physicalPMass p g'=mixedIntervalMass p f χ a' b'/S:=by unfold g' mixedIntervalMass;rw[mixedScaledInput_power];ring
  have hR0:0≤G.R:=by linarith[G.hR]
  unfold physicalPNorm at H'
  rw[hgM,hgM',show G'.R=G.R/S^2 from rfl,show volume.real F=volume.real E/S^2 from mixedScale_real_mass E hE S hS0] at H'
  refine H'.trans_eq ?_
  calc
    _=J*(S^2*(volume.real E/S^2)^A*(G.R/S^2)^(1/2-1/p)*(mixedIntervalMass p f χ a b/S)^(1/p))+
      J*(S^2*(volume.real E/S^2)^A*(G.R/S^2)^(1/2-1/p)*(mixedIntervalMass p f χ a' b'/S)^(1/p)):=by ring
    _=_:=by
      rw[mixed_parabolic_power S G.R _ _ p A hS0 hR0 measureReal_nonneg (mixedIntervalMass_nonneg _ _ _ _ _),
        mixed_parabolic_power S G.R _ _ p A hS0 hR0 measureReal_nonneg (mixedIntervalMass_nonneg _ _ _ _ _)]
      ring
end
end R532
