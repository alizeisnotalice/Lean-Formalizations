module
public import R532.ActualAnnularFractionalSum
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff FourierTransform
noncomputable section
set_option maxHeartbeats 3000000

theorem fractional_annular_normalized_mass (α p q:ℝ)(hα:0<α)(hα1:α<1)(hExp:AnnularExponent p q)(hBroad:FullAnnularBroadLaw)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hSupp:FractionalAnnularSupport χ):
    ∃J≥0,∀(E:Set ℝ),MeasurableSet E→volume E≠⊤→∀T:ℝ→ℝ,Measurable T→∀R≥1,
      (∀x∈E,|T x|≤R)→∀f:LineL2,MemLp (f:ℝ→ℂ) (ENNReal.ofReal p)→
      (∫x in E,‖fractionalAnnularEvolution α T χ f x‖)≤J*R^(1/2-1/p)*(volume.real E)^(1-1/q)*physicalPNorm p f:=by
  have hBand:=fractionalAnnular_band χ hSupp
  have hK:HasCompactSupport χ:=HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun ξ hξ=>by
    by_contra H;exact hξ (hBand ξ H))
  obtain ⟨D,hD⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (-2:ℝ) 2) hχ.continuous.continuousOn
  let B:=max 0 D
  have hB:0≤B:=le_max_left _ _
  have hχD:∀ξ,‖χ ξ‖≤B:=by
    intro ξ
    by_cases hx:ξ∈Icc (-2:ℝ) 2
    · exact (hD ξ hx).trans (le_max_right _ _)
    · rw[hBand ξ hx,norm_zero];exact hB
  have hp:2≤p:=(annularExponent_bounds hExp).1
  have hp3:p≤3:=(annularExponent_bounds hExp).2.1
  have hEach:∀k:Fin 64,∃J≥0,∀(E:Set ℝ),MeasurableSet E→volume E≠⊤→∀T:ℝ→ℝ,Measurable T→∀R≥1,
      (∀x∈E,|T x|≤R)→∀f:LineL2,Integrable (fun y=>‖cubicProjection f χ 6 k y‖^p)→
      (∫x in E,fractionalCellAmplitude α T χ f k x)≤J*R^(1/2-1/p)*(volume.real E)^(1-1/q)*(mixedDyadicMass p f χ 6 k)^(1/p):=by
    intro k
    by_cases hk:fractionalCellActive k
    · obtain ⟨J,hJ,H⟩:=fractional_cell_mass α p q hα hα1 hExp hBroad k hk k.isLt
      exact ⟨J,hJ,fun E hE hVol T hT R hR hTime f hI=>H E hE hVol T hT R hR hTime χ hχ.continuous.measurable B hB hχD f hI⟩
    · refine ⟨0,le_rfl,?_⟩
      intro E hE hVol T hT R hR hTime f hf
      simp_rw[fractionalCell_inactive α T χ hSupp f k hk]
      simp
  choose J hJ hCell using hEach
  let K:=mixedProjectionConstant p B χ
  have hK0:0≤K:=mixedProjectionConstant_nonneg _ _ _
  refine ⟨(∑k:Fin 64,J k)*K^(1/p),mul_nonneg (Finset.sum_nonneg (fun k _=>hJ k)) (Real.rpow_nonneg hK0 _),?_⟩
  intro E hE hVol T hT R hR hTime f hf
  have hI:∀k,IntegrableOn (fractionalCellAmplitude α T χ f k) E:=fractionalCell_integrable hVol α T hT χ hχ.continuous.measurable f
  have hF:IntegrableOn (fun u=>‖fractionalAnnularEvolution α T χ f u‖) E:=by
    apply (integrable_finsetSum (μ:=volume.restrict E) (Finset.range 64) (fun k _=>hI k)).mono'
      (fractionalAnnular_measurable α T hT χ hχ.continuous.measurable f).norm.aestronglyMeasurable
    exact ae_of_all _ fun u=>by rw[Real.norm_of_nonneg (norm_nonneg _)];exact fractionalAnnular_pointwise α T χ hχ.continuous.measurable B hB hχD hSupp f u
  have H:=integral_mono hF (integrable_finsetSum (μ:=volume.restrict E) (Finset.range 64) (fun k _=>hI k))
    (fractionalAnnular_pointwise α T χ hχ.continuous.measurable B hB hχD hSupp f)
  rw[integral_finsetSum _ (fun k _=>hI k)] at H
  rw[←Fin.sum_univ_eq_sum_range] at H
  have hProj:=mixed_projection_mass_wide f p hp hp3 hf χ hχ hK B hB hχD hBand 6
  have hEnergy:∀k:Fin 64,mixedDyadicMass p f χ 6 k≤K*physicalPMass p f:=by
    intro k
    exact (Finset.single_le_sum (fun k hk=>mixedDyadicMass_nonneg p f χ 6 k) (Finset.mem_range.mpr (show (k:ℕ)<2^6 from k.isLt))).trans hProj.2
  have hR0:0≤R:=by linarith
  have hV:∀k:Fin 64,(∫x in E,fractionalCellAmplitude α T χ f k x)≤
    J k*R^(1/2-1/p)*(volume.real E)^(1-1/q)*K^(1/p)*physicalPNorm p f:=by
    intro k
    refine (hCell k E hE hVol T hT R hR hTime f (hProj.1 k (show (k:ℕ)<2^6 from k.isLt))).trans ?_
    have HH:=Real.rpow_le_rpow (mixedDyadicMass_nonneg p f χ 6 k) (hEnergy k) (by positivity:0≤1/p)
    rw[Real.mul_rpow hK0 (physicalPMass_nonneg _ _)] at HH
    unfold physicalPNorm
    exact (mul_le_mul_of_nonneg_left HH (by positivity[hJ k])).trans_eq (by ring)
  refine H.trans ((Finset.sum_le_sum fun k _=>hV k).trans_eq ?_)
  simp_rw[←Finset.sum_mul]
  ring
end
end R532
