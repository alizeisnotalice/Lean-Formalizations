module
public import R532.ActualDiagonalFractionalCell
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff FourierTransform
noncomputable section
set_option maxHeartbeats 3000000

theorem diagonal_finset_power {ι:Type*}(I:Finset ι)(hI:I.Nonempty)(v:ι→ℝ)(hv:∀i∈I,0≤v i)(p:ℝ)(hp:0≤p):
    (∑i∈I,v i)^p≤(I.card:ℝ)^p*(∑i∈I,(v i)^p):=by
  obtain ⟨k,hk,hmax⟩:=Finset.exists_max_image I v hI
  have H:∑i∈I,v i≤(I.card:ℝ)*v k:=by simpa using Finset.sum_le_sum (fun i hi=>hmax i hi)
  exact (Real.rpow_le_rpow (Finset.sum_nonneg hv) H hp).trans (by
    rw[Real.mul_rpow (by positivity) (hv k hk)]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i hi=>Real.rpow_nonneg (hv i hi) _) hk) (by positivity))

theorem diagonal_fractionalCell_integrable {E:Set ℝ}(hVol:volume E≠⊤)(α:ℝ)(T:ℝ→ℝ)(hT:Measurable T)(χ:ℝ→ℂ)(hχ:Measurable χ)(f:LineL2)(k:ℕ)(p:ℝ)(hp:0<p):
    IntegrableOn (fun u=>fractionalCellAmplitude α T χ f k u^p) E:=by
  haveI:IsFiniteMeasure (volume.restrict E):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
  let C:=∫ξ in annularFreqCell 6 k,‖physicalFrequencyCutoff f χ ξ‖/(2*Real.pi)
  apply (integrable_const (C^p)).mono' ((fractionalCell_measurable α T hT χ hχ f k).pow_const _).aestronglyMeasurable
  exact ae_of_all _ fun x=>by
    have h:0≤fractionalCellAmplitude α T χ f k x:=norm_nonneg _
    rw[Real.norm_of_nonneg (Real.rpow_nonneg h _)]
    apply Real.rpow_le_rpow h _ hp.le
    unfold fractionalCellAmplitude physicalIntervalAmplitude C
    exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun ξ=>physicalPhaseDensity_norm _ _ _ _))

theorem diagonal_fractional_annular_power (α p q:ℝ)(hα:0<α)(hα1:α<1)(hExp:AnnularExponent p q)(hBroad:FullAnnularBroadLaw)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hSupp:FractionalAnnularSupport χ):
    ∃J≥0,∀(E:Set ℝ),MeasurableSet E→volume E≠⊤→∀T:ℝ→ℝ,Measurable T→∀R≥1,
      (∀x∈E,|T x|≤R)→∀f:LineL2,MemLp (f:ℝ→ℂ) (ENNReal.ofReal p)→
      (∫x in E,‖fractionalAnnularEvolution α T χ f x‖^p)≤J*R^(p/2-p/q)*physicalPMass p f:=by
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
  have hp0:0<p:=by linarith
  have hEach:∀k:Fin 64,∃J≥0,∀(E:Set ℝ),MeasurableSet E→volume E≠⊤→∀T:ℝ→ℝ,Measurable T→∀R≥1,
      (∀x∈E,|T x|≤R)→∀f:LineL2,Integrable (fun y=>‖cubicProjection f χ 6 k y‖^p)→
      (∫x in E,fractionalCellAmplitude α T χ f k x^p)≤J*R^(p/2-p/q)*mixedDyadicMass p f χ 6 k:=by
    intro k
    by_cases hk:fractionalCellActive k
    · obtain ⟨J,hJ,H⟩:=diagonal_fractional_cell_power α p q hα hα1 hExp hBroad k hk k.isLt
      exact ⟨J,hJ,fun E hE hVol T hT R hR hTime f hI=>H E hE hVol T hT R hR hTime χ hχ.continuous.measurable B hB hχD f hI⟩
    · refine ⟨0,le_rfl,?_⟩
      intro E hE hVol T hT R hR hTime f hf
      simp_rw[fractionalCell_inactive α T χ hSupp f k hk,Real.zero_rpow hp0.ne']
      simp
  choose J hJ hCell using hEach
  let K:=mixedProjectionConstant p B χ
  have hK0:0≤K:=mixedProjectionConstant_nonneg _ _ _
  refine ⟨64^p*(∑k:Fin 64,J k)*K,by positivity[Finset.sum_nonneg (s:=Finset.univ) (fun k _=>hJ k)],?_⟩
  intro E hE hVol T hT R hR hTime f hf
  have hI:∀k,IntegrableOn (fun u=>fractionalCellAmplitude α T χ f k u^p) E:=
    fun k=>diagonal_fractionalCell_integrable hVol α T hT χ hχ.continuous.measurable f k p hp0
  have hR0:0≤R:=by linarith
  have hPoint:∀u,‖fractionalAnnularEvolution α T χ f u‖^p≤64^p*∑k∈Finset.range 64,fractionalCellAmplitude α T χ f k u^p:=by
    intro u
    refine (Real.rpow_le_rpow (norm_nonneg _) (fractionalAnnular_pointwise α T χ hχ.continuous.measurable B hB hχD hSupp f u) hp0.le).trans ?_
    simpa using diagonal_finset_power (Finset.range 64) (by simp) (fun k=>fractionalCellAmplitude α T χ f k u) (fun k _=>norm_nonneg _) p hp0.le
  have hGI:IntegrableOn (fun u=>64^p*∑k∈Finset.range 64,fractionalCellAmplitude α T χ f k u^p) E:=
    (integrable_finsetSum (μ:=volume.restrict E) _ (fun k (_:k∈Finset.range 64)=>hI k)).const_mul _
  have hF:IntegrableOn (fun u=>‖fractionalAnnularEvolution α T χ f u‖^p) E:=by
    apply hGI.mono' ((fractionalAnnular_measurable α T hT χ hχ.continuous.measurable f).norm.pow_const _).aestronglyMeasurable
    exact ae_of_all _ fun u=>by rw[Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)];exact hPoint u
  have H:=integral_mono hF hGI hPoint
  rw[integral_const_mul,integral_finsetSum _ (fun k _=>hI k),←Fin.sum_univ_eq_sum_range] at H
  have hProj:=mixed_projection_mass_wide f p hp hp3 hf χ hχ hK B hB hχD hBand 6
  have hEnergy:∀k:Fin 64,mixedDyadicMass p f χ 6 k≤K*physicalPMass p f:=by
    intro k
    exact (Finset.single_le_sum (fun k hk=>mixedDyadicMass_nonneg p f χ 6 k) (Finset.mem_range.mpr (show (k:ℕ)<2^6 from k.isLt))).trans hProj.2
  have hV:∀k:Fin 64,(∫x in E,fractionalCellAmplitude α T χ f k x^p)≤
    J k*R^(p/2-p/q)*K*physicalPMass p f:=by
    intro k
    refine (hCell k E hE hVol T hT R hR hTime f (hProj.1 k (show (k:ℕ)<2^6 from k.isLt))).trans ?_
    exact (mul_le_mul_of_nonneg_left (hEnergy k) (by positivity[hJ k])).trans_eq (by ring)
  refine H.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _=>hV k) (by positivity)).trans_eq ?_)
  simp_rw[←Finset.sum_mul]
  ring
end
end R532
