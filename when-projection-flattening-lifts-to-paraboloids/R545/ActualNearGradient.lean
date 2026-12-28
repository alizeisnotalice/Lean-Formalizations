module
public import R545.ActualUniformNormalizedGraph
public import R545.ActualLocalizedPacket
public import R545.ActualLargeGradient

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 8000000

/-- Genuine common even-moment bound after the physical transported
localized packets, with no support bound and no packet-count loss. -/
theorem actual_nearGradient_moment {d k:ℕ}(hd:0 < d) (hk:2 ≤ k)
    (μ:Measure (EVec d))[IsProbabilityMeasure μ]
    {c r₀:ℝ}(hc:1 ≤ c) (hr₀:0 < r₀) (φ:ℝ → ℝ) (hφ:ancModulus φ) (hANC:supportedEuclideanANC μ c r₀ φ)
    (g:EVec d → ℝ) (hg:ContDiff ℝ k g)
    {B m:ℝ}(hB:0 ≤ B) (hm:0 < m)
    (hDer:∀j:ℕ,2 ≤ j → j ≤ k → ∀x,‖iteratedFDeriv ℝ j g x‖≤B)
    (hTop:UniformContinuous (iteratedFDeriv ℝ k g)) (hJet:uniformGraphJet (k:=k) g hd m)
    {η:ℝ}(hη:0<η):
    ∃p:ℕ,2 ≤ p∧Even p∧∃Q≥0,∀L≥1,∀R≥1,
      ballFourierMoment ((μ.restrict {x|‖fderiv ℝ g x‖≤L}).map (graphMap g)) p R≤
        Q*L^η*R^η:=by
  let c':=2*c+3
  let r':=min (r₀/2) (1/(2*c+1))
  let φ':=foldedLocalModulus d (2*c+1) (r₀/2) (fun t=>φ (t/2))
  have hr':0 < r':=lt_min (by positivity) (one_div_pos.mpr (by linarith))
  have hφ':ancModulus φ':=foldedLocalModulus_small _ _ _ _ (ancModulus_half hφ)
  obtain ⟨p,hp,hEven,Q,hQ,hMoment⟩:=actual_uniform_normalizedGraph_moment hd hk g hg hB hm hDer hTop hJet
    c' r' φ' hr' hφ' hη
  have ⟨h,hh⟩:=hEven
  have hp2:2 ≤ p:=by omega
  have hpEq:p=2*h:=by omega
  let W:ℝ:=∑'j:Fin d → ℤ,(packetWeight μ j).toReal
  have hw:Summable (fun j:Fin d → ℤ=>(packetWeight μ j).toReal):=
    ENNReal.summable_toReal (packetWeight_sum_fin hd μ).ne
  have hW:0 ≤ W:=tsum_nonneg fun _=>ENNReal.toReal_nonneg
  let K:ℝ:=3+B*Real.sqrt d
  have hK:1 ≤ K:=by dsimp[K];nlinarith [mul_nonneg hB (Real.sqrt_nonneg d)]
  let Q':ℝ:=W^p*((2:ℝ)^(d+1)*Q*(4*K)^η)
  refine ⟨p,hp2,hEven,Q',by dsimp[Q'];positivity,fun L hL R hR=>?_⟩
  let A:Set (EVec d):={x|‖fderiv ℝ g x‖≤L}
  have hC:Continuous (fderiv ℝ g):=hg.continuous_fderiv (by exact_mod_cast (show k≠0 by omega))
  have hA:MeasurableSet A:=measurableSet_le hC.norm.measurable measurable_const
  have hRp:0 < R:=lt_of_lt_of_le zero_lt_one hR
  let ω:=positiveFrequency (d+1) R
  letI:IsFiniteMeasure ω:=positiveFrequency_finite hRp
  let ν(j:Fin d → ℤ):Measure (EVec (d+1)):=packetNormalized μ g A j
  letI (j:Fin d → ℤ):IsFiniteMeasure (ν j):=packetNormalized_finite μ g A j
  have hDom(j:Fin d → ℤ):ν j ≤ affineMeasure
      ((foldNormalizedLaw μ (latticeVector j)).map (normalizedGraph g (latticeVector j)))
      (graphAppend (latticeVector j) (g (latticeVector j))) (graphShear (fderiv ℝ g (latticeVector j))):=
    actual_packet_affine_domination μ g (hg.of_le (by exact_mod_cast (show 1 ≤ k by omega))) A hA j
  have hMass(j:Fin d → ℤ):ν j univ ≤ 1:=by
    have hh:=hDom j univ
    unfold affineMeasure at hh
    rw[Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,
      Measure.map_apply (normalizedGraph_contDiff g hg (latticeVector j)).continuous.measurable MeasurableSet.univ,preimage_univ] at hh
    letI:=foldNormalizedLaw_probability μ (latticeVector j)
    exact hh.trans_eq measure_univ
  have hNu(j:Fin d → ℤ):(∫ξ,‖fourierMeasure (ν j) ξ‖^p∂ω)≤
      ((2:ℝ)^(d+1)*Q*(4*K)^η)*L^η*R^η:=by
    by_cases hJ:(A∩latticeCube j).Nonempty
    · obtain ⟨x,hx⟩:=hJ
      let z:=latticeVector j
      let τ:=foldNormalizedLaw μ z
      letI:IsProbabilityMeasure τ:=foldNormalizedLaw_probability μ z
      let S:=τ.map (normalizedGraph g z)
      letI:IsFiniteMeasure S:=inferInstance
      have hτ:=foldNormalizedLaw_supported μ z
      have hτANC:=actual_foldNormalized_ANC μ hc φ hANC z
      have hMom:=hMoment z τ hτ hτANC
      have hGrad:‖fderiv ℝ g z‖≤L+B*Real.sqrt d:=by
        have hg2:ContDiff ℝ 2 g:=hg.of_le (by exact_mod_cast hk)
        have hDiff:=actual_global_gradient_lipschitz g hg2 hB (hDer 2 (by norm_num) hk) x z
        rw[dist_comm z x] at hDiff
        have hdiff:=hDiff.trans (mul_le_mul_of_nonneg_left (latticeCube_dist_le j hx.2) hB)
        have htri:=norm_add_le (fderiv ℝ g z-fderiv ℝ g x) (fderiv ℝ g x)
        rw[sub_add_cancel] at htri
        exact htri.trans (by linarith [show ‖fderiv ℝ g x‖≤L from hx.1])
      have hShear:‖graphShear (fderiv ℝ g z)‖≤K*L:=by
        refine (graphShear_norm _).trans ?_
        dsimp[K]
        nlinarith [mul_nonneg (sub_nonneg.mpr hL) (mul_nonneg hB (Real.sqrt_nonneg d))]
      let v:=graphAppend z (g z)
      let A₁:=graphShear (fderiv ℝ g z)
      have hIt:(∫ξ,‖fourierMeasure (ν j) ξ‖^(2*h)∂ω)≤
          ∫ξ,‖fourierMeasure (affineMeasure S v A₁) ξ‖^(2*h)∂ω:=
        positiveFourierMoment_mono hRp _ _ (hDom j) h
      rw[hpEq]
      refine hIt.trans ?_
      have hh:=actual_group_affine_bound S v A₁ (u:=1) (C:=K*L) (c:=1) (D:=0)
        zero_lt_one (by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hL)]) zero_lt_one
        (by rw[graphShear_det];norm_num) hShear hη.le hQ hR h
        (fun R hR=>hpEq ▸ hMom R hR)
      refine hh.trans_eq ?_
      rw[show 4*(K*L)=4*K*L by ring,Real.mul_rpow (by positivity) (by positivity)]
      simp only[inv_one,one_mul,neg_zero,Real.one_rpow,mul_one]
      ring
    · rw[Set.not_nonempty_iff_eq_empty] at hJ
      have hz:ν j=0:=by unfold ν packetNormalized packetPhysical;rw[hJ,Measure.restrict_empty,Measure.map_zero,smul_zero]
      rw[hz];simp[fourierMeasure,charFun_zero_measure,zero_pow (by omega:p≠0)]
      positivity
  have hSum:=actual_countable_grouped_sum_moment ω (fun j:Fin d → ℤ=>(packetWeight μ j).toReal) ν
    (fun _=>ENNReal.toReal_nonneg) hw hMass (by omega:0 < p) (by positivity)
    (show (∑'j:Fin d → ℤ,(packetWeight μ j).toReal)≤W from le_rfl) hNu
  rw[←packetNormalized_sum μ g (hg.of_le (by exact_mod_cast (show 1 ≤ k by omega))) A hA] at hSum
  refine (positiveFrequency_moment_lower _ _ hRp).trans (hSum.trans_eq ?_)
  dsimp[Q'];ring

end
end R545.Actual
