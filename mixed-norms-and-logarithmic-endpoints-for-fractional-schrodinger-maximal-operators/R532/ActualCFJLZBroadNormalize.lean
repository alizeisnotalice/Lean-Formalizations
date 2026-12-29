module
public import R532.ActualCFJLZBroadAmplitude

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def ActualUnitBroadBound (a D γ b Cb:ℝ)(Cphase Ctest:ℕ→ℝ)(c:ℝ):Prop:=
  ∀(K:ℝ),2≤K→∀(o:Plane)(μ:Measure Plane)[IsFiniteMeasure μ],
    (∀x s,1≤s→μ.real (closedSquare x s)≤s)→
    ∀(φ:ℝ→ℝ)(h:ℝ→ℂ),Measurable φ→ActualCFJLZPhaseClass Cphase c φ→
      Measurable h→MemLp h 2 volume→(∫ξ,‖h ξ‖^2)≤1→(∀ᵐ ξ∂volume,ξ∈Icc (-a) a∨h ξ=0)→
      (∫z in actualBroadSet φ h (halfOpenSquare o (K^2)) K b γ Ctest,
        ‖actualPhaseEvolution φ h (fun _=>1) z‖^3∂μ)^(2/3:ℝ)≤Cb*K^D

theorem unitBroadBound_homogeneous (a D γ b Cb:ℝ)(Cphase Ctest:ℕ→ℝ)(c:ℝ)
    (hCT:∀j,0≤Ctest j)(hCb:0≤Cb)
    (hUnit:ActualUnitBroadBound a D γ b Cb Cphase Ctest c):
    ActualBroadBound a D γ b Cb Cphase Ctest c:=by
  intro K hK o μ _ hMu φ h hφM hφ hh hLp hSupp
  let E:=∫ξ,‖h ξ‖^2
  have hE:0≤E:=integral_nonneg (fun _=>sq_nonneg _)
  let Q:=halfOpenSquare o (K^2)
  let Ω:=actualBroadSet φ h Q K b γ Ctest
  have hΩ:MeasurableSet Ω:=actualBroadSet_measurable φ h hφM hh (compact_frequency_integrable h hLp hSupp)
    Q (halfOpenSquare_measurable _ _) K b γ Ctest hCT
  by_cases hE0:E=0
  · have he:∀ᵐ ξ∂volume,‖h ξ‖^2=0:=(integral_eq_zero_iff_of_nonneg (fun _=>sq_nonneg _)
        (hLp.integrable_norm_pow (by norm_num))).mp hE0
    have hz:∀ᵐ ξ∂volume,h ξ=0:=he.mono (fun x H=>norm_eq_zero.mp (by nlinarith [H]))
    have hevo:∀z,actualPhaseEvolution φ h (fun _=>1) z=0:=fun z=>by
      unfold actualPhaseEvolution
      exact integral_eq_zero_of_ae (hz.mono (fun ξ H=>by simp [physicalPhaseDensity,H]))
    simp [hevo,E,hE0,Real.zero_rpow (by norm_num:(2/3:ℝ)≠0)]
  · let B:=Real.sqrt E
    have hB:0<B:=Real.sqrt_pos.mpr (lt_of_le_of_ne hE (Ne.symm hE0))
    let g:=normalizeFrequency B h
    have hEn: (∫ξ,‖h ξ‖^2)≤B^2:=by rw [Real.sq_sqrt hE]
    have hgLp:=normalizeFrequency_memLp B h hLp
    have hgM:=normalizeFrequency_measurable B h hh
    have hgS:∀ᵐ ξ∂volume,ξ∈Icc (-a) a∨g ξ=0:=hSupp.mono (fun ξ H=>H.imp_right (fun H=>by simp [g,normalizeFrequency,H]))
    let Ω':=actualBroadSet φ g Q K b γ Ctest
    have hΩ':MeasurableSet Ω':=actualBroadSet_measurable φ g hφM hgM (compact_frequency_integrable g hgLp hgS)
      Q (halfOpenSquare_measurable _ _) K b γ Ctest hCT
    have hsub:Ω⊆Ω':=normalizeFrequency_broad hB h φ Q K b γ Ctest
    have hUnit':=(hUnit K hK o μ hMu φ g hφM hφ hgM hgLp (normalizeFrequency_energy hB h hEn) hgS)
    have hI:=actualPhaseEvolution_cube_integrable φ g hφM hgM (compact_frequency_integrable g hgLp hgS) μ
    have hRow:(∫z in Ω,‖actualPhaseEvolution φ g (fun _=>1) z‖^3∂μ)≤∫z in Ω',‖actualPhaseEvolution φ g (fun _=>1) z‖^3∂μ:=
      setIntegral_mono_set hI.integrableOn (ae_of_all _ (fun _=>pow_nonneg (norm_nonneg _) _)) (Eventually.of_forall hsub)
    have hEq:∀z,‖actualPhaseEvolution φ h (fun _=>1) z‖^3=B^3*‖actualPhaseEvolution φ g (fun _=>1) z‖^3:=by
      intro z
      unfold g
      rw [normalizeFrequency_evolution,norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hB.le),mul_pow,←mul_assoc,←mul_pow,mul_inv_cancel₀ hB.ne',one_pow,one_mul]
    have H: (∫z in Ω,‖actualPhaseEvolution φ h (fun _=>1) z‖^3∂μ)^(2/3:ℝ)=
      B^2*(∫z in Ω,‖actualPhaseEvolution φ g (fun _=>1) z‖^3∂μ)^(2/3:ℝ):=by
      simp_rw [hEq,integral_const_mul]
      rw [Real.mul_rpow (pow_nonneg hB.le _) (integral_nonneg (fun _=>pow_nonneg (norm_nonneg _) _)),
        ←Real.rpow_natCast_mul hB.le]
      norm_num
    change (∫z in Ω,‖actualPhaseEvolution φ h (fun _=>1) z‖^3∂μ)^(2/3:ℝ)≤_
    rw [H]
    have hPow:=Real.rpow_le_rpow (integral_nonneg (fun _=>pow_nonneg (norm_nonneg _) _)) hRow (by norm_num:(0:ℝ)≤2/3)
    have H' := mul_le_mul_of_nonneg_left (hPow.trans hUnit') (sq_nonneg B)
    rw [Real.sq_sqrt hE] at H'
    rw [show B^2=E from Real.sq_sqrt hE]
    change _≤Cb*K^D*E
    simpa [mul_comm E] using H'

theorem actual_unit_broad_base (a γ b:ℝ)(ha:a<5/4)(Cphase Ctest:ℕ→ℝ)(c:ℝ)
    (hCT:∀j,0≤Ctest j):ActualUnitBroadBound a 2 γ b 1 Cphase Ctest c:=by
  intro K hK o μ _ hMu φ h hφM hφ hh hLp hEn hSupp
  let Ω:=actualBroadSet φ h (halfOpenSquare o (K^2)) K b γ Ctest
  have hΩ:MeasurableSet Ω:=actualBroadSet_measurable φ h hφM hh (compact_frequency_integrable h hLp hSupp)
    _ (halfOpenSquare_measurable o (K^2)) K b γ Ctest hCT
  have hI:=actualPhaseEvolution_cube_integrable φ h hφM hh (compact_frequency_integrable h hLp hSupp) μ
  have hAmp:=actualPhaseEvolution_unit_bound φ h hφM hh hLp hEn a ha hSupp
  have hMass:=closedSquare_measure_bound μ hMu Ω o K (by linarith) (fun _ hz=>hz.1)
  have H: (∫z in Ω,‖actualPhaseEvolution φ h (fun _=>1) z‖^3∂μ)≤K^2:=by
    calc
      _≤∫z in Ω,(1:ℝ) ∂μ:=integral_mono hI.integrableOn (integrable_const _) (fun z=>by simpa using pow_le_pow_left₀ (norm_nonneg _) (hAmp z) 3)
      _=μ.real Ω:=by simp [Measure.real]
      _≤_:=hMass
  have hP:=Real.rpow_le_rpow (integral_nonneg (fun _=>pow_nonneg (norm_nonneg _) _)) H (by norm_num:(0:ℝ)≤2/3)
  rw [←Real.rpow_natCast_mul (show 0≤K by linarith)] at hP
  simp only [one_mul]
  exact hP.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))

end R532.CFJLZSelection
