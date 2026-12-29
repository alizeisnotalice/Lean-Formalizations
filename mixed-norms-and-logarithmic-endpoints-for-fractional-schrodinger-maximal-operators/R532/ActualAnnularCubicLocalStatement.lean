module
public import R532.ActualAnnularCubicMaxPartition

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal FourierTransform ContDiff ComplexConjugate
noncomputable section

/-- A fixed uniform smooth cutoff class, containing both the original
cutoff and the fixed rescaled localization cutoff. -/
structure CubicCutoff (D B H:ℝ) where
  χ:ℝ→ℂ
  smooth:ContDiff ℝ ∞ χ
  band:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0
  normBound:∀ξ,‖χ ξ‖≤D
  derivBound:∀ξ∈Icc (-2:ℝ) 2,‖cutoffSquare χ ξ‖≤B∧‖deriv (cutoffSquare χ) ξ‖≤B
  projBound:(cubicProjectionConstant χ).toReal≤H

theorem cubic_cutoff_compact {D B H:ℝ}(Q:CubicCutoff D B H):HasCompactSupport Q.χ:=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun ξ hξ=>by
    by_contra h;exact hξ (Q.band ξ h))

theorem cubic_cutoffSquare_smooth (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ):ContDiff ℝ ∞ (cutoffSquare χ):=
  hχ.mul (Complex.conjCLE.contDiff.comp hχ)

theorem cubic_cutoff_bounds (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)
    (hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0):
    ∃D B H:ℝ,0<D∧0≤B∧0<H∧Nonempty (CubicCutoff D B H)∧
      ∀D'≥D,∀B'≥B,∀H'≥H,∃Q:CubicCutoff D' B' H',Q.χ=χ:=by
  obtain ⟨d,hd⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (-9/8:ℝ) (9/8)) hχ.continuous.continuousOn
  have hSq:=cubic_cutoffSquare_smooth χ hχ
  obtain ⟨b,hb⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (-2:ℝ) 2) hSq.continuous.continuousOn
  obtain ⟨a,ha⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (-2:ℝ) 2)
    (hSq.continuous_deriv (by simp)).continuousOn
  let D:=max 1 d
  let B:=max 0 (max a b)
  let H:=max 1 (cubicProjectionConstant χ).toReal
  have hD:0<D:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB:0≤B:=le_max_left _ _
  have hH:0<H:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have build:∀D'≥D,∀B'≥B,∀H'≥H,∃Q:CubicCutoff D' B' H',Q.χ=χ:=by
    intro D' hD' B' hB' H' hH'
    refine ⟨⟨χ,hχ,hBand,?_,?_,(le_max_right _ _).trans hH'⟩,rfl⟩
    · intro ξ
      by_cases hx:ξ∈Icc (-9/8:ℝ) (9/8)
      · exact (hd ξ hx).trans ((le_max_right _ _).trans hD')
      · rw[hBand ξ hx,norm_zero]
        exact hD.le.trans hD'
    · intro ξ hx
      exact ⟨(hb ξ hx).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hB')),
        (ha ξ hx).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hB'))⟩
  obtain ⟨Q,hQ⟩:=build D le_rfl B le_rfl H le_rfl
  exact ⟨D,B,H,hD,hB,hH,⟨Q⟩,build⟩

def CubicLocalBound (C:ℕ→ℝ)(c W Q D B H ε A M:ℝ):Prop:=
  ∀E:Set ℝ,MeasurableSet E→volume E≠⊤→volume.real E≤M→
    ∀G:AnnularGraph E,G.W≤W→∀φ:ℝ→ℝ,ActualCFJLZPhaseClass C c φ→Measurable φ→G.phaseCompatible φ→
    ∀χ:CubicCutoff D B H,∀f:LineL2,MemLp (f:ℝ→ℂ) 3→
    ∀X Y:ℝ,(∀u∈E,|G.X u-X|≤Q*G.R)→
      (∀ᵐy∂volume,y∈actualSpatialWindow Y (Q*G.R)∨f y=0)→
    (∫u in E,‖physicalForward φ G χ.χ f u‖)≤
      A*(volume.real E)^(2/3+ε)*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ)

theorem cubic_local_base (C:ℕ→ℝ)(c W Q D B H ε M:ℝ)(hc:0<c)(hQ:1≤Q)(hD:0<D)
    (hε:0<ε)(hε1:ε<1/20)(hM:1≤M):
    CubicLocalBound C c W Q D B H ε (D*(2*Q)^(1/6:ℝ)*M) M:=by
  intro E hE hVol hm G hW φ hφ hφM hComp χ f hf X Y hX hSupp
  let P:=annularPhaseOfClass C c φ hc hφ
  have hR:0<G.R:=by linarith[G.hR]
  have hQ0:0<Q:=by linarith
  haveI:IsFiniteMeasure (volume.restrict E):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
  have hMeas:Measurable (physicalForward φ G χ.χ f):=
    physicalForward_measurable P G χ.χ f χ.band χ.smooth.continuous.measurable hφM
  have hSup:∀u,‖physicalForward φ G χ.χ f u‖≤D*‖f‖:=
    physicalForward_sup P G χ.χ f χ.band χ.smooth.continuous.measurable hφM D hD.le χ.normBound
  have hI:IntegrableOn (fun u=>‖physicalForward φ G χ.χ f u‖) E:=
    (integrable_const (D*‖f‖)).mono' hMeas.norm.aestronglyMeasurable (ae_of_all _ fun u=>by simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hSup u)
  have hEst:=integral_mono hI (integrable_const (D*‖f‖)) hSup
  rw[integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,←Measure.real] at hEst
  have hL2:=cubic_input_L2_bound f hf Y (Q*G.R) (by positivity) hSupp
  have hL2':‖f‖≤(2*Q)^(1/6:ℝ)*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ):=by
    refine hL2.trans_eq ?_
    rw[show 2*(Q*G.R)=(2*Q)*G.R by ring,Real.mul_rpow (by positivity) hR.le]
  let m:=volume.real E
  have hm0:0≤m:=measureReal_nonneg
  have hMass:m≤M*m^(2/3+ε):=by
    by_cases hz:m=0
    · simp [hz,Real.zero_rpow (show 2/3+ε≠0 by linarith)]
    have hp:0<m:=lt_of_le_of_ne hm0 (Ne.symm hz)
    have hA:0≤1-(2/3+ε):=by linarith
    have Hm:m^(1-(2/3+ε))≤M:=
      (Real.rpow_le_rpow hm0 hm hA).trans (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM (show 1-(2/3+ε)≤1 by linarith))
    calc
      _=m^(1-(2/3+ε))*m^(2/3+ε):=by rw[←Real.rpow_add hp,show 1-(2/3+ε)+(2/3+ε)=1 by ring,Real.rpow_one]
      _≤_:=mul_le_mul_of_nonneg_right Hm (Real.rpow_nonneg hm0 _)
  exact hEst.trans (by
    change m*(D*‖f‖)≤_
    have H1:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL2' hD.le) hm0
    have H2:=mul_le_mul_of_nonneg_right hMass (show 0≤D*((2*Q)^(1/6:ℝ)*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ))
      by positivity[cubicInputMass_nonneg f])
    exact H1.trans (H2.trans_eq (by ring)))

end
end R532
