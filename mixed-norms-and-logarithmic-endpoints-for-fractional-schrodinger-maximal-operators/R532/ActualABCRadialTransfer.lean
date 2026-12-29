module
public import R532.ActualABCSlopeGeometry

@[expose] public section
namespace R532.OS29
open Set Finset MeasureTheory Metric
open scoped Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1800000

/-- Integrate true thin sections. Outside the actual positive support
the section is empty, not an assumed pointwise tube bound. -/
theorem abcBand_mass_of_thin {d K s:ℝ}(hd:0<d)(X Y:Finset ℤ)(hX:X.Nonempty)(hY:Y.Nonempty)
    (G:Set (ℂ × ℂ))(hG:MeasurableSet G)(hSub:G⊆abcPosRect×ˢabcNegRect)
    (hK:0≤K)(hThin:oswPhysicalThin (abcNegLaw d X Y) G K s)(u r:ℝ)(hr:0<r):
    ((abcPosLaw d X Y).prod (abcNegLaw d X Y)).real (abcBand G u r)≤K*(2*r)^s:=by
  let μ:=abcPosLaw d X Y
  let ν:=abcNegLaw d X Y
  letI : IsProbabilityMeasure μ:=abcPosLaw_probability hd X Y hX hY
  letI : IsProbabilityMeasure ν:=abcNegLaw_probability hd X Y hX hY
  have hBound:∀x:ℂ,ν ((Prod.mk x)⁻¹'abcBand G u r)≤ENNReal.ofReal (K*(2*r)^s):=by
    intro x
    by_cases hx:x∈abcPosRect
    · have hne:((⟨u,1⟩:ℂ))≠0:=by intro he;have hi:=congrArg Complex.im he;norm_num at hi
      have hxTube:x∈oswPhysicalTube x (⟨u,1⟩:ℂ) (2*r):=by
        refine ⟨0,?_⟩;simp;linarith
      exact (measure_mono (abcBand_section_tube G u r x)).trans
        (hThin x (abcPosRect_box hx) x (⟨u,1⟩:ℂ) hne _ (by positivity) hxTube)
    · have hEmpty:(Prod.mk x)⁻¹'abcBand G u r=∅:=by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact hx (hSub hy.1).1
      rw [hEmpty,measure_empty]
      positivity
  have hMass:μ.prod ν (abcBand G u r)≤ENNReal.ofReal (K*(2*r)^s):=by
    rw [Measure.prod_apply (abcBand_measurable hG u r)]
    exact (lintegral_mono hBound).trans_eq (by simp [measure_univ])
  have H:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass
  rw [ENNReal.toReal_ofReal (by positivity)] at H
  exact H

/-- Every retained high-probability component whose *center* slope
lies in an r-window contributes at least its G-mass to the real band.
The complement of its literal cell rectangle has zero mass. -/
theorem abcPairCell_band_mass {d r u:ℝ}(hd:0<d)(hdr:d≤r)(hr1:r≤1)
    (X Y:Finset ℤ)(hX:∀x∈X,d*(x:ℝ)∈Icc (0:ℝ) 1)
    (hY:∀y∈Y,d*(y:ℝ)∈Icc (1:ℝ) 2)
    (q:ABCQuad)(hq:q∈(Y×ˢY)×ˢ(X×ˢX))
    (hSlope:|abcQuadSlope d q-u|≤r)(G:Set (ℂ × ℂ)):
    (abcPairCell d q).real G≤(abcPairCell d q).real (abcBand G u r):=by
  let μ:=abcPairCell d q
  letI : IsProbabilityMeasure μ:=abcPairCell_probability hd q
  have hfull:μ (abcPairRect d q)=1:=abcPairCell_full hd q
  have hnull:μ (abcPairRect d q)ᶜ=0:=by
    rw [measure_compl (abcPairRect_measurable d q) (measure_ne_top _ _),measure_univ,hfull,tsub_self]
  have hae:∀ᵐ x ∂μ,x∈abcPairRect d q:=by exact ae_iff.mpr hnull
  have he:μ (G∩abcPairRect d q)=μ G:=by rw [Set.inter_comm];exact Measure.measure_inter_eq_of_ae hae
  have hSub:G∩abcPairRect d q⊆abcBand G u r:=by
    intro p hp
    exact ⟨hp.1,abcPairRect_band hd hdr hr1 X Y hX hY q hq hSlope p hp.2⟩
  exact ENNReal.toReal_mono (measure_ne_top _ _) (he ▸ measure_mono hSub)

end
end R532.OS29
