module
public import R532.ActualCFJLZProjectedMeasure

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset Filter
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff

theorem actualPhaseEvolution_continuous (φ:ℝ → ℝ)(h:ℝ → ℂ)(hφ:Measurable φ)(hhM:Measurable h)(hh:Integrable h)
    (m:ℝ → ℂ)(hm:Measurable m){D:ℝ}(hD:0 ≤ D)(hM:∀ξ,‖m ξ‖ ≤ D):
    Continuous (actualPhaseEvolution φ h m):=by
  unfold actualPhaseEvolution
  apply continuous_of_dominated (bound:=fun ξ=>D*‖h ξ‖/(2*Real.pi))
  · intro z
    apply (hm.aestronglyMeasurable).mul
    exact ((physicalPhaseDensity_measurable φ h hφ hhM).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · intro z
    exact ae_of_all _ (fun ξ=>by
      rw [norm_mul,physicalPhaseDensity_norm,mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (hM _) (div_nonneg (norm_nonneg _) (by positivity)))
  · exact (hh.norm.const_mul D).div_const _
  · exact ae_of_all _ (fun ξ=>by unfold physicalPhaseDensity;fun_prop)

theorem actualBroadSet_measurable (φ:ℝ → ℝ)(h:ℝ → ℂ)(hφ:Measurable φ)(hh:Measurable h)(hInt:Integrable h)
    (Q:Set Plane)(hQ:MeasurableSet Q)(K b γ:ℝ)(C:ℕ → ℝ)(hC:∀j,0 ≤ C j):
    MeasurableSet (actualBroadSet φ h Q K b γ C):=by
  have hM (m:ℝ → ℂ)(r:ℝ)(hm:ActualBroadTest K b C m r):Continuous (actualPhaseEvolution φ h m):=by
    apply actualPhaseEvolution_continuous φ h hφ hh hInt m hm.smooth.continuous.measurable (hC 0)
    intro x
    simpa using hm.derivativeSup 0 x
  have hOne:Continuous (actualPhaseEvolution φ h (fun _=>1)):=actualPhaseEvolution_continuous φ h hφ hh hInt _ measurable_const (D:=1) (by norm_num) (by simp)
  let L:=⋂(m:ℝ → ℂ),⋂(r:ℝ),⋂(_h:ActualBroadTest K b C m r),{z|‖actualPhaseEvolution φ h m z‖ ≤ r^γ*‖actualPhaseEvolution φ h (fun _=>1) z‖}
  have hClosed:IsClosed L:=isClosed_iInter (fun m=>isClosed_iInter (fun r=>isClosed_iInter (fun hm=>
    isClosed_le (hM m r hm).norm (continuous_const.mul hOne.norm))))
  have he:actualBroadSet φ h Q K b γ C=Q∩L:=by
    ext z
    simp [actualBroadSet,L]
  rw [he]
  exact hQ.inter hClosed.measurableSet

theorem compact_frequency_integrable (h:ℝ → ℂ)(hLp:MemLp h 2 volume){a:ℝ}(hSup:∀ᵐ ξ∂volume,ξ ∈ Icc (-a) a∨h ξ=0):
    Integrable h:=by
  let E:=Icc (-a) a
  have h₁:MemLp h 2 (volume.restrict E):=hLp.mono_measure Measure.restrict_le_self
  have hInt:IntegrableOn h E volume:=by
    letI:IsFiniteMeasure (volume.restrict E):=⟨by simp [E]⟩
    exact h₁.integrable (by norm_num)
  have hEq:E.indicator h=ᵐ[volume]h:=by
    filter_upwards [hSup] with ξ H
    rcases H with H|H
    · simp [E,H]
    · simp [H]
  have hInt':Integrable (E.indicator h) volume:=(integrable_indicator_iff (show MeasurableSet E from measurableSet_Icc)).2 hInt
  exact hInt'.congr hEq

/-- Literal broad L³ estimate, recast in actual angular-frequency
coordinates. This is the induction hypothesis B(D), not a global
assumption of the final theorem. -/
def ActualBroadBound (a D γ b Cb:ℝ)(Cphase Ctest:ℕ → ℝ)(c:ℝ):Prop:=
  ∀(K:ℝ),2 ≤ K → ∀(o:Plane)(μ:Measure Plane)[IsFiniteMeasure μ],
    (∀x s,1 ≤ s → μ.real (closedSquare x s) ≤ s)  → 
    ∀(φ:ℝ → ℝ)(h:ℝ → ℂ)(hφM:Measurable φ),ActualCFJLZPhaseClass Cphase c φ → 
      Measurable h → MemLp h 2 volume → (∀ᵐ ξ∂volume,ξ ∈ Icc (-a) a∨h ξ=0) → 
      (∫z in actualBroadSet φ h (halfOpenSquare o (K^2)) K b γ Ctest,
        ‖actualPhaseEvolution φ h (fun _=>1) z‖^3 ∂μ)^(2/3:ℝ)  ≤  Cb*K^D*(∫ξ,‖h ξ‖^2)

end R532.CFJLZSelection
