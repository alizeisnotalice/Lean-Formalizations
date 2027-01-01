module
public import R604.ActualSmoothAllRadii
public import R604.ActualWallEndpointCarrier

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped Classical ENNReal Topology InnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

theorem alternativePhysicalSum_continuous {n s d K q:ℕ}
    (I:Fin K→Fin s→Finset (Fin d))(J:Fin d→Fin K)(B:ℝ)(hB:1≤B)(w:Fin d→Ambient n)
    (c:(Fin q→ℝ)→Fin d→ℝ)(hc:Continuous c)(f:AmbientPacket n)(x:Ambient n):
    Continuous (fun r=>alternativePhysicalSum I J B hB w (c r) f x):=by
  unfold alternativePhysicalSum
  apply continuous_finsetSum
  intro S hS
  apply continuous_const.mul
  apply continuous_of_dominated
    (bound:=fun t:Ambient d=>‖substitutionKernel (alternativeTermList I S) B hB t‖*SchwartzMap.seminorm ℝ 0 0 f)
  · intro r
    exact (show Continuous (fun t:Ambient d=>substitutionKernel (alternativeTermList I S) B hB t*
      f (x-formalLinear (fun j=>alternativeTermCoeff J S (c r) j • w j) t)) by fun_prop).aestronglyMeasurable
  · intro r
    filter_upwards [] with t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ f _) (norm_nonneg _)
  · exact (substitutionKernel (alternativeTermList I S) B hB).integrable.norm.mul_const _
  · filter_upwards [] with t
    have hC:∀j,Continuous (fun r=>alternativeTermCoeff J S (c r) j):=by
      intro j
      by_cases hj:J j∈S
      · simpa [alternativeTermCoeff,hj,Function.comp_def] using (continuous_apply j).comp hc
      · simpa [alternativeTermCoeff,hj] using (continuous_const : Continuous (fun _:(Fin q→ℝ)=>(0:ℝ)))
    simp only [formalLinear_apply]
    fun_prop

theorem actual_alternative_continuous_rep (n s d K q:ℕ)
    (I:Fin K→Fin s→Finset (Fin d))(J:Fin d→Fin K)(B:ℝ)(hB:1≤B)(w:Fin d→Ambient (n+1))
    (c:(Fin q→ℝ)→Fin d→ℝ)(hc:Continuous c)(f:AmbientL2 (n+1)):
    ∃R:(Fin q→ℝ)→Ambient (n+1)→ℂ,
      (∀r,(actualBoundedMultiplier (actualAlternativeOperator I J B hB w (c r)) f:Ambient (n+1)→ℂ)=ᵐ[volume]R r)∧
      ∀ᵐx:Ambient (n+1)∂volume,Continuous (fun r=>R r x):=by
  obtain ⟨N,C,hC,H⟩:=alternativePhysicalSum_majorant (n+1) s d K
  let A:=fun r=>actualBoundedMultiplierCLM (actualAlternativeOperator I J B hB w (c r))
  let U:=fun r p x=>alternativePhysicalSum I J B hB w (c r) p x
  apply actual_uniform_group_continuous_family ({()}:Finset Unit) (fun _=>w) A U (ENNReal.ofReal (C*B^N)) ENNReal.ofReal_ne_top
  · intro r p
    exact actualAlternativeOperator_physical _ _ _ _ _ _ _
  · intro r p p' x
    exact alternativePhysicalSum_sub _ _ _ _ _ _ _ _ _
  · intro r p x
    exact H I J B hB w (c r) p x
  · exact fun p x=>alternativePhysicalSum_continuous I J B hB w c hc p x

theorem curveComparisonCoeffs_continuous {n s m:ℕ}{a c:ℝ}(D:Fin s→FiberChainData n a c)(u v t:ℝ):
    Continuous (fun r:Fin s→ℝ=>curveComparisonCoeffs (m:=m) D u v t r):=by
  apply continuous_pi
  intro j
  unfold curveComparisonCoeffs
  dsimp
  split
  · fun_prop
  · exact continuous_const

/-- The actual endpoint comparison operator has a continuous-in-radius
representative, so arbitrary allowed radius subsets are retained by
one common AE identity, not replaced by rationally allowed radii. -/
theorem actual_wall_curve_comparison_continuous {n s m:ℕ}{a c:ℝ}(D:Fin s→FiberChainData (n+1) a c)
    (u v t:ℝ)(f:AmbientL2 (n+1)):
    ∃R:(Fin s→ℝ)→Ambient (n+1)→ℂ,
      (∀r,(actualBoundedMultiplier (curveComparisonSymbol (m:=m) D u v t r) f:Ambient (n+1)→ℂ)=ᵐ[volume]R r)∧
      ∀ᵐx:Ambient (n+1)∂volume,Continuous (fun r=>R r x):=
  actual_alternative_continuous_rep n s (curveFlatCount s m) (curvePatternCount s m) s _ _ _ _ _
    _ (curveComparisonCoeffs_continuous D u v t) f

end
end R604
