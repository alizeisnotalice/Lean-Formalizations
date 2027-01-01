module
public import R604.HelperAugmentedPsiAllRadii
public import R604.HelperJointPsiAlternativeSum
public import R604.ActualWallProjectionIdentity
public import R604.ActualWallAlternativeContinuous
@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped Classical ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1500000

theorem actual_jointAlternative_continuous_rep (n s d K q:ℕ)(Ψ:AmbientPacket s)
    (I:Fin K→Fin s→Finset (Fin d))(J:Fin d→Fin K)(B:ℝ)(hB:1≤B)(w:Fin d→Ambient (n+1))
    (c:(Fin q→ℝ)→Fin d→ℝ)(hc:Continuous c)(f:AmbientL2 (n+1)):
    ∃R:(Fin q→ℝ)→Ambient (n+1)→ℂ,
      (∀r,(actualBoundedMultiplier (jointPsiAlternativeOp Ψ I J B hB w (c r)) f:Ambient (n+1)→ℂ)=ᵐ[volume]R r)∧
      ∀ᵐx:Ambient (n+1)∂volume,Continuous (fun r=>R r x):=by
  let F:=alternativeTermFamily K
  let T:=fun S=>jointPsiFormalPacket Ψ (formalSubsetSum (alternativeTermList I S)) B hB
  let a:=fun S:Finset (Fin K)=>-((-1:ℂ)^S.card)
  let v:=fun S r=>alternativeTermCoeff J S (c r)
  choose R hR hRC using fun S:Finset (Fin K)=>actual_jointPsi_radius_continuous_rep (T S) w f
  refine ⟨fun r x=>∑S∈F,a S*R S (v S r) x,?_,?_⟩
  · intro r
    have HE:∀S,(actualBoundedMultiplier (jointPsiAlternativeTerm Ψ I J S B hB w (c r)) f)=
      actualBoundedMultiplier (actualJointPsiSymbol (T S) w (v S r)) f:=by
      intro S
      apply actualBoundedMultiplier_symbol_congr
      intro ξ
      exact (actualJointPsiSymbol_as_formal (T S) w (v S r) ξ).symm
    have H:=boundedSymbolSum_actual F a (fun S=>jointPsiAlternativeTerm Ψ I J S B hB w (c r)) f
    change actualBoundedMultiplier (jointPsiAlternativeOp Ψ I J B hB w (c r)) f= _ at H
    rw [H]
    filter_upwards [ambientLp_coe_sum_smul F a (fun S=>actualBoundedMultiplier (jointPsiAlternativeTerm Ψ I J S B hB w (c r)) f),
      (ae_ball_iff F.finite_toSet.countable).mpr (fun S _=>hR S (v S r))] with x hx hAll
    rw [hx]
    apply Finset.sum_congr rfl
    intro S hS
    rw [HE S,hAll S hS]
  · filter_upwards [(ae_ball_iff F.finite_toSet.countable).mpr (fun S _=>hRC S)] with x hx
    apply continuous_finsetSum
    intro S hS
    apply continuous_const.mul
    apply (hx S hS).comp
    apply continuous_pi
    intro j
    by_cases hj:J j∈S
    · simpa [v,alternativeTermCoeff,hj,Function.comp_def] using (continuous_apply j).comp hc
    · simpa [v,alternativeTermCoeff,hj] using (continuous_const : Continuous (fun _:(Fin q→ℝ)=>(0:ℝ)))

def jointWallComparisonSymbol {n s m:ℕ}{a c:ℝ}(Ψ:AmbientPacket s)(D:Fin s→FiberChainData n a c)
    (u v t:ℝ)(r:Fin s→ℝ):BoundedFrequencySymbol n:=
  jointPsiAlternativeOp Ψ (curveComparisonI s m) (curveComparisonJ s m) 1 le_rfl
    (curveComparisonVectors D u v) (curveComparisonCoeffs D u v t r)

theorem jointWallComparison_good_larger_projection {n s m:ℕ}{a c:ℝ}(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)
    (D:Fin s→FiberChainData n a c)(hac:a<c)(hm:∀i,(D i).b<m){u v t:ℝ}(huv:u<v)(ht:t∈Icc u v)
    (Γ:Set (Ambient n))(hΓ:MeasurableSet Γ)(hBad:curveBadSet D u v⊆Γ)
    (r:Fin s→ℝ)(f:AmbientL2 n):
    let A:=actualBoundedMultiplier (actualJointPsiSymbol Ψ (fun i=>chainExtended (D i) 0 t) r)
    let L:=actualBoundedMultiplier (jointWallComparisonSymbol (m:=m) Ψ D u v t r)
    A f=L f+A (actualFrequencyProjection n Γ hΓ f)-L (actualFrequencyProjection n Γ hΓ f):=by
  apply actual_multiplier_good_identity
  filter_upwards [] with ξ
  intro hξ
  symm
  apply jointPsiAlternativeOp_good Ψ hΨ (curveComparisonI s m) (curveComparisonJ s m) 1 le_rfl
      (curveComparisonVectors D u v) (curveComparisonCoeffs D u v t r) (fun i=>chainExtended (D i) 0 t) r ξ
      (curveComparison_part s m) (curveComparison_expansion D hac hm u v t r)
  obtain ⟨σ,hσ⟩:=curveComparison_good D hac hm huv ht r ξ (fun h=>hξ (hBad h))
  exact ⟨σ,fun j hj=>by simpa using hσ j hj⟩

theorem actual_jointWall_comparison_continuous {n s m:ℕ}{a c:ℝ}(Ψ:AmbientPacket s)(D:Fin s→FiberChainData (n+1) a c)
    (u v t:ℝ)(f:AmbientL2 (n+1)):
    ∃R:(Fin s→ℝ)→Ambient (n+1)→ℂ,
      (∀r,(actualBoundedMultiplier (jointWallComparisonSymbol (m:=m) Ψ D u v t r) f:Ambient (n+1)→ℂ)=ᵐ[volume]R r)∧
      ∀ᵐx:Ambient (n+1)∂volume,Continuous (fun r=>R r x):=
  actual_jointAlternative_continuous_rep n s (curveFlatCount s m) (curvePatternCount s m) s Ψ _ _ _ _ _
    _ (curveComparisonCoeffs_continuous D u v t) f
end
end R604
