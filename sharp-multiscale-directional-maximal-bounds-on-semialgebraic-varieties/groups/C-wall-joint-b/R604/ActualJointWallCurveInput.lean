module
public import R604.ActualWallSquareReceiver
public import R604.ActualJointWallComparison

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Classical Topology ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

/-- Exact input partition on all allowable real radii for actual
prepared-chain labels off a polynomial wall. Global and local
comparison vectors are the same endpoint groups. Cell projection
bad sets contain the fiber zero-frequency sets, not just a generic
per-radius exceptional set. -/
theorem actual_joint_wall_curve_input_partition (n s m:ℕ)(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ):
    ∃C:ℝ≥0∞,C≠⊤∧∀{α β:Type*}(E:Finset α)(I:Finset β)(κ:α→β)(hκ:∀z∈E,κ z∈I)
      (U:α→Set (Fin s→ℝ))(a c u v t:α→ℝ)
      (D:∀z,Fin s→FiberChainData (n+1) (a z) (c z))
      (hac:∀z,a z<c z)(hm:∀z i,(D z i).b<m)(huv:∀z∈E,u z<v z)
      (ht:∀z∈E,t z∈Icc (u z) (v z))
      (Γ:β→Set (Ambient (n+1)))(hΓ:∀i,MeasurableSet (Γ i))
      (hBad:∀z∈E,curveBadSet (D z) (u z) (v z)⊆Γ (κ z))(f:AmbientL2 (n+1)),
      let g:=fun i=>actualFrequencyProjection (n+1) (Γ i) (hΓ i) f
      let w:=fun z=>curveComparisonVectors (m:=m) (D z) (u z) (v z)
      let original:=fun z i=>chainExtended (D z i) 0 (t z)
      ∃A P:α→(Fin s→ℝ)→Ambient (n+1)→ℂ,
        (∀z r,(actualBoundedMultiplier (actualJointPsiSymbol Ψ (original z) r) f:Ambient (n+1)→ℂ)=ᵐ[volume]A z r)∧
        (∀z r,(actualBoundedMultiplier (actualJointPsiSymbol Ψ (original z) r) (g (κ z)):Ambient (n+1)→ℂ)=ᵐ[volume]P z r)∧
        (∀ᵐx:Ambient (n+1)∂volume,∀z∈E,Continuous (fun r=>A z r x)∧Continuous (fun r=>P z r x))∧
        ennL2Size volume (allowedRadiusMax E U A)≤
          C*ennL2Size volume (groupMaximal E w f)+
          (∑i∈I,(ennL2Size volume (allowedRadiusMax (wallCellLabels E κ i) U P)+
            C*ennL2Size volume (groupMaximal (wallCellLabels E κ i) w (g i)))^2)^(1/2:ℝ):=by
  obtain ⟨N,C,hC,HC⟩:=actual_jointPsiAlternative_upper n s (curveFlatCount s m) (curvePatternCount s m) Ψ
  refine ⟨ENNReal.ofReal C,ENNReal.ofReal_ne_top,?_⟩
  intro α β E I κ hκ U a c u v t D hac hm huv ht Γ hΓ hBad f
  let g:=fun i=>actualFrequencyProjection (n+1) (Γ i) (hΓ i) f
  let w:=fun z=>curveComparisonVectors (m:=m) (D z) (u z) (v z)
  let original:=fun z i=>chainExtended (D z i) 0 (t z)
  choose A hA hAC using fun z:α=>actual_jointPsi_radius_continuous_rep Ψ (original z) f
  choose P hP hPC using fun z:α=>actual_jointPsi_radius_continuous_rep Ψ (original z) (g (κ z))
  choose L hL hLC using fun z:α=>actual_jointWall_comparison_continuous (m:=m) Ψ (D z) (u z) (v z) (t z) f
  choose Q hQ hQC using fun z:α=>actual_jointWall_comparison_continuous (m:=m) Ψ (D z) (u z) (v z) (t z) (g (κ z))
  refine ⟨A,P,hA,hP,?_ ,?_⟩
  · exact (ae_ball_iff E.finite_toSet.countable).mpr (fun z hz=>(hAC z).and (hPC z))
  have hAme:∀z r,AEMeasurable (A z r) volume:=fun z r=>
    (Lp.stronglyMeasurable _).aemeasurable.congr (hA z r)
  have hPme:∀z r,AEMeasurable (P z r) volume:=fun z r=>
    (Lp.stronglyMeasurable _).aemeasurable.congr (hP z r)
  have hContA:∀ᵐx:Ambient (n+1)∂volume,∀z∈E,Continuous (fun r=>A z r x):=
    (ae_ball_iff E.finite_toSet.countable).mpr (fun z _=>hAC z)
  have hContP:∀i,∀ᵐx:Ambient (n+1)∂volume,∀z∈wallCellLabels E κ i,Continuous (fun r=>P z r x):=
    fun i=>(ae_ball_iff (wallCellLabels E κ i).finite_toSet.countable).mpr (fun z _=>hPC z)
  have hId:∀ᵐx:Ambient (n+1)∂volume,∀z∈E,∀r,A z r x=L z r x+P z r x-Q z r x:=by
    apply (ae_ball_iff E.finite_toSet.countable).mpr
    intro z hz
    exact actual_continuous_radius_identity
      (fun r=>actualBoundedMultiplier (actualJointPsiSymbol Ψ (original z) r) f)
      (fun r=>actualBoundedMultiplier (jointWallComparisonSymbol (m:=m) Ψ (D z) (u z) (v z) (t z) r) f)
      (fun r=>actualBoundedMultiplier (actualJointPsiSymbol Ψ (original z) r) (g (κ z)))
      (fun r=>actualBoundedMultiplier (jointWallComparisonSymbol (m:=m) Ψ (D z) (u z) (v z) (t z) r) (g (κ z)))
      (A z) (L z) (P z) (Q z) (hA z) (hL z) (hP z) (hQ z)
      (hAC z) (hLC z) (hPC z) (hQC z)
      (fun r=>jointWallComparison_good_larger_projection Ψ hΨ (D z) (hac z) (hm z) (huv z hz) (ht z hz)
        (Γ (κ z)) (hΓ (κ z)) (hBad z hz) r f)
  have hLUp:∀ᵐx:Ambient (n+1)∂volume,∀z∈E,∀r,ENNReal.ofReal ‖L z r x‖≤
      ENNReal.ofReal C*groupMaximal ({()}:Finset Unit) (fun _=>w z) f x:=by
    apply (ae_ball_iff E.finite_toSet.countable).mpr
    intro z hz
    apply actual_continuous_radius_majorant _ (L z) (hL z) (hLC z)
    intro r
    simpa [jointWallComparisonSymbol,w] using HC (curveComparisonI s m) (curveComparisonJ s m) 1 le_rfl
      (w z) (curveComparisonCoeffs (m:=m) (D z) (u z) (v z) (t z) r) f
  have hQUp:∀ᵐx:Ambient (n+1)∂volume,∀z∈E,∀r,ENNReal.ofReal ‖Q z r x‖≤
      ENNReal.ofReal C*groupMaximal ({()}:Finset Unit) (fun _=>w z) (g (κ z)) x:=by
    apply (ae_ball_iff E.finite_toSet.countable).mpr
    intro z hz
    apply actual_continuous_radius_majorant _ (Q z) (hQ z) (hQC z)
    intro r
    simpa [jointWallComparisonSymbol,w] using HC (curveComparisonI s m) (curveComparisonJ s m) 1 le_rfl
      (w z) (curveComparisonCoeffs (m:=m) (D z) (u z) (v z) (t z) r) (g (κ z))
  exact actual_wall_square_receiver E I κ hκ U w f g (ENNReal.ofReal C) A P L Q
    (allowedRadiusMax_aemeasurable E U A hAme hContA)
    (fun i=>allowedRadiusMax_aemeasurable _ U P hPme (hContP i))
    (hId.mono (fun x h z hz r _=>h z hz r)) (hLUp.mono (fun x h z hz r _=>h z hz r)) (hQUp.mono (fun x h z hz r _=>h z hz r))

end
end R604
