module
public import R604.ActualCurveGroupOverlap

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

def curveDirections {n s:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c) (t:ℝ) (i:Fin s):Ambient n:=
  chainExtended (D i) 0 t

/-- Actual uniform comparison on one prepared fiber interval.
The projection-free input hypothesis is exactly the manuscript's
u_I=(1-P_I)g, not a sharp upper bound assumption. -/
theorem actual_curve_local_comparison (n s m:ℕ):
    ∃C:ℝ≥0∞,C≠⊤∧∀{a c:ℝ}(D:Fin s→FiberChainData (n+1) a c) (hac:a<c)
      (hm:∀i,(D i).b<m) {u v:ℝ} (huv:u≤v) (E:Finset ℝ)
      (hE:∀t∈E,t∈Icc u v) (f:AmbientL2 (n+1)),
      actualFrequencyProjection (n+1) (curveBadSet D u v) (curveBadSet_measurable D hac u v) f=0→
      (∫⁻x,(smoothGroupMaxRat E (curveDirections D) f x)^2∂volume)≤C*ENNReal.ofReal ‖f‖^2:=by
  let d:=curveFlatCount s m
  let K:=curvePatternCount s m
  obtain ⟨N,C,hC,H⟩:=actualAlternative_L2_upper n s d K
  obtain ⟨B,hB,HB⟩:=actualSmoothGroup_L2_upper n s
  let C0:ℝ≥0∞:=ENNReal.ofReal C^2*24^d
  let C1:ℝ≥0∞:=B^2*24^s
  refine ⟨C0+C1,by dsimp [C0,C1];finiteness,fun D hac hm u v huv E hE f hP=>?_⟩
  by_cases h:u=v
  · subst v
    have hA:∀ᵐx:Ambient (n+1)∂volume,∀t∈E,∀r:Fin s→ℚ,
      ENNReal.ofReal ‖actualBoundedMultiplier (actualSmoothGroupSymbol (curveDirections D t) (fun i=>(r i:ℝ))) f x‖≤
        B*groupMaximal ({()}:Finset Unit) (fun _=>curveDirections D u) f x:=by
      apply (ae_ball_iff E.finite_toSet.countable).mpr
      intro t ht
      have ht':t=u:=by have h:=hE t ht;linarith [h.1,h.2]
      subst t
      exact ae_all_iff.mpr (fun r=>HB _ (fun i=>(r i:ℝ)) f)
    have hMax:∀ᵐx:Ambient (n+1)∂volume,smoothGroupMaxRat E (curveDirections D) f x≤
      B*groupMaximal ({()}:Finset Unit) (fun _=>curveDirections D u) f x:=by
      filter_upwards [hA] with x hx
      unfold smoothGroupMaxRat
      exact iSup_le (fun t=>iSup_le (fun ht=>iSup_le (fun r=>iSup_le (fun _=>hx t ht r))))
    calc
      _≤∫⁻x,(B*groupMaximal ({()}:Finset Unit) (fun _=>curveDirections D u) f x)^2∂volume:=
        lintegral_mono_ae (hMax.mono (fun _ h=>pow_le_pow_left' h _))
      _≤C1*ENNReal.ofReal ‖f‖^2:=by
        simp only [mul_pow]
        rw [lintegral_const_mul'' _ ((groupMaximalL2_aemeasurable ({()}:Finset Unit) (fun _=>curveDirections D u) f).pow_const 2)]
        unfold C1
        rw [mul_assoc]
        apply mul_le_mul' le_rfl
        simpa using groupMaximalL2_integral_square ({()}:Finset Unit) (fun _=>curveDirections D u) f
      _≤_:=mul_le_mul' le_add_self le_rfl
  · have huv':u<v:=lt_of_le_of_ne huv h
    let w:Fin d→Ambient (n+1):=curveComparisonVectors D u v
    have hA:∀ᵐx:Ambient (n+1)∂volume,∀t∈E,∀r:Fin s→ℚ,
      ENNReal.ofReal ‖actualBoundedMultiplier (actualSmoothGroupSymbol (curveDirections D t) (fun i=>(r i:ℝ))) f x‖≤
        ENNReal.ofReal C*groupMaximal ({()}:Finset Unit) (fun _=>w) f x:=by
      apply (ae_ball_iff E.finite_toSet.countable).mpr
      intro t ht
      apply ae_all_iff.mpr
      intro r
      have hEq:=curveComparison_good_projection D hac hm huv' (hE t ht) (fun i=>(r i:ℝ)) f
      dsimp only at hEq
      rw [hP,map_zero,map_zero,add_zero,sub_zero] at hEq
      change actualBoundedMultiplier (actualSmoothGroupSymbol (curveDirections D t) (fun i=>(r i:ℝ))) f=
        actualBoundedMultiplier (curveComparisonSymbol (m:=m) D u v t (fun i=>(r i:ℝ))) f at hEq
      rw [hEq]
      simpa [curveComparisonSymbol,w] using H (curveComparisonI s m) (curveComparisonJ s m)
        1 le_rfl w (curveComparisonCoeffs D u v t (fun i=>(r i:ℝ))) f
    have hMax:∀ᵐx:Ambient (n+1)∂volume,smoothGroupMaxRat E (curveDirections D) f x≤
      ENNReal.ofReal C*groupMaximal ({()}:Finset Unit) (fun _=>w) f x:=by
      filter_upwards [hA] with x hx
      unfold smoothGroupMaxRat
      exact iSup_le (fun t=>iSup_le (fun ht=>iSup_le (fun r=>iSup_le (fun _=>hx t ht r))))
    calc
      _≤∫⁻x,(ENNReal.ofReal C*groupMaximal ({()}:Finset Unit) (fun _=>w) f x)^2∂volume:=
        lintegral_mono_ae (hMax.mono (fun _ h=>pow_le_pow_left' h _))
      _≤C0*ENNReal.ofReal ‖f‖^2:=by
        simp only [mul_pow]
        rw [lintegral_const_mul'' _ ((groupMaximalL2_aemeasurable ({()}:Finset Unit) (fun _=>w) f).pow_const 2)]
        unfold C0
        rw [mul_assoc]
        apply mul_le_mul' le_rfl
        simpa using groupMaximalL2_integral_square ({()}:Finset Unit) (fun _=>w) f
      _≤_:=mul_le_mul' le_self_add le_rfl

end
end R604
