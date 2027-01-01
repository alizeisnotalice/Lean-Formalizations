module
public import R604.HelperAugmentedCurveGood
@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_augmented_curve_local (n s q m:ℕ)(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ):
    ∃C:ℝ≥0∞,C≠⊤∧∀{a c:ℝ}(D:Fin (s+q)→FiberChainData (n+1) a c)(hac:a<c)
      (hm:∀i,(D i).b<m){u v:ℝ}(huv:u≤v)(hu:u∈Icc a c)(hv:v∈Icc a c)(E:Finset ℝ)
      (hE:∀t∈E,t∈Icc u v)(f:AmbientL2 (n+1)),
      actualFrequencyProjection (n+1) (curveBadSet D u v) (curveBadSet_measurable D hac u v) f=0→
      (∫⁻x,(augmentedPsiMaxRat Ψ E (curveDirections (augmentedCurveSmooth (q:=q) D))
        (curveDirections (augmentedCurveSign (s:=s) D)) f x)^2∂volume)≤C*ENNReal.ofReal ‖f‖^2:=by
  let d:=curveFlatCount s m
  let K:=curvePatternCount s m
  obtain ⟨N,C,hC,H⟩:=actual_jointPsiAlternative_upper n s d K Ψ
  let C0:ℝ≥0∞:=ENNReal.ofReal C^2*24^d
  let C1:ℝ≥0∞:=(jointPsiKernelBound Ψ)^2*24^s
  have hf:jointPsiKernelBound Ψ≠⊤:=jointPsiKernelBound_ne_top Ψ
  refine ⟨C0+C1,by dsimp [C0,C1];finiteness,?_⟩
  intro a c D hac hm u v huv hu hv E hE f hP
  let Ds:=augmentedCurveSmooth (q:=q) D
  let Du:=augmentedCurveSign (s:=s) D
  by_cases he:u=v
  · subst v
    have hMax:∀x,augmentedPsiMaxRat Ψ E (curveDirections Ds) (curveDirections Du) f x≤
      augmentedPsiMaxRat Ψ ({()}:Finset Unit) (fun _=>curveDirections Ds u) (fun _=>curveDirections Du u) f x:=by
      intro x
      unfold augmentedPsiMaxRat
      apply iSup_le;intro t
      apply iSup_le;intro ht
      have ht':t=u:=by have h:=hE t ht;linarith [h.1,h.2]
      subst t
      simp
    apply (lintegral_mono (fun x=>pow_le_pow_left' (hMax x) 2)).trans
    apply (actual_augmentedPsi_singleton_square Ψ (curveDirections Ds u) (curveDirections Du u) f).trans
    exact mul_le_mul' le_add_self le_rfl
  · have huv':u<v:=lt_of_le_of_ne huv he
    let w:Fin d→Ambient (n+1):=curveComparisonVectors Ds u v
    let g:=actualBoundedMultiplier (actualDirectionalSignProduct (curveDirections Du u)) f
    have hg:=actualDirectionalSignProduct_contraction (curveDirections Du u) f
    have hA:∀ᵐx:Ambient (n+1)∂volume,∀t∈E,∀r:Fin s→ℚ,
      ENNReal.ofReal ‖actualBoundedMultiplier (actualAugmentedPsiSymbol Ψ (curveDirections Ds t) (curveDirections Du t) (fun i=>(r i:ℝ))) f x‖≤
        ENNReal.ofReal C*groupMaximal ({()}:Finset Unit) (fun _=>w) g x:=by
      apply (ae_ball_iff E.finite_toSet.countable).mpr
      intro t ht
      apply ae_all_iff.mpr
      intro r
      have hT:t∈Icc a c:=⟨hu.1.trans (hE t ht).1,(hE t ht).2.trans hv.2⟩
      have hEq:=augmentedCurve_good_projection (m:=m) Ψ hΨ D hac hm huv' hu hT (hE t ht) (fun i=>(r i:ℝ)) f
      dsimp only at hEq
      rw [hP,map_zero,map_zero,add_zero,sub_zero] at hEq
      change actualBoundedMultiplier (actualAugmentedPsiSymbol Ψ (curveDirections Ds t) (curveDirections Du t) (fun i=>(r i:ℝ))) f=
        actualBoundedMultiplier ((jointPsiAlternativeOp Ψ (curveComparisonI s m) (curveComparisonJ s m) 1 le_rfl w
          (curveComparisonCoeffs Ds u v t (fun i=>(r i:ℝ)))).mul (actualDirectionalSignProduct (curveDirections Du u))) f at hEq
      rw [hEq,actualBoundedMultiplier_mul_comp]
      simpa [g] using H (curveComparisonI s m) (curveComparisonJ s m) 1 le_rfl w
        (curveComparisonCoeffs Ds u v t (fun i=>(r i:ℝ))) g
    have hMax:∀ᵐx:Ambient (n+1)∂volume,augmentedPsiMaxRat Ψ E (curveDirections Ds) (curveDirections Du) f x≤
      ENNReal.ofReal C*groupMaximal ({()}:Finset Unit) (fun _=>w) g x:=by
      filter_upwards [hA] with x hx
      unfold augmentedPsiMaxRat
      exact iSup_le (fun t=>iSup_le (fun ht=>iSup_le (fun r=>iSup_le (fun _=>hx t ht r))))
    change (∫⁻x,(augmentedPsiMaxRat Ψ E (curveDirections Ds) (curveDirections Du) f x)^2∂volume)≤_
    calc
      _≤∫⁻x,(ENNReal.ofReal C*groupMaximal ({()}:Finset Unit) (fun _=>w) g x)^2∂volume:=
        lintegral_mono_ae (hMax.mono (fun _ h=>pow_le_pow_left' h _))
      _≤C0*ENNReal.ofReal ‖g‖^2:=by
        simp only [mul_pow]
        rw [lintegral_const_mul'' _ ((groupMaximalL2_aemeasurable ({()}:Finset Unit) (fun _=>w) g).pow_const 2)]
        unfold C0
        rw [mul_assoc]
        apply mul_le_mul' le_rfl
        simpa using groupMaximalL2_integral_square ({()}:Finset Unit) (fun _=>w) g
      _≤_:=mul_le_mul' le_self_add (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hg) 2)

end
end R604
