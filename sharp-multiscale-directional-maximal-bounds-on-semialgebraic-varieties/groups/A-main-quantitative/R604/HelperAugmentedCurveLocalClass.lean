module
public import R604.HelperAugmentedCurveGood
public import R604.HelperJointPsiUniformSum
@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_augmented_curve_local_class (n s q m:ℕ):
    ∃N P:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→JointPsiUnitSupport Ψ→jointPsiDerivativeClass Ψ N M→∀{a c:ℝ}(D:Fin (s+q)→FiberChainData (n+1) a c)(hac:a<c)
      (hm:∀i,(D i).b<m){u v:ℝ}(huv:u≤v)(hu:u∈Icc a c)(hv:v∈Icc a c)(E:Finset ℝ)
      (hE:∀t∈E,t∈Icc u v)(f:AmbientL2 (n+1)),
      actualFrequencyProjection (n+1) (curveBadSet D u v) (curveBadSet_measurable D hac u v) f=0→
      (∫⁻x,(augmentedPsiMaxRat Ψ E (curveDirections (augmentedCurveSmooth (q:=q) D))
        (curveDirections (augmentedCurveSign (s:=s) D)) f x)^2∂volume)≤C*(ENNReal.ofReal (M+1))^P*ENNReal.ofReal ‖f‖^2:=by
  let d:=curveFlatCount s m
  let K:=curvePatternCount s m
  obtain ⟨N₁,C,hC,H⟩:=actual_jointPsiAlternative_upper_class n s d K
  obtain ⟨N₂,S,hS,HS⟩:=actual_unitPsi_kernel_class s
  let A:ℝ≥0∞:=(ENNReal.ofReal C)^2*24^d+(ENNReal.ofReal S)^2*24^s
  refine ⟨max N₁ N₂,2*(d+1),A,by dsimp [A];finiteness,?_⟩
  intro Ψ M hM hΨ hD a c D hac hm u v huv hu hv E hE f hP
  let C' := C*(M+1)^(d+1)
  let C0:ℝ≥0∞:=ENNReal.ofReal C'^2*24^d
  let C1:ℝ≥0∞:=(jointPsiKernelBound Ψ)^2*24^s
  have hD₁:jointPsiDerivativeClass Ψ N₁ M:=fun j hj y=>hD j (hj.trans (le_max_left _ _)) y
  have hD₂:jointPsiDerivativeClass Ψ N₂ M:=fun j hj y=>hD j (hj.trans (le_max_right _ _)) y
  have hS':jointPsiKernelBound Ψ≤ENNReal.ofReal (S*(M+1)):=HS Ψ M hM hΨ hD₂
  have hA:C0+C1≤A*(ENNReal.ofReal (M+1))^(2*(d+1)):=by
    have hF:1≤ENNReal.ofReal (M+1):=by simpa using ENNReal.ofReal_le_ofReal (show 1≤M+1 by linarith)
    have h0:C0=(ENNReal.ofReal C)^2*24^d*(ENNReal.ofReal (M+1))^(2*(d+1)):=by
      unfold C0 C'
      rw [ENNReal.ofReal_mul hC.le,ENNReal.ofReal_pow (by linarith:0≤M+1),mul_pow,←pow_mul,Nat.mul_comm (d+1) 2]
      ac_rfl
    have h1:C1≤(ENNReal.ofReal S)^2*24^s*(ENNReal.ofReal (M+1))^(2*(d+1)):=by
      unfold C1
      apply (mul_le_mul' (pow_le_pow_left' hS' 2) le_rfl).trans
      rw [ENNReal.ofReal_mul hS.le,mul_pow]
      have H':(ENNReal.ofReal (M+1))^2≤(ENNReal.ofReal (M+1))^(2*(d+1)):=pow_le_pow_right' hF (by omega)
      exact (mul_le_mul' (mul_le_mul' le_rfl H') le_rfl).trans_eq (by ac_rfl)
    rw [h0]
    apply (add_le_add le_rfl h1).trans_eq
    unfold A;rw [add_mul]
  apply (show _≤(C0+C1)*ENNReal.ofReal ‖f‖^2 from ?_).trans (mul_le_mul' hA le_rfl)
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
        ENNReal.ofReal C'*groupMaximal ({()}:Finset Unit) (fun _=>w) g x:=by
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
      simpa [g,C'] using H Ψ M hM hD₁ (curveComparisonI s m) (curveComparisonJ s m) 1 le_rfl w
        (curveComparisonCoeffs Ds u v t (fun i=>(r i:ℝ))) g
    have hMax:∀ᵐx:Ambient (n+1)∂volume,augmentedPsiMaxRat Ψ E (curveDirections Ds) (curveDirections Du) f x≤
      ENNReal.ofReal C'*groupMaximal ({()}:Finset Unit) (fun _=>w) g x:=by
      filter_upwards [hA] with x hx
      unfold augmentedPsiMaxRat
      exact iSup_le (fun t=>iSup_le (fun ht=>iSup_le (fun r=>iSup_le (fun _=>hx t ht r))))
    change (∫⁻x,(augmentedPsiMaxRat Ψ E (curveDirections Ds) (curveDirections Du) f x)^2∂volume)≤_
    calc
      _≤∫⁻x,(ENNReal.ofReal C'*groupMaximal ({()}:Finset Unit) (fun _=>w) g x)^2∂volume:=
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
