module
public import R604.HelperAugmentedComparisonSingleClass
public import R604.ActualComparisonError

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

theorem actualAugmentedComparisonFamily_error_square_class (n s q d K:ℕ):
    ∃N L P:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→JointPsiUnitSupport Ψ→jointPsiDerivativeClass Ψ L M→∀{α:Type*}{v:α→Fin s→Ambient (n+1)}{u:α→Fin q→Ambient (n+1)}
      (F:ActualAugmentedComparisonFamily (n+1) s q d K α v u) (hΨ:F.Ψ=Ψ)(E:Finset α) (f:AmbientL2 (n+1)),
      (∫⁻x,(F.errMaxRat E f x)^2∂volume)≤
        C*(ENNReal.ofReal (M+1))^P*(ENNReal.ofReal F.B)^N*∑z∈E,ENNReal.ofReal ‖F.proj z f‖^2:=by
  obtain ⟨N,A0,hA0,HA⟩:=actual_augmentedComparison_single_class n s q d K
  obtain ⟨N2,S0,hS0,HS⟩:=actual_unitPsi_kernel_class s
  let C0:ℝ≥0∞:=2*((ENNReal.ofReal S0)^2*24^s+(ENNReal.ofReal A0)^2*24^d)
  refine ⟨2*N,max N N2,2*(d+1),C0,by unfold C0;finiteness,?_⟩
  intro Ψ M hM hBox hMD α v u F hΨ E f
  let S:=jointPsiKernelBound Ψ
  have hS:S≠⊤:=jointPsiKernelBound_ne_top Ψ
  let A:=A0*(M+1)^(d+1)
  have hA:0<A:=by unfold A;positivity
  let C:ℝ≥0∞:=2*(S^2*24^s+(ENNReal.ofReal A)^2*24^d)
  have hD1:jointPsiDerivativeClass Ψ N M:=fun j hj y=>hMD j (hj.trans (le_max_left _ _)) y
  have hD2:jointPsiDerivativeClass Ψ N2 M:=fun j hj y=>hMD j (hj.trans (le_max_right _ _)) y
  have hC:C≤C0*(ENNReal.ofReal (M+1))^(2*(d+1)):=by
    have hS':S≤ENNReal.ofReal (S0*(M+1)):=HS Ψ M hM hBox hD2
    have hM1:1≤ENNReal.ofReal (M+1):=by simpa using ENNReal.ofReal_le_ofReal (show 1≤M+1 by linarith)
    have h1:S^2*24^s≤(ENNReal.ofReal S0)^2*24^s*(ENNReal.ofReal (M+1))^(2*(d+1)):=by
      apply (mul_le_mul' (pow_le_pow_left' hS' 2) le_rfl).trans
      rw [ENNReal.ofReal_mul hS0.le,mul_pow]
      have hP:(ENNReal.ofReal (M+1))^2≤(ENNReal.ofReal (M+1))^(2*(d+1)):=pow_le_pow_right' hM1 (by omega)
      exact (mul_le_mul' (mul_le_mul' le_rfl hP) le_rfl).trans_eq (by ac_rfl)
    have h2:(ENNReal.ofReal A)^2*24^d=(ENNReal.ofReal A0)^2*24^d*(ENNReal.ofReal (M+1))^(2*(d+1)):=by
      unfold A
      rw [ENNReal.ofReal_mul hA0.le,ENNReal.ofReal_pow (by linarith:0≤M+1),mul_pow,←pow_mul,Nat.mul_comm (d+1) 2]
      ac_rfl
    unfold C C0
    rw [h2]
    exact (mul_le_mul' le_rfl (add_le_add h1 le_rfl)).trans_eq (by ring)
  apply (show _≤C*(ENNReal.ofReal F.B)^(2*N)*∑z∈E,ENNReal.ofReal ‖F.proj z f‖^2 from ?_).trans
    (mul_le_mul' (mul_le_mul' hC le_rfl) le_rfl)
  let X:=fun z (x:Ambient (n+1))=>groupMaximal ({()}:Finset Unit) (fun _=>v z) (actualBoundedMultiplier (actualDirectionalSignProduct (u z)) (F.proj z f)) x
  let Y:=fun z (x:Ambient (n+1))=>groupMaximal ({()}:Finset Unit) (fun _=>F.w z) (actualBoundedMultiplier (actualDirectionalSignProduct (F.signAt z)) (F.proj z f)) x
  let B:=ENNReal.ofReal (A*F.B^N)
  have hB: B=(ENNReal.ofReal A)*(ENNReal.ofReal F.B)^N:=by
    simp [B,ENNReal.ofReal_mul hA.le,ENNReal.ofReal_pow (by linarith [F.hB]:0≤F.B)]
  have hX:∀z,AEMeasurable (X z) volume:=fun z=>groupMaximalL2_aemeasurable _ _ _
  have hY:∀z,AEMeasurable (Y z) volume:=fun z=>groupMaximalL2_aemeasurable _ _ _
  let Z:=fun z (x:Ambient (n+1))=>2*((S*X z x)^2+(B*Y z x)^2)
  have hZ:∀z,AEMeasurable (Z z) volume:=fun z=>
    aemeasurable_const.mul (((aemeasurable_const.mul (hX z)).pow_const 2).add
      ((aemeasurable_const.mul (hY z)).pow_const 2))
  have hall:∀ᵐx:Ambient (n+1)∂volume,∀z∈E,∀r:Fin s→ℚ,
      (ENNReal.ofReal ‖F.err z r f x‖)^2≤Z z x:=by
    apply (ae_ball_iff E.finite_toSet.countable).mpr
    intro z hz
    apply ae_all_iff.mpr
    intro r
    have hEq:=F.err_projected z r f
    rw [hEq]
    unfold ActualAugmentedComparisonFamily.err
    filter_upwards [Lp.coeFn_sub
      (actualBoundedMultiplier (actualAugmentedPsiSymbol F.Ψ (v z) (u z) (fun i=>(r i:ℝ))) (F.proj z f))
      (actualBoundedMultiplier (F.op z r) (F.proj z f)),
      augmentedPsi_fixed_radius_pointwise F.Ψ (v z) (u z) (fun i=>(r i:ℝ)) (F.proj z f),
      HA Ψ M hM hD1 F hΨ z r (F.proj z f)] with x hsub hsm hal
    rw [hsub]
    have hsum:ENNReal.ofReal ‖actualBoundedMultiplier (actualAugmentedPsiSymbol F.Ψ (v z) (u z) (fun i=>(r i:ℝ))) (F.proj z f) x-
          actualBoundedMultiplier (F.op z r) (F.proj z f) x‖≤S*X z x+B*Y z x:=by
      refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
      rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      rw [hΨ] at hsm ⊢
      exact add_le_add hsm (by simpa [A,B] using hal)
    exact (pow_le_pow_left' hsum 2).trans (ennreal_add_sq_le _ _)
  have hMax:∀ᵐx:Ambient (n+1)∂volume,(F.errMaxRat E f x)^2≤∑z∈E,Z z x:=by
    filter_upwards [hall] with x hx
    unfold ActualAugmentedComparisonFamily.errMaxRat
    simp_rw [ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)]
    exact iSup_le (fun z=>iSup_le (fun hz=>iSup_le (fun r=>iSup_le (fun _=>
      (hx z hz r).trans (Finset.single_le_sum (f:=fun z=>Z z x) (fun _ _=>zero_le) hz)))))
  apply (lintegral_mono_ae hMax).trans
  rw [lintegral_finsetSum' _ (fun z _=>hZ z),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hz
  unfold Z
  have hSX:AEMeasurable (fun x=>(S*X z x)^2) volume:=(aemeasurable_const.mul (hX z)).pow_const 2
  have hBY:AEMeasurable (fun x=>(B*Y z x)^2) volume:=(aemeasurable_const.mul (hY z)).pow_const 2
  have hAB:AEMeasurable (fun x=>(S*X z x)^2+(B*Y z x)^2) volume:=hSX.add hBY
  rw [lintegral_const_mul'' _ hAB,lintegral_add_left' hSX]
  simp only [mul_pow]
  rw [lintegral_const_mul'' _ ((hX z).pow_const 2),lintegral_const_mul'' _ ((hY z).pow_const 2)]
  have h1:(∫⁻x,(X z x)^2∂volume)≤24^s*ENNReal.ofReal ‖F.proj z f‖^2:=by
    exact (by simpa [X] using groupMaximalL2_integral_square ({()}:Finset Unit) (fun _=>v z) (actualBoundedMultiplier (actualDirectionalSignProduct (u z)) (F.proj z f)) : _ ≤ _).trans (mul_le_mul' le_rfl (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (actualDirectionalSignProduct_contraction (u z) (F.proj z f))) 2))
  have h2:(∫⁻x,(Y z x)^2∂volume)≤24^d*ENNReal.ofReal ‖F.proj z f‖^2:=by
    exact (by simpa [Y] using groupMaximalL2_integral_square ({()}:Finset Unit) (fun _=>F.w z) (actualBoundedMultiplier (actualDirectionalSignProduct (F.signAt z)) (F.proj z f)) : _ ≤ _).trans (mul_le_mul' le_rfl (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (actualDirectionalSignProduct_contraction (F.signAt z) (F.proj z f))) 2))
  apply (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl h1) (mul_le_mul' le_rfl h2))).trans
  have hP:1≤(ENNReal.ofReal F.B)^(2*N):=one_le_pow₀ (by simpa using ENNReal.ofReal_le_ofReal F.hB)
  have hbPow:B^2=(ENNReal.ofReal A)^2*(ENNReal.ofReal F.B)^(2*N):=by
    rw [hB,mul_pow,←pow_mul,Nat.mul_comm N 2]
  rw [hbPow]
  have H: S^2*(24^s*ENNReal.ofReal ‖F.proj z f‖^2)≤
      S^2*24^s*(ENNReal.ofReal F.B)^(2*N)*ENNReal.ofReal ‖F.proj z f‖^2:=by
    calc
      _≤S^2*(24^s*ENNReal.ofReal ‖F.proj z f‖^2)*(ENNReal.ofReal F.B)^(2*N):=le_mul_of_one_le_right' hP
      _=_:=by ac_rfl
  have H2:(ENNReal.ofReal A)^2*(ENNReal.ofReal F.B)^(2*N)*(24^d*ENNReal.ofReal ‖F.proj z f‖^2)=
          (ENNReal.ofReal A)^2*24^d*(ENNReal.ofReal F.B)^(2*N)*ENNReal.ofReal ‖F.proj z f‖^2:=by ac_rfl
  refine (mul_le_mul' le_rfl (add_le_add H H2.le)).trans_eq ?_
  unfold C
  simp only [mul_add,add_mul];ac_rfl

end
end R604
