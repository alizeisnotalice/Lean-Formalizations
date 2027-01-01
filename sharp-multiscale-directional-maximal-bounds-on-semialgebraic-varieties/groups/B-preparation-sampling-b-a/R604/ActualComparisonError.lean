module
public import R604.ActualComparisonFamily

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

theorem actualComparisonFamily_error_square (n s d K:ℕ):
    ∃N:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀{α:Type*}{v:α→Fin s→Ambient (n+1)}
      (F:ActualComparisonFamily (n+1) s d K α v) (E:Finset α) (f:AmbientL2 (n+1)),
      (∫⁻x,(F.errMaxRat E f x)^2∂volume)≤
        C*(ENNReal.ofReal F.B)^N*∑z∈E,ENNReal.ofReal ‖F.proj z f‖^2:=by
  obtain ⟨N,A,hA,HA⟩:=actualAlternative_L2_upper n s d K
  obtain ⟨S,hS,HS⟩:=actualSmoothGroup_L2_upper n s
  let C:ℝ≥0∞:=2*(S^2*24^s+(ENNReal.ofReal A)^2*24^d)
  refine ⟨2*N,C,by dsimp [C];finiteness, ?_⟩
  intro α v F E f
  let X:=fun z (x:Ambient (n+1))=>groupMaximal ({()}:Finset Unit) (fun _=>v z) (F.proj z f) x
  let Y:=fun z (x:Ambient (n+1))=>groupMaximal ({()}:Finset Unit) (fun _=>F.w z) (F.proj z f) x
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
    unfold ActualComparisonFamily.err
    filter_upwards [Lp.coeFn_sub
      (actualBoundedMultiplier (actualSmoothGroupSymbol (v z) (fun i=>(r i:ℝ))) (F.proj z f))
      (actualBoundedMultiplier (F.op z r) (F.proj z f)),
      HS (v z) (fun i=>(r i:ℝ)) (F.proj z f),
      HA (F.I z) (F.J z) F.B F.hB (F.w z) (F.coeff z r) (F.proj z f)] with x hsub hsm hal
    rw [hsub]
    have hsum:ENNReal.ofReal ‖actualBoundedMultiplier (actualSmoothGroupSymbol (v z) (fun i=>(r i:ℝ))) (F.proj z f) x-
          actualBoundedMultiplier (F.op z r) (F.proj z f) x‖≤S*X z x+B*Y z x:=by
      refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
      rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact add_le_add hsm hal
    exact (pow_le_pow_left' hsum 2).trans (ennreal_add_sq_le _ _)
  have hMax:∀ᵐx:Ambient (n+1)∂volume,(F.errMaxRat E f x)^2≤∑z∈E,Z z x:=by
    filter_upwards [hall] with x hx
    unfold ActualComparisonFamily.errMaxRat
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
    simpa [X] using groupMaximalL2_integral_square ({()}:Finset Unit) (fun _=>v z) (F.proj z f)
  have h2:(∫⁻x,(Y z x)^2∂volume)≤24^d*ENNReal.ofReal ‖F.proj z f‖^2:=by
    simpa [Y] using groupMaximalL2_integral_square ({()}:Finset Unit) (fun _=>F.w z) (F.proj z f)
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
