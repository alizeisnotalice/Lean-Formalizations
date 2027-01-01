module
public import R604.HelperAugmentedCurveComparisonBound
public import R604.HelperAugmentedConflictMax
@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 1500000

theorem actual_augmented_comparison_curve_bound_class (n s q d K:ℕ):
    ∃N L P:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→jointPsiDerivativeClass Ψ L M→∀{α:Type*}{v:α→Fin s→Ambient (n+1)}{u:α→Fin q→Ambient (n+1)}
      (F:ActualAugmentedComparisonFamily (n+1) s q d K α v u)(hΨ:F.Ψ=Ψ)
      (E:Finset α){D:ℕ}(y:α→Ambient 1){S:Set (Ambient 1)}{W:Ambient 1→Fin (d+q)→Ambient (n+1)}
      (hW:GroupCarrier D 1 S W)(hy:∀z∈E,y z∈S∧W (y z)=Fin.addCases (F.w z) (F.signAt z))(f:AmbientL2 (n+1)),
      (∫⁻x,(F.maxRat E f x)^2∂volume)≤C*(ENNReal.ofReal (M+1))^P*(ENNReal.ofReal F.B)^N*
        (((curveGroupCoverBudgetPoly (n+1) (d+q)).eval D:ℕ):ℝ≥0∞)*
        (ENNReal.ofReal (Real.log (2+E.card)))^2*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨N,P,C0,hC0,H⟩:=actual_one_parameter_augmented_log_bound_class n d q
  obtain ⟨A,hA,HA⟩:=actual_normalized_term_derivative_transfer s d N
  let R0:=A*(2:ℝ)^N+1
  let C1:=C0*(ENNReal.ofReal R0)^P
  have hC1:C1≠⊤:=by unfold C1;finiteness
  let C:ℝ≥0∞:=(2:ℝ≥0∞)^(2*K)*(Fintype.card (Fin s→Finset (Fin d)):ℝ≥0∞)*(Fintype.card (Fin d→Bool):ℝ≥0∞)*C1
  refine ⟨N*P,N,(d+1)*P,C,by unfold C;finiteness,?_⟩
  intro Ψ M hM hMD α v u F hΨ E D y S W hW hy f
  let R:=A*(M+1)^(d+1)*(2:ℝ)^N
  have hR:R+1≤R0*(M+1)^(d+1):=by
    have hM1:1≤(M+1)^(d+1):=one_le_pow₀ (by linarith)
    unfold R R0;nlinarith
  let C2:=C1*(ENNReal.ofReal (M+1))^((d+1)*P)
  let B:=F.B
  let hB:=F.hB
  let cap:=R*B^N
  have hCap:0≤cap:=by unfold cap R;positivity
  have hBpow:1≤B^N:=one_le_pow₀ hB
  have hCapBound:cap+1≤(R+1)*B^N:=by unfold cap;nlinarith
  have hPow:(ENNReal.ofReal (cap+1))^P≤(ENNReal.ofReal R0)^P*(ENNReal.ofReal (M+1))^((d+1)*P)*(ENNReal.ofReal B)^(N*P):=by
    have hCapBound':cap+1≤R0*(M+1)^(d+1)*B^N:=hCapBound.trans (mul_le_mul_of_nonneg_right hR (by positivity))
    apply (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hCapBound') P).trans_eq
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by unfold R0;positivity),ENNReal.ofReal_pow (by linarith:0≤B),ENNReal.ofReal_pow (by linarith:0≤M+1),mul_pow,mul_pow,←pow_mul,←pow_mul]
  let V:=C2*(ENNReal.ofReal B)^(N*P)*(((curveGroupCoverBudgetPoly (n+1) (d+q)).eval D:ℕ):ℝ≥0∞)*
    (ENNReal.ofReal (Real.log (2+E.card)))^2*ENNReal.ofReal ‖f‖^2
  have hOne:∀I:Fin s→Finset (Fin d),∀p:Fin d→Bool,
    (∫⁻x,(augmentedPsiMaxRat (normalizedTermPacket F.Ψ I F.B F.hB p) E F.w F.signAt f x)^2∂volume)≤V:=by
    intro I p
    let ψ:=normalizedTermPacket Ψ I B hB p
    have hψ:normalizedTermPacket F.Ψ I F.B F.hB p=ψ:=by unfold ψ;rw [hΨ]
    have hDψ:jointPsiDerivativeClass ψ N cap:=by
      intro j hj z
      apply (HA Ψ M hM hMD I B hB p j hj z).trans_eq
      unfold cap R;rw [mul_pow];ring
    have hV:∀z∈E,F.w z=(fun i=>W (y z) (Fin.castAdd q i)):=by
      intro z hz;funext i;rw [(hy z hz).2];simp
    have hU:∀z∈E,F.signAt z=(fun i=>W (y z) (Fin.natAdd d i)):=by
      intro z hz;funext i;rw [(hy z hz).2];simp
    rw [hψ]
    have hEq:∀x,augmentedPsiMaxRat ψ E F.w F.signAt f x=
        augmentedPsiMaxRat ψ E (fun z i=>W (y z) (Fin.castAdd q i)) (fun z i=>W (y z) (Fin.natAdd d i)) f x:=by
      intro x;unfold augmentedPsiMaxRat
      congr 1;funext z;congr 1;funext hz;rw [hV z hz,hU z hz]
    simp_rw [hEq]
    apply (H ψ cap hCap (normalizedTermPacket_unit Ψ I B hB p) hDψ hW E y (fun z hz=>(hy z hz).1) f).trans
    apply (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hPow) le_rfl) le_rfl) le_rfl).trans_eq
    unfold V C2 C1;ring
  apply (actual_augmentedComparison_normalized_square F E f).trans
  apply (mul_le_mul' le_rfl (Finset.sum_le_sum (fun I _=>Finset.sum_le_sum (fun p _=>hOne I p)))).trans_eq
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  unfold V C C2 B
  ring

end
end R604
