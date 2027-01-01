module
public import R604.HelperNormalizedDerivativeTransfer
public import R604.ActualGroupScaleSquared
public import R604.HelperAugmentedSamplingPowerClass
public import R604.ActualHigherDimensionalDescent
@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

def AugmentedGroupSquareClass (a n s q k L P:ℕ)(p:ℕ[X])(C:ℝ≥0∞):Prop:=
  ∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→JointPsiUnitSupport Ψ→jointPsiDerivativeClass Ψ L M→
  ∀{D:ℕ}{S:Set (Ambient a)}{V:Ambient a→Fin (s+q)→Ambient (n+1)},
    GroupCarrier D k S V→∀E:Finset (Ambient a),(∀z∈E,z∈S)→∀f:AmbientL2 (n+1),
    (∫⁻x,(augmentedPsiMaxRat Ψ E (fun z i=>V z (Fin.castAdd q i)) (fun z i=>V z (Fin.natAdd s i)) f x)^2∂volume)≤
    C*(ENNReal.ofReal (M+1))^P*((p.eval D:ℕ):ℝ≥0∞)*groupScaleSquared k E.card*ENNReal.ofReal ‖f‖^2

theorem augmented_group_class_monotone {a n s q k L P L' P':ℕ}{p:ℕ[X]}{C:ℝ≥0∞}
    (h:AugmentedGroupSquareClass a n s q k L P p C)(hL:L≤L')(hP:P≤P'):
    AugmentedGroupSquareClass a n s q k L' P' p C:=by
  intro Ψ M hM hΨ hD D S V hV E hE f
  have hMD:jointPsiDerivativeClass Ψ L M:=fun j hj y=>hD j (hj.trans hL) y
  have hA:1≤ENNReal.ofReal (M+1):=by simpa using ENNReal.ofReal_le_ofReal (show 1≤M+1 by linarith)
  exact (h Ψ M hM hΨ hMD hV E hE f).trans
    (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_right' hA hP)) le_rfl) le_rfl) le_rfl)

theorem actual_normalized_term_class_cost (s d L P:ℕ):
    ∃A:ℝ,0≤A∧∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→jointPsiDerivativeClass Ψ L M→
      ∀(I:Fin s→Finset (Fin d))(B:ℝ)(hB:1≤B)(p:Fin d→Bool),
        ∃R:ℝ,0≤R∧jointPsiDerivativeClass (normalizedTermPacket Ψ I B hB p) L R∧
          (ENNReal.ofReal (R+1))^P≤ENNReal.ofReal A ^P*(ENNReal.ofReal (M+1))^((d+1)*P)*(ENNReal.ofReal B)^(L*P):=by
  obtain ⟨A,hA,H⟩:=actual_normalized_term_derivative_transfer s d L
  let A0:=A*(2:ℝ)^L+1
  refine ⟨A0,by unfold A0;positivity,?_⟩
  intro Ψ M hM hMD I B hB p
  let R:=A*(M+1)^(d+1)*(2*B)^L
  have hR:0≤R:=by unfold R;positivity
  refine ⟨R,hR,H Ψ M hM hMD I B hB p,?_⟩
  have h1:1≤(M+1)^(d+1):=one_le_pow₀ (by linarith)
  have h2:1≤B^L:=one_le_pow₀ hB
  have h3:1≤(M+1)^(d+1)*B^L:=one_le_mul_of_one_le_of_one_le h1 h2
  have hBound:R+1≤A0*(M+1)^(d+1)*B^L:=by unfold R A0;rw [mul_pow];nlinarith
  apply (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hBound) P).trans_eq
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by unfold A0;positivity),
    ENNReal.ofReal_pow (by linarith:0≤B),ENNReal.ofReal_pow (by linarith:0≤M+1),mul_pow,mul_pow,←pow_mul,←pow_mul]

end
end R604
