module
public import R604.HelperAugmentedPsiScale
public import R604.HelperAugmentedCurveLogClass
public import R604.HelperAugmentedCurveLabels
public import R604.ActualGeneralCurveGroupBound
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_prepared_augmented_curve_labels_class (n s q:ℕ):
    ∃N P:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→JointPsiUnitSupport Ψ→jointPsiDerivativeClass Ψ N M→∀{α:Type*}(E:Finset α){a c:ℝ}(D:Fin (s+q)→FiberChainData (n+1) a c)
      (hac:a<c)(t:α→ℝ)(ht:∀z∈E,t z∈Ioo a c)(f:AmbientL2 (n+1)),
      (∫⁻x,(augmentedPsiMaxRat Ψ E (fun z=>curveDirections (augmentedCurveSmooth (q:=q) D) (t z))
        (fun z=>curveDirections (augmentedCurveSign (s:=s) D) (t z)) f x)^2∂volume)≤
           C*(ENNReal.ofReal (M+1))^P*(ENNReal.ofReal (Real.log (2+E.card)))^2*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨N,P,C,hC,H⟩:=actual_prepared_augmented_curve_log_square_class n s q
  refine ⟨N,P,C,hC,?_⟩
  intro Ψ M hM hΨ hD α E a c D hac t ht f
  simp_rw [augmentedPsiMaxRat_image Ψ E t _ _ _ _ (fun _ _=>rfl) (fun _ _=>rfl) f]
  have hT:∀u∈E.image t,u∈Ioo a c:=by
    intro u hu
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hu
    exact ht z hz
  have HH:=H Ψ M hM hΨ hD D hac (E.image t) hT f
  have hCard:(E.image t).card≤E.card:=Finset.card_image_le
  have hReal:Real.log (2+((E.image t).card:ℝ))≤Real.log (2+(E.card:ℝ)):=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_left hCard 2)
  exact HH.trans (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hReal) 2)) le_rfl)

end
end R604
