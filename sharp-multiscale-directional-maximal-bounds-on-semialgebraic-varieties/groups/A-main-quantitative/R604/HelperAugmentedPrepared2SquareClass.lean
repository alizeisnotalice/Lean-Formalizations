module
public import R604.HelperAugmentedPrepared2TelescopeClass
public import R604.ActualSortedPhysicalColumns
@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem actual_augmented_prepared_twoDimensional_square_class (n s q:ℕ):
    ∃Mi Mt Md L Pi Pt Pd:ℕ,∃Ci Ct Cd:ℝ≥0∞,Ci≠⊤∧Ct≠⊤∧Cd≠⊤∧
      ∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→(hΨ:JointPsiUnitSupport Ψ)→jointPsiDerivativeClass Ψ L M→∀{E:ℕ}{α:Type*}[Fintype α]
      (P:SamplingPreparedCell 1 (n+1) (s+q) E α)(Q:ℕ[X])(hQ:P.K≤((Q.eval E:ℕ):ℝ))
      (hN:1≤Fintype.card α)(f:AmbientL2 (n+1)),
      (∫⁻x,(augmentedPsiMaxRat Ψ Finset.univ (augmentedSmoothOriginal P) (augmentedSignOriginal P) f x)^2∂volume)≤
        31^2*(augmentedPrepared2InitialCost (s:=s) (q:=q) P Q Mi (Ci*(ENNReal.ofReal (M+1))^Pi)+augmentedPrepared2TerminalCost (s:=s) (q:=q) P Q Mt (Ct*(ENNReal.ofReal (M+1))^Pt)+
             augmentedPrepared2DifferenceCost (s:=s) (q:=q) P Q Md (Cd*(ENNReal.ofReal (M+1))^Pd))*
          (ENNReal.ofReal ((Fintype.card α:ℝ)^(1/4:ℝ)))^2*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨Mi,Mt,Md,L,Pi,Pt,Pd,Ci,Ct,Cd,hCi,hCt,hCd,H⟩:=actual_prepared_augmented_twoDimensional_telescope_class n s q
  refine ⟨Mi,Mt,Md,L,Pi,Pt,Pd,Ci,Ct,Cd,hCi,hCt,hCd,?_⟩
  intro Ψ M hM hΨ hMD E α _ P Q hQ hN f
  by_cases hf:f=0
  · subst f
    have H0:=actual_augmentedPsi_finite_square Ψ (Finset.univ:Finset α) (augmentedSmoothOriginal P) (augmentedSignOriginal P) (0:AmbientL2 (n+1))
    simpa using H0
  have hNon:(Finset.univ:Finset α).Nonempty:=Finset.one_le_card.mp (by simpa using hN)
  obtain ⟨L,col,idx,_,_,hy,hIdx⟩:=actual_sorted_physical_columns P Finset.univ hNon
  let src:=preparedCanonicalMarkerSource P Q hQ
  have H' := H Ψ M hM hΨ hMD P Q src col idx (fun z=>hIdx z (Finset.mem_univ _)) hy hN f hf
  have Hsq:=pow_le_pow_left' H' 2
  unfold ennL2Size at Hsq
  rw [ennreal_rpow_half_two] at Hsq
  simpa only [mul_pow,ennreal_rpow_half_two] using Hsq

end
end R604
