module
public import R604.HelperAugmentedAllDimensions
public import R604.HelperPsiCompactNormalize
@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter Polynomial
open scoped ENNReal Classical ContDiff SchwartzMap Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem actual_compactPsi_unit_class {s L:ℕ}(Ψ:AmbientPacket s)(R M:ℝ)(hR:1≤R)(hM:0≤M)
    (hBox:∀y,Ψ y≠0→∀i,|y i|≤R)(hD:jointPsiDerivativeClass Ψ L M):
    ∃Φ:AmbientPacket s,JointPsiUnitSupport Φ∧(∀y,Φ y=Ψ (psiDilateMap s R y))∧
      jointPsiDerivativeClass Φ L (M*R^L):=by
  let F:=fun y:Ambient s=>Ψ (psiDilateMap s R y)
  have hF:∀y,F y≠0→∀i,|y i|≤1:=by
    intro y hy i
    have H:=hBox (psiDilateMap s R y) hy i
    rw [psiDilateMap_coord,abs_mul,abs_of_nonneg (by linarith:0≤R)] at H
    by_contra! hn
    nlinarith
  have hC:HasCompactSupport F:=by
    apply IsCompact.of_isClosed_subset (isCompact_closedBall (0:Ambient s) ((s:ℝ)+1)) (isClosed_tsupport _)
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    rw [mem_closedBall,dist_zero_right]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _≤∑_:Fin s,(1:ℝ):=Finset.sum_le_sum fun i _=>by rw [←sq_abs];nlinarith [hF y hy i,abs_nonneg (y i)]
      _=(s:ℝ):=by simp
      _≤((s:ℝ)+1)^2:=by nlinarith [Nat.cast_nonneg (α:=ℝ) s]
  let Φ:=hC.toSchwartzMap ((Ψ.smooth ⊤).comp (psiDilateMap s R).contDiff)
  refine ⟨Φ,hF,fun _=>rfl,?_⟩
  intro j hj y
  have hEq:(Φ:Ambient s→ℂ)=Function.comp (Ψ:Ambient s→ℂ) (psiDilateMap s R):=rfl
  rw [hEq,(psiDilateMap s R).iteratedFDeriv_comp_right (Ψ.smooth ⊤) y (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hOp:‖psiDilateMap s R‖≤R:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by linarith)
    intro x
    change ‖R • x‖≤R*‖x‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  exact mul_le_mul (hD j hj _) ((pow_le_pow_left₀ (norm_nonneg _) hOp j).trans (pow_le_pow_right₀ hR hj)) (by positivity) hM

/-- Literal original support and derivative bound; every scale is still independent
and arbitrary. The stronger label count bound is passed directly from the same unit theorem. -/
theorem actual_augmented_compact_class (a n s q k:ℕ):
    ∃L P:ℕ,∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧
    ∀(Ψ:AmbientPacket s)(R M:ℝ),1≤R→0≤M→(∀y,Ψ y≠0→∀i,|y i|≤R)→jointPsiDerivativeClass Ψ L M→
      ∀{D:ℕ}{S:Set (Ambient a)}{V:Ambient a→Fin (s+q)→Ambient (n+1)},
      GroupCarrier D k S V→∀E:Finset (Ambient a),(∀z∈E,z∈S)→∀f:AmbientL2 (n+1),
      (∫⁻x,(augmentedPsiMaxRat Ψ E (fun z i=>V z (Fin.castAdd q i)) (fun z i=>V z (Fin.natAdd s i)) f x)^2∂volume)≤
      C*(ENNReal.ofReal (M*R^L+1))^P*((p.eval D:ℕ):ℝ≥0∞)*groupScaleSquared k E.card*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨L,P,p,C,hC,H⟩:=actual_augmented_all_dimensions k a n s q
  refine ⟨L,P,p,C,hC,?_⟩
  intro Ψ R M hR hM hBox hD D S V hV E hE f
  obtain ⟨Φ,hΦ,hEq,hDΦ⟩:=actual_compactPsi_unit_class Ψ R M hR hM hBox hD
  have hh:=actual_compactPsi_radius_bound Ψ Φ R hR hEq E
    (fun z i=>V z (Fin.castAdd q i)) (fun z i=>V z (Fin.natAdd s i)) f
  apply (lintegral_mono_ae (hh.mono (fun _ hx=>pow_le_pow_left' hx 2))).trans
  exact H Φ (M*R^L) (by positivity) hΦ hDΦ hV E hE f

end
end R604
