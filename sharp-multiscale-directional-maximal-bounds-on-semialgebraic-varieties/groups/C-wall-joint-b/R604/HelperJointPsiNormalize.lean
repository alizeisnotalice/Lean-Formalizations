module
public import R604.HelperAugmentedComparisonError
@[expose] public section
namespace R604
open Set Metric MeasureTheory FourierTransform
open scoped ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

def psiDilateMap (d:ℕ)(R:ℝ):Ambient d→L[ℝ] Ambient d:=R • ContinuousLinearMap.id ℝ (Ambient d)

theorem psiDilateMap_coord {d:ℕ}(R:ℝ)(y:Ambient d)(i:Fin d):
    psiDilateMap d R y i=R*y i:=rfl

def jointPsiNormalizedValue {s d:ℕ}(Ψ:AmbientPacket s)(a:Fin s→Ambient d→L[ℝ]ℝ)(B:ℝ)(y:Ambient d):ℂ:=
  jointPsiFormalValue Ψ a B (psiDilateMap d (2*B) y)

theorem jointPsiNormalizedValue_unit {s d:ℕ}(Ψ:AmbientPacket s)(a:Fin s→Ambient d→L[ℝ]ℝ)
    {B:ℝ}(hB:1≤B){y:Ambient d}(hy:jointPsiNormalizedValue Ψ a B y≠0):
    ∀i:Fin d,|y i|≤1:=by
  intro i
  by_contra! hi
  have hB0:0<B:=by linarith
  have hZ:smoothExtraCutoff (B⁻¹*((psiDilateMap d (2*B) y) i))=0:=by
    apply smoothExtraCutoff_zero
    rw [psiDilateMap_coord,show B⁻¹*(2*B*y i)=2*y i by field_simp]
    rw [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    linarith
  apply hy
  unfold jointPsiNormalizedValue jointPsiFormalValue
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hZ,mul_zero]

def jointPsiNormalizedPacket {s d:ℕ}(Ψ:AmbientPacket s)(a:Fin s→Ambient d→L[ℝ]ℝ)(B:ℝ)(hB:1≤B):
    AmbientPacket d:=
  (show HasCompactSupport (jointPsiNormalizedValue Ψ a B) from by
    apply IsCompact.of_isClosed_subset (isCompact_closedBall (0:Ambient d) ((d:ℝ)+1)) (isClosed_tsupport _)
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have H:=jointPsiNormalizedValue_unit Ψ a hB hy
    rw [mem_closedBall,dist_zero_right]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _≤∑_:Fin d,(1:ℝ):=Finset.sum_le_sum fun i _=>by rw [←sq_abs];nlinarith [H i,abs_nonneg (y i)]
      _=(d:ℝ):=by simp
      _≤((d:ℝ)+1)^2:=by nlinarith [Nat.cast_nonneg (α:=ℝ) d]
    ).toSchwartzMap ((jointPsiFormalValue_smooth Ψ a B).comp (psiDilateMap d (2*B)).contDiff)

theorem jointPsiNormalizedPacket_apply {s d:ℕ}(Ψ:AmbientPacket s)(a:Fin s→Ambient d→L[ℝ]ℝ)
    (B:ℝ)(hB:1≤B)(y:Ambient d):
    jointPsiNormalizedPacket Ψ a B hB y=jointPsiNormalizedValue Ψ a B y:=rfl

theorem jointPsiNormalizedPacket_unit {s d:ℕ}(Ψ:AmbientPacket s)(a:Fin s→Ambient d→L[ℝ]ℝ)
    (B:ℝ)(hB:1≤B):JointPsiUnitSupport (jointPsiNormalizedPacket Ψ a B hB):=
  fun y hy=>jointPsiNormalizedValue_unit Ψ a hB hy

theorem jointPsiNormalized_derivative_bound {s d:ℕ}(Ψ:AmbientPacket s)(N:ℕ)(Q:ℝ)(hQ:1≤Q):
    ∃A:ℝ,0≤A∧∀(a:Fin s→Ambient d→L[ℝ]ℝ)(B:ℝ)(hB:1≤B),(∀i,‖a i‖≤Q)→
    ∀j≤N,∀y,‖iteratedFDeriv ℝ j (jointPsiNormalizedPacket Ψ a B hB) y‖≤A*(2*B)^j:=by
  obtain ⟨A,hA,H⟩:=jointPsiFormal_derivative_uniform (d:=d) Ψ N Q hQ
  refine ⟨A,hA,fun a B hB ha j hj y=>?_⟩
  let L:=psiDilateMap d (2*B)
  let F:=jointPsiFormalPacket Ψ a B hB
  change ‖iteratedFDeriv ℝ j ((jointPsiNormalizedPacket Ψ a B hB):Ambient d→ℂ) y‖≤_
  have heq:(jointPsiNormalizedPacket Ψ a B hB:Ambient d→ℂ)=Function.comp (F:Ambient d→ℂ) L:=by
    funext x;rfl
  rw [heq,L.iteratedFDeriv_comp_right (F.smooth ⊤) y (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hL:‖L‖≤2*B:=by
    unfold L psiDilateMap
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith:0≤2*B)]
    simpa using mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=Ambient d)) (by linarith:0≤2*B)
  exact mul_le_mul (H a B hB ha j hj (L y)) (pow_le_pow_left₀ (norm_nonneg _) hL j) (by positivity) hA

end
end R604
