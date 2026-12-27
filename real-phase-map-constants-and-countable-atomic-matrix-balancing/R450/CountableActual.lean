module

public import R450.ActualAtomicCB

@[expose] public section
namespace R450
open Matrix Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace Finset
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {𝕜:Type*}[RCLike 𝕜]
variable {H K:Type*}[NormedAddCommGroup H][InnerProductSpace 𝕜 H][CompleteSpace H]
  [NormedAddCommGroup K][InnerProductSpace 𝕜 K][CompleteSpace K]

lemma actual_scalar_series (T:ℕ→H→L[𝕜]K)(hC:countablePhaseNorm T<⊤)
    (z:ℕ→𝕜)(hz:BoundedPhase z)(x:H):Summable (fun i=>z i•T i x):=by
  apply atomic_phase_summable_of_uniform_bound T z x (countablePhaseNorm T).toReal _ hz
  intro F w hw
  rw [←Finset.sum_attach]
  exact countablePhase_bound T hC F (fun i=>w i.1) (fun i=>hw i.1)

/-- The infinite amplified operator is precisely the matrix whose entries
are the bounded scalar atomic maps, not just an unrelated indexed sum. -/
theorem atomicAmpOperator_entries (T:ℕ→H→L[𝕜]K)(hC:countablePhaseNorm T<⊤)
    {M:ℝ}(hM:0≤M)(h:UniformAmpBound T M)(l:ℕ)(W:AmpContractions 𝕜 l)
    (X:HTuple l H)(a:Fin l):
    atomicAmpOperator T hM h l W X a=∑b,∑'i,W.1 i a b•T i (X b):=by
  let P:=PiLp.proj (𝕜:=𝕜) 2 (fun _:Fin l=>K) a
  change P (atomicAmpOperator T hM h l W X)=_
  rw [atomicAmpOperator_apply,P.map_tsum (atomic_amp_summable T hM h l W X)]
  have he (i:ℕ):P (ampVector (T i) (W.1 i) X)=∑b,W.1 i a b•T i (X b):=rfl
  simp_rw [he]
  rw [Summable.tsum_finsetSum]
  intro b hb
  exact actual_scalar_series T hC _ ⟨1,zero_le_one,fun i=>
    (Matrix.norm_apply_le_l2_opNorm _ _ _).trans (W.2 i)⟩ _

/-- Genuine continuity of the scalar atomic maps for arbitrary bounded
phases, obtained as a scalar compression of the actual matrix-level map. -/
theorem actual_scalar_operator (T:ℕ→H→L[𝕜]K)(hC:countablePhaseNorm T<⊤)
    {M:ℝ}(hM:0≤M)(h:UniformAmpBound T M)(z:ℕ→𝕜)(hz:BoundedPhase z):
    ∃Φ:H→L[𝕜]K,∀x,Φ x=∑'i,z i•T i x:=by
  obtain ⟨B,hB,hzB⟩:=hz
  let a:=B+1
  have ha:0<a:=by dsimp [a];linarith
  let W:AmpContractions 𝕜 1:=⟨fun i=>Matrix.diagonal (fun _=>(a:𝕜)⁻¹*z i),fun i=>by
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    rw [norm_mul,norm_inv,RCLike.norm_ofReal,abs_of_pos ha]
    have h:‖z i‖≤a:=(hzB i).trans (by dsimp [a];linarith)
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ha.le)).trans_eq (inv_mul_cancel₀ ha.ne')⟩
  let J:H→L[𝕜]HTuple 1 H:=(PiLp.continuousLinearEquiv 2 𝕜 (fun _:Fin 1=>H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun _=>ContinuousLinearMap.id 𝕜 H)
  let P:=PiLp.proj (𝕜:=𝕜) 2 (fun _:Fin 1=>K) 0
  let Φ: H→L[𝕜]K:=(a:𝕜)•(P ∘L atomicAmpOperator T hM h 1 W ∘L J)
  refine ⟨Φ,?_⟩
  intro x
  change (a:𝕜)•(atomicAmpOperator T hM h 1 W (J x) 0)=_
  rw [atomicAmpOperator_entries T hC hM h]
  simp only [Fintype.sum_unique,Fin.default_eq_zero]
  have hSm:=actual_scalar_series T hC (fun i=>W.1 i 0 0)
    ⟨1,zero_le_one,fun i=>(Matrix.norm_apply_le_l2_opNorm _ _ _).trans (W.2 i)⟩ x
  have hJ:(J x) 0=x:=rfl
  rw [hJ,←hSm.tsum_const_smul]
  apply tsum_congr
  intro i
  have hW:W.1 i 0 0=(a:𝕜)⁻¹*z i:=by simp [W]
  rw [hW,smul_smul,←mul_assoc,mul_inv_cancel₀ (by exact_mod_cast ha.ne'),one_mul]

variable {ks:ℕ→ℕ}

/-- Original countable atomic matrix balancing, simultaneously retaining the
actual weights, strong unconditional scalar and matrix-level convergence,
and the exact finite-subfamily complete-norm formula. -/
theorem actual_countable_balancing {r:ℕ}[NeZero r]
    (U:∀i,EuclideanSpace 𝕜 (Fin (ks i))→L[𝕜]H)
    (V:∀i,EuclideanSpace 𝕜 (Fin (ks i))→L[𝕜]K)
    (hU:∀i,Function.Injective (U i))(hV:∀i,Function.Injective (V i))
    (hr:∀i,ks i≤r)(hC:countablePhaseNorm (atomOperator U V)<⊤):
    let T:=atomOperator U V
    let M:=uniformConst 𝕜 r*(countablePhaseNorm T).toReal
    (∃ A:Internal 𝕜 ks,(∀i,(A i).PosDef) ∧
      (∀x:H,Summable (fun i=>‖matCLM (msqrt (A i)) ((U i).adjoint x)‖^2) ∧
        (∑'i,‖matCLM (msqrt (A i)) ((U i).adjoint x)‖^2)≤M*‖x‖^2) ∧
      (∀y:K,Summable (fun i=>‖matCLM (msqrt ((A i)⁻¹)) ((V i).adjoint y)‖^2) ∧
        (∑'i,‖matCLM (msqrt ((A i)⁻¹)) ((V i).adjoint y)‖^2)≤M*‖y‖^2)) ∧
    (∀z:ℕ→𝕜,BoundedPhase z→∃Φ:H→L[𝕜]K,∀x:H,Summable (fun i=>z i•T i x) ∧
      Tendsto (fun F:Finset ℕ=>∑i∈F,z i•T i x) atTop (𝓝 (Φ x)) ∧ Φ x=∑'i,z i•T i x) ∧
    (∀l:ℕ,∀W:AmpContractions 𝕜 l,∀X:HTuple l H,Summable (fun i=>ampVector (T i) (W.1 i) X)) ∧
    infiniteAtomicCB T≤ENNReal.ofReal M ∧ infiniteAtomicCB T=⨆F:Finset ℕ,finiteAtomicCB T F:=by
  dsimp only
  let T:=atomOperator U V
  let M:=uniformConst 𝕜 r*(countablePhaseNorm T).toReal
  have hM:0≤M:=by
    have hB:=gammaMean_pos 𝕜 (by norm_num:0<1)
    have hR:=gammaMean_pos 𝕜 (Nat.pos_of_ne_zero (NeZero.ne r))
    unfold M uniformConst
    positivity
  obtain ⟨Z,hZ,hUq,hVq⟩:=countable_matrix_selection U V hU hV hr hC
  have hA:∀i,(Z.1 i).PosDef:=fun i=>(hZ i).1.posDef_iff_isUnit.mpr
    (isUnit_iff_exists_inv.mpr ⟨Z.2 i,(hZ i).2.2⟩)
  have hInv (i:ℕ):Z.2 i=(Z.1 i)⁻¹:=(Matrix.inv_eq_right_inv (hZ i).2.2).symm
  have hU' (F:Finset ℕ)(x:H):∑i∈F,‖(weightedFactor U Z.1 i).adjoint x‖^2≤M*‖x‖^2:=by
    simp_rw [weightedFactor_adjoint,←quadratic_sqrt_norm (hZ _).1]
    exact hUq F x
  have hV' (F:Finset ℕ)(y:K):∑i∈F,‖(weightedFactor V Z.2 i).adjoint y‖^2≤M*‖y‖^2:=by
    simp_rw [weightedFactor_adjoint,←quadratic_sqrt_norm (hZ _).2.1]
    exact hVq F y
  have h:UniformAmpBound T M:=fun l W F X=>finite_weighted_amplification U V hZ hM hU' hV' W.1 W.2 F X
  refine ⟨⟨Z.1,hA,?_,?_⟩,?_,?_,infiniteCB_le_bound T hM h,infiniteCB_eq_finiteCB T hM h⟩
  · intro x
    have hS:=summable_of_sum_le (fun i=>sq_nonneg (‖(weightedFactor U Z.1 i).adjoint x‖)) (fun F=>hU' F x)
    simpa only [weightedFactor_adjoint] using And.intro hS (hS.tsum_le_of_sum_le (fun F=>hU' F x))
  · intro y
    have hS:=summable_of_sum_le (fun i=>sq_nonneg (‖(weightedFactor V Z.2 i).adjoint y‖)) (fun F=>hV' F y)
    simpa only [weightedFactor_adjoint,hInv] using And.intro hS (hS.tsum_le_of_sum_le (fun F=>hV' F y))
  · intro z hz
    obtain ⟨Φ,hΦ⟩:=actual_scalar_operator T hC hM h z hz
    refine ⟨Φ,?_⟩
    intro x
    have hs:=actual_scalar_series T hC z hz x
    refine ⟨hs,?_,hΦ x⟩
    rw [hΦ]
    exact hs.hasSum
  · exact atomic_amp_summable T hM h

end
end R450
