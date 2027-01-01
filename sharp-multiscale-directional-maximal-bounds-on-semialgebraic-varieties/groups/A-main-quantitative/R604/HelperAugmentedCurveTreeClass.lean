module
public import R604.HelperAugmentedCurveDyadic
public import R604.HelperAugmentedCurveLocalClass
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

/-- Actual full binary-tree estimate on a prepared fiber: all
directions jointly, all countable positive radii, and the literal
orthogonal frequency projections with true multiplicity. -/
theorem actual_prepared_augmented_curve_tree_class (n s q m:ℕ):
    ∃N P:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→JointPsiUnitSupport Ψ→jointPsiDerivativeClass Ψ N M→∀{a c:ℝ}(D:Fin (s+q)→FiberChainData (n+1) a c) (hac:a<c)
      (hm:∀i,(D i).b<m) {N:ℕ} (t:Fin N→ℝ) (ht:StrictMono t) (hT:∀i,t i∈Ioo a c)
      (h:ℕ) (hN:N≤2^h) (f:AmbientL2 (n+1)),
      (∫⁻x,(augmentedPsiMaxRat Ψ (Finset.univ.image t) (curveDirections (augmentedCurveSmooth (q:=q) D)) (curveDirections (augmentedCurveSign (s:=s) D)) f x)^2∂volume)≤
        C*(ENNReal.ofReal (M+1))^P*((h+1:ℕ):ℝ≥0∞)^2*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨N0,P0,C,hC,H⟩:=actual_augmented_curve_local_class n s q m
  let B:ℝ:=1+2*((s+q:ℕ):ℝ)*m^2
  let A0:ℝ≥0∞:=C*ENNReal.ofReal B
  refine ⟨N0,P0,A0,by dsimp [A0];finiteness,fun Ψ M hM hΨ hD {a c} D hac hm N t ht hT h hN f=>?_⟩
  let A:=A0*(ENNReal.ofReal (M+1))^P0
  have hLevel:∀k≤h,(∫⁻x,augmentedCurveLevelSq Ψ D hac t h k f x∂volume)≤A*ENNReal.ofReal ‖f‖^2:=by
    intro k hk
    unfold augmentedCurveLevelSq
    rw [lintegral_finsetSum _ (fun q _=>(augmentedPsiMaxRat_measurable _ _ _ _ _).pow_const 2)]
    have hLocal:=fun q hq=>H Ψ M hM hΨ hD D hac hm (curveNodeLower_le_upper ht hq)
      (by unfold curveNodeLower curveTimeAt; rw [dif_pos ((curveNode_bounds hq).1.trans_lt (curveNode_bounds hq).2)]; exact Ioo_subset_Icc_self (hT _))
      (by unfold curveNodeUpper curveTimeAt; rw [dif_pos (curveNode_bounds hq).2]; exact Ioo_subset_Icc_self (hT _))
      (curveNodeLabels t k q) (fun z hz=>curveNodeLabels_interval ht hz)
      (curveNodeInput D hac t h k q f) (curveNodeInput_projection_zero D hac ht h k q hq f)
    apply (Finset.sum_le_sum hLocal).trans
    rw [←Finset.mul_sum]
    have hE:=curveNodeInput_level_energy D hac hm ht hT h k hN hk f
    have H':(∑q∈curveLevelNodes N k,ENNReal.ofReal ‖curveNodeInput D hac t h k q f‖^2)≤
      ENNReal.ofReal B*ENNReal.ofReal ‖f‖^2:=by
      have h':=ENNReal.ofReal_le_ofReal hE
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _),ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (norm_nonneg _)] at h'
      simp only [ENNReal.ofReal_pow (norm_nonneg _)] at h'
      exact h'
    exact (mul_le_mul' le_rfl H').trans_eq (by unfold A A0;ring)
  apply (lintegral_mono_ae (augmentedCurveDyadic_pointwise Ψ D hac t h f)).trans
  rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun k _=>augmentedCurveLevelSq_measurable Ψ D hac t h k f)),
    lintegral_finsetSum _ (fun k _=>augmentedCurveLevelSq_measurable Ψ D hac t h k f)]
  calc
    _≤((h+1:ℕ):ℝ≥0∞)*∑k∈Finset.range (h+1),A*ENNReal.ofReal ‖f‖^2:=
      mul_le_mul' le_rfl (Finset.sum_le_sum (fun k hk=>hLevel k (by have h:=Finset.mem_range.mp hk;omega)))
    _=_:=by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,pow_two]
      unfold A; simp only [pow_two];ac_rfl


end
end R604
