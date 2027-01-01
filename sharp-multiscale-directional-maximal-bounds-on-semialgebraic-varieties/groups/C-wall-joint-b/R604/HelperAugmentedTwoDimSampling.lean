module
public import R604.HelperAugmentedGeneralCurveClass
public import R604.HelperAugmentedSamplingBound
@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Full literal two-dimensional prepared sampling tradeoff.
Unlike the final sharp two-dimensional theorem of the manuscript,
this still contains the logarithmic one-dimensional comparison factor. -/
theorem actual_augmented_two_dim_sampling (n s q:ℕ)(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ):
    ∃N K P:ℕ,∃C A:ℝ≥0∞,C≠⊤∧A≠⊤∧∀{E r:ℕ}{α:Type*}[Finite α]
      (G:SamplingPreparedCell 1 (n+1) (s+q) E α)(Q:ℕ[X])(hQ:G.K≤((Q.eval E:ℕ):ℝ))
      (L:Finset α)(f:AmbientL2 (n+1))(hf:f≠0),
      let B:=samplingAnalyticBudget 1 (n+1) (s+q) G.b Q (augmentedRootBudget 1 (n+1) E)
      let D:=(augmentedSampleCarrierPoly 1 (n+1) s q G.b).eval E
      let J:=(augmentedSampleCountPoly 1 (n+1) s q G.b).eval E
      let T:=A*(ENNReal.ofReal B)^K*(((curveGroupCoverBudgetPoly (n+1) (s*(n+1)+q)).eval D:ℕ):ℝ≥0∞)*
        (ENNReal.ofReal (Real.log (2+L.card)))^2
      (∫⁻x,(augmentedPsiMaxRat Ψ L (augmentedSmoothOriginal G) (augmentedSignOriginal G) f x)^2∂volume)≤
        2*((2:ℝ≥0∞)^2*(Fintype.card (Fin s→Finset (Fin (s*(n+1)))):ℝ≥0∞)*
          (Fintype.card (Fin (s*(n+1))→Bool):ℝ≥0∞)*((J*(r+1):ℕ):ℝ≥0∞)*T+
          C*(ENNReal.ofReal B)^N*(L.card:ℝ≥0∞)*((r+1:ℕ):ℝ≥0∞)⁻¹)*ENNReal.ofReal ‖f‖^2:=by
  let d:=s*(n+1)
  obtain ⟨N,C,hC,HC⟩:=actual_augmented_sampling_bound 1 n s q Ψ hΨ
  obtain ⟨K,P,C0,hC0,H⟩:=actual_one_parameter_augmented_log_bound_class n d q
  obtain ⟨A,hA,HA⟩:=actual_normalized_term_derivative_transfer s d K
  let M:ℝ:=∑j∈Finset.range (K+1),SchwartzMap.seminorm ℝ 0 j Ψ
  have hM:0≤M:=by dsimp [M];positivity
  have hMD:jointPsiDerivativeClass Ψ K M:=by
    intro j hj y
    exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ Ψ j y).trans
      (Finset.single_le_sum (f:=fun j=>SchwartzMap.seminorm ℝ 0 j Ψ) (fun _ _=>apply_nonneg _ _) (Finset.mem_range.mpr (by omega)))
  let R:=A*(M+1)^(d+1)*(2:ℝ)^K
  let C1:=C0*(ENNReal.ofReal (R+1))^P
  have hC1:C1≠⊤:=by unfold C1;finiteness
  refine ⟨N,K*P,P,C,C1,hC,hC1,?_⟩
  intro E r α _ G Q hQ L f hf
  dsimp only
  apply HC G Q hQ L f hf
  intro I p L0 S W hL hW hY
  let B:=samplingAnalyticBudget 1 (n+1) (s+q) G.b Q (augmentedRootBudget 1 (n+1) E)
  let hB:=samplingAnalyticBudget_ge_one 1 (n+1) (s+q) (augmentedRootBudget 1 (n+1) E) G.b Q
  let D:=(augmentedSampleCarrierPoly 1 (n+1) s q G.b).eval E
  let ψ:=normalizedTermPacket Ψ I B hB p
  let cap:=R*B^K
  have hCap:0≤cap:=by unfold cap R;positivity
  have hDψ:jointPsiDerivativeClass ψ K cap:=by
    have h:=HA Ψ M hM hMD I B hB p
    intro j hj y
    apply (h j hj y).trans_eq
    unfold cap R
    rw [mul_pow];ring
  have hlog:Real.log (2+(L0.card:ℝ))≤Real.log (2+(L.card:ℝ)):=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_left (Finset.card_le_card hL) 2)
  have hBpow:1≤B^K:=one_le_pow₀ hB
  have hCapBound:cap+1≤(R+1)*B^K:=by unfold cap; nlinarith
  have hPow:(ENNReal.ofReal (cap+1))^P≤(ENNReal.ofReal (R+1))^P*(ENNReal.ofReal B)^(K*P):=by
    apply (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hCapBound) P).trans_eq
    rw [ENNReal.ofReal_mul (by positivity),mul_pow,ENNReal.ofReal_pow (by linarith:0≤B),←pow_mul]
  apply (H ψ cap hCap (normalizedTermPacket_unit Ψ I B hB p) hDψ hW L0 G.y hY f).trans
  apply (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hPow) le_rfl)
    (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hlog) 2)) le_rfl).trans_eq
  unfold C1
  ring

end
end R604
