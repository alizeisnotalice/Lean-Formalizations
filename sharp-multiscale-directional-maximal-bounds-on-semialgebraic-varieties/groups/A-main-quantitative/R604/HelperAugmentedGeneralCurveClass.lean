module
public import R604.HelperAugmentedCurvePieceClass
public import R604.ActualGroupScaleL2
public import R604.ActualConflictCurveGroup
public import R604.ActualCurveCoverPolynomial

@[expose] public section
namespace R604
open Set MeasureTheory
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

/-- Unconditional actual one-parameter semialgebraic group logarithmic
bound.  All original labels (including repeats and zero components)
are covered, and the fixed-degree quantitative factor is explicit. -/
theorem actual_one_parameter_augmented_log_bound_class (n s q:ℕ):
    ∃N P:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→JointPsiUnitSupport Ψ→jointPsiDerivativeClass Ψ N M→∀{D:ℕ}{S:Set (Ambient 1)}{V:Ambient 1→Fin (s+q)→Ambient (n+1)}
      (H:GroupCarrier D 1 S V){α:Type*}(E:Finset α)(y:α→Ambient 1)(hy:∀z∈E,y z∈S)(f:AmbientL2 (n+1)),
      (∫⁻x,(augmentedPsiMaxRat Ψ E (fun z i=>V (y z) (Fin.castAdd q i)) (fun z i=>V (y z) (Fin.natAdd s i)) f x)^2∂volume)≤
        C*(ENNReal.ofReal (M+1))^P*(((curveGroupCoverBudgetPoly (n+1) (s+q)).eval D:ℕ):ℝ≥0∞)*
          (ENNReal.ofReal (Real.log (2+E.card)))^2*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨N,P,C,hC,HC⟩:=actual_joint_augmented_curve_piece_class n s q
  refine ⟨N,P,C,hC,?_⟩
  intro Ψ M hM hΨ hD D S V H α E y hy f
  let A0:=C*(ENNReal.ofReal (M+1))^P
  change _≤A0*_*_*_
  obtain ⟨A,hAS,hAD,hA⟩:=actual_one_parameter_group_coordinates H
  let t:=fun z=>(y z) 0
  have hY:∀z,scalarPoint (t z)=y z:=by
    intro z;ext i;fin_cases i;rfl
  let v:=fun u=>V (scalarPoint u)
  obtain ⟨F,hF,hCov,hPieces⟩:=actual_joint_curve_cover (Nat.succ_pos n) E t v
    (fun z hz=>by change scalarPoint (t z)∈S;rw [hY];exact hy z hz) A hAS hAD hA
  have hEq:(fun z i=>V (y z) (Fin.castAdd q i))=(fun z i=>v (t z) (Fin.castAdd q i)):=by funext z i;dsimp [v];rw [hY]
  have hEq2:(fun z i=>V (y z) (Fin.natAdd s i))=(fun z i=>v (t z) (Fin.natAdd s i)):=by funext z i;dsimp [v];rw [hY]
  rw [hEq,hEq2]
  apply (lintegral_mono (augmentedPsiMaxRat_cover_square Ψ E F hCov (fun z i=>v (t z) (Fin.castAdd q i)) (fun z i=>v (t z) (Fin.natAdd s i)) f)).trans
  rw [lintegral_finsetSum' _ (fun J _=>(augmentedPsiMaxRat_measurable Ψ J _ _ f).aemeasurable.pow_const 2)]
  have hSub:∀J∈F,J⊆E:=by
    intro J hJ z hz
    rw [←hCov]
    exact Finset.mem_biUnion.mpr ⟨J,hJ,hz⟩
  have hLog:∀J∈F,Real.log (2+(J.card:ℝ))≤Real.log (2+(E.card:ℝ)):=by
    intro J hJ
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_left (Finset.card_le_card (hSub J hJ)) 2)
  calc
    _≤∑J∈F,A0*(ENNReal.ofReal (Real.log (2+E.card)))^2*ENNReal.ofReal ‖f‖^2:=
      Finset.sum_le_sum fun J hJ=>(HC Ψ M hM hΨ hD J t v (hPieces J hJ) f).trans
        (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hLog J hJ)) 2)) le_rfl)
    _=A0*(F.card:ℝ≥0∞)*(ENNReal.ofReal (Real.log (2+E.card)))^2*ENNReal.ofReal ‖f‖^2:=by
      rw [Finset.sum_const,nsmul_eq_mul];ac_rfl
    _≤_:=by
      rw [curveGroupCoverBudgetPoly_eval]
      exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (by exact_mod_cast hF)) le_rfl) le_rfl

end
end R604
