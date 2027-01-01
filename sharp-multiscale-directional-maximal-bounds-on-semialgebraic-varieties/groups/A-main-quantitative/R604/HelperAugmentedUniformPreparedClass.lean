module
public import R604.HelperAugmentedPreparedHigherClass
public import R604.ActualUniformPreparedGroupBound
@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
universe u
set_option maxHeartbeats 3000000

theorem actual_uniform_prepared_augmented_class (m n s q L P0:ℕ)(hm:1≤m)
    (Q pL:ℕ[X])(CL:ℝ≥0∞)(hCL:CL≠⊤)
    (hInd:AugmentedGroupSquareClass m n (s*(n+1)) q m L P0 pL CL):
    ∃LL PP:ℕ,∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧
    ∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→JointPsiUnitSupport Ψ→jointPsiDerivativeClass Ψ LL M→
    ∀{D:ℕ}{α:Type u}[Fintype α](P:SamplingPreparedCell m (n+1) (s+q) D α)(hQ:P.K≤((Q.eval D:ℕ):ℝ))
      (hN:1≤Fintype.card α)(f:AmbientL2 (n+1)),
      (∫⁻x,(augmentedPsiMaxRat Ψ Finset.univ (augmentedSmoothOriginal P) (augmentedSignOriginal P) f x)^2∂volume)≤
        C*(ENNReal.ofReal (M+1))^PP*((p.eval D:ℕ):ℝ≥0∞)*groupScaleSquared (m+1) (Fintype.card α)*ENNReal.ofReal ‖f‖^2:=by
  have hSpec:∀b:Fin (s+q)→Fin (n+1),∃LL PP:ℕ,∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧
    ∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→JointPsiUnitSupport Ψ→jointPsiDerivativeClass Ψ LL M→
    ∀{D:ℕ}{α:Type u}[Fintype α](P:SamplingPreparedCell m (n+1) (s+q) D α)(hb:P.b=fun i=>(b i).val)
      (hQ:P.K≤((Q.eval D:ℕ):ℝ))(hN:1≤Fintype.card α)(f:AmbientL2 (n+1)),
      (∫⁻x,(augmentedPsiMaxRat Ψ Finset.univ (augmentedSmoothOriginal P) (augmentedSignOriginal P) f x)^2∂volume)≤
        C*(ENNReal.ofReal (M+1))^PP*((p.eval D:ℕ):ℝ≥0∞)*groupScaleSquared (m+1) (Fintype.card α)*ENNReal.ofReal ‖f‖^2:=by
    intro b
    by_cases hm1:m=1
    · subst m
      obtain ⟨LL,PP,p,C,hC,H⟩:=actual_augmented_prepared_twoDimensional_polynomial_class n s q (fun i=>(b i).val) Q
      refine ⟨LL,PP,p,C,hC,?_⟩
      intro Ψ M hM hΨ hD D α _ P hb hQ hN f
      simpa only [groupScaleSquared_two] using H Ψ M hM hΨ hD P hb hQ hN f
    · exact actual_prepared_augmented_higher_class m n s q L P0 (by omega) (fun i=>(b i).val) Q pL CL hCL hInd
  choose LL PP p C hC H using hSpec
  let pAll:ℕ[X]:=∑b:Fin (s+q)→Fin (n+1),p b
  let CAll:ℝ≥0∞:=∑b:Fin (s+q)→Fin (n+1),C b
  let LAll:=Finset.univ.sup LL
  let PAll:=Finset.univ.sup PP
  refine ⟨LAll,PAll,pAll,CAll,by unfold CAll;exact ENNReal.sum_ne_top.mpr (fun b _=>hC b),?_⟩
  intro Ψ M hM hΨ hMD D α _ P hQ hN f
  have hNon:(Finset.univ:Finset α).Nonempty:=Finset.one_le_card.mp (by simpa using hN)
  obtain ⟨z,hz⟩:=hNon
  have hLen:∀i:Fin (s+q),P.b i<n+1:=by intro i;rw [←P.hb z i];exact (P.D z i).length_lt_dim (P.hac z)
  let b:Fin (s+q)→Fin (n+1):=fun i=>⟨P.b i,hLen i⟩
  have hb:P.b=fun i=>(b i).val:=rfl
  have hP:(p b).eval D≤pAll.eval D:=by
    unfold pAll
    rw [Polynomial.eval_finsetSum]
    exact Finset.single_le_sum (f:=fun i=>(p i).eval D) (fun _ _=>Nat.zero_le _) (Finset.mem_univ b)
  have hB:(C b)≤CAll:=Finset.single_le_sum (f:=C) (fun _ _=>zero_le) (Finset.mem_univ b)
  have hLL:LL b≤LAll:=Finset.le_sup (Finset.mem_univ b)
  have hPP:PP b≤PAll:=Finset.le_sup (Finset.mem_univ b)
  have hMD':jointPsiDerivativeClass Ψ (LL b) M:=fun j hj y=>hMD j (hj.trans hLL) y
  have hA:1≤ENNReal.ofReal (M+1):=by simpa using ENNReal.ofReal_le_ofReal (show 1≤M+1 by linarith)
  exact (H b Ψ M hM hΨ hMD' P hb hQ hN f).trans
    (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hB (pow_le_pow_right' hA hPP)) (by exact_mod_cast hP)) le_rfl) le_rfl)

end
end R604
