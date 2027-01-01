module
public import R604.ActualUniformPreparedGroupBound
public import R604.ActualGroupChartCollection

@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

/-- The actual arbitrary-ambient graph chart cover transfers the
free-dimensional estimates to any semialgebraic carrier of bounded
intrinsic dimension, without changing the actual directional group
norm or losing any original finite labels. -/
theorem actual_group_chart_bound_receiver (a n s k:ℕ)
    (hLocal:∀m≤k,∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧GroupSquareBound m n s m p C):
    ∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧GroupSquareBound a n s k p C:=by
  have hE:∀i:Fin (k+1),∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧GroupSquareBound i.val n s i.val p C:=
    fun i=>hLocal i.val (by omega)
  choose p C hC HP using hE
  let P:ℕ[X]:=∑i:Fin (k+1),(p i).comp (groupChartBudgetPoly a (n+1) s i.val)
  let B:ℝ≥0∞:=∑i:Fin (k+1),C i
  refine ⟨cadBudgetPoly a*P,196*B,by exact ENNReal.mul_ne_top (by norm_num) (ENNReal.sum_ne_top.mpr (fun i _=>hC i)),?_⟩
  intro D S V H E hES f
  by_cases hN:E.Nonempty
  · obtain ⟨F,hFC,hCov,hChart⟩:=actual_group_chart_collection H E id hES
    let N:=E.card
    let U:=groupScaleSquared k N*ENNReal.ofReal ‖f‖^2
    have hEach:∀A∈F,(∫⁻x,(groupMaximal (chartPieceLabels E id A) (fun z=>V z) f x)^2∂volume)≤
        196*B*((P.eval D:ℕ):ℝ≥0∞)*U:=by
      intro A hA
      obtain ⟨m,hm,T,W,J,hG,hJ,hJC,hEq⟩:=hChart A hA
      have hJN:J.card≤E.card:=hJC.trans (Finset.card_filter_le _ _)
      let i:Fin (k+1):=⟨m,by omega⟩
      rw [show groupMaximal (chartPieceLabels E id A) (fun z=>V z)=groupMaximal J W from hEq]
      have H:=HP i hG J hJ f
      have hP:(p i).eval ((groupChartBudgetPoly a (n+1) s i.val).eval D)≤P.eval D:=by
        unfold P
        rw [Polynomial.eval_finsetSum]
        simpa only [Polynomial.eval_comp] using
          Finset.single_le_sum (f:=fun i:Fin (k+1)=>((p i).comp (groupChartBudgetPoly a (n+1) s i.val)).eval D)
            (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
      have hB:C i≤B:=Finset.single_le_sum (f:=C) (fun _ _=>zero_le) (Finset.mem_univ i)
      have hScale:groupScaleSquared m J.card≤196*groupScaleSquared k N:=
        (groupScaleSquared_mono_labels m _ _ hJN).trans (groupScaleSquared_dim_mono hm (Finset.one_le_card.mpr hN))
      have hP':(((p i).eval ((groupChartBudgetPoly a (n+1) s m).eval D):ℕ):ℝ≥0∞)≤((P.eval D:ℕ):ℝ≥0∞):=by
        exact_mod_cast hP
      exact H.trans ((mul_le_mul' (mul_le_mul' (mul_le_mul' hB hP') hScale) le_rfl).trans_eq (by dsimp [U];ring))
    apply (lintegral_mono (groupMaximal_biUnion_square E F (chartPieceLabels E id) hCov V f)).trans
    rw [lintegral_finsetSum' _ (fun A _=>(groupMaximalL2_aemeasurable (chartPieceLabels E id A) V f).pow_const 2)]
    calc
      _≤∑A∈F,196*B*((P.eval D:ℕ):ℝ≥0∞)*U:=Finset.sum_le_sum hEach
      _=196*B*((F.card:ℝ≥0∞)*((P.eval D:ℕ):ℝ≥0∞))*U:=by rw [Finset.sum_const,nsmul_eq_mul];ring
      _≤_:=by
        simp only [Polynomial.eval_mul,Nat.cast_mul,cadBudgetPoly_eval]
        have hFC':(F.card:ℝ≥0∞)≤(cadBudget a D:ℝ≥0∞):=by exact_mod_cast hFC
        calc
          _≤196*B*(((cadBudget a D:ℕ):ℝ≥0∞)*((P.eval D:ℕ):ℝ≥0∞))*U:=by
            exact mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' hFC' le_rfl)) le_rfl
          _=_:=by dsimp [U,N];ring
  · have h:E=∅:=Finset.not_nonempty_iff_eq_empty.mp hN
    subst E
    simp [groupMaximal]

end
end R604
