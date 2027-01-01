module
public import R604.HelperAugmentedScaleClass
public import R604.HelperAugmentedGeneralCurveClass
public import R604.HelperAugmentedGroupChartCollection

@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

theorem augmentedPsiMaxRat_biUnion_square {n s q:ℕ}{α β:Type*}(Ψ:AmbientPacket s)
    (E:Finset α)(F:Finset β)(B:β→Finset α)(hF:F.biUnion B=E)(v:α→Fin s→Ambient n)(u:α→Fin q→Ambient n)
    (f:AmbientL2 n)(x:Ambient n):
    (augmentedPsiMaxRat Ψ E v u f x)^2≤∑J∈F,(augmentedPsiMaxRat Ψ (B J) v u f x)^2:=by
  simp_rw [augmentedPsiMaxRat,ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)]
  apply iSup_le;intro z
  apply iSup_le;intro hz
  rw [←hF] at hz
  obtain ⟨J,hJ,hzJ⟩:=Finset.mem_biUnion.mp hz
  apply iSup_le;intro r
  apply iSup_le;intro hr
  let W:=fun K:β=>(augmentedPsiMaxRat Ψ (B K) v u f x)^2
  apply LE.le.trans (b:=W J)
  · unfold W augmentedPsiMaxRat
    simp_rw [ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)]
    exact le_iSup_of_le z (le_iSup_of_le hzJ (le_iSup_of_le r (le_iSup_of_le hr le_rfl)))
  · simpa [W,augmentedPsiMaxRat,ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)] using
      Finset.single_le_sum (f:=W) (fun _ _=>zero_le) hJ

/-- The actual arbitrary-ambient graph chart cover transfers the
free-dimensional estimates to any semialgebraic carrier of bounded
intrinsic dimension, without changing the actual directional group
norm or losing any original finite labels. -/
theorem actual_augmented_group_chart_bound_receiver (a n s q k:ℕ)
    (hLocal:∀m≤k,∃L P0:ℕ,∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧AugmentedGroupSquareClass m n s q m L P0 p C):
    ∃L P0:ℕ,∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧AugmentedGroupSquareClass a n s q k L P0 p C:=by
  have hE:∀i:Fin (k+1),∃L P0:ℕ,∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧AugmentedGroupSquareClass i.val n s q i.val L P0 p C:=
    fun i=>hLocal i.val (by omega)
  choose LL PP p C hC HP using hE
  let P:ℕ[X]:=∑i:Fin (k+1),(p i).comp (groupChartBudgetPoly a (n+1) (s+q) i.val)
  let B:ℝ≥0∞:=∑i:Fin (k+1),C i
  let LAll:=Finset.univ.sup LL
  let PAll:=Finset.univ.sup PP
  refine ⟨LAll,PAll,cadBudgetPoly a*P,196*B,by exact ENNReal.mul_ne_top (by norm_num) (ENNReal.sum_ne_top.mpr (fun i _=>hC i)),?_⟩
  intro Ψ M hM hΨ hMD D S V H E hES f
  let A0:=ENNReal.ofReal (M+1)
  have hA0:1≤A0:=by simpa [A0] using ENNReal.ofReal_le_ofReal (show 1≤M+1 by linarith)
  by_cases hN:E.Nonempty
  · obtain ⟨F,hFC,hCov,hChart⟩:=actual_augmented_group_chart_collection Ψ H E id hES
    let N:=E.card
    let U:=groupScaleSquared k N*ENNReal.ofReal ‖f‖^2
    have hEach:∀A∈F,(∫⁻x,(augmentedPsiMaxRat Ψ (chartPieceLabels E id A) (fun z i=>V z (Fin.castAdd q i)) (fun z i=>V z (Fin.natAdd s i)) f x)^2∂volume)≤
        196*B*A0^PAll*((P.eval D:ℕ):ℝ≥0∞)*U:=by
      intro A hA
      obtain ⟨m,hm,T,W,J,hG,hJ,hJC,hEq⟩:=hChart A hA
      have hJN:J.card≤E.card:=hJC.trans (Finset.card_filter_le _ _)
      let i:Fin (k+1):=⟨m,by omega⟩
      simp_rw [show ∀x,augmentedPsiMaxRat Ψ (chartPieceLabels E id A) (fun z i=>V z (Fin.castAdd q i)) (fun z i=>V z (Fin.natAdd s i)) f x=augmentedPsiMaxRat Ψ J (fun z i=>W z (Fin.castAdd q i)) (fun z i=>W z (Fin.natAdd s i)) f x from fun x=>hEq f x]
      have hL:LL i≤LAll:=Finset.le_sup (Finset.mem_univ i)
      have hP0:PP i≤PAll:=Finset.le_sup (Finset.mem_univ i)
      have hD0:jointPsiDerivativeClass Ψ (LL i) M:=fun j hj y=>hMD j (hj.trans hL) y
      have H:=HP i Ψ M hM hΨ hD0 hG J hJ f
      have hP:(p i).eval ((groupChartBudgetPoly a (n+1) (s+q) i.val).eval D)≤P.eval D:=by
        unfold P
        rw [Polynomial.eval_finsetSum]
        simpa only [Polynomial.eval_comp] using
          Finset.single_le_sum (f:=fun i:Fin (k+1)=>((p i).comp (groupChartBudgetPoly a (n+1) (s+q) i.val)).eval D)
            (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
      have hB:C i≤B:=Finset.single_le_sum (f:=C) (fun _ _=>zero_le) (Finset.mem_univ i)
      have hScale:groupScaleSquared m J.card≤196*groupScaleSquared k N:=
        (groupScaleSquared_mono_labels m _ _ hJN).trans (groupScaleSquared_dim_mono hm (Finset.one_le_card.mpr hN))
      have hP':(((p i).eval ((groupChartBudgetPoly a (n+1) (s+q) m).eval D):ℕ):ℝ≥0∞)≤((P.eval D:ℕ):ℝ≥0∞):=by
        exact_mod_cast hP
      exact H.trans ((mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hB (pow_le_pow_right' hA0 hP0)) hP') hScale) le_rfl).trans_eq (by dsimp [U];ring))
    apply (lintegral_mono (augmentedPsiMaxRat_biUnion_square Ψ E F (chartPieceLabels E id) hCov (fun z i=>V z (Fin.castAdd q i)) (fun z i=>V z (Fin.natAdd s i)) f)).trans
    rw [lintegral_finsetSum' _ (fun A _=>(augmentedPsiMaxRat_measurable Ψ (chartPieceLabels E id A) _ _ f).aemeasurable.pow_const 2)]
    calc
      _≤∑A∈F,196*B*A0^PAll*((P.eval D:ℕ):ℝ≥0∞)*U:=Finset.sum_le_sum hEach
      _=196*B*A0^PAll*((F.card:ℝ≥0∞)*((P.eval D:ℕ):ℝ≥0∞))*U:=by rw [Finset.sum_const,nsmul_eq_mul];ring
      _≤_:=by
        simp only [Polynomial.eval_mul,Nat.cast_mul,cadBudgetPoly_eval]
        have hFC':(F.card:ℝ≥0∞)≤(cadBudget a D:ℝ≥0∞):=by exact_mod_cast hFC
        calc
          _≤196*B*A0^PAll*(((cadBudget a D:ℕ):ℝ≥0∞)*((P.eval D:ℕ):ℝ≥0∞))*U:=by
            exact mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' hFC' le_rfl)) le_rfl
          _=_:=by dsimp [U,N];ring
  · have h:E=∅:=Finset.not_nonempty_iff_eq_empty.mp hN
    subst E
    simp [augmentedPsiMaxRat]

end
end R604
