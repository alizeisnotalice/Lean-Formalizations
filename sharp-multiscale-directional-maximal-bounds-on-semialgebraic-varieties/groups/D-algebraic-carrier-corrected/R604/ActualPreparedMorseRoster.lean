module
public import R604.ActualPreparedWallMorsePoint

@[expose] public section
namespace R604
open Set Filter MvPolynomial MeasureTheory
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_chart_box_projection_bound {n m:ℕ}(e:Fin m↪Fin n)(R:ℝ):
    ∃M:ℝ,1≤M∧∀z∈criticalClosedBox n R,‖coordinateProjection e z‖≤M:=by
  let f:Ambient n→ℝ:=fun z=>‖coordinateProjection e z‖
  have hf:Continuous f:=(cadFreeCoordinateCLM e).continuous.norm
  have H: BddAbove (f '' criticalClosedBox n R):=
    ((criticalClosedBox_compact n R).image hf).bddAbove
  obtain ⟨M,hM⟩:=H
  exact ⟨max 1 M,le_max_left _ _,fun z hz=>(hM ⟨z,hz,rfl⟩).trans (le_max_right _ _)⟩

/-- Every finite roster of different original wall components yields
different REGULAR gradient roots on the free-coordinate chart, for one
common small perturbing linear form and common coercive penalty. -/
theorem actual_prepared_wall_morse_roster {n L:ℕ}{S:Set (Ambient n)}
    (A:CADFreeChart S)(b:SAExpr A.m)(hb:b.denotation=A.U)
    (Q:MvPolynomial (Fin n) ℝ)(hP:(A.barrierWall b Q).totalDegree≤L)
    (T:Set (actualTopologicalComponents {y∈A.U|saEval Q (A.f y)≠0}))[Fintype T]:
    ∃ε:ℝ,0<ε∧∃ell:Ambient A.m,∃g:T→Ambient A.m,Function.Injective g∧
      ∀x:T,g x∈A.U∧
        let f:Ambient A.m→ℝ:=fun y=>saEval (penalizedWallPolynomial (A.barrierWall b Q) L ε) (A.f y)
        actualFreeGradient f (g x)=ell∧
        ∃B:Ambient A.m≃L[ℝ]Ambient A.m,
          HasFDerivAt (actualFreeGradient f) B.toContinuousLinearMap (g x):=by
  let U: Set (Ambient A.m):={y∈A.U|saEval Q (A.f y)≠0}
  let P:=A.barrierWall b Q
  have hOpen:IsOpen U:=A.wall_domain_open Q
  have hDense:=actual_nonzero_polynomial_dense_complement b.cutPolynomial b.cutPolynomial_ne_zero
  have hRep:∀K:T,∃y∈K.val.val,saEval P (A.f y)≠0:=by
    intro K
    obtain ⟨x,hx,hK⟩:=K.val.property
    have hKO:IsOpen K.val.val:=hK.symm ▸ hOpen.connectedComponentIn
    have hN:K.val.val.Nonempty:=⟨x,hK.symm ▸ mem_connectedComponentIn hx⟩
    obtain ⟨y,hy,hCut⟩:=(dense_iff_inter_open.mp hDense) K.val.val hKO hN
    have hyU:y∈U:=connectedComponentIn_subset U x (hK ▸ hy)
    refine ⟨y,hy,?_⟩
    unfold P
    rw [A.barrierWall_eval,A.inverse_coordinates y hyU.1]
    exact mul_ne_zero hyU.2 hCut
  choose r hr hR using hRep
  obtain ⟨ε,R,hε,hR1,hDom,hW⟩:=
    actual_wall_finite_witness_parameters (L:=L) P (fun K=>A.f (r K)) hR
  let F:=saEval (penalizedWallPolynomial P L ε)
  let f:Ambient A.m→ℝ:=fun y=>F (A.f y)
  have hf:AnalyticOnNhd ℝ f A.U:=fun y hy=>
    analytic_saEval_of_coord A.f y (A.analytic_coordinates y hy) _
  have hPos:∀K:T,0<F (A.f (r K)):=fun K=>(hW K).2
  obtain ⟨η,hη,hηW⟩:=finite_uniform_positive (Finset.univ:Finset T)
    (fun K=>F (A.f (r K))/4) (fun K _=>by have H:=hPos K; positivity)
  obtain ⟨M,hM,hBox⟩:=actual_chart_box_projection_bound A.e R
  obtain ⟨ell,hEll,hRegular⟩:=actual_exists_small_regular_gradient_value f A.U hf
    (η/(M+1)) (by positivity)
  have hSmall:∀z∈criticalClosedBox n R,|innerSL ℝ ell (coordinateProjection A.e z)|<η:=by
    intro z hz
    have H:|innerSL ℝ ell (coordinateProjection A.e z)|≤‖ell‖*‖coordinateProjection A.e z‖:=by
      have HH:=(innerSL ℝ ell).le_opNorm (coordinateProjection A.e z)
      rw [innerSL_apply_norm,Real.norm_eq_abs] at HH
      exact HH
    apply H.trans_lt
    have HH:‖ell‖*(M+1)<η:=(lt_div_iff₀ (by positivity)).mp hEll
    have H2:‖ell‖*‖coordinateProjection A.e z‖≤‖ell‖*(M+1):=
      mul_le_mul_of_nonneg_left ((hBox z hz).trans (by linarith)) (norm_nonneg _)
    exact H2.trans_lt HH
  have hHit:∀K:T,∃y∈K.val.val,actualFreeGradient f y=ell:=by
    intro K
    obtain ⟨x,hx,hK⟩:=K.val.property
    have hrU:r K∈U:=connectedComponentIn_subset U x (hK ▸ hr K)
    have hK':K.val.val=connectedComponentIn U (r K):=
      hK.trans (connectedComponentIn_eq (hK ▸ hr K))
    have hPos2:2*η<F (A.f (r K)):=by
      have H:=hηW K (Finset.mem_univ K)
      linarith
    obtain ⟨y,hy,hGrad⟩:=actual_prepared_wall_component_morse_point A b hb Q hP ε R η
      hε hR1 hη hDom ell hSmall (r K) hrU.1 hrU.2 (hW K).1 hPos2
    exact ⟨y,hK'.symm ▸ hy,hGrad⟩
  choose g hg hgG using hHit
  have hgInj:Function.Injective g:=by
    intro K K' h
    apply Subtype.ext
    apply Subtype.ext
    obtain ⟨x,hx,hK⟩:=K.val.property
    obtain ⟨y,hy,hK'⟩:=K'.val.property
    calc
      K.val.val=connectedComponentIn U x:=hK
      _=connectedComponentIn U (g K):=connectedComponentIn_eq (hK ▸ hg K)
      _=connectedComponentIn U (g K'):=by rw [h]
      _=connectedComponentIn U y:=(connectedComponentIn_eq (hK' ▸ hg K')).symm
      _=K'.val.val:=hK'.symm
  refine ⟨ε,hε,ell,g,hgInj,?_⟩
  intro K
  obtain ⟨x,hx,hK⟩:=K.val.property
  have hGU:g K∈A.U:=(connectedComponentIn_subset U x (hK ▸ hg K)).1
  exact ⟨hGU,hgG K,hRegular (g K) hGU (hgG K)⟩

end
end R604
