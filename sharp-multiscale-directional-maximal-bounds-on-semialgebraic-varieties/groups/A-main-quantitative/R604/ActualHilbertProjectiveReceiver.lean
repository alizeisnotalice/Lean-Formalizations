module
public import R604.ActualRepeatedLineCarrier
public import R604.ActualLineGroupEquality
public import R604.ActualPlaneTheorem12
@[expose] public section
namespace R604
open Set Polynomial MeasureTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_hilbert_projective_from_local (n k:ℕ)
    (hLocal:∃p:ℕ[X],∃C A:ℝ≥0∞,C≠⊤∧A≠⊤∧
      ∀D N:ℕ,1≤N→∀S:Set (Ambient (n+1)),GroupCarrier D k S (fun v (_:Fin 2)=>v)→
      ∀E:Finset (Ambient (n+1)),(∀v∈E,v∈S)→(∀v∈E,v≠0)→E.card≤N→
      ∀B:ℝ≥0∞,B≠⊤→strongOperatorNorm 2 (lineMaximal E)≤B→
      strongOperatorNorm 2 (lineHilbertMaximal E)≤
      (4*(C*(p.eval D:ℕ)*groupScaleSquared k N+A*B^2))^(1/2:ℝ)):
    ∃M:ℕ,1≤M∧∀D N:ℕ,2≤D→1≤N→∀Z:Set (Ambient (n+1)),ProjectiveCarrier D k Z→
      worstSubsetNorm Z N lineHilbertMaximal 2≤
        (M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi k N):=by
  obtain ⟨p,C,A,hC,hA,H⟩:=hLocal
  obtain ⟨K,hGrp⟩:=actual_repeated_line_group_carrier (n+1)
  obtain ⟨M,hM,hLine⟩:=actual_line_positive_l2_upper n k
  let q:ℕ[X]:=p.comp (X+Polynomial.C K)+Polynomial.C (M^2)*X^(2*M)
  obtain ⟨L,hL,hPow⟩:=actual_group_bound_power q (4*(C+A)) (by finiteness :4*(C+A)≠⊤)
  refine ⟨L,hL,?_⟩
  intro D N hD hN Z hZ
  have hGC:=hGrp hZ.2.2.1 hZ.2.2.2.2
  let B:ℝ≥0∞:=(M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi k N)
  have hB:B≠⊤:=by dsimp[B];finiteness
  unfold worstSubsetNorm
  refine iSup_le fun E=>iSup_le fun hE=>iSup_le fun hCard=>?_
  have hNorm:strongOperatorNorm 2 (lineMaximal E)≤B:=by
    apply le_trans ?_ (hLine hD hN hZ)
    unfold worstSubsetNorm
    exact le_iSup_of_le E (le_iSup_of_le hE (le_iSup_of_le hCard le_rfl))
  have hV:∀v∈E,v≠0:=fun v hv=>projectiveRep_ne_zero (hZ.2.1 v (hE hv))
  have T:=H (D+K) N hN Z hGC E hE hV hCard B hB hNorm
  apply T.trans
  rw [groupScaleSquared_phi k N]
  let Φ:=ENNReal.ofReal (directionalPhi k N)
  have hEval:q.eval D=p.eval (D+K)+M^2*D^(2*M):=by simp [q,Polynomial.eval_comp]
  have hTerm:4*(C*(p.eval (D+K):ℕ)*Φ^2+A*B^2)≤
      (4*(C+A)*(q.eval D:ℕ))*Φ^2:=by
    unfold B
    change 4*(C*(p.eval (D+K):ℕ)*Φ^2+A*((M:ℝ≥0∞)*(D:ℝ≥0∞)^M*Φ)^2)≤_
    rw [mul_pow,mul_pow,←pow_mul,show M*2=2*M by omega,hEval]
    push_cast
    calc
      _=4*(C*(p.eval (D+K):ℕ)+A*((M:ℝ≥0∞)^2*(D:ℝ≥0∞)^(2*M)))*Φ^2:=by ring
      _≤_:=by
        apply mul_le_mul' _ le_rfl
        rw [mul_assoc]
        apply mul_le_mul' le_rfl
        calc
          _≤(C+A)*(p.eval (D+K):ℕ)+(C+A)*((M:ℝ≥0∞)^2*(D:ℝ≥0∞)^(2*M)):=add_le_add (mul_le_mul' le_self_add le_rfl) (mul_le_mul' le_add_self le_rfl)
          _=_:=by ring
  have HH:=hTerm.trans (mul_le_mul' (hPow D hD) le_rfl)
  exact (ENNReal.rpow_le_rpow HH (by norm_num:0≤(1/2:ℝ))).trans_eq (by rw [←mul_pow,ennreal_half_square])
end
end R604
