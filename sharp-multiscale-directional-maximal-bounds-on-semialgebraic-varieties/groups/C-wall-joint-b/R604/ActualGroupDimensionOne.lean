module
public import R604.ActualGroupChartCollection
public import R604.ActualGroupStrongNormReceiver

@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

theorem groupMaximal_biUnion_square {n s:ℕ}{α β:Type*}(E:Finset α)(L:Finset β)
    (J:β→Finset α)(hJ:L.biUnion J=E)(v:α→Fin s→Ambient n)(f:Ambient n→ℂ)(x:Ambient n):
    (groupMaximal E v f x)^2≤∑i∈L,(groupMaximal (J i) v f x)^2:=by
  unfold groupMaximal
  simp_rw [ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)]
  apply iSup_le;intro z
  apply iSup_le;intro hz
  rw [←hJ] at hz
  obtain ⟨i,hi,hzi⟩:=Finset.mem_biUnion.mp hz
  apply iSup_le;intro r
  apply iSup_le;intro hr
  let W:=fun i=>(groupMaximal (J i) v f x)^2
  apply LE.le.trans (b:=W i)
  · unfold W groupMaximal
    simp_rw [ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)]
    exact le_iSup_of_le z (le_iSup_of_le hzi (le_iSup_of_le r (le_iSup_of_le hr le_rfl)))
  · simpa [W,groupMaximal,ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)] using
      Finset.single_le_sum (f:=W) (fun _ _=>zero_le) hi

def groupDimOneBudgetPoly (a n s:ℕ):ℕ[X]:=
  cadBudgetPoly a*(1+(curveGroupCoverBudgetPoly n s).comp (groupChartBudgetPoly a n s 1))

/-- Arbitrary ambient parameter dimension, intrinsic dimension <=1,
actual complete positive independent-radius logarithmic estimate.
This is not restricted to a globally single-valued parameter chart. -/
theorem actual_group_dimensionOne_square (a n s:ℕ):
    ∃C:ℝ≥0∞,C≠⊤∧∀{D:ℕ}{S:Set (Ambient a)}{V:Ambient a→Fin s→Ambient (n+1)}
      (H:GroupCarrier D 1 S V){α:Type*}(E:Finset α)(y:α→Ambient a)(hy:∀z∈E,y z∈S)
      (f:AmbientL2 (n+1)),
      (∫⁻x,(groupMaximal E (fun z=>V (y z)) f x)^2∂volume)≤
        C*(((groupDimOneBudgetPoly a (n+1) s).eval D:ℕ):ℝ≥0∞)*
          (ENNReal.ofReal (Real.log (2+E.card)))^2*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨C,hC,HC⟩:=actual_one_parameter_group_log_bound n s
  let L:=ENNReal.ofReal (Real.log 2)^2
  have hL:L≠0:=pow_ne_zero _ (ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num))).ne'
  have hL':L≠⊤:=by dsimp [L];finiteness
  let C':ℝ≥0∞:=24^s/L+C
  refine ⟨C',by dsimp [C'];have :=ENNReal.inv_ne_top.mpr hL;finiteness,?_⟩
  intro D S V H α E y hy f
  obtain ⟨F,hFC,hCover,hChart⟩:=actual_group_chart_collection H E y hy
  let B:ℝ≥0∞:=((curveGroupCoverBudgetPoly (n+1) s).eval ((groupChartBudgetPoly a (n+1) s 1).eval D):ℕ)
  let U:ℝ≥0∞:=(ENNReal.ofReal (Real.log (2+E.card)))^2
  have hU:L≤U:=by
    apply pow_le_pow_left' (ENNReal.ofReal_le_ofReal _) 2
    exact Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) E.card])
  have hC0:24^s≤C'*(1+B)*U:=by
    calc
      _=(24^s/L)*L:=by rw [div_eq_mul_inv,mul_assoc,ENNReal.inv_mul_cancel hL hL',mul_one]
      _≤C'*U:=mul_le_mul' (le_add_right (le_refl _)) hU
      _≤_:=by
        exact mul_le_mul' (le_mul_of_one_le_right' le_self_add) le_rfl
  have hEach:∀A∈F,(∫⁻x,(groupMaximal (chartPieceLabels E y A) (fun z=>V (y z)) f x)^2∂volume)≤
      C'*(1+B)*U*ENNReal.ofReal ‖f‖^2:=by
    intro A hA
    obtain ⟨m,hm,T,W,J,hG,hJ,hJC,hEq⟩:=hChart A hA
    rw [hEq]
    have hJCard:J.card≤E.card:=hJC.trans (Finset.card_filter_le _ _)
    interval_cases m
    · have hCard:J.card≤1:=by simpa using Finset.card_le_univ J
      apply (groupMaximalL2_integral_square J W f).trans
      exact mul_le_mul' (((mul_le_mul' (show (J.card:ℝ≥0∞)≤1 from by exact_mod_cast hCard) (le_refl ((24:ℝ≥0∞)^s))).trans (by simpa using hC0))) le_rfl
    · apply (HC hG J id (fun z hz=>hJ z hz) f).trans
      have hLog:(ENNReal.ofReal (Real.log (2+J.card)))^2≤U:=pow_le_pow_left'
        (ENNReal.ofReal_le_ofReal (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_left hJCard 2))) 2
      exact mul_le_mul' (mul_le_mul' (mul_le_mul' (le_add_left (le_refl C)) (le_add_left (le_refl B))) hLog) le_rfl
  apply (lintegral_mono (groupMaximal_biUnion_square E F (chartPieceLabels E y) hCover (fun z=>V (y z)) f)).trans
  rw [lintegral_finsetSum' _ (fun A _=>(groupMaximalL2_aemeasurable (chartPieceLabels E y A) (fun z=>V (y z)) f).pow_const 2)]
  calc
    _≤∑A∈F,C'*(1+B)*U*ENNReal.ofReal ‖f‖^2:=Finset.sum_le_sum hEach
    _=C'*((F.card:ℝ≥0∞)*(1+B))*U*ENNReal.ofReal ‖f‖^2:=by rw [Finset.sum_const,nsmul_eq_mul];ring
    _≤_:=by
      unfold groupDimOneBudgetPoly
      simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_comp,Nat.cast_mul,Nat.cast_add,Nat.cast_one,cadBudgetPoly_eval]
      exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' (by exact_mod_cast hFC) le_rfl)) le_rfl) le_rfl

end
end R604
