module
public import Gap.Recovery.Section10.ActualPhaseMovementUniformBracket
public import Gap.Recovery.Section10.ActualPhaseMovementGradientBound
public import Gap.Recovery.RecoveryBracketCauchy

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {f:ℝ→ℝ}{T α:ℕ→ℝ}{Pgrad Ptens Pvol V D B₀ E:ℝ}

/-- Actual last-paragraph P32 movement contribution under the original
uτ heat law. Constant uniform in k and δ and all genuinely constructed
P18 choices; φ is fixed before the tail. This is the marker error only,
not the full P32 mixed estimate. -/
theorem actual_phase_movement_selected_tail
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pgrad Ptens Pvol V D B₀ E)
    (hj:2≤j)(hK:0<K) {C:ℝ}(hC:0≤C)
    {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀x,φ x∈Icc 0 1)
    {A₁:ℝ}(hA₁:0≤A₁)(hDφ:∀v,|deriv φ v|≤A₁):
    ∃ M≥0,∀ k (δ:ℝ)(hδ:0<δ)(S:ActualPhaseP18Data (Q.row k) δ C hδ)
      {h:ℝ}(hh:h∈Ioc (0:ℝ) 1),
    (∫⁻q,ENNReal.ofReal |S.second.displacementMarkerDifference φ q|∂(Q.row k).sec10MarkerHeatLaw h)≤
      ENNReal.ofReal (M*h^(49/200:ℝ)):=by
  obtain ⟨A₀,hA₀,hDχ⟩:=risingCutoff_deriv_bound (by norm_num:(1:ℝ)/3<2/3)
  obtain ⟨G,hG,hMove⟩:=RecoveryRetainedSelection.sec10_marker_movement_squared_uniform c hc j
  let H:=3*(8*Real.log 8+Real.log ((2^52:ℝ)*8)/48)
  have hH:0≤H:=by dsimp [H];positivity
  let A:=2*A₀^2*C+6*A₁^2*(2*H)*4
  have hA:0≤A:=by dsimp [A];positivity
  let M:=Real.sqrt (9*C)*Real.sqrt (G*A)
  refine ⟨M,by dsimp [M];positivity,?_⟩
  intro k δ hδ S h hh
  let P:=Q.row k
  have hForm:recoveryBracket P.indices P.list.weight (T (k+Q.offset)) S.second.formCost≤ENNReal.ofReal C:=by
    apply le_trans _ S.combinedBudget
    calc
      _ ≤ recoveryBracket P.indices P.list.weight (T (k+Q.offset)) S.wJets.formCost+
          recoveryBracket P.indices P.list.weight (T (k+Q.offset)) S.second.formCost:=le_add_of_nonneg_left bot_le
      _ ≤ _ := (le_add_of_nonneg_right bot_le).trans ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le))
  have hVol: (∫⁻x,ENNReal.ofReal (r.s (k+Q.offset)*‖gradS (r.a (k+Q.offset)) x‖^2)∂round (I (k+Q.offset)).dim)≤ENNReal.ofReal 4:=
    (recovery_smooth_graph_volume_cost (p:=p (k+Q.offset)) (pair:=(I (k+Q.offset)).pair)
      (zero_lt_two.trans_le (I (k+Q.offset)).dim_ge) (r.scale_pos _) _ (r.smooth _).2.1).trans
        (ENNReal.ofReal_le_ofReal (Q.hNorm k))
  have hGrad:=S.second.sec10Marker_total_gradient_budget_of_form hForm hφ hφB hA₀ hA₁ hDχ hDφ
  have hGradA:recoveryBracket P.indices P.list.weight (T (k+Q.offset))
      (fun i t=>∫⁻x,ENNReal.ofReal (r.s (k+Q.offset)*‖S.second.displacementMarkerGradient φ i t x‖^2)∂round (I (k+Q.offset)).dim)≤ENNReal.ofReal A:=by
    apply hGrad.trans
    apply le_trans (add_le_add le_rfl (mul_le_mul' le_rfl hVol))
    change ENNReal.ofReal (2*A₀^2)*ENNReal.ofReal C+
      ENNReal.ofReal (6*A₁^2)*(2*ENNReal.ofReal H)*ENNReal.ofReal 4≤ENNReal.ofReal A
    rw [show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num,←ENNReal.ofReal_mul (by positivity:0≤2*A₀^2),
      ←ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤2),←ENNReal.ofReal_mul (by positivity:0≤6*A₁^2),
      ←ENNReal.ofReal_mul (by positivity:0≤6*A₁^2*(2*H)),
      ←ENNReal.ofReal_add (by positivity) (by positivity)]
  have hJ: j∈Finset.Icc 2 (k+Q.offset):=Finset.mem_Icc.mpr ⟨hj,Q.hJ k⟩
  have hSq:=S.second.actual_marker_squared_movement_of_row hG (hMove P hJ hK) (Q.normal k) hφ hφB hh
  let μ:=P.sec10MarkerHeatLaw h
  have hMass:μ univ≤ENNReal.ofReal (9*C):=by
    unfold μ
    rw [P.sec10MarkerHeatLaw_mass hh.1,ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤9),ENNReal.ofReal_ofNat]
    exact S.sec10MarkerStartingMass
  have hSquare:(∫⁻q,ENNReal.ofReal ((S.second.displacementMarkerDifference φ q)^2)∂μ)≤
      ENNReal.ofReal (G*A*h^(49/100:ℝ)):=by
    apply hSq.trans
    apply le_trans (mul_le_mul' le_rfl hGradA)
    rw [←ENNReal.ofReal_mul (mul_nonneg hG (Real.rpow_nonneg hh.1.le _))]
    apply ENNReal.ofReal_le_ofReal
    ring_nf
    exact le_rfl
  have hCS:=lintegral_recovery_sqrt_mul_le μ (F:=fun _=>1) (G:=fun q=>(S.second.displacementMarkerDifference φ q)^2)
    measurable_const ((S.second.displacementMarkerDifference_measurable hφ.continuous.measurable).pow_const 2)
    (Eventually.of_forall fun _=>by norm_num) (Eventually.of_forall fun _=>sq_nonneg _)
    (B:=9*C) (C:=G*A*h^(49/100:ℝ)) (by positivity) (mul_nonneg (mul_nonneg hG hA) (Real.rpow_nonneg hh.1.le _))
    (by simpa only [ENNReal.ofReal_one,lintegral_const,one_mul] using hMass) hSquare
  simp only [Real.sqrt_one,one_mul,Real.sqrt_sq_eq_abs] at hCS
  apply hCS.trans_eq
  congr 1
  unfold M
  have he:Real.sqrt (h^(49/100:ℝ))=h^(49/200:ℝ):=by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.1.le]
    norm_num
  rw [Real.sqrt_mul (mul_nonneg hG hA),he]
  ring

end YauGap.Recovery
