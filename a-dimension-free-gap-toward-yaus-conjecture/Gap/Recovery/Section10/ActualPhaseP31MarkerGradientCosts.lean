module
public import Gap.Recovery.Section10.ActualPhaseP31ThreeTransport
public import Gap.Endpoint.WeakActivationEnergy
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Mixed Comparison Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}

theorem actual_P31_dynamic_marker_gradient_cost (S:ActualPhaseP18Data P δ C hδ)(ℓ:ℕ):
    ENNReal.ofReal (r.s k)*recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻x,ENNReal.ofReal (‖phaseP31WedgeMarker S ℓ 0 i t x‖^2)∂round (I k).dim)≤ENNReal.ofReal C:=by
  let n:=(I k).dim
  let s:=r.s k
  have hs:0<s:=r.scale_pos k
  let a:=ENNReal.ofReal s
  have hB:recoveryBracket P.indices P.list.weight T S.second.formCost≤ENNReal.ofReal C:=by
    refine le_trans ?_ S.combinedBudget
    exact le_trans (le_trans (le_trans (le_add_self) le_self_add) le_self_add) le_self_add
  change a*recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻x,ENNReal.ofReal (‖phaseP31WedgeMarker S ℓ 0 i t x‖^2)∂round n)≤_
  rw [←phase_bracket_spatial_const_mul _ _ _ _ ENNReal.ofReal_ne_top]
  refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=S.second.formCost) ?_).trans hB
  intro i hi
  filter_upwards [] with t
  have hGe:roundH2Gradient (S.second.domain i t)=ᵐ[round n] fun x=>S.second.G i (t,x):=
    (S.second.fields i hi).2.2.2.2.2.2.2 t |>.2.1
  let V:=roundH2Gradient (S.second.domain i t)
  have hEq:(∫⁻x,a*ENNReal.ofReal (‖phaseP31WedgeMarker S ℓ 0 i t x‖^2)∂round n)=ENNReal.ofReal (s*‖V‖^2):=by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul hs.le]
    congr 1
    rw [lp_norm_sq_eq_of_ae V V EventuallyEq.rfl,ofReal_integral_eq_lintegral_ofReal ((Lp.memLp V).integrable_norm_pow (p:=2) (by norm_num)) (ae_of_all _ fun _=>sq_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [hGe] with x hx
    change roundH2Gradient (S.second.domain i t) x=S.second.G i (t,x) at hx
    simp [phaseP31WedgeMarker,V,hx]
  rw [hEq]
  unfold ActualPhaseSecondMarkerData.formCost
  refine ENNReal.ofReal_le_ofReal ?_
  change s*‖V‖^2≤‖weightedH2Value (p k) (S.second.domain i t)‖^2+s*‖V‖^2+
    physicalJetEnergy (I k).ρ (I k).A (I k).pair.1.continuous (I k).pair.2.1.continuous V
  linarith only [sq_nonneg ‖weightedH2Value (p k) (S.second.domain i t)‖,S.second.domain_stress_nonneg i hi t]

theorem actual_P31_fixed_input_gradient_cost {ε D:ℝ}(hε:0<ε)
    (U:ℕ→PhysicalCoefficientInput (I k).ρ)
    (hCost:∑i∈P.indices,(amplitudeLevel i)^2*((U i).norm (I k).pair (r.scale_pos k).le)^2≤D):
    let n:=(I k).dim;let s:=r.s k
    let F i:=(weightedGraphShift (zero_lt_two.trans_le (I k).dim_ge) (p k) (I k).pair.1.continuous
      (mul_pos hε (r.scale_pos k))).symm (U i).G
    ENNReal.ofReal s*(∑i∈P.indices,P.list.weight i*(∫⁻x,ENNReal.ofReal (‖roundH2Gradient (F i) x‖^2)∂round n))≤ENNReal.ofReal D:=by
  intro n s F
  let pair:=(I k).pair
  have hs:0<s:=r.scale_pos k
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have hG(i:ℕ):s*‖roundH2Gradient (F i)‖^2≤((U i).norm pair hs.le)^2:=by
    have he:=(weak_activation_resolvent_energy hn (p k) pair hs hε (U i).G (U i).hG (U i).hJet).2.2.1
    have hPos:0≤∫ x,weakStressEnergyDensity (I k).A (U i).dg x∂weighted (I k).ρ:=
      integral_nonneg_of_ae (pair.2.2.1.2.2.2.1.mono fun x hx=>hx.2.2.1 _)
    rw [(U i).norm_sq pair hs.le]
    exact (mul_le_mul_of_nonneg_left he hs.le).trans (le_add_of_nonneg_right hPos)
  have hInt(i:ℕ):(∫⁻x,ENNReal.ofReal (‖roundH2Gradient (F i) x‖^2)∂round n)=ENNReal.ofReal (‖roundH2Gradient (F i)‖^2):=by
    let V:=roundH2Gradient (F i)
    rw [←ofReal_integral_eq_lintegral_ofReal ((Lp.memLp V).integrable_norm_pow (p:=2) (by norm_num)) (ae_of_all _ fun _=>sq_nonneg _)]
    rw [←lp_norm_sq_eq_of_ae V V EventuallyEq.rfl]
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (g:=fun i=>P.list.weight i*ENNReal.ofReal (((U i).norm pair hs.le)^2)) (fun i hi=>?_)).trans ?_
  · rw [hInt i,mul_left_comm]
    refine mul_le_mul' le_rfl ?_
    rw [←ENNReal.ofReal_mul hs.le]
    exact ENNReal.ofReal_le_ofReal (hG i)
  · change (∑i∈P.indices,ENNReal.ofReal (amplitudeLevel i)^2*ENNReal.ofReal (((U i).norm pair hs.le)^2))≤_
    simp_rw [←ENNReal.ofReal_pow (amplitudeLevel_pos _).le,←ENNReal.ofReal_mul (sq_nonneg _)]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hCost
end YauGap.Recovery
