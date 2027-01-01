module
public import Gap.Recovery.ActualPhaseCoefficientPreinputs
public import Gap.Recovery.ActualRecoveryZeroTailSelection

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  {P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

def phaseExteriorOverlapBound : ℝ :=
  2*max (3*(8*Real.log 8+Real.log ((2^52:ℝ)*8)/48)) 0

def phaseExteriorBound (δ ε B C D : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (B^2*(2*δ⁻¹+4+16*δ⁻¹^2)+4*(2*B/ε)^2)*ENNReal.ofReal C+
    ENNReal.ofReal (2*phaseExteriorOverlapBound*(4+2*ε⁻¹+16*ε⁻¹^2+4*δ⁻¹^2))*ENNReal.ofReal D

set_option maxHeartbeats 2800000 in
/-- The actual P18 marker consumes the stationary physical weak input
jets in the literal fixed-order exterior identity. All inputs use the
same retained indices and original unweighted/weighted measures. -/
theorem phase_exterior_from_actual_inputs {δ C ε B₁ D : ℝ} {hδ : 0<δ}
    (S : ActualPhaseP18Data P δ C hδ) (hε : 0<ε) (hB : 0≤B₁)
    (U : ℕ→PhysicalCoefficientInput (I k).ρ)
    (hUB : ∀ i∈P.indices,∀ᵐ x ∂round (I k).dim,|(U i).g x|≤B₁)
    (hCost : ∑ i∈P.indices,(amplitudeLevel i)^2*((U i).norm (I k).pair (r.scale_pos k).le)^2≤D) :
    let J i := (weightedGraphShift (zero_lt_two.trans_le (I k).dim_ge) (p k) (I k).pair.1.continuous
      (mul_pos hε (r.scale_pos k))).symm (U i).G
    recoveryBracket P.indices P.list.weight T (fun i t=>ENNReal.ofReal
      (r.s k*(∫ x,‖wedgeComponents (roundH2Gradient (S.second.domain i t) x)
        (roundH2Gradient (J i) x)‖^2 ∂round (I k).dim)))≤phaseExteriorBound δ ε B₁ C D := by
  let hn := zero_lt_two.trans_le (I k).dim_ge
  let n := (I k).dim
  let τ := weighted (I k).ρ
  let pair := (I k).pair
  let A := (I k).A
  let s := r.s k
  let w i (z : ℝ×Amb n) := P.phaseWeight i z.1 z.2
  let dw := S.wJets.d
  let V i t := s*(∫ x,‖dw i t x‖^2 ∂round n)
  let Z i t := ∫ x,weakStressEnergyDensity A (dw i t) x ∂τ
  have hWt (t : ℝ) (i : ℕ) (hi : i∈P.indices) (ht : t∈Ioc 0 T) :
      VolumeHOne (P.phaseWeight i t) (dw i t) := by
    have hh := S.wJets.hJet i hi t ht
    change VolumeHOne (fun x=>activationWeight K (P.ctx i t x)) (dw i t)
    simpa only [recoveryWWindow_eq] using hh
  have ht : ∀ᵐ t ∂logTime T,t∈Ioc 0 T :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have hW (i : ℕ) (_hi : i∈P.indices) : Measurable (w i) :=
    (activationWeight_smooth K).continuous.measurable.comp (P.ctx_measurable i)
  have hN : 0≤phaseExteriorOverlapBound := by unfold phaseExteriorOverlapBound; positivity
  have hOver : ∀ᵐ x ∂τ,(∑ i∈P.indices,∫⁻ t,ENNReal.ofReal (w i (t,x)) ∂logTime T)
      ≤ENNReal.ofReal phaseExteriorOverlapBound := by
    filter_upwards [(withDensity_absolutelyContinuous _ _) S.second.overlap] with x hx
    refine (Finset.sum_le_sum (fun i hi=>lintegral_mono fun t=>ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right ((S.second.fields i hi).2.2.2.2.1 (t,x)).1))).trans ?_
    refine hx.trans ?_
    unfold phaseExteriorOverlapBound
    rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  have hFRep i (hi : i∈P.indices) : ∀ᵐ t ∂logTime T,
      obstacleValueResolvent hn (p k) pair (r.scale_pos k) hδ (S.second.W i t)=ᵐ[τ] fun x=>S.second.F i (t,x) :=
    ae_of_all _ fun t=>by
      rw [obstacleValueResolvent_eq_physical]
      exact S.second.domain_value_ae i hi t
  have hExt := exterior_resolved_list hn (p k) pair P.indices P.list.weight
    (r.scale_pos k) hδ hε hB hN (fun i=>(U i).G) (fun i=>(U i).g) (fun i=>(U i).dg)
    (fun i _=>(U i).hG) (fun i _=>(U i).hJet) (fun i _=>(U i).hdm) hUB
    w S.second.F S.second.W dw hW (fun i hi=>(S.second.fields i hi).1)
    (fun i _ z=>activationWeight_le_one K (P.ctx i z.1 z.2))
    (fun i hi=>(S.second.fields i hi).2.2.2.2.1)
    (fun i hi=>(S.second.fields i hi).2.2.2.2.2.1.aestronglyMeasurable)
    (fun i hi=>ae_of_all _ ((S.second.fields i hi).2.2.2.2.2.2.1))
    hFRep (fun i hi=>ht.mono fun t htt=>hWt t i hi htt) hOver
  have hWC : recoveryBracket P.indices P.list.weight T
      (fun i t=>ENNReal.ofReal (V i t+Z i t))≤ENNReal.ofReal C := by
    have hWC₀ : recoveryBracket P.indices P.list.weight T S.wJets.formCost≤ENNReal.ofReal C :=
      le_trans (le_trans (le_trans (le_trans le_self_add le_self_add) le_self_add) le_self_add) S.combinedBudget
    refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=S.wJets.formCost) ?_).trans hWC₀
    intro i hi
    filter_upwards [ht] with t htt
    have hV : 0≤V i t := mul_nonneg (r.scale_pos k).le (integral_nonneg fun _=>sq_nonneg _)
    have hZ₀ : ∀ᵐ x ∂τ,0≤weakStressEnergyDensity A (dw i t) x := pair.2.2.1.2.2.2.1.mono fun x hx=>hx.2.2.1 _
    have hZ := integral_nonneg_of_ae hZ₀
    have hVI : Integrable (fun x=>s*‖dw i t x‖^2) (round n) :=
      (((hWt t i hi htt).2.1.integrable_norm_pow (p:=2) (by norm_num)).const_mul s)
    have hZI : Integrable (weakStressEnergyDensity A (dw i t)) τ :=
      weak_stress_energy_integrable pair ((hWt t i hi htt).2.1.of_measure_le_smul ENNReal.ofReal_ne_top (p k).weighted_le)
    have hVE : ENNReal.ofReal (V i t)=∫⁻ x,ENNReal.ofReal (s*‖dw i t x‖^2) ∂round n := by
      unfold V
      rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal hVI
        (ae_of_all _ fun x=>mul_nonneg (r.scale_pos k).le (sq_nonneg _))]
    have hZE : ENNReal.ofReal (Z i t)=∫⁻ x,ENNReal.ofReal ⟪A x (dw i t x),dw i t x⟫_ℝ ∂τ :=
      ofReal_integral_eq_lintegral_ofReal hZI hZ₀
    rw [ENNReal.ofReal_add hV hZ,hVE,hZE]
    unfold ActualPhaseWindowJets.formCost
    exact add_le_add le_add_self le_rfl
  have hDC : (∑ i∈P.indices,P.list.weight i*
      ENNReal.ofReal (s*(∫ x,‖(U i).dg x‖^2 ∂round n)+∫ x,weakStressEnergyDensity A (U i).dg x ∂τ))≤ENNReal.ofReal D := by
    change (∑ i∈P.indices,ENNReal.ofReal (amplitudeLevel i)^2*ENNReal.ofReal
      (s*(∫ x,‖(U i).dg x‖^2 ∂round n)+∫ x,weakStressEnergyDensity A (U i).dg x ∂τ))≤_
    calc
      _ = ∑ i∈P.indices,ENNReal.ofReal ((amplitudeLevel i)^2*((U i).norm pair (r.scale_pos k).le)^2) := by
        apply Finset.sum_congr rfl
        intro i hi
        have he := (U i).norm_sq pair (r.scale_pos k).le
        change ((U i).norm pair (r.scale_pos k).le)^2 =
          s*(∫ x,‖(U i).dg x‖^2 ∂round n)+∫ x,weakStressEnergyDensity A (U i).dg x ∂τ at he
        rw [← he,← ENNReal.ofReal_pow (amplitudeLevel_pos i).le,← ENNReal.ofReal_mul (sq_nonneg (amplitudeLevel i))]
      _ = ENNReal.ofReal (∑ i∈P.indices,(amplitudeLevel i)^2*((U i).norm pair (r.scale_pos k).le)^2) :=
        (ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hCost
  exact hExt.trans (add_le_add (mul_le_mul' le_rfl hWC) (mul_le_mul' le_rfl hDC))

set_option maxHeartbeats 2000000 in
/-- P22 on the actual common selected tail, with one finite constant for
every input and the two original stationary coefficient resolvents. -/
theorem actual_phase_P22_selected_tail
    {f : ℝ→ℝ} {T₀ α₀ : ℕ→ℝ} {Pgrad Ptens Pvol V D B₀ E : ℝ}
    (Q : RecoverySelectedTail I r p L Nmin j K c T₀ α₀ hc f Pgrad Ptens Pvol V D B₀ E)
    (hZero : ∀ k j l,(Q.row k).O.N j≤l → (Q.row k).O.up j l=0 ∧ (Q.row k).O.un j l=0)
    (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {δ C : ℝ} {hδ : 0<δ} (S : ∀ k,ActualPhaseP18Data (Q.row k) δ C hδ)
    {ℓ : ℕ} (hℓ : 0<ℓ) :
    ∃ C₁ : ℝ≥0∞, C₁<(⊤:ℝ≥0∞) ∧ ∀ k,
      recoveryBracket (Q.row k).indices (Q.row k).list.weight (T₀ (k+Q.offset))
        (fun i t=>ENNReal.ofReal (r.s (k+Q.offset)*(∫ x,‖wedgeComponents
          (roundH2Gradient ((S k).second.domain i t) x)
          (roundH2Gradient ((Q.row k).O.signedDomain ℓ i) x)‖^2 ∂round (I (k+Q.offset)).dim)))≤C₁ ∧
      recoveryBracket (Q.row k).indices (Q.row k).list.weight (T₀ (k+Q.offset))
        (fun i t=>ENNReal.ofReal (r.s (k+Q.offset)*(∫ x,‖wedgeComponents
          (roundH2Gradient ((S k).second.domain i t) x)
          (roundH2Gradient ((Q.row k).O.tailDomain ℓ i) x)‖^2 ∂round (I (k+Q.offset)).dim)))≤C₁ := by
  let ε := (coefficientOrderParameters L ℓ).ε/2
  have hε : 0<ε := half_pos (coefficientOrderParameters L ℓ).ε_pos
  let C₁ := phaseExteriorBound δ ε (baseMaskPointwiseBound ℓ) C (800*commonOrderCostBound L ℓ)
  have hC₁ : C₁<(⊤:ℝ≥0∞) := by
    unfold C₁ phaseExteriorBound
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  refine ⟨C₁,hC₁,?_⟩
  intro k
  let P := Q.row k
  let O := P.O
  have hZ := hZero k ℓ
  have hS := O.signed_norm_budget hℓ hZ (Q.hNorm k) hL P.indices
  have hS' : (∑ i∈P.indices,(amplitudeLevel i)^2*((O.signedInput ℓ i).norm (I (k+Q.offset)).pair
      (r.scale_pos (k+Q.offset)).le)^2)≤800*commonOrderCostBound L ℓ :=
    hS.trans (by linarith only [(commonOrderCostBound_pos L ℓ).le])
  exact ⟨phase_exterior_from_actual_inputs (S k) hε (baseMaskPointwiseBound_nonneg ℓ)
      (O.signedInput ℓ) (fun i _=>O.signed_bound hℓ hZ i) hS',
    phase_exterior_from_actual_inputs (S k) hε (baseMaskPointwiseBound_nonneg ℓ)
      (O.tailInput ℓ) (fun i _=>O.tail_bound hℓ hZ i) (O.tail_norm_budget hℓ hZ (Q.hNorm k) hL P.indices)⟩

end YauGap.Recovery
