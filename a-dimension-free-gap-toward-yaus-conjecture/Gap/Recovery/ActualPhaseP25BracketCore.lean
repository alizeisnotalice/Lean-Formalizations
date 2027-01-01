module
public import Gap.Recovery.ActualPhaseSelectedProjectionRow
public import Gap.Recovery.ActualPhaseP25LimitAlgebra
public import Gap.Recovery.ActualPhaseM13Receiver
public import Gap.Recovery.ActualPhaseP25BandMeas

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  {P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

/-- The actual entire P25 second projection at fixed ε,η,δ admits one
true bracket estimate using the existing P23 vanishing cost and first
P25 dual norm. The original test multiplier is not time-smoothed or
reselected in δ. -/
theorem actual_phase_P25_bracket_from_rows
    (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    (hNorm : (graphClipNorm (p k) (I k).pair (r.s k)
      (smoothGraphMap (I k).dim ⟨r.a k,(r.smooth k).2.1⟩))^2≤4)
    {W : ℕ→Amb (I k).dim→ℝ} (hW : ∀ i,Charge (W i))
    {ε η δ C : ℝ} (hε : ε∈Ioc 0 1) (hη : 0<η) {hδ : 0<δ}
    (S : ActualPhaseP18Data P δ C hδ)
    {a M H : ℝ} (ha : 0<a) (hM : 0≤M) (hH : 0≤H)
    (N : PhaseNormalSampling (I k).A)
    (m : ℕ→ℝ→Amb (I k).dim→ℝ)
    (hRows : ∀ i∈P.indices,∀ t∈Ioc 0 T,
      let d := gradS ((amplitudeLevel i)⁻¹ • r.a k)
      phaseProjectedDualNorm t (phaseProjectedCharge (I k).ρ N (m i t) d)^2≤
        5*(phaseP25SmallCoefficient c j a M H ε η δ*r.s k*phaseOriginalSupportEnergy P a i t+
          phaseP25BadCoefficient c j M ε*r.s k*
            (phaseOriginalBandCost S ε (phaseSelectedCenterSet P W ε η) (phaseP25Cutoff a) (1/4) 6 i t).toReal+
          phaseP25FirstCoefficient ε*(roundTangentDualNorm (I k).dim t
            (fun x=>((amplitudeLevel i)⁻¹*((I k).ρ x*m i t x)) • (I k).A x (gradS (r.a k) x)))^2)) :
    let d i := gradS ((amplitudeLevel i)⁻¹ • r.a k)
    let U i t := ENNReal.ofReal ((roundTangentDualNorm (I k).dim t
        (fun x=>((amplitudeLevel i)⁻¹*((I k).ρ x*m i t x)) • (I k).A x (gradS (r.a k) x)))^2)
    let F i t := ENNReal.ofReal ((phaseProjectedDualNorm t (phaseProjectedCharge (I k).ρ N (m i t) (d i)))^2)+U i t
    recoveryBracket P.indices P.list.weight T F/ENNReal.ofReal (r.s k)≤
      ENNReal.ofReal (5*phaseP25SmallCoefficient c j a M H ε η δ)*
        ENNReal.ofReal (4*(phaseExteriorOverlapBound/a))+
      ENNReal.ofReal (5*phaseP25BadCoefficient c j M ε)*
        recoveryBracket P.indices P.list.weight T
          (phaseOriginalBandCost S ε (phaseSelectedCenterSet P W ε η) (phaseP25Cutoff a) (1/4) 6)+
      (ENNReal.ofReal (5*phaseP25FirstCoefficient ε)+1)*
        (recoveryBracket P.indices P.list.weight T U/ENNReal.ofReal (r.s k)) := by
  intro d U F
  let E i t := ENNReal.ofReal (phaseOriginalSupportEnergy P a i t)
  let G := phaseOriginalBandCost S ε (phaseSelectedCenterSet P W ε η) (phaseP25Cutoff a) (1/4) 6
  let C₀ := phaseP25SmallCoefficient c j a M H ε η δ
  let C₁ := phaseP25BadCoefficient c j M ε
  let C₂ := phaseP25FirstCoefficient ε
  have hεpos : 0<ε := hε.1
  have hC₀ : 0≤C₀ := by
    have hExp : 0<1-Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hEC : 0≤phaseP25EnergyCoefficient c j M := div_nonneg (sq_nonneg _) (mul_nonneg (hc j).le (by norm_num))
    have hTr : 0≤Components.traceConstant 16 := Components.traceConstant_nonneg (by norm_num)
    unfold C₀ phaseP25SmallCoefficient
    positivity
  have hC₁ : 0≤C₁ := mul_nonneg (actualPhaseCenterMassConstant_nonneg ε)
    (div_nonneg (sq_nonneg _) (mul_nonneg (hc j).le (by norm_num)))
  have hC₂ : 0≤C₂ := by unfold C₂ phaseP25FirstCoefficient;positivity
  have hs := r.scale_pos k
  refine phase_projection_bracket_upper P.indices P.list.weight T hs F E G U
    (fun i _=>phaseOriginalSupportEnergy_ofReal_measurable (P:=P) a i)
    (fun i hi=>phaseOriginalBandCost_measurable S ε (fun i=>phaseSelectedCenterSet_measurable P hW ε η i)
      (phaseP25Cutoff_smooth a).continuous (1/4) 6 i hi)
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.one_ne_top⟩)
    (actual_phase_support_energy_budget S ha hNorm) ?_
  intro i hi
  filter_upwards [ae_time T] with t ht
  have hRow := hRows i hi t ht
  have hE₀ : 0≤phaseOriginalSupportEnergy P a i t := phaseOriginalSupportEnergy_nonneg (P:=P) a i t
  have hU₀ : 0≤(roundTangentDualNorm (I k).dim t (fun x=>((amplitudeLevel i)⁻¹*((I k).ρ x*m i t x)) •
      (I k).A x (gradS (r.a k) x)))^2 := sq_nonneg _
  change _≤5*(C₀*r.s k*phaseOriginalSupportEnergy P a i t+C₁*r.s k*(G i t).toReal+
    C₂*(roundTangentDualNorm (I k).dim t (fun x=>((amplitudeLevel i)⁻¹*((I k).ρ x*m i t x)) •
      (I k).A x (gradS (r.a k) x)))^2) at hRow
  have hP' := ENNReal.ofReal_le_ofReal hRow
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤5),
    ENNReal.ofReal_add (add_nonneg (mul_nonneg (mul_nonneg hC₀ hs.le) hE₀)
      (mul_nonneg (mul_nonneg hC₁ hs.le) ENNReal.toReal_nonneg)) (mul_nonneg hC₂ hU₀),
    ENNReal.ofReal_add (mul_nonneg (mul_nonneg hC₀ hs.le) hE₀)
      (mul_nonneg (mul_nonneg hC₁ hs.le) ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul (mul_nonneg hC₀ hs.le),ENNReal.ofReal_mul hC₀,
    ENNReal.ofReal_mul (mul_nonneg hC₁ hs.le),ENNReal.ofReal_mul hC₁,
    ENNReal.ofReal_mul hC₂,mul_add,mul_add] at hP'
  have hBound : ENNReal.ofReal ((phaseProjectedDualNorm t (phaseProjectedCharge (I k).ρ N (m i t) (d i)))^2)≤
      ENNReal.ofReal (5*C₀)*ENNReal.ofReal (r.s k)*E i t+
      ENNReal.ofReal (5*C₁)*ENNReal.ofReal (r.s k)*G i t+
      ENNReal.ofReal (5*C₂)*U i t := by
    unfold E U
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤5),ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤5),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤5)]
    simp only [mul_assoc] at hP' ⊢
    exact hP'.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (ENNReal.ofReal_toReal_le (a:=G i t)) bot_le) bot_le) bot_le)) le_rfl)
  change _+U i t≤_
  calc
    _ ≤ (ENNReal.ofReal (5*C₀)*ENNReal.ofReal (r.s k)*E i t+
          ENNReal.ofReal (5*C₁)*ENNReal.ofReal (r.s k)*G i t+
          ENNReal.ofReal (5*C₂)*U i t)+U i t := add_le_add hBound le_rfl
    _ = _ := by simp only [add_assoc,add_mul,one_mul];rfl

end YauGap.Recovery
