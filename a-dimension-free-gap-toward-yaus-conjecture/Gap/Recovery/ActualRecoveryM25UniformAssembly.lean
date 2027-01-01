module

public import Gap.Recovery.ActualRecoveryM25UniformCosts

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection RecoveryGradientList
open scoped ENNReal ContDiff NNReal Topology

set_option maxHeartbeats 2400000 in
/-- The uniform M:25 receiver with all four genuine weak detector costs.
Its constant is fixed by the previously chosen base order, global
majorant form bound and the shared common coefficient sum. -/
theorem actual_recovery_M25_uniform (L : NNReal) (j : ℕ) {K V P : ℝ}
    (hK : 0<K) (hV : 0≤V) (hP : 0≤P) :
    ∃ C ≥ 0, ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      (hn : 0<n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
      {s : ℝ} (hs : 0<s) {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a)
      (O : CommonOrderObstacleFamily hn p pair hs ha L) (hj : 0<j)
      (I : Finset ℕ) (hI : ∀ i∈I, i<O.N j)
      (M : RoundDomain n) (hM : (graphClipNorm p pair s M)^2≤V)
      (Q : ℕ → CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)))
      {T : ℝ} (hT : 0<T) (hT₁ : T≤1) (hTU : ∀ i∈I,2*T≤(Q i).U)
      (hTail : ∀ i∈I,(2/3:ℝ)*(T^96/(Q i).U^144)≤(1/8)/2)
      (hNorm : (graphClipNorm p pair s (smoothGraphMap n ⟨a,ha⟩))^2≤4)
      (hL : LipschitzWith L dyadicAmplitudeCutoff)
      (hBand : (∑ i∈I,ENNReal.ofReal (amplitudeLevel i)^2*
        ENNReal.ofReal (bandRoundVolumeConstant (1/8) 16*(Q i).volumeBandBudget))≤ENNReal.ofReal P)
      (b : Amb n→ℝ) (hb : ContDiff ℝ ∞ b)
      (hCharge : ∀ x,‖x‖=Real.sqrt n → ρ x*b x = -s*lapS a x),
      let ctx i := O.retainedContext j i (weightedH2Value p M) (Q i)
      let R := actualRecoveryList pair hs a b ha hb hCharge I T K ctx
        (fun i => O.retainedContext_measurable j i (weightedH2Value p M) (Q i))
      let ψ := recoveryPhysicalGate I T (fun i t x => (recoveryPsiWindow K).value (ctx i t x))
      let β := recoveryPhysicalGate I T (fun i t x => (recoveryBetaWindow K).value (ctx i t x))
      let g := R.localRecoveryCharge (fun i t x => (recoveryEtaWindow K).value (ctx i t x))
      ∃ dψ dβ : ℕ→ℝ→Amb n→Amb n,
      (∀ i,Measurable (Function.uncurry (ψ i))) ∧ (∀ i,Measurable (Function.uncurry (β i))) ∧
      (∀ i,Measurable (Function.uncurry (dψ i))) ∧ (∀ i,Measurable (Function.uncurry (dβ i))) ∧
      (∀ i t,VolumeHOne (ψ i t) (dψ i t)) ∧ (∀ i t,VolumeHOne (β i t) (dβ i t)) ∧
      R.WeakRecoveryCutoffData g ψ β dψ dβ C := by
  obtain ⟨Dψ,hDψ,Dβ,hDβ,hCut⟩ := actual_recovery_M25_cutoff_data hK
  let H : ℝ := 8*Real.log 128+Real.log ((2^52:ℝ)*128)/48
  have hH : 0≤H := by
    unfold H
    have h1 := Real.log_nonneg (by norm_num : (1:ℝ)≤128)
    have h2 := Real.log_nonneg (by norm_num : (1:ℝ)≤(2^52:ℝ)*128)
    positivity
  let J := (5:ℝ)*H*4+H*(50*commonOrderCostBound L j)+H*(50*commonOrderCostBound L j)+
    5*H*V+(4608*16^2)*P
  have hJ : 0≤J := by
    have hCost := (commonOrderCostBound_pos L j).le
    unfold J
    positivity
  let C := P+5*H*4+Dψ*J+Dβ*J
  refine ⟨C,by unfold C; positivity,?_⟩
  intro n ρ A hn p pair s hs a ha O hj I hI M hM Q T hT hT₁ hTU hTail hNorm hL hBand b hb hCharge
    ctx R ψ β g
  obtain ⟨dψ,dβ,hψ,hβ,hdψ,hdβ,hJψ,hJβ,hApply⟩ :=
    hCut hn p pair hs ha O hj I hI M Q hT hT₁ hTU hTail hNorm hL b hb hCharge
  have haBound := (recovery_smooth_graph_volume_cost (p:=p) (pair:=pair) hn hs a ha).trans
    (ENNReal.ofReal_le_ofReal hNorm)
  have hMBound := (recovery_graph_volume_cost (p:=p) (pair:=pair) hn hs M).trans
    (ENNReal.ofReal_le_ofReal hM)
  have hA : (5:ℝ≥0∞)*ENNReal.ofReal H*
      (∫⁻ x,ENNReal.ofReal (s*‖gradS a x‖^2) ∂round n) ≤ ENNReal.ofReal (5*H*4) := by
    refine (mul_le_mul' (le_rfl : (5:ℝ≥0∞)*ENNReal.ofReal H≤_) haBound).trans ?_
    rw [ENNReal.ofReal_mul (by positivity : (0:ℝ)≤5*H),ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤5)]
    norm_num
  have hAll : (5:ℝ≥0∞)*ENNReal.ofReal H*
      (∫⁻ x,ENNReal.ofReal (s*‖gradS a x‖^2) ∂round n)+
      ENNReal.ofReal H*ENNReal.ofReal (50*commonOrderCostBound L j)+
      ENNReal.ofReal H*ENNReal.ofReal (50*commonOrderCostBound L j)+
      (5:ℝ≥0∞)*ENNReal.ofReal H*(∫⁻ x,ENNReal.ofReal (s*‖roundH2Gradient M x‖^2) ∂round n)+
      ENNReal.ofReal (4608*16^2:ℝ)*(∑ i∈I,ENNReal.ofReal (amplitudeLevel i)^2*
        ENNReal.ofReal (bandRoundVolumeConstant (1/8) 16*(Q i).volumeBandBudget)) ≤ ENNReal.ofReal J := by
    have hCost : 0≤50*commonOrderCostBound L j := mul_nonneg (by norm_num) (commonOrderCostBound_pos L j).le
    have hV' : (5:ℝ≥0∞)*ENNReal.ofReal H*
        (∫⁻ x,ENNReal.ofReal (s*‖roundH2Gradient M x‖^2) ∂round n)≤ENNReal.ofReal (5*H*V) := by
      refine (mul_le_mul' (le_rfl : (5:ℝ≥0∞)*ENNReal.ofReal H≤_) hMBound).trans ?_
      rw [ENNReal.ofReal_mul (by positivity : (0:ℝ)≤5*H),ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤5)]
      norm_num
    have hCostEq : ENNReal.ofReal H*ENNReal.ofReal (50*commonOrderCostBound L j) =
        ENNReal.ofReal (H*(50*commonOrderCostBound L j)) := (ENNReal.ofReal_mul hH).symm
    have hP' := mul_le_mul' (le_rfl : ENNReal.ofReal (4608*16^2:ℝ)≤_) hBand
    rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4608*16^2)] at hP'
    rw [hCostEq]
    refine (add_le_add (add_le_add (add_le_add (add_le_add hA le_rfl) le_rfl) hV') hP').trans ?_
    unfold J
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
  have hpA : 0≤(5:ℝ)*H*4 := by positivity
  have hpψ : 0≤Dψ*J := mul_nonneg hDψ.le hJ
  have hpβ : 0≤Dβ*J := mul_nonneg hDβ.le hJ
  refine ⟨dψ,dβ,hψ,hβ,hdψ,hdβ,hJψ,hJβ,hApply C ?_ ?_ ?_ ?_⟩
  · exact hBand.trans (ENNReal.ofReal_le_ofReal (by unfold C; linarith only [hpA,hpψ,hpβ]))
  · exact hA.trans (ENNReal.ofReal_le_ofReal (by unfold C; linarith only [hP,hpψ,hpβ]))
  · refine (mul_le_mul' (le_rfl : ENNReal.ofReal Dψ≤_) hAll).trans ?_
    rw [← ENNReal.ofReal_mul hDψ.le]
    exact ENNReal.ofReal_le_ofReal (by unfold C; linarith only [hP,hpA,hpβ])
  · refine (mul_le_mul' (le_rfl : ENNReal.ofReal Dβ≤_) hAll).trans ?_
    rw [← ENNReal.ofReal_mul hDβ.le]
    exact ENNReal.ofReal_le_ofReal (by unfold C; linarith only [hP,hpA,hpψ])

end YauGap.Recovery
