module
public import Gap.Recovery.ActualPhaseP25Bracket
public import Gap.Recovery.ActualPhaseP25SmallParameters

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace Limit
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j : ℕ} {K : ℝ}
  {c T₀ α₀ : ℕ→ℝ} {hc : ∀ j,0<c j}
  {f : ℝ→ℝ} {Pgrad Ptens Pvol V D B₀ E : ℝ}

/-- Original second P25 projected assertion on the same true selected
tail, after the actual M13 mixed-angle budget. The conclusion holds
for the original multiplier, independent of every auxiliary choice
ε,η,δ, and for every fixed actual normal-line sampling of A. -/
theorem actual_phase_P25_combined_selected_tail
    (Q : RecoverySelectedTail I r p L Nmin j K c T₀ α₀ hc f Pgrad Ptens Pvol V D B₀ E)
    (hZero : ∀ k j l,(Q.row k).O.N j≤l → (Q.row k).O.up j l=0 ∧ (Q.row k).O.un j l=0)
    (hj : 2≤j) (hK : 0<K) (hV : 0≤V) (hPg : 0≤Pgrad) (hPv : 0≤Pvol)
    (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {Pang : ℝ} (hPa : 0≤Pang)
    (hAngle : ∀ k,∀ ε∈Ioc (0:ℝ) (1/2),
      ∀ W : ℕ→Amb (I (k+Q.offset)).dim→ℝ,
        (∀ i,Charge (W i))→
        (∀ i,W i=ᵐ[weighted (I (k+Q.offset)).ρ] ((Q.row k).Q i).weight)→
        (∀ i,raw ((I (k+Q.offset)).ρ*W i)=((Q.row k).Q i).law)→
        phaseP25MixedAngleCost (Q.row k) W ε≤ENNReal.ofReal (Pang*r.s (k+Q.offset)))
    {a M N₀ : ℝ} (ha : 0<a) (hM : 0≤M) (hN₀ : 0≤N₀)
    (m : ∀ k,ℕ→ℝ→Amb (I (k+Q.offset)).dim→ℝ)
    (dm : ∀ k,ℕ→ℝ→Amb (I (k+Q.offset)).dim→Amb (I (k+Q.offset)).dim)
    (hm : ∀ k i,i∈(Q.row k).indices→∀ t∈Ioc 0 (T₀ (k+Q.offset)),VolumeHOne (m k i t) (dm k i t))
    (hmB : ∀ k i,i∈(Q.row k).indices→∀ t∈Ioc 0 (T₀ (k+Q.offset)),
      ∀ᵐ x ∂round (I (k+Q.offset)).dim,|m k i t x|≤M)
    (hSupp : ∀ k i,i∈(Q.row k).indices→∀ t∈Ioc 0 (T₀ (k+Q.offset)),
      ∀ᵐ x ∂round (I (k+Q.offset)).dim,(Q.row k).phaseWeight i t x≤a→m k i t x=0 ∧ dm k i t x=0)
    (hMul : ∀ k i,i∈(Q.row k).indices→∀ t∈Ioc 0 (T₀ (k+Q.offset)),
      ∀ Y : Amb (I (k+Q.offset)).dim→Amb (I (k+Q.offset)).dim,ContDiff ℝ ∞ Y→
      (∀ x,‖x‖=Real.sqrt (I (k+Q.offset)).dim→⟪Y x,x⟫_ℝ=0)→
      (∫ x,‖dm k i t x‖^2*‖Y x‖^2 ∂round (I (k+Q.offset)).dim)≤N₀*roundFieldCost (I (k+Q.offset)).dim t Y)
    (N : ∀ k,PhaseNormalSampling (I (k+Q.offset)).A) :
    Tendsto (fun k=>recoveryBracket (Q.row k).indices (Q.row k).list.weight (T₀ (k+Q.offset))
      (fun i t=>ENNReal.ofReal ((phaseProjectedDualNorm t (phaseProjectedCharge (I (k+Q.offset)).ρ
        (N k) (m k i t) (gradS ((amplitudeLevel i)⁻¹ • r.a (k+Q.offset)))))^2)+
        ENNReal.ofReal ((roundTangentDualNorm (I (k+Q.offset)).dim t
          (fun x=>((amplitudeLevel i)⁻¹*((I (k+Q.offset)).ρ x*m k i t x)) •
            (I (k+Q.offset)).A x (gradS (r.a (k+Q.offset)) x)))^2)) /
      ENNReal.ofReal (r.s (k+Q.offset))) atTop (𝓝 0) := by
  let σ k := k+Q.offset
  let T k := T₀ (σ k)
  let A k := (Q.row k).indices
  let w k := (Q.row k).list.weight
  let U k i t := ENNReal.ofReal ((roundTangentDualNorm (I (σ k)).dim t
        (fun x=>((amplitudeLevel i)⁻¹*((I (σ k)).ρ x*m k i t x)) •
          (I (σ k)).A x (gradS (r.a (σ k)) x)))^2)
  let Ucost k := recoveryBracket (A k) (w k) (T k) (U k)/ENNReal.ofReal (r.s (σ k))
  have hUcost : Tendsto Ucost atTop (𝓝 0) :=
    actual_phase_P25_first_selected_tail Q hK ha hM hN₀ m dm hm hmB hSupp hMul
  let BE := 4*(phaseExteriorOverlapBound/a)
  have hBE : 0≤BE := by unfold BE phaseExteriorOverlapBound;positivity
  obtain ⟨C,hC,hP18⟩ := actual_phase_P18_selected_tail Q hj hK hV hPg hPv hL
  obtain ⟨H,hH,hResidual⟩ := actual_phase_P19_residual_selected L j hj c hc hK
  have hWeights k := actual_phase_center_common_weights (Q.row k)
  choose W hW hWrep hLaw using hWeights
  apply phase_projection_tendsto_zero_of_small_upper
  intro q hq
  obtain ⟨ε,hε,η,hη,δ,hδ,hSmall⟩ :=
    phaseP25_small_parameters c j (hc j) ha hM hH hBE hq
  have hεpos : 0<ε := hε.1
  have hε' : ε∈Ioc (0:ℝ) 1 := ⟨hε.1,hε.2.trans (by norm_num)⟩
  let S k : ActualPhaseP18Data (Q.row k) δ C hδ := Classical.choice (hP18 k δ hδ)
  let Dset k := phaseSelectedCenterSet (Q.row k) (W k) ε η
  have hD k i : MeasurableSet (Dset k i) := phaseSelectedCenterSet_measurable (Q.row k) (hW k) ε η i
  have hArea k : recoveryBracket (A k) (w k) (T k)
      (fun i t=>ENNReal.ofReal (phaseCenterAreaCost (r.s (σ k)) (Dset k) i t))≤ENNReal.ofReal (Pang/η^2) :=
    actual_phase_M13_area_receiver (Q.row k) (Q.wide k) (hW k) (hLaw k) hε.1 hη hPa
      (hAngle k ε hε (W k) (hW k) (hWrep k) (hLaw k))
  let ζ := fun x=>1-risingCutoff (1/4) (1/2) x
  have hζ : ContDiff ℝ 2 ζ := (contDiff_const.sub (risingCutoff_smooth _ _)).of_le (by norm_num)
  have hζB (y : ℝ) : |ζ y|≤1 := by
    unfold ζ
    rw [abs_of_nonneg (sub_nonneg.mpr (risingCutoff_le_one _ _ _))]
    exact sub_le_self _ (risingCutoff_nonneg _ _ _)
  have hζ₁ (y : ℝ) (hy : y≤1/4) : ζ y=1 := by
    change 1-risingCutoff (1/4) (1/2) y=1
    rw [risingCutoff_zero (by norm_num : (1/4:ℝ)<1/2) hy,sub_zero]
  have hζ₀ (y : ℝ) (hy : y≥1/2) : ζ y=0 := by
    change 1-risingCutoff (1/4) (1/2) y=0
    rw [risingCutoff_one (by norm_num : (1/4:ℝ)<1/2) hy,sub_self]
  let Gcost k := recoveryBracket (A k) (w k) (T k)
    (phaseOriginalBandCost (S k) ε (Dset k) (phaseP25Cutoff a) (1/4) 6)
  have hGcost : Tendsto Gcost atTop (𝓝 0) :=
    actual_phase_P23_selected_tail Q hZero hj hK hL hC S (show 0<a/4 by positivity) hε.1
      (by norm_num : (0:ℝ)<1/4) (by norm_num : (1/4:ℝ)≤6)
      (phaseP25Cutoff a) ζ ((phaseP25Cutoff_smooth a).of_le (by norm_num)) hζ
      (phaseP25Cutoff_compact ha) (phaseP25Cutoff_between a) (fun _ hx=>phaseP25Cutoff_zero ha hx)
      hζB hζ₁ hζ₀ Dset hD (div_nonneg hPa (sq_nonneg _)) hArea
  let C₀ := ENNReal.ofReal (5*phaseP25SmallCoefficient c j a M H ε η δ)*ENNReal.ofReal BE
  let C₁ := ENNReal.ofReal (5*phaseP25BadCoefficient c j M ε)
  let C₂ := ENNReal.ofReal (5*phaseP25FirstCoefficient ε)+1
  have hC₀q : C₀<ENNReal.ofReal q := by
    have hCsmall : 0≤5*phaseP25SmallCoefficient c j a M H ε η δ := by
      have hExp : 0<1-Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
      have hEC : 0≤phaseP25EnergyCoefficient c j M :=
        div_nonneg (sq_nonneg _) (mul_nonneg (hc j).le (by norm_num))
      have hTr : 0≤Components.traceConstant 16 := Components.traceConstant_nonneg (by norm_num)
      unfold phaseP25SmallCoefficient
      positivity
    unfold C₀
    rw [← ENNReal.ofReal_mul hCsmall]
    exact (ENNReal.ofReal_lt_ofReal_iff hq).mpr hSmall
  refine ⟨C₀,hC₀q,(fun k=>C₀+C₁*Gcost k+C₂*Ucost k),?_,?_⟩
  · have h₁ := ENNReal.Tendsto.const_mul (a:=C₁) hGcost (Or.inr ENNReal.ofReal_ne_top)
    have h₂ := ENNReal.Tendsto.const_mul (a:=C₂) hUcost (Or.inr (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.one_ne_top⟩))
    simpa only [mul_zero,add_zero] using (tendsto_const_nhds.add h₁).add h₂
  · apply Filter.Eventually.of_forall
    intro k
    have hRes (i : ℕ) (hi : i∈(Q.row k).indices) (t : ℝ) (ht : t∈Ioc 0 (T k)) :=
      hResidual I r p Nmin (Q.hJ k) (Q.row k) (Q.normal k) (S k) i hi t ht
    exact actual_phase_P25_fixed_bracket (Q.row k) hK (Finset.mem_Icc.mpr ⟨hj,Q.hJ k⟩)
      ((Q.hT k).2.trans (by norm_num)) (Q.hNorm k) (hW k) (hWrep k) (hLaw k)
      (Q.wide k) (Q.normal k) hε' hη (S k) ha hM hH hRes (N k) (m k)
      (fun i hi t ht=>(hm k i hi t ht).1.aestronglyMeasurable) (hmB k)
      (fun i hi t ht=>(hSupp k i hi t ht).mono fun x hx h=> (hx h).1)

end YauGap.Recovery
