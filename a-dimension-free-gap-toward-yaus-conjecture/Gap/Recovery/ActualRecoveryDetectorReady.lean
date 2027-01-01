module
public import Gap.Recovery.ActualRecoveryRetainedForwardBand
public import Gap.Recovery.ActualRecoveryM26M27LocalData
public import Gap.Recovery.ActualRecoveryM25UniformAssembly

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection RecoveryGradientList Limit
open scoped ENNReal ContDiff NNReal Topology

/-- All actual physical retained input for native row-specific Proposition
9.1, except the separate short-displacement bound M:28. -/
structure RecoveryDetectorReady {n : ℕ} (L : RecoveryGradientList n ℕ) (hn : 0<n)
    (A : Amb n→End n) (g V ψ β : ℕ→ℝ→Amb n→ℝ)
    (ε : ℕ→ℝ→Measure (Amb n)) (D B J N R : ℝ) where
  dψ : ℕ→ℝ→Amb n→Amb n
  dβ : ℕ→ℝ→Amb n→Amb n
  hgm : ∀ i,Measurable (Function.uncurry (g i))
  hVm : ∀ i,Measurable (Function.uncurry (V i))
  hψm : ∀ i,Measurable (Function.uncurry (ψ i))
  hβm : ∀ i,Measurable (Function.uncurry (β i))
  hεm : ∀ i,Measurable (fun t=>(ε i t).real univ)
  hdψm : ∀ i,Measurable (Function.uncurry (dψ i))
  hdβm : ∀ i,Measurable (Function.uncurry (dβ i))
  h₂ : ∀ i t,MemLp (fun x=>L.ρ x*g i t x) 2 (round n)
  hψ : ∀ i t,VolumeHOne (ψ i t) (dψ i t)
  hβ : ∀ i t,VolumeHOne (β i t) (dβ i t)
  hb : ∀ i,ContDiff ℝ ∞ (L.b i)
  hε : ∀ i t,IsFiniteMeasure (ε i t)
  forward : L.ForwardChargeData g V D B
  cut : L.WeakRecoveryCutoffData g ψ β dψ dβ B
  band : L.RowDisplacementBandData (1/2) 3 ((Real.log 2)^2/491520000) D B
  localData : ∀ WJ : L.WeakRecoveryJets hn g,L.WeakLocalChargeData WJ A β ε (1/2) B J N (fun _=>R)

set_option maxHeartbeats 4200000 in
/-- The entire non-displacement retained detector interface is produced
from the one actual common law. Uniform constants precede all inputs. -/
theorem actual_recovery_retained_detector_ready
    (L₀ : NNReal) (j : ℕ) (hj : 2≤j)
    (c : ℕ→ℝ) (hc : ∀ j,0<c j) {K V P Pvol : ℝ} (hK : 0<K) (hV : 0≤V) (hP : 0≤P) (hPvol : 0≤Pvol) :
    ∃ D≥0, ∃ B≥0, ∃ E>0, ∀ {n : ℕ} (hn : 0<n) (hn₂ : 2≤n) {ρ : Amb n→ℝ} {A : Amb n→End n}
      (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A) {s : ℝ} (hs : 0<s)
      {a : Amb n→ℝ} (ha : ContDiff ℝ ∞ a)
      (b d : SmoothSphereTests n)
      (hab : weightedH2X p pair.1.continuous s (smoothGraphMap n ⟨a,ha⟩) = weightedH2Value p (smoothGraphMap n b))
      (hbd : weightedH2X p pair.1.continuous s (smoothGraphMap n b) = weightedH2Value p (smoothGraphMap n d))
      (hCharge : ∀ x,‖x‖=Real.sqrt n→ρ x*b.val x= -s*lapS a x)
      (O : CommonOrderObstacleFamily hn p pair hs ha L₀) {J : ℕ} (hJ : j≤J)
      (I : Finset ℕ) (hN : ∀ i∈I,i<O.N j)
      (hq : ∀ i∈I,∃ z∈commonOrderIndices J i O.N,weightedH2Value p (O.source z).q≠0)
      (Q : ℕ→CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)))
      (hQ : ∀ i (hi : i∈I),Q i=(O.physicalSources J i c hc (hq i hi)).pruneZero)
      (hPos : ∀ i∈I,0<weighted ρ (O.retainedMarker j i
        (weightedH2Value p (actualAmplitudeMajorant hn p pair hs (smoothGraphMap n ⟨a,ha⟩)
          (smoothGraphMap n b) (smoothGraphMap n d))) K))
      {T : ℝ} (hT : 0<T) (hT₁ : T≤1)
      (Bwide : ∀ i∈I, Transport.Range (Q i) (1/256) 64 T)
      (hTail : ∀ i∈I,(2/3:ℝ)*(T^96/(Q i).U^144)≤(1/8)/2)
      (hNorm : (graphClipNorm p pair s (smoothGraphMap n ⟨a,ha⟩))^2≤4)
      (hL : LipschitzWith L₀ dyadicAmplitudeCutoff)
      (hM : (graphClipNorm p pair s (actualAmplitudeMajorant hn p pair hs (smoothGraphMap n ⟨a,ha⟩)
        (smoothGraphMap n b) (smoothGraphMap n d)))^2≤V)
      (hB : (graphClipNorm p pair s (smoothGraphMap n b))^2≤V)
      (haUnit : ∫ x,a x^2 ∂weighted ρ=1)
      (hVolume : (∑ i∈I,ENNReal.ofReal (amplitudeLevel i)^2*
        ENNReal.ofReal (bandRoundVolumeConstant (1/8) 16*(Q i).volumeBandBudget))≤ENNReal.ofReal Pvol)
      (hBand : (∑ i∈I,ENNReal.ofReal (amplitudeLevel i)^2*
        (∫⁻ t,∫⁻ x in centralBand (1/8) 16 s (Q i).scale t,
          ENNReal.ofReal (commonNormalizedScaleStressEnergy (Q i) t x) ∂(Q i).law ∂logTime T))≤ENNReal.ofReal P),
      let M := actualAmplitudeMajorant hn p pair hs (smoothGraphMap n ⟨a,ha⟩) (smoothGraphMap n b) (smoothGraphMap n d)
      let ctx := fun i=>O.retainedContext j i (weightedH2Value p M) (Q i)
      let R := actualRecoveryList pair hs a b.val ha (SmoothSphereTests.smooth b) hCharge I T K ctx
        (fun i=>O.retainedContext_measurable j i (weightedH2Value p M) (Q i))
      let η := fun i t x=>(recoveryEtaWindow K).value (ctx i t x)
      let g := R.localRecoveryCharge η
      let ψ := recoveryPhysicalGate I T (fun i t x=>(recoveryPsiWindow K).value (ctx i t x))
      let β := recoveryPhysicalGate I T (fun i t x=>(recoveryBetaWindow K).value (ctx i t x))
      let ε := R.localRecoveryError η
      let W := fun i=>recoveryBandWeight (Q i)
      let Z := ∫ x,s⁻¹*hsSq (correctedTensor ρ A s a b.val x) ∂round n
      let N := 2*(5*(8*Real.log 128+Real.log ((2^52:ℝ)*128)/48))*
        (∫ x,4* |a x| * |b.val x-a x| ∂weighted ρ)
      Nonempty (RecoveryDetectorReady R hn A g W ψ β ε D B (E*Z) N (E*(Z+T))) := by
  obtain ⟨D,hD,B₁,hB₁,hForward⟩ := actual_recovery_retained_forward_band L₀ j hj c hc hK hV hP
  obtain ⟨B₂,hB₂,hCut⟩ := actual_recovery_M25_uniform L₀ j hK hV hPvol
  obtain ⟨B₃,hB₃,E,hE,hLocal⟩ := actual_recovery_M26_M27_localData L₀ j hj c hc hK hV hP
  let B := B₁+B₂+B₃
  have hB : 0≤B := add_nonneg (add_nonneg hB₁ hB₂) hB₃.le
  have hB₁' : B₁≤B := by unfold B; linarith only [hB₂,hB₃]
  have hB₂' : B₂≤B := by unfold B; linarith only [hB₁,hB₃]
  have hB₃' : B₃≤B := by unfold B; linarith only [hB₁,hB₂]
  refine ⟨D,hD,B,hB,E,hE,?_⟩
  intro n hn hn₂ ρ A p pair s hs a ha b d hab hbd hCharge O J hJ I hN hq Q hQ hPos T hT hT₁ Bwide hTail hNorm hL hM hBgraph haUnit hVolume hBand
    M ctx R η g ψ β ε W Z N
  have hTU : ∀ i∈I,2*T≤(Q i).U := fun i hi=>(Bwide i hi).hU
  obtain ⟨hgm,hVm,h₂,hFor,hBandData⟩ :=
    hForward hn hn₂ p pair hs ha b d hab hbd hCharge O hJ I hN hq Q hQ hPos hT hT₁ Bwide hTail hNorm hL hM hBgraph haUnit hBand
  obtain ⟨dψ,dβ,hψm,hβm,hdψm,hdβm,hψ,hβ,hCutData⟩ :=
    hCut hn p pair hs ha O (zero_lt_two.trans_le hj) I hN M hM Q hT hT₁ hTU hTail hNorm hL hVolume
      b.val (SmoothSphereTests.smooth b) hCharge
  obtain ⟨hε,hεm,hLocalData⟩ :=
    hLocal hn hn₂ p pair hs ha b d hab hbd hCharge O hJ I hN hq Q hQ hPos hT hT₁ Bwide hTail hNorm hL hM hBgraph haUnit hBand
  obtain ⟨band⟩ := hBandData
  have hb (i : ℕ) : ContDiff ℝ ∞ (R.b i) := (SmoothSphereTests.smooth b).const_smul ((amplitudeLevel i)⁻¹)
  refine ⟨⟨dψ,dβ,hgm,hVm,hψm,hβm,hεm,hdψm,hdβm,h₂,hψ,hβ,hb,hε,?_,?_,?_,?_⟩⟩
  · exact ⟨hFor.charge,hFor.budget.trans (ENNReal.ofReal_le_ofReal hB₁'),hFor.source,hFor.target⟩
  · exact ⟨hCutData.cutoff,hCutData.buffer,hCutData.patch_one,hCutData.local_charge,
      hCutData.area.trans (ENNReal.ofReal_le_ofReal hB₂'),hCutData.inner.trans (ENNReal.ofReal_le_ofReal hB₂'),
      hCutData.outer.trans (ENNReal.ofReal_le_ofReal hB₂'),hCutData.gradient.trans (ENNReal.ofReal_le_ofReal hB₂')⟩
  · exact ⟨band.center,band.center_measurable,band.amplitude,
      fun j=>(band.bands j).trans (ENNReal.ofReal_le_ofReal hB₁'),band.heat_bands⟩
  · intro WJ
    have h := hLocalData WJ
    exact ⟨h.positive,h.error,h.original,fun u hu r hr=>(h.corrected u hu r hr).trans (ENNReal.ofReal_le_ofReal
      (add_le_add (mul_le_mul_of_nonneg_right hB₃' (Real.rpow_nonneg (hu.1.trans_le hr.1).le _)) le_rfl))⟩

end YauGap.Recovery
