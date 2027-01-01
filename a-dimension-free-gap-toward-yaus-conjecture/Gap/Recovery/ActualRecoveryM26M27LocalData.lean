module
public import Gap.Recovery.ActualRecoveryM27UniformRetained
public import Gap.Recovery.ActualRecoveryM26ErrorReceiver

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection RecoveryGradientList Limit
open scoped ENNReal ContDiff NNReal Topology

set_option maxHeartbeats 3400000 in
/-- The precise weak signed/curvature input to Proposition 9.1 of the
original retained list. The positive law is the exact activated patch
and the error is the same finite cutoff approximation measure. -/
theorem actual_recovery_M26_M27_localData
    (L₀ : NNReal) (j : ℕ) (hj : 2≤j)
    (c : ℕ→ℝ) (hc : ∀ j,0<c j) {K V P : ℝ} (hK : 0<K) (hV : 0≤V) (hP : 0≤P) :
    ∃ G>0, ∃ E>0, ∀ {n : ℕ} (hn : 0<n) (hn₂ : 2≤n) {ρ : Amb n→ℝ} {A : Amb n→End n}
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
      (hBand : (∑ i∈I,ENNReal.ofReal (amplitudeLevel i)^2*
        (∫⁻ t,∫⁻ x in centralBand (1/8) 16 s (Q i).scale t,
          ENNReal.ofReal (commonNormalizedScaleStressEnergy (Q i) t x) ∂(Q i).law ∂logTime T))≤ENNReal.ofReal P),
      let M := actualAmplitudeMajorant hn p pair hs (smoothGraphMap n ⟨a,ha⟩) (smoothGraphMap n b) (smoothGraphMap n d)
      let ctx := fun i=>O.retainedContext j i (weightedH2Value p M) (Q i)
      let R := actualRecoveryList pair hs a b.val ha (SmoothSphereTests.smooth b) hCharge I T K ctx
        (fun i=>O.retainedContext_measurable j i (weightedH2Value p M) (Q i))
      let η := fun i t x=>(recoveryEtaWindow K).value (ctx i t x)
      let β := recoveryPhysicalGate I T (fun i t x=>(recoveryBetaWindow K).value (ctx i t x))
      let g := R.localRecoveryCharge η
      let Z := ∫ x,s⁻¹*hsSq (correctedTensor ρ A s a b.val x) ∂round n
      let N := 2*(5*(8*Real.log 128+Real.log ((2^52:ℝ)*128)/48))*
        (∫ x,4* |a x| * |b.val x-a x| ∂weighted ρ)
      (∀ i t,IsFiniteMeasure (R.localRecoveryError η i t)) ∧
      (∀ i,Measurable (fun t=>(R.localRecoveryError η i t).real univ)) ∧
      (∀ WJ : R.WeakRecoveryJets hn g,
        R.WeakLocalChargeData WJ A β (R.localRecoveryError η) (1/2) G (E*Z) N (fun _=>E*(Z+T))) := by
  obtain ⟨G,hG,E,hE,hBud⟩ := actual_recovery_M27_uniform_retained L₀ j hj c hc hK hV hP
  refine ⟨G,hG,E,hE,?_⟩
  intro n hn hn₂ ρ A p pair s hs a ha b d hab hbd hCharge O J hJ I hN hq Q hQ hPos T hT hT₁ Bwide hTail hNorm hL hM hB haUnit hBand
    M ctx R η β g Z N
  have hTU : ∀ i∈I,2*T≤(Q i).U := fun i hi=>(Bwide i hi).hU
  have hj' : j∈Finset.Icc 2 J := Finset.mem_Icc.mpr ⟨hj,hJ⟩
  have hηm (i : ℕ) : Measurable (Function.uncurry (η i)) :=
    (recoveryEtaWindow K).value_smooth.continuous.measurable.comp (O.retainedContext_measurable j i (weightedH2Value p M) (Q i))
  have hBoxη (i : ℕ) (t : ℝ) (x : Amb n) : η i t x∈Icc (0:ℝ) 1 := (recoveryEtaWindow K).value_between (ctx i t x)
  have hMu : IsProbabilityMeasure (weighted R.ρ) := pair.2.2.1.1
  have hFin (i : ℕ) (t : ℝ) : IsFiniteMeasure (R.localRecoveryError η i t) :=
    recovery_local_error_finite R hMu η hηm hBoxη i t
  have hεm (i : ℕ) : Measurable (fun t=>(R.localRecoveryError η i t).real univ) :=
    (R.localRecoveryError_mass_measurable hηm i).ennreal_toReal
  obtain ⟨_,hErr,hPosNeg⟩ := actual_recovery_M26_retained_assembly O hj' b d hab hbd hCharge c hc I hN hq hK Q hQ hTU hPos
  obtain ⟨hOriginal,hRem⟩ := hBud hn hn₂ p pair hs ha b d hab hbd hCharge O hJ I hN hq Q hQ hPos hT hT₁ Bwide hTail hNorm hL hM hB haUnit hBand
  have hRealErr : recoveryBracket I R.weight T (fun i t=>ENNReal.ofReal ((R.localRecoveryError η i t).real univ+
      ∫ x,max (-g i t x) 0 ∂weighted R.ρ))≤ENNReal.ofReal N := by
    refine (recovery_signed_error_bracket_of_neg R η hηm (fun i t=>(hPosNeg i t).2)).trans ?_
    let H := ENNReal.ofReal (8*Real.log 128+Real.log ((2^52:ℝ)*128)/48)
    have hErr' : recoveryBracket I R.weight T (fun i t=>R.localRecoveryError η i t univ)≤
      (5:ℝ≥0∞)*H*∫⁻ x,ENNReal.ofReal (4* |a x| * |b.val x-a x|) ∂weighted ρ := hErr
    refine (mul_le_mul' le_rfl hErr').trans_eq ?_
    have hI : Integrable (fun x=>4* |a x| * |b.val x-a x|) (weighted ρ) :=
      pair.2.2.1.integrable ((ha.continuous.abs.const_mul 4).mul ((SmoothSphereTests.smooth b).continuous.sub ha.continuous).abs)
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _=>by positivity)]
    let H₀ := 8*Real.log 128+Real.log ((2^52:ℝ)*128)/48
    have hH₀ : 0≤H₀ := by
      unfold H₀
      have h1 := Real.log_nonneg (by norm_num : (1:ℝ)≤128)
      have h2 := Real.log_nonneg (by norm_num : (1:ℝ)≤(2^52:ℝ)*128)
      positivity
    let e : ℝ := ∫ x,4* |a x| * |b.val x-a x| ∂weighted ρ
    change (2:ℝ≥0∞)*((5:ℝ≥0∞)*ENNReal.ofReal H₀*ENNReal.ofReal e)=ENNReal.ofReal (2*(5*H₀)*e)
    rw [show (5:ℝ≥0∞)=ENNReal.ofReal 5 by norm_num,show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤5),← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hH₀),
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    congr 1
    ring
  refine ⟨hFin,hεm,fun WJ=>⟨?_,hRealErr,hOriginal,?_⟩⟩
  · intro i hi
    exact ae_of_all _ fun t=>(hPosNeg i t).1
  · intro h hh r hr
    exact hRem WJ ⟨hh.1.trans_le hr.1,hr.2.trans (min_le_right _ _)⟩

end YauGap.Recovery
