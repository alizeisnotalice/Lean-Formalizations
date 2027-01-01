module
public import Gap.Recovery.ActualRecoveryM27GlobalBound
public import Gap.Recovery.ActualRecoveryIntrinsicWindowAssembly
public import Gap.Recovery.ActualRecoveryP17Multiplier
public import Gap.Recovery.ActualRecoveryM26RetainedSupport

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace RecoveryGradientList Limit
open scoped ENNReal ContDiff InnerProductSpace NNReal

set_option maxHeartbeats 3200000 in
/-- Same literal retained eta, exact weak current and cutoff derivative.
The two independent constructions of its gradient are identified using
the closed H¹ graph; the multiplier joins the actual intrinsic costs. -/
theorem actual_recovery_M27_retained_inputs
    (L₀ : NNReal) (j : ℕ) (hj : 2≤j)
    (c : ℕ→ℝ) (hc : ∀ j,0<c j) {K : ℝ} (hK : 0<K) :
    ∃ C≥0, ∃ D>0, ∀ {n : ℕ} (hn : 0<n) {ρ : Amb n→ℝ} {A : Amb n→End n}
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
      (hL : LipschitzWith L₀ dyadicAmplitudeCutoff),
      let M := actualAmplitudeMajorant hn p pair hs (smoothGraphMap n ⟨a,ha⟩) (smoothGraphMap n b) (smoothGraphMap n d)
      let ctx := fun i=>O.retainedContext j i (weightedH2Value p M) (Q i)
      let R := actualRecoveryList pair hs a b.val ha (SmoothSphereTests.smooth b) hCharge I T K ctx
        (fun i=>O.retainedContext_measurable j i (weightedH2Value p M) (Q i))
      let η := fun i t x=>(recoveryEtaWindow K).value (ctx i t x)
      let g := R.localRecoveryCharge η
      let w := c j*(3/16:ℝ)^4
      let H := ENNReal.ofReal (8*Real.log 128 + Real.log ((2^52:ℝ)*128)/48)
      let B := ∑ i∈I,R.weight i*∫⁻ t,∫⁻ x in centralBand (1/8) 16 s (Q i).scale t,
        ENNReal.ofReal (commonNormalizedScaleStressEnergy (Q i) t x) ∂(Q i).law ∂logTime T
      ∃ dη : ℕ→ℝ→Amb n→Amb n,
        (∀ i,Measurable (Function.uncurry (η i))) ∧
        (∀ i∈I,Measurable (Function.uncurry (dη i))) ∧
        (∀ i∈I,∀ t∈Ioc 0 T,VolumeHOne (η i t) (dη i t)) ∧
        (∀ i t x,η i t x∈Icc (0:ℝ) 1) ∧
        (∀ i∈I,∀ t x,‖x‖=Real.sqrt n→0<η i t x→
          a x/amplitudeLevel i∈Icc (1/4:ℝ) 6 ∧ x∈centralBand (1/8) 16 s (Q i).scale t) ∧
        (∀ i∈I,∀ t,∀ᵐ x ∂weighted ρ,0<η i t x→w≤(Q i).weight x ∧ |R.b i x|≤4*K) ∧
        (∀ i∈I,∀ t∈Ioc 0 T,∀ {Y : Amb n→ℝ},ContDiff ℝ ∞ Y →
          (∫ x,Y x^2*‖dη i t x‖^2 ∂round n)≤C*(∫ x,t⁻¹*Y x^2+‖gradS Y x‖^2 ∂round n)) ∧
        (Nonempty (R.WeakRecoveryJets hn g)) ∧
        recoveryBracket I R.weight T (fun i t=>∫⁻ x,ENNReal.ofReal ⟪A x (dη i t x),dη i t x⟫_ℝ ∂weighted ρ)≤
          ENNReal.ofReal D*((5:ℝ≥0∞)*H*(∫⁻ x,ENNReal.ofReal ⟪A x (gradS a x),gradS a x⟫_ℝ ∂weighted ρ)+
            H*ENNReal.ofReal (50*commonOrderCostBound L₀ j)+H*ENNReal.ofReal (50*commonOrderCostBound L₀ j)+
            (5:ℝ≥0∞)*H*(∫⁻ x,ENNReal.ofReal ⟪A x (roundH2Gradient M x),roundH2Gradient M x⟫_ℝ ∂weighted ρ)+ENNReal.ofReal w⁻¹*B) := by
  obtain ⟨U,hU,hHeat⟩ := exists_retained_recovery_eta_positive_heat L₀ j hj c hc hK
  let C := U/(1-Real.exp (-1))
  have hC : 0≤C := div_nonneg hU (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
  have hWindow := (recovery_windows_valid hK).2.2
  have hSuppWindow (z : Fin 5→ℝ) (hz : (recoveryEtaWindow K).value z≠0) :
      z 0∈Icc (1/4:ℝ) 6 ∧ z 4∈Icc (1/8:ℝ) 16 := by
    have h := (recovery_windows_nested hK z).2.2.2 hz
    exact ⟨⟨by linarith only [h.1.1],by linarith only [h.1.2]⟩,⟨h.2.2.2.2.1.le,h.2.2.2.2.2.le⟩⟩
  obtain ⟨D,hD,hGrad⟩ := actual_recovery_window_intrinsic_gradient (recoveryEtaWindow K) hWindow hSuppWindow
  refine ⟨C,hC,D,hD,?_⟩
  intro n hn ρ A p pair s hs a ha b d hab hbd hCharge O J hJ I hN hq Q hQ hPos T hT hT₁ Bwide hTail hNorm hL
    M ctx R η g w H B
  have hj' : j∈Finset.Icc 2 J := Finset.mem_Icc.mpr ⟨hj,hJ⟩
  have hW : 0<w := mul_pos (hc j) (by norm_num)
  have hTU : ∀ i∈I,2*T≤(Q i).U := fun i hi=>(Bwide i hi).hU
  have hEta (i : ℕ) : Measurable (Function.uncurry (η i)) :=
    (recoveryEtaWindow K).value_smooth.continuous.measurable.comp (O.retainedContext_measurable j i (weightedH2Value p M) (Q i))
  have hBox : ∀ i t x,η i t x∈Icc (0:ℝ) 1 := fun i t x=>(recoveryEtaWindow K).value_between (ctx i t x)
  have hRow (i : ℕ) (hi : i∈I) :=
    actual_recovery_eta_retained_support O hj' (hN i hi) b d hab hbd c hc (hq i hi) hK (hPos i hi)
  have hSupp (i : ℕ) (hi : i∈I) (t : ℝ) (x : Amb n) (_hx : ‖x‖=Real.sqrt n) (hxη : 0<η i t x) :
      a x/amplitudeLevel i∈Icc (1/4:ℝ) 6 ∧ x∈centralBand (1/8) 16 s (Q i).scale t := by
    change 0<(recoveryEtaWindow K).value (O.retainedContext j i (weightedH2Value p M) (Q i) t x) at hxη
    rw [hQ i hi] at hxη ⊢
    exact (hRow i hi).2.2.1 t x hxη
  have hWeight (i : ℕ) (hi : i∈I) (t : ℝ) :
      ∀ᵐ x ∂weighted ρ,0<η i t x→w≤(Q i).weight x ∧ |R.b i x|≤4*K := by
    have h := (hRow i hi).2.2.2 t
    filter_upwards [h] with x hx hη
    change c j*(3/16:ℝ)^4≤(Q i).weight x ∧ |(amplitudeLevel i)⁻¹*b.val x|≤4*K
    change 0<(recoveryEtaWindow K).value (O.retainedContext j i (weightedH2Value p M) (Q i) t x) at hη
    rw [hQ i hi] at hη ⊢
    exact hx hη
  obtain ⟨dη,hdm,hJet,hCost⟩ := hGrad hn p pair hs ha O (zero_lt_two.trans_le hj) I hN M Q hT hT₁ hTU hTail hNorm hL hW
    (fun i hi t=>(hWeight i hi t).mono fun _ hx hη=>(hx hη).1)
  have hMul (i : ℕ) (hi : i∈I) (t : ℝ) (ht : t∈Ioc 0 T) :
      ∀ {Y : Amb n→ℝ},ContDiff ℝ ∞ Y →
      (∫ x,Y x^2*‖dη i t x‖^2 ∂round n)≤C*(∫ x,t⁻¹*Y x^2+‖gradS Y x‖^2 ∂round n) := by
    have hiWide := Bwide i hi
    rw [hQ i hi] at hiWide
    obtain ⟨v,hv,hvs,hH⟩ := hHeat hn p pair hs ha b d hab hbd O hJ (hN i hi) (hq i hi) (hPos i hi) hiWide ht
    have he : v.value=ᵐ[round n] η i t := by
      filter_upwards [hv] with x hx
      change _=(recoveryEtaWindow K).value (O.retainedContext j i (weightedH2Value p M) (Q i) t x)
      rw [hQ i hi]
      exact hx
    intro Y hY
    exact actual_recovery_eta_scalar_multiplier hn v (hJet i hi t ht) he ht.1 hU hH Y hY
  have hgM (i : ℕ) : Measurable (Function.uncurry (g i)) :=
    (hEta i).mul ((R.b_continuous i).measurable.comp measurable_snd)
  have hSrc (i : ℕ) (t : ℝ) : MemLp (fun x=>R.ρ x*g i t x) 2 (round n) := by
    have hbM : MemLp (fun x=>R.ρ x*R.b i x) 2 (round n) := memLp_roundSupport (round_support n) ((R.density_continuous).mul (R.b_continuous i))
    refine hbM.norm.mono' ?_ ?_
    · exact ((R.density_continuous.measurable).mul ((hgM i).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    · filter_upwards [] with x
      change ‖R.ρ x*(η i t x*R.b i x)‖≤‖R.ρ x*R.b i x‖
      rw [show R.ρ x*(η i t x*R.b i x)=η i t x*(R.ρ x*R.b i x) by ring,norm_mul,Real.norm_of_nonneg (hBox i t x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hBox i t x).2
  refine ⟨dη,hEta,hdm,hJet,hBox,hSupp,hWeight,hMul,R.weakRecoveryJets_nonempty hn R.density_continuous hgM hSrc,?_⟩
  exact hCost

end YauGap.Recovery
