module
public import Gap.Recovery.ActualRecoveryM24RowReceiver
public import Gap.Recovery.ActualRecoveryM26RetainedAssembly
public import Gap.Recovery.ActualRecoveryM25UniformCosts

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat RecoveryGradientList Limit
open scoped ENNReal ContDiff NNReal Topology

set_option maxHeartbeats 3500000 in
/-- The actual retained source/patch and row-relative logarithmic scales
satisfy the full forward charge and M:24 input, with one uniform constant
and the original true restricted common weight. -/
theorem actual_recovery_retained_forward_band
    (L₀ : NNReal) (j : ℕ) (hj : 2≤j)
    (c : ℕ→ℝ) (hc : ∀ j,0<c j) {K V P : ℝ} (hK : 0<K) (hV : 0≤V) (hP : 0≤P) :
    ∃ D≥0, ∃ B≥0, ∀ {n : ℕ} (hn : 0<n) (hn₂ : 2≤n) {ρ : Amb n→ℝ} {A : Amb n→End n}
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
      let g := R.localRecoveryCharge η
      let W i := recoveryBandWeight (Q i)
      (∀ i,Measurable (Function.uncurry (g i))) ∧
      (∀ i,Measurable (Function.uncurry (W i))) ∧
      (∀ i t,MemLp (fun x=>R.ρ x*g i t x) 2 (round n)) ∧
      R.ForwardChargeData g W D B ∧
      Nonempty (R.RowDisplacementBandData (1/2) 3 ((Real.log 2)^2/491520000) D B) := by
  let w := c j*(3/16:ℝ)^4
  have hw : 0<w := mul_pos (hc j) (by norm_num)
  let H := 8*Real.log 128+Real.log ((2^52:ℝ)*128)/48
  let H₀ := 8*Real.log 2+Real.log ((2^52:ℝ)*2)/48
  have hH : 0≤H := by
    unfold H
    have h1 := Real.log_nonneg (by norm_num : (1:ℝ)≤128)
    have h2 := Real.log_nonneg (by norm_num : (1:ℝ)≤(2^52:ℝ)*128)
    positivity
  have hH₀ : 0≤H₀ := by
    unfold H₀
    have h1 := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
    have h2 := Real.log_nonneg (by norm_num : (1:ℝ)≤(2^52:ℝ)*2)
    positivity
  let B₁ := (4*K+(4*K)^2/w)*(5*H*16)
  let B₂ := 5*H₀*(4+2*(1+V))
  let B := B₁+B₂
  have hB₁ : 0≤B₁ := by unfold B₁; positivity
  have hB₂ : 0≤B₂ := by unfold B₂; positivity
  have hB : 0≤B := add_nonneg hB₁ hB₂
  obtain ⟨D,hD,hFor⟩ := actual_recovery_forward_charge_data hw (by positivity : 0≤4*K)
  refine ⟨D,hD,B,hB,?_⟩
  intro n hn hn₂ ρ A p pair s hs a ha b d hab hbd hCharge O J hJ I hN hq Q hQ hPos T hT hT₁ Bwide hTail hNorm hL hM hBgraph haUnit hBand
    M ctx R η g W
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  have hTU (i : ℕ) (hi : i∈I) : 2*T≤(Q i).U := (Bwide i hi).hU
  have Bsmall (i : ℕ) (hi : i∈I) : Transport.Range (Q i) (1/8) 16 T := by
    have Bh := Bwide i hi
    refine ⟨hs,by norm_num,by norm_num,hT,hTU i hi,?_⟩
    refine le_trans ?_ Bh.small
    gcongr
    norm_num
  have hj' : j∈Finset.Icc 2 J := Finset.mem_Icc.mpr ⟨hj,hJ⟩
  have hEta (i : ℕ) : Measurable (Function.uncurry (η i)) :=
    (recoveryEtaWindow K).value_smooth.continuous.measurable.comp (O.retainedContext_measurable j i (weightedH2Value p M) (Q i))
  have hBox (i : ℕ) (t : ℝ) (x : Amb n) : η i t x∈Icc (0:ℝ) 1 := (recoveryEtaWindow K).value_between (ctx i t x)
  have hRow (i : ℕ) (hi : i∈I) :=
    actual_recovery_eta_retained_support O hj' (hN i hi) b d hab hbd c hc (hq i hi) hK (hPos i hi)
  have hSupp (i : ℕ) (hi : i∈I) (t : ℝ) (x : Amb n) (_hx : ‖x‖=Real.sqrt n) (hxη : 0<η i t x) :
      x∈centralBand (1/8) 16 s (Q i).scale t := by
    change 0<(recoveryEtaWindow K).value (O.retainedContext j i (weightedH2Value p M) (Q i) t x) at hxη
    rw [hQ i hi] at hxη ⊢
    exact ((hRow i hi).2.2.1 t x hxη).2
  have hWeight (i : ℕ) (hi : i∈I) (t : ℝ) :
      ∀ᵐ x ∂weighted ρ,0<η i t x→w≤(Q i).weight x ∧ |R.b i x|≤4*K := by
    have h := (hRow i hi).2.2.2 t
    filter_upwards [h] with x hx hη
    change c j*(3/16:ℝ)^4≤(Q i).weight x ∧ |(amplitudeLevel i)⁻¹*b.val x|≤4*K
    change 0<(recoveryEtaWindow K).value (O.retainedContext j i (weightedH2Value p M) (Q i) t x) at hη
    rw [hQ i hi] at hη ⊢
    exact hx hη
  have hBoxA (i : ℕ) (_hi : i∈I) (t : ℝ) (_ht : t∈Ioc 0 T) :
      ∀ᵐ x ∂weighted ρ,R.a i (t,x)∈Icc (0:ℝ) 1 := by
    apply ae_of_all
    intro x
    change (activatedFactor K (ctx i t x))^2∈Icc (0:ℝ) 1
    exact ⟨sq_nonneg _,pow_le_one₀ (risingCutoff_nonneg ..) (risingCutoff_le_one ..)⟩
  have hAct (i : ℕ) (_hi : i∈I) (t : ℝ) (_ht : t∈Ioc 0 T) :
      ∀ᵐ x ∂weighted ρ,0<R.a i (t,x)→0<η i t x := by
    apply ae_of_all
    intro x hp
    have hNE : activationWeight K (ctx i t x)≠0 := by
      intro hz
      change 0<(activatedFactor K (ctx i t x))^2 at hp
      rw [activatedFactor,hz,risingCutoff_zero (by norm_num : (1:ℝ)/3<2/3)
        (by norm_num : (0:ℝ)≤1/3)] at hp
      norm_num at hp
    have hNest := recovery_windows_nested hK (ctx i t x)
    have hψ := hNest.1 hNE
    have hβ := hNest.2.1 (by rw [hψ]; norm_num)
    have hη := hNest.2.2.1 (by rw [hβ]; norm_num)
    change 0<(recoveryEtaWindow K).value (ctx i t x)
    rw [hη]
    norm_num
  obtain ⟨hChargeBudget,_,_⟩ := actual_recovery_M26_retained_assembly O hj' b d hab hbd hCharge c hc I hN hq hK Q hQ hTU hPos
  have hMass : (∫⁻ x,ENNReal.ofReal (16*a x^2) ∂weighted ρ)=ENNReal.ofReal 16 := by
    have hI : Integrable (fun x=>16*a x^2) (weighted ρ) := (pair.2.2.1.integrable (ha.continuous.pow 2)).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _=>by positivity),integral_const_mul,haUnit,mul_one]
  have hBud : recoveryBracket I R.weight T (fun i t=>∫⁻ x,ENNReal.ofReal (|g i t x|+(g i t x)^2/(Q i).weight x) ∂weighted ρ)≤ENNReal.ofReal B := by
    refine hChargeBudget.trans ?_
    change ENNReal.ofReal (4*K+(4*K)^2/w)*((5:ℝ≥0∞)*ENNReal.ofReal H*(∫⁻ x,ENNReal.ofReal (16*a x^2) ∂weighted ρ))≤_
    rw [hMass,show (5:ℝ≥0∞)=ENNReal.ofReal 5 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤5),
      ← ENNReal.ofReal_mul (by positivity : 0≤5*H),← ENNReal.ofReal_mul (by positivity : 0≤4*K+(4*K)^2/w)]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hB₂)
  obtain ⟨hForward,hHeat⟩ := hFor hn p pair hs Q R rfl rfl Bsmall η hEta hBox hSupp hWeight hBoxA hAct hBud
  have hgm (i : ℕ) : Measurable (Function.uncurry (g i)) := R.localRecoveryCharge_measurable hEta i
  have hg₂ (i : ℕ) (t : ℝ) : MemLp (fun x=>R.ρ x*g i t x) 2 (round n) := by
    have hbM : MemLp (fun x=>R.ρ x*R.b i x) 2 (round n) :=
      memLp_roundSupport (round_support n) (R.density_continuous.mul (R.b_continuous i))
    refine hbM.norm.mono' ((R.density_continuous.measurable.mul ((hgm i).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable) ?_
    filter_upwards [] with x
    change ‖R.ρ x*(η i t x*R.b i x)‖≤‖R.ρ x*R.b i x‖
    rw [show R.ρ x*(η i t x*R.b i x)=η i t x*(R.ρ x*R.b i x) by ring,norm_mul,Real.norm_of_nonneg (hBox i t x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hBox i t x).2
  refine ⟨hgm,(fun i=>recoveryBandWeight_measurable (Q i) hs),hg₂,hForward,?_⟩
  have hAmp := (actualRecoveryList_nested pair hs a b.val ha (SmoothSphereTests.smooth b) hCharge I T K ctx
    (fun i=>O.retainedContext_measurable j i (weightedH2Value p M) (Q i)) hK (fun _ _ _=>rfl)).2.2.1
  apply actual_recovery_M24_row_receiver Q R rfl rfl a b.val ha (SmoothSphereTests.smooth b)
    (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) hTU
    (fun i _=>ae_of_all _ fun t=>(hAmp i t).mono fun _ hx=>hx.2) _ hHeat
  have hVol : (∫⁻ x,ENNReal.ofReal (s*‖gradS a x‖^2) ∂round n)≤ENNReal.ofReal 4 :=
    (recovery_smooth_graph_volume_cost (p:=p) (pair:=pair) hn hs a ha).trans (ENNReal.ofReal_le_ofReal hNorm)
  have hMb : (∫ x,(b.val x)^2 ∂weighted ρ)≤V := by
    have h := hBgraph
    change (graphClipNorm p pair s (smoothRoundH2 (round n) (round_support n) b.val (SmoothSphereTests.smooth b)))^2≤V at h
    rw [graphClipNorm_smooth hn p pair s (SmoothSphereTests.smooth b)] at h
    unfold smoothFormNorm at h
    have hGrad : 0≤roundGradSq n b.val := integral_nonneg fun _=>sq_nonneg _
    rw [Real.sq_sqrt (add_nonneg (add_nonneg (massSq_nonneg _ _) (pair.2.2.1.energy_nonneg _)) (mul_nonneg hs.le hGrad))] at h
    change massSq (weighted ρ) b.val≤V
    exact (le_add_of_nonneg_right (add_nonneg (pair.2.2.1.energy_nonneg _) (mul_nonneg hs.le hGrad))).trans (by simpa [add_assoc] using h)
  have hAB : (∫⁻ x,ENNReal.ofReal (4* |a x*b.val x|) ∂weighted ρ)≤ENNReal.ofReal (2*(1+V)) := by
    have hI : Integrable (fun x=>4* |a x*b.val x|) (weighted ρ) :=
      pair.2.2.1.integrable ((ha.continuous.mul (SmoothSphereTests.smooth b).continuous).abs.const_mul _)
    have hJ : Integrable (fun x=>2*(a x^2+(b.val x)^2)) (weighted ρ) :=
      pair.2.2.1.integrable (((ha.continuous.pow 2).add ((SmoothSphereTests.smooth b).continuous.pow 2)).const_mul 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _=>by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (integral_mono_ae hI hJ (ae_of_all _ fun x=>?_)).trans ?_
    · change 4* |a x*b.val x|≤2*(a x^2+(b.val x)^2)
      rw [abs_mul]
      have h := sq_nonneg (|a x|-|b.val x|)
      nlinarith only [h,sq_abs (a x),sq_abs (b.val x)]
    · have hA : Integrable (fun x=>a x^2) (weighted ρ) := pair.2.2.1.integrable (ha.continuous.pow 2)
      have hB : Integrable (fun x=>(b.val x)^2) (weighted ρ) := pair.2.2.1.integrable ((SmoothSphereTests.smooth b).continuous.pow 2)
      rw [integral_const_mul,integral_add hA hB,haUnit]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hMb) (by norm_num)
  have hM24 : (5:ℝ≥0∞)*ENNReal.ofReal H₀*((∫⁻ x,ENNReal.ofReal (s*‖gradS a x‖^2) ∂round n)+
      ∫⁻ x,ENNReal.ofReal (4* |a x*b.val x|) ∂weighted ρ)≤ENNReal.ofReal B₂ := by
    refine (mul_le_mul' le_rfl (add_le_add hVol hAB)).trans_eq ?_
    unfold B₂
    rw [show (5:ℝ≥0∞)=ENNReal.ofReal 5 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤5),
      ← ENNReal.ofReal_add (by norm_num) (by positivity),← ENNReal.ofReal_mul (by positivity : 0≤5*H₀)]
  exact hM24.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hB₁))

end YauGap.Recovery
