module
public import Gap.Recovery.ActualRecoveryM27RetainedInputs
public import Gap.Recovery.ActualRecoveryM27PhysicalBudget

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace RecoveryGradientList Limit
open scoped ENNReal ContDiff InnerProductSpace NNReal

set_option maxHeartbeats 4000000 in
/-- Original retained recovery tensor budgets with a dimension-free
constant and only the two explicit vanishing errors: the actual
normalized selected corrected Hessian and common shrinking horizon. -/
theorem actual_recovery_M27_uniform_retained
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
      (recoveryBracket I R.weight T (fun i t=>ENNReal.ofReal (R.detectorOriginal A β (i,t,0,())))≤ENNReal.ofReal (E*Z)) ∧
      (∀ (WJ : R.WeakRecoveryJets hn g) {r : ℝ},r∈Ioc 0 1 →
        recoveryBracket I R.weight T (fun i t=>ENNReal.ofReal (weakRemainderCost WJ A i t (r*t)))≤
          ENNReal.ofReal (G*r^(49/100:ℝ)+E*(Z+T))) := by
  let w := c j*(3/16:ℝ)^4
  have hw : 0<w := mul_pos (hc j) (by norm_num)
  obtain ⟨C,hC,D,hD,hIn⟩ := actual_recovery_M27_retained_inputs L₀ j hj c hc hK
  obtain ⟨U,hU,hBud⟩ := actual_recovery_M27_physical_budget hC hw (by positivity : 0≤4*K)
  let H := 8*Real.log 128+Real.log ((2^52:ℝ)*128)/48
  have hH : 0≤H := by
    unfold H
    have h1 := Real.log_nonneg (by norm_num : (1:ℝ)≤128)
    have h2 := Real.log_nonneg (by norm_num : (1:ℝ)≤(2^52:ℝ)*128)
    positivity
  let F := 5*H
  have hF : 0≤F := by unfold F; positivity
  let B₀ := 50*commonOrderCostBound L₀ j
  have hB₀ : 0≤B₀ := mul_nonneg (by norm_num) (commonOrderCostBound_pos L₀ j).le
  let G₀ := D*(F*4+H*B₀+H*B₀+F*V+w⁻¹*P)
  have hG₀ : 0≤G₀ := by unfold G₀; positivity
  let G := U*(1+(2/w)*((4*K)^2*G₀+F*V)+(4*K+(4*K)^2/w)*(F*16)+G₀)
  let E := U*(1+F+4*F)+F
  have hG : 0<G := by unfold G; positivity
  have hE : 0<E := by unfold E; positivity
  refine ⟨G,hG,E,hE,?_⟩
  intro n hn hn₂ ρ A p pair s hs a ha b d hab hbd hCharge O J hJ I hN hq Q hQ hPos T hT hT₁ Bwide hTail hNorm hL hM hB haUnit hBand
    M ctx R η β g Z
  obtain ⟨dη,hηm,hdηm,hη,hBox,hSupp,hWeight,hMul,hJet,hCost⟩ :=
    hIn hn p pair hs ha b d hab hbd hCharge O hJ I hN hq Q hQ hPos hT hT₁ Bwide hTail hNorm hL
  have hTU (i : ℕ) (hi : i∈I) : 2*T≤(Q i).U := (Bwide i hi).hU
  have Bsmall (i : ℕ) (hi : i∈I) : Transport.Range (Q i) (1/8) 16 T := by
    have Bh := Bwide i hi
    refine ⟨hs,by norm_num,by norm_num,hT,hTU i hi,?_⟩
    refine le_trans ?_ Bh.small
    gcongr
    norm_num
  have hZ₀ : 0≤Z := integral_nonneg fun _=>mul_nonneg (inv_nonneg.mpr hs.le) (sq_nonneg _)
  have hZ : (∫⁻ x,ENNReal.ofReal (s⁻¹*hsSq (correctedTensor ρ A s a b.val x)) ∂round n)=ENNReal.ofReal Z := by
    have hCont := Transfer.cont_tensE (Transfer.cont_corr (s:=s) pair ha (SmoothSphereTests.smooth b))
    rw [ofReal_integral_eq_lintegral_ofReal ((round_integrable_of_continuous hCont).const_mul _)
      (ae_of_all _ fun _=>mul_nonneg (inv_nonneg.mpr hs.le) (sq_nonneg _))]
  have hFE : (5:ℝ≥0∞)*ENNReal.ofReal H=ENNReal.ofReal F := by
    unfold F
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤5)]
    norm_num
  have hA : (∫⁻ x,ENNReal.ofReal ⟪A x (gradS a x),gradS a x⟫_ℝ ∂weighted ρ)≤ENNReal.ofReal 4 :=
    (recovery_smooth_graph_intrinsic_cost (p:=p) (pair:=pair) hn hs a ha).trans (ENNReal.ofReal_le_ofReal hNorm)
  have hM' : (∫⁻ x,ENNReal.ofReal ⟪A x (roundH2Gradient M x),roundH2Gradient M x⟫_ℝ ∂weighted ρ)≤ENNReal.ofReal V :=
    (recovery_graph_intrinsic_cost (p:=p) (pair:=pair) hn hs M).trans (ENNReal.ofReal_le_ofReal hM)
  have hB' : (∫⁻ x,ENNReal.ofReal ⟪A x (gradS b.val x),gradS b.val x⟫_ℝ ∂weighted ρ)≤ENNReal.ofReal V :=
    (recovery_smooth_graph_intrinsic_cost (p:=p) (pair:=pair) hn hs b.val (SmoothSphereTests.smooth b)).trans (ENNReal.ofReal_le_ofReal hB)
  have hVol : (∫⁻ x,ENNReal.ofReal (s*‖gradS a x‖^2) ∂round n)≤ENNReal.ofReal 4 :=
    (recovery_smooth_graph_volume_cost (p:=p) (pair:=pair) hn hs a ha).trans (ENNReal.ofReal_le_ofReal hNorm)
  have hMass : (∫⁻ x,ENNReal.ofReal (16*a x^2) ∂weighted ρ)=ENNReal.ofReal 16 := by
    let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
    have hI : Integrable (fun x=>16*a x^2) (weighted ρ) := (pair.2.2.1.integrable (ha.continuous.pow 2)).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _=>by positivity),integral_const_mul,haUnit,mul_one]
  have hGcost : recoveryBracket I R.weight T
      (fun i t=>∫⁻ x,ENNReal.ofReal ⟪A x (dη i t x),dη i t x⟫_ℝ ∂weighted ρ)≤ENNReal.ofReal G₀ := by
    refine hCost.trans ?_
    change ENNReal.ofReal D*((5:ℝ≥0∞)*ENNReal.ofReal H*(∫⁻ x,ENNReal.ofReal ⟪A x (gradS a x),gradS a x⟫_ℝ ∂weighted ρ)+
      ENNReal.ofReal H*ENNReal.ofReal B₀+ENNReal.ofReal H*ENNReal.ofReal B₀+
      (5:ℝ≥0∞)*ENNReal.ofReal H*(∫⁻ x,ENNReal.ofReal ⟪A x (roundH2Gradient M x),roundH2Gradient M x⟫_ℝ ∂weighted ρ)+
      ENNReal.ofReal w⁻¹*(∑ i∈I,ENNReal.ofReal (amplitudeLevel i)^2*
        (∫⁻ t,∫⁻ x in centralBand (1/8) 16 s (Q i).scale t,ENNReal.ofReal (commonNormalizedScaleStressEnergy (Q i) t x) ∂(Q i).law ∂logTime T)))≤ENNReal.ofReal G₀
    rw [hFE]
    refine (mul_le_mul' le_rfl (add_le_add (add_le_add (add_le_add (add_le_add
      (mul_le_mul' le_rfl hA) le_rfl) le_rfl) (mul_le_mul' le_rfl hM')) (mul_le_mul' le_rfl hBand))).trans_eq ?_
    unfold G₀
    rw [← ENNReal.ofReal_mul hF,← ENNReal.ofReal_mul hH,
      ← ENNReal.ofReal_mul hF,← ENNReal.ofReal_mul (inv_nonneg.mpr hw.le),
      ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul hD.le]
  have hβm (i : ℕ) : Measurable (Function.uncurry (β i)) :=
    recoveryPhysicalGate_measurable I T (fun i t x=>(recoveryBetaWindow K).value (ctx i t x))
      (fun i _=>(recoveryBetaWindow K).value_smooth.continuous.measurable.comp
        (O.retainedContext_measurable j i (weightedH2Value p M) (Q i))) i
  have hβSupp (i : ℕ) (hi : i∈I) (t : ℝ) (x : Amb n) (hx : ‖x‖=Real.sqrt n) (hβ : 0<β i t x) :
      a x/amplitudeLevel i∈Icc (1/4:ℝ) 6 ∧ x∈centralBand (1/8) 16 s (Q i).scale t := by
    have hb0 : (recoveryBetaWindow K).value (ctx i t x)≠0 := by
      intro hz
      unfold β recoveryPhysicalGate at hβ
      by_cases hgate : i∈I ∧ t∈Ioc 0 T
      · rw [ite_eq_left hgate] at hβ
        change 0<(recoveryBetaWindow K).value (ctx i t x) at hβ
        rw [hz] at hβ
        exact (lt_irrefl _ hβ)
      · rw [ite_eq_right hgate] at hβ
        exact (lt_irrefl _ hβ)
    have he := (recovery_windows_nested hK (ctx i t x)).2.2.1 hb0
    exact hSupp i hi t x hx (by change 0<(recoveryEtaWindow K).value (ctx i t x); rw [he]; norm_num)
  have hOriginal := actual_recovery_M27_original R rfl rfl Q a b.val ha (SmoothSphereTests.smooth b)
    (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) β hβm hTU hβSupp
  refine ⟨?_,?_⟩
  · refine hOriginal.trans ?_
    change (5:ℝ≥0∞)*ENNReal.ofReal H*(∫⁻ x,ENNReal.ofReal (s⁻¹*hsSq (correctedTensor ρ A s a b.val x)) ∂round n)≤_
    rw [hFE,hZ,← ENNReal.ofReal_mul hF]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ hZ₀
    unfold E
    exact le_add_of_nonneg_left (by positivity)
  · intro WJ r hr
    have h := (hBud hn₂ hn p pair Q R rfl rfl η dη WJ Bsmall hT₁ hT.le a b.val ha
      (SmoothSphereTests.smooth b) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) hηm hdηm hη hBox hSupp hWeight hMul).2 r hr
    change _≤ENNReal.ofReal _
    have hEqG : recoveryBracket R.indices R.weight R.T (fun i t=>∫⁻ x,ENNReal.ofReal ⟪A x (dη i t x),dη i t x⟫_ℝ ∂weighted ρ)≤ENNReal.ofReal G₀ := hGcost
    change (recoveryBracket I R.weight T (fun i t=>ENNReal.ofReal (weakRemainderCost WJ A i t (r*t))))≤
      ENNReal.ofReal U*(ENNReal.ofReal (r^(49/100:ℝ))*
        (ENNReal.ofReal (2/w)*(ENNReal.ofReal ((4*K)^2)*recoveryBracket I R.weight T (fun i t=>∫⁻ x,ENNReal.ofReal ⟪A x (dη i t x),dη i t x⟫_ℝ ∂weighted ρ)+
          (5:ℝ≥0∞)*ENNReal.ofReal H*(∫⁻ x,ENNReal.ofReal ⟪A x (gradS b.val x),gradS b.val x⟫_ℝ ∂weighted ρ))+
          ENNReal.ofReal (4*K+(4*K)^2/w)*((5:ℝ≥0∞)*ENNReal.ofReal H*(∫⁻ x,ENNReal.ofReal (16*a x^2) ∂weighted ρ))+
          recoveryBracket I R.weight T (fun i t=>∫⁻ x,ENNReal.ofReal ⟪A x (dη i t x),dη i t x⟫_ℝ ∂weighted ρ))+
          (5:ℝ≥0∞)*ENNReal.ofReal H*(∫⁻ x,ENNReal.ofReal (s⁻¹*hsSq (correctedTensor ρ A s a b.val x)) ∂round n)+
          ENNReal.ofReal T*((5:ℝ≥0∞)*ENNReal.ofReal H*(∫⁻ x,ENNReal.ofReal (s*‖gradS a x‖^2) ∂round n))) at h
    rw [hFE,hZ,hMass] at h
    let q := r^(49/100:ℝ)
    have hq₀ : 0≤q := Real.rpow_nonneg hr.1.le _
    let A₀ := (2/w)*((4*K)^2*G₀+F*V)+(4*K+(4*K)^2/w)*(F*16)+G₀
    have hA₀ : 0≤A₀ := by unfold A₀; positivity
    refine h.trans (le_trans (b:=ENNReal.ofReal U*(ENNReal.ofReal q*
      (ENNReal.ofReal (2/w)*(ENNReal.ofReal ((4*K)^2)*ENNReal.ofReal G₀+ENNReal.ofReal F*ENNReal.ofReal V)+
        ENNReal.ofReal (4*K+(4*K)^2/w)*(ENNReal.ofReal F*ENNReal.ofReal 16)+ENNReal.ofReal G₀)+
        ENNReal.ofReal F*ENNReal.ofReal Z+ENNReal.ofReal T*(ENNReal.ofReal F*ENNReal.ofReal 4))) ?_ ?_)
    · apply mul_le_mul' le_rfl
      apply add_le_add
      · apply add_le_add
        · apply mul_le_mul' le_rfl
          exact add_le_add (add_le_add (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hGcost)
            (mul_le_mul' le_rfl hB'))) le_rfl) hGcost
        · exact le_rfl
      · exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hVol)
    · rw [← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul hF,← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity : 0≤2/w),← ENNReal.ofReal_mul hF,← ENNReal.ofReal_mul (by positivity : 0≤4*K+(4*K)^2/w),
        ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul hq₀,← ENNReal.ofReal_mul hF,← ENNReal.ofReal_mul hF,← ENNReal.ofReal_mul hT.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul hU.le]
      apply ENNReal.ofReal_le_ofReal
      change U*(q*A₀+F*Z+T*(F*4))≤G*q+E*(Z+T)
      have hGA : U*A₀≤G := by unfold G A₀; nlinarith only [hU]
      have hEZ : U*F≤E := by unfold E; nlinarith only [hU,hF]
      have hET : U*(F*4)≤E := by unfold E; nlinarith only [hU,hF]
      have hh := add_le_add (add_le_add (mul_le_mul_of_nonneg_right hGA hq₀)
        (mul_le_mul_of_nonneg_right hEZ hZ₀)) (mul_le_mul_of_nonneg_right hET hT.le)
      nlinarith only [hh]

end YauGap.Recovery
