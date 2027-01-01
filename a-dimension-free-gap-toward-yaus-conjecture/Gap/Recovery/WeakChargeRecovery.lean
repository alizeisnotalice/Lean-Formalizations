module

public import Gap.Recovery.RecoveryChargeData
public import Gap.Recovery.WeakRecoveryProbabilities
public import Gap.Recovery.WeakClippedVolumeBracket
public import Gap.Recovery.WeakChargeRecoveryLimit

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Endpoint Selection Moving RecoveryGradientList
open scoped ENNReal ContDiff Topology

section

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

namespace RecoveryGradientList

/-- Borel representatives are constructed from the bounded physical
source using the true closed round Poisson graph. -/
def boundedRecoveryJets (L : RecoveryGradientList n ι) (hn : 0 < n) (hρ : Continuous L.ρ)
    {g : ι → ℝ → Amb n → ℝ} (hg : ∀ i,Measurable (Function.uncurry (g i)))
    (hGB : ∀ i t, ∃ G B : ℝ, ∀ x, ‖x‖ = Real.sqrt n → |g i t x| ≤ G ∧ |L.ρ x*g i t x| ≤ B) :
    L.WeakRecoveryJets hn g := by
  have h₂ (i : ι) (t : ℝ) : MemLp (fun x => L.ρ x*g i t x) 2 (round n) := by
    obtain ⟨_,B,hB⟩ := hGB i t
    have hs : Measurable (fun x : Amb n => (t,x)) := measurable_const.prodMk measurable_id
    have hm : Measurable (fun x => L.ρ x*g i t x) := hρ.measurable.mul ((hg i).comp hs)
    exact MemLp.of_bound hm.aestronglyMeasurable B ((round_support n).mono fun x hx => by
      rw [Real.norm_eq_abs]
      exact (hB x hx).2)
  exact Classical.choice (L.weakRecoveryJets_nonempty hn hρ hg h₂)

/-- Physical support and the four nonnegative volume costs of (M:25).
Each separate upper bound follows from the displayed bound on their sum. -/
structure WeakRecoveryCutoffData (L : RecoveryGradientList n ι)
    (g ψ β : ι → ℝ → Amb n → ℝ) (dψ dβ : ι → ℝ → Amb n → Amb n) (B : ℝ) : Prop where
  cutoff : ∀ i t x, ‖x‖ = Real.sqrt n → 0 ≤ ψ i t x ∧ ψ i t x ≤ β i t x ∧ β i t x ≤ 1
  buffer : ∀ i t x, ‖x‖ = Real.sqrt n → β i t x ≠ 1 → ψ i t x = 0
  patch_one : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ∀ᵐ y ∂L.patch i t, ψ i t y = 1
  local_charge : ∀ i t x, ‖x‖ = Real.sqrt n → 0 < β i t x → L.b i x = g i t x
  area : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal (L.detectorArea β (i,t,0,()))) ≤ ENNReal.ofReal B
  inner : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal (L.weakDetectorGradient dψ (i,t,0,()))) ≤ ENNReal.ofReal B
  outer : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal (L.weakDetectorGradient dβ (i,t,1,()))) ≤ ENNReal.ofReal B
  gradient : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal (L.localizedGradientCost β i t)) ≤ ENNReal.ofReal B

/-- The signed domination, mass errors and actual geometric tensor costs
in (M:26)–(M:27). The reference density in the positive law is the
same physical density as in the rest of the input. -/
structure WeakLocalChargeData (L : RecoveryGradientList n ι) {hn : 0 < n}
    {g : ι → ℝ → Amb n → ℝ} (WJ : L.WeakRecoveryJets hn g)
    (A : Amb n → End n) (β : ι → ℝ → Amb n → ℝ) (ε : ι → ℝ → Measure (Amb n))
    (c C J N : ℝ) (R : ℝ → ℝ) : Prop where
  positive : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ENNReal.ofReal c • L.patch i t ≤
    (weighted L.ρ).withDensity (fun x => ENNReal.ofReal (max (g i t x) 0))+ε i t
  error : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal ((ε i t).real univ+∫ y,max (-g i t y) 0 ∂weighted L.ρ)) ≤ ENNReal.ofReal N
  original : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal (L.detectorOriginal A β (i,t,0,()))) ≤ ENNReal.ofReal J
  corrected : ∀ h ∈ Ioc (0:ℝ) 1, ∀ r ∈ Icc h (min (2*h) 1),
    recoveryBracket L.indices L.weight L.T (fun i t =>
      ENNReal.ofReal (weakRemainderCost WJ A i t (r*t))) ≤ ENNReal.ofReal (C*r^(49/100 : ℝ)+R h)

end RecoveryGradientList

end

set_option maxHeartbeats 2600000 in
/-- Proposition 9.1 for physical finite lists with a smooth common stress,
bounded Borel charges, and genuine weak cutoffs. The displacement tolerance has no
effect on the constant in the limiting input. The other estimates
(M:30) and (M:33)–(M:36) are proved inside the argument. -/
theorem actual_weak_charge_recovery
    (n : ℕ → ℕ) (hn₂ : ∀ k, 2 ≤ n k) (ι : ℕ → Type*)
    [∀ k, MeasurableSpace (ι k)] [∀ k, Countable (ι k)] [∀ k, MeasurableSingletonClass (ι k)]
    (L : (k : ℕ) → RecoveryGradientList (n k) (ι k)) (hT : ∀ k, (L k).T ≤ 1)
    (A : (k : ℕ) → Amb (n k) → End (n k)) (hPair : ∀ k, SmoothPair (L k).ρ (A k))
    (g V ψ β : (k : ℕ) → ι k → ℝ → Amb (n k) → ℝ)
    (dψ dβ : (k : ℕ) → ι k → ℝ → Amb (n k) → Amb (n k))
    (ε : (k : ℕ) → ι k → ℝ → Measure (Amb (n k)))
    (hgm : ∀ k i, Measurable (Function.uncurry (g k i)))
    (hVm : ∀ k i, Measurable (Function.uncurry (V k i)))
    (hψm : ∀ k i, Measurable (Function.uncurry (ψ k i)))
    (hβm : ∀ k i, Measurable (Function.uncurry (β k i)))
    (hεm : ∀ k i, Measurable (fun t => (ε k i t).real univ))
    (hdψm : ∀ k i, Measurable (Function.uncurry (dψ k i)))
    (hdβm : ∀ k i, Measurable (Function.uncurry (dβ k i)))
    (hGB : ∀ k i t, ∃ G B : ℝ, ∀ x, ‖x‖ = Real.sqrt (n k) → |g k i t x| ≤ G ∧ |(L k).ρ x*g k i t x| ≤ B)
    (hψ : ∀ k i t, VolumeHOne (ψ k i t) (dψ k i t))
    (hβ : ∀ k i t, VolumeHOne (β k i t) (dβ k i t))
    (hb : ∀ k i, ContDiff ℝ ∞ ((L k).b i))
    (hε : ∀ k i t, IsFiniteMeasure (ε k i t))
    {c C a D B M G c₁ : ℝ}
    (hc : 0 < c) (hC : c ≤ C) (ha : 0 < a) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hG : 0 ≤ G) (hc₁ : 0 < c₁)
    (hMass : ∀ k, (L k).mass ≤ ENNReal.ofReal M)
    (band : ∀ k, (L k).DisplacementBandData c C a D B)
    (hDisplacement : ∀ d > 0, ∀ r ∈ Ioc (0:ℝ) (1/2),
      limsup (fun k => (L k).displacement d r) atTop ≤ ENNReal.ofReal (G*r^(49/200 : ℝ)))
    (hForward : ∀ k, (L k).ForwardChargeData (g k) (V k) D B)
    (cut : ∀ k, (L k).WeakRecoveryCutoffData (g k) (ψ k) (β k) (dψ k) (dβ k) B)
    (J N : ℕ → ℝ) (R : ℝ → ℕ → ℝ) (hJ₀ : ∀ k, 0 ≤ J k) (hR₀ : ∀ h k, 0 ≤ R h k) (hN₀ : ∀ k, 0 ≤ N k)
    (hJL : Tendsto J atTop (𝓝 0)) (hRL : ∀ h ∈ Ioc (0:ℝ) 1, Tendsto (R h) atTop (𝓝 0))
    (hNL : Tendsto N atTop (𝓝 0)) :
    let hn : ∀ k, 0 < n k := fun k => lt_of_lt_of_le (by decide) (hn₂ k)
    let WJ := fun k => (L k).boundedRecoveryJets (hn k) (hPair k).1.continuous (hgm k) (hGB k)
    (∀ k, (L k).WeakLocalChargeData (WJ k) (A k) (β k) (ε k)
      c₁ B (J k) (N k) (fun h => R h k)) →
    Tendsto (fun k => (L k).mass) atTop (𝓝 0) := by
  intro hn WJ localData
  have hTime (k : ℕ) : ∀ᵐ t ∂logTime (L k).T, t ≤ 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le ((ae_restrict_mem measurableSet_Ioc).mono
      (fun _ (ht : _ ∈ Ioc 0 (L k).T) => ht.2.trans (hT k)))
  have hρ₀ (k : ℕ) : 0 ≤ᵐ[round (n k)] (L k).ρ :=
    (round_support (n k)).mono fun x hx => ((hPair k).2.2.2 x hx).1.le
  have hβB (k : ℕ) (i : ι k) (t : ℝ) (x : Amb (n k)) (hx : ‖x‖ = Real.sqrt (n k)) :
      0 ≤ β k i t x ∧ β k i t x ≤ 1 := by
    obtain ⟨h₁,h₂,h₃⟩ := (cut k).cutoff i t x hx
    exact ⟨h₁.trans h₂,h₃⟩
  have hVolSupport (k : ℕ) (i : ι k) (hi : i ∈ (L k).indices) : ∀ᵐ t ∂logTime (L k).T,
      t ≤ 1 ∧ (∀ᵐ x ∂round (n k),0 ≤ β k i t x ∧ β k i t x ≤ 1) ∧
      ∀ x,‖x‖ = Real.sqrt (n k) → 0 < β k i t x → (L k).b i x = g k i t x :=
    (hTime k).mono fun t ht => ⟨ht,(round_support (n k)).mono (hβB k i t),(cut k).local_charge i t⟩
  obtain ⟨J₀,hJ⟩ := (Metric.isBounded_range_of_tendsto J hJL).bddAbove
  obtain ⟨R₀,hR⟩ := (Metric.isBounded_range_of_tendsto (R 1) (hRL 1 ⟨zero_lt_one,le_rfl⟩)).bddAbove
  let K := max B (max J₀ (B+R₀))
  let K₀ := 20*K+(8*chargePotentialObservationConstant*(2:ℝ)^(51/100 : ℝ)+6)*(D*(3:ℝ)^(51/100 : ℝ))*B
  let W := 8*(K+K₀)
  have hK : 0 ≤ K := hB.trans (le_max_left _ _)
  have hK₀ : 0 ≤ K₀ := by unfold K₀ chargePotentialObservationConstant; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  have hKW : K₀ ≤ W := by unfold W; linarith only [hK,hK₀]
  have hBK : B ≤ K := le_max_left _ _
  have hJK (k : ℕ) : J k ≤ K :=
    (hJ (mem_range_self k)).trans ((le_max_left J₀ (B+R₀)).trans (le_max_right _ _))
  have hRK (k : ℕ) : B+R 1 k ≤ K :=
    (add_le_add_right (hR (mem_range_self k)) B).trans ((le_max_right J₀ (B+R₀)).trans (le_max_right _ _))
  have hVolume (k : ℕ) (h : ℝ) (hh : h ∈ Ioo (0:ℝ) (1/8)) :
      recoveryBracket (L k).indices (L k).weight (L k).T (weakClippedMassCost (WJ k) (β k) h) ≤ ENNReal.ofReal W ∧
      recoveryBracket (L k).indices (L k).weight (L k).T (weakClippedEnergy (WJ k) (β k) (dβ k) h) ≤
        ENNReal.ofReal (W*(h^(-1/16 : ℝ))^2) := by
    have hK' := ENNReal.ofReal_le_ofReal hBK
    have hRem := (localData k).corrected 1 ⟨zero_lt_one,le_rfl⟩ 1 (by norm_num)
    rw [Real.one_rpow,mul_one] at hRem
    have hGB₀ (i : ι k) (t : ℝ) : ∃ B,∀ x,‖x‖ = Real.sqrt (n k) → (L k).ρ x*|g k i t x| ≤ B := by
      obtain ⟨_,b,hb⟩ := hGB k i t
      exact ⟨b,fun x hx => by
        rw [← abs_of_nonneg ((hPair k).2.2.2 x hx).1.le,← abs_mul]
        exact (hb x hx).2⟩
    have hRemEq : (fun i t => ENNReal.ofReal (weakRemainderCost (WJ k) (A k) i t (1*t))) =
        (fun i t => ENNReal.ofReal (weakRemainderCost (WJ k) (A k) i t t)) := by simp only [one_mul]
    rw [hRemEq] at hRem
    obtain ⟨h₁,h₂⟩ := (L k).weakClippedVolume_bracket_from_local (hn₂ k) (hPair k) (WJ k)
      (V k) (β k) (dβ k) (hgm k) (hβm k) (hVm k) (hdβm k) hGB₀ (hβ k) (hb k)
      hD hB hK hh.1 (by linarith only [hh.2]) (hForward k) (hVolSupport k)
      ((cut k).gradient.trans hK') ((cut k).outer.trans hK')
      ((localData k).original.trans (ENNReal.ofReal_le_ofReal (hJK k)))
      (hRem.trans (ENNReal.ofReal_le_ofReal (hRK k)))
    exact ⟨h₁.trans (ENNReal.ofReal_le_ofReal hKW),h₂⟩
  have hGrad (η : ℝ) (hη : 0 < η) (h : ℝ) (hh : h ∈ Ioc (0:ℝ) (1/4)) :
      limsup (fun k => ∫⁻ r,(L k).gradient η r ∂recoveryAverageLaw h) atTop ≤
        ENNReal.ofReal (G*(2*h)^(49/200 : ℝ)) :=
    actual_limsup_recovery_gradient hc hC n hn ι L hρ₀ (fun k => (band k).amplitude)
      (fun k => (band k).center) (fun k => (band k).center_measurable) ha hD hB hM hG hMass
      (fun k => (band k).bands) (fun k => (band k).heat_bands) hDisplacement hh.1 hh.2 hη
  have hψBox (k : ℕ) (i : ι k) (t : ℝ) : ∀ᵐ x ∂round (n k), ψ k i t x ∈ Icc (0:ℝ) 1 :=
    (round_support (n k)).mono fun x hx => ⟨((cut k).cutoff i t x hx).1,
      ((cut k).cutoff i t x hx).2.1.trans ((cut k).cutoff i t x hx).2.2⟩
  obtain ⟨C₀,hC₀,hCut,hShort⟩ := actual_weak_recovery_probabilities n hn ι L A hPair
    WJ V β ψ dβ dψ hgm hVm hβm hψm hdβm hdψm hβ hψ hψBox hβB (fun k => (cut k).buffer)
    (fun k => (cut k).patch_one) hD hB hB hW hM hG hForward hMass
    (fun k => (cut k).inner) hVolume hGrad
  let C₁ := C₀+B*(2:ℝ)^(49/100 : ℝ)+1
  have hC₁ : 0 < C₁ := by unfold C₁; positivity
  let remainder := fun h k => B*(2*max h 0)^(49/100 : ℝ)+R h k
  have hRemL (h : ℝ) (hh : h ∈ Ioo (0:ℝ) (1/8)) :
      Tendsto (remainder h) atTop (𝓝 (B*(2*max h 0)^(49/100 : ℝ))) := by
    have hl := hRL h ⟨hh.1,by linarith only [hh.2]⟩
    simpa only [add_zero] using hl.const_add (B*(2*max h 0)^(49/100 : ℝ))
  have hRemB (h : ℝ) (hh : h ∈ Ioo (0:ℝ) (1/8)) : IsBoundedUnder (· ≤ ·) atTop (remainder h) := by
    obtain ⟨b,hb⟩ := (Metric.isBounded_range_of_tendsto (remainder h) (hRemL h hh)).bddAbove
    exact isBoundedUnder_of_eventually_le (a := b) (Eventually.of_forall fun k => hb (mem_range_self k))
  have hRemLim (h : ℝ) (hh : h ∈ Ioo (0:ℝ) (1/8)) :
      limsup (remainder h) atTop ≤ C₁*h^(49/100 : ℝ) := by
    rw [(hRemL h hh).limsup_eq,max_eq_left hh.1.le,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hh.1.le,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold C₁; linarith only [hC₀]) (Real.rpow_nonneg hh.1.le _)
  have hSupport (k : ℕ) (i : ι k) (hi : i ∈ (L k).indices) : ∀ᵐ t ∂logTime (L k).T, t ≤ 1 ∧
      (∀ x, ‖x‖ = Real.sqrt (n k) → 0 ≤ ψ k i t x ∧ ψ k i t x ≤ β k i t x ∧ β k i t x ≤ 1) ∧
      (∀ᵐ x ∂round (n k), ψ k i t x ≠ 0 → (L k).b i x = g k i t x) := by
    filter_upwards [hTime k] with t ht
    refine ⟨ht,(cut k).cutoff i t,(round_support (n k)).mono fun x hx hψ₀ => ?_⟩
    exact (cut k).local_charge i t x hx ((lt_of_le_of_ne ((cut k).cutoff i t x hx).1 (Ne.symm hψ₀)).trans_le
      ((cut k).cutoff i t x hx).2.1)
  apply actual_weak_charge_recovery_limit n hn ι L A hPair WJ ψ β dψ ε hgm hψm hβm hεm hdψm hGB hψ
    hb hSupport hε hc₁ hC₁ hB hB hM
    (fun k => (localData k).positive) hMass J N remainder hJ₀
    (fun h k => add_nonneg (mul_nonneg hB (Real.rpow_nonneg
      (mul_nonneg (by norm_num) (le_max_right h 0)) _)) (hR₀ h k))
    hN₀ hJL hNL hRemB hRemLim
  · intro k h hh
    rw [(L k).detectorLaw_fixed_cost h hh.1 ((L k).detectorArea_measurable (hβm k)).ennreal_ofReal (fun _ _ _ => rfl)]
    exact (cut k).area
  · intro k h hh
    rw [(L k).detectorLaw_fixed_cost h hh.1 ((L k).weakDetectorGradient_measurable (hdψm k)).ennreal_ofReal (fun _ _ _ => rfl)]
    exact (cut k).inner
  · intro k h hh
    rw [(L k).detectorLaw_fixed_cost h hh.1 ((L k).detectorOriginal_measurable (hPair k) (hβm k)).ennreal_ofReal (fun _ _ _ => rfl)]
    exact (localData k).original
  · intro k h hh
    dsimp only [remainder]
    rw [max_eq_left hh.1.le]
    apply weakRemainderCost_fraction_bracket (WJ k) (hPair k) (hgm k) hh.1
    intro r hr
    refine ((localData k).corrected h ⟨hh.1,by linarith only [hh.2]⟩ r
      ⟨hr.1.le,le_min hr.2 (by linarith only [hr.2,hh.2])⟩).trans (ENNReal.ofReal_le_ofReal ?_)
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hh.1.trans hr.1).le hr.2 (by norm_num : (0:ℝ) ≤ 49/100)) hB) _
  · exact fun k => (localData k).error
  · intro k h hh
    exact (hCut k h hh).trans (mul_le_mul_of_nonneg_right
      (by unfold C₁; linarith only [mul_nonneg hB (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (49/100 : ℝ))])
      (Real.rpow_nonneg hh.1.le _))
  · exact fun γ hγ => hShort γ hγ.1

end YauGap.Recovery
