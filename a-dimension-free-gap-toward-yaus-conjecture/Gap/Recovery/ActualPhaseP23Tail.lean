module
public import Gap.Recovery.ActualPhaseP23Pairing

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat Mixed InnerProductSpace Limit
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c T₀ α₀ : ℕ→ℝ} {hc : ∀ j,0<c j}
  {f : ℝ→ℝ} {Pgrad Ptens Pvol V D B₀ E : ℝ}
  {P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

/-- Literal original P23 finite amplitude-band integrand before its
amplitude-weighted recovery bracket. The real gradient is that of
a/M_i, not of the unnormalized stationary response. -/
def phaseOriginalBandCost {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (ε : ℝ) (D : ℕ→Set (ℝ×Amb (I k).dim)) (χ : ℝ→ℝ) (lo hi : ℝ) (i : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, {x : Amb (I k).dim | r.a k x/amplitudeLevel i∈Icc lo hi}.indicator
    (fun x=>ENNReal.ofReal (χ (S.second.F i (t,x))*exceptionalHeat ε (D i) t x*
      ⟪(I k).A x (gradS ((amplitudeLevel i)⁻¹ • r.a k) x),
        gradS ((amplitudeLevel i)⁻¹ • r.a k) x⟫_ℝ)) x ∂weighted (I k).ρ

/-- The actual product energy-law band is exactly P23's original
amplitude-squared bracket, by the physical cancellation of grad(a/M_i)
and M_i². -/
theorem phaseDefectEnergyLaw_eq_bracket {δ C : ℝ} {hδ : 0<δ}
    (S : ActualPhaseP18Data P δ C hδ) (ε : ℝ) {D : ℕ→Set (ℝ×Amb (I k).dim)}
    (hD : ∀ i,MeasurableSet (D i)) {χ : ℝ→ℝ} (hχ : Continuous χ)
    (lo hi : ℝ) :
    phaseDefectEnergyLaw S ε D χ {z|phaseResponseArgument (r:=r) (k:=k) z∈Icc lo hi}=
      recoveryBracket P.indices P.list.weight T (phaseOriginalBandCost S ε D χ lo hi) := by
  let τ := weighted (I k).ρ
  let _ : IsProbabilityMeasure τ := (I k).pair.2.2.1.1
  let ν := dyadicLogTime P.indices T
  let A₀ : Set (PhaseProduct (I k).dim) := {z|phaseResponseArgument (r:=r) (k:=k) z∈Icc lo hi}
  have hA : MeasurableSet A₀ := measurableSet_Icc.preimage phaseResponseArgument_measurable
  let F := A₀.indicator (fun z=>ENNReal.ofReal (phaseDefectEnergyDensity S ε D χ z))
  have hFm : Measurable F := (phaseDefectEnergyDensity_measurable S ε hD hχ).ennreal_ofReal.indicator hA
  unfold phaseDefectEnergyLaw
  change ((τ.prod ν).withDensity (fun z=>ENNReal.ofReal (phaseDefectEnergyDensity S ε D χ z))) A₀=_
  rw [withDensity_apply _ hA,← lintegral_indicator hA]
  change (∫⁻ z,F z ∂τ.prod ν)=_
  rw [lintegral_prod_symm _ hFm.aemeasurable,lintegral_dyadic_logTime P.indices T _
    hFm.lintegral_prod_left']
  unfold recoveryBracket
  apply Finset.sum_congr rfl
  intro i hiP
  let m := amplitudeLevel i
  have hm : 0<m := amplitudeLevel_pos i
  let J₀ : Set (Amb (I k).dim) := {x|r.a k x/m∈Icc lo hi}
  have hSet : MeasurableSet J₀ := measurableSet_Icc.preimage (((r.smooth k).2.1.continuous.measurable).div_const _)
  let W (z : ℝ×Amb (I k).dim) := J₀.indicator (fun x:Amb (I k).dim=>
    ENNReal.ofReal (χ (S.second.F i (z.1,x))*exceptionalHeat ε (D i) z.1 x*
      ⟪(I k).A x (gradS (m⁻¹ • r.a k) x),gradS (m⁻¹ • r.a k) x⟫_ℝ)) z.2
  have hGc : Continuous (fun x=>⟪(I k).A x (gradS (m⁻¹ • r.a k) x),gradS (m⁻¹ • r.a k) x⟫_ℝ) := by
    have h : ContDiff ℝ ∞ (m⁻¹ • r.a k) := (r.smooth k).2.1.const_smul m⁻¹
    exact ((I k).pair.2.1.continuous.clm_apply (contDiff_gradS h).continuous).inner (contDiff_gradS h).continuous
  have hWm : Measurable W := by
    let J' : Set (ℝ×Amb (I k).dim) := {z|z.2∈J₀}
    have hJ' : MeasurableSet J' := hSet.preimage measurable_snd
    have hV : Measurable (fun z : ℝ×Amb (I k).dim=>
      ENNReal.ofReal (χ (S.second.F i z)*exceptionalHeat ε (D i) z.1 z.2*
        ⟪(I k).A z.2 (gradS (m⁻¹ • r.a k) z.2),gradS (m⁻¹ • r.a k) z.2⟫_ℝ)) :=
      (((hχ.measurable.comp ((S.second.fields i hiP).1)).mul (exceptionalHeat_measurable (hD i))).mul
        (hGc.measurable.comp measurable_snd)).ennreal_ofReal
    convert hV.indicator hJ' using 1
    funext z
    by_cases hz : z.2∈J₀ <;> simp [W,J',hz]
  have hCostM : Measurable (phaseOriginalBandCost S ε D χ lo hi i) := hWm.lintegral_prod_right'
  have hWeight : ∀ i,P.list.weight i=ENNReal.ofReal ((amplitudeLevel i)^2) := by
    intro i
    change ENNReal.ofReal (amplitudeLevel i)^2=_
    rw [ENNReal.ofReal_pow (amplitudeLevel_pos i).le]
  rw [hWeight i,← lintegral_const_mul _ hCostM]
  apply lintegral_congr
  intro t
  unfold phaseOriginalBandCost
  rw [← lintegral_const_mul'' _]
  · apply lintegral_congr
    intro x
    by_cases hx : x∈J₀
    · have hx' : (x,i,t)∈A₀ := hx
      rw [show F (x,i,t)=ENNReal.ofReal (phaseDefectEnergyDensity S ε D χ (x,i,t)) by
        unfold F;exact Set.indicator_of_mem hx' _,Set.indicator_of_mem hx,← ENNReal.ofReal_mul (sq_nonneg m)]
      apply congrArg ENNReal.ofReal
      unfold phaseDefectEnergyDensity phaseProductValue phaseExceptionalValue
      rw [if_pos hiP,gradS_const_smul,map_smul,real_inner_smul_left,real_inner_smul_right]
      simp only [Prod.fst,Prod.snd]
      dsimp only [m]
      field_simp [(amplitudeLevel_pos i).ne'] <;> ring
    · have hx' : (x,i,t)∉A₀ := hx
      rw [show F (x,i,t)=0 by unfold F;exact Set.indicator_of_notMem hx' _,
        Set.indicator_of_notMem hx,mul_zero]
  · exact (hWm.comp (measurable_const.prodMk measurable_id)).aemeasurable

/-- The original P23 vanishing bracket on the actual selected tail.
All quantities use the same selected F and same actual arbitrary
measurable exceptional centers. No projection conclusion is assumed. -/
theorem actual_phase_P23_selected_tail
    (Q : RecoverySelectedTail I r p L Nmin j K c T₀ α₀ hc f Pgrad Ptens Pvol V D B₀ E)
    (hZero : ∀ k j l,(Q.row k).O.N j≤l → (Q.row k).O.up j l=0 ∧ (Q.row k).O.un j l=0)
    (hj : 2≤j) (hK : 0<K) (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {δ C : ℝ} {hδ : 0<δ} (hC : 0≤C) (S : ∀ k,ActualPhaseP18Data (Q.row k) δ C hδ)
    {a ε lo hi : ℝ} (ha : 0<a) (hε : 0<ε) (hLo : 0<lo) (hHi : lo≤hi)
    (χ ζ : ℝ→ℝ) (hχ : ContDiff ℝ 2 χ) (hζ : ContDiff ℝ 2 ζ)
    (hχc : HasCompactSupport χ) (hχB : ∀ y,χ y∈Icc 0 1) (hχ₀ : ∀ y≤a,χ y=0)
    (hζB : ∀ y,|ζ y|≤1) (hζ₁ : ∀ y≤1/4,ζ y=1) (hζ₀ : ∀ y≥1/2,ζ y=0)
    (Dset : ∀ k,ℕ→Set (ℝ×Amb (I (k+Q.offset)).dim)) (hD : ∀ k i,MeasurableSet (Dset k i))
    {X₀ : ℝ} (hX₀ : 0≤X₀)
    (hX : ∀ k,recoveryBracket (Q.row k).indices (Q.row k).list.weight (T₀ (k+Q.offset))
      (fun i t=>ENNReal.ofReal (phaseCenterAreaCost (r.s (k+Q.offset)) (Dset k) i t))≤ENNReal.ofReal X₀) :
    Tendsto (fun k=> recoveryBracket (Q.row k).indices (Q.row k).list.weight (T₀ (k+Q.offset))
      (phaseOriginalBandCost (S k) ε (Dset k) χ lo hi)) atTop (𝓝 0) := by
  let Ω (k : ℕ) := PhaseProduct (I (k+Q.offset)).dim
  let law (k : ℕ) := phaseDefectEnergyLaw (S k) ε (Dset k) χ
  let amp (k : ℕ) := phaseResponseArgument (r:=r) (k:=k+Q.offset)
  let H := 4*(phaseExteriorOverlapBound/a)
  have hH : 0≤H := by unfold H phaseExteriorOverlapBound; positivity
  have hBudget (k : ℕ) : law k univ≤ENNReal.ofReal H :=
    (phaseDefectEnergyLaw_budget (S k) hε ha (hD k) hχ.continuous hχB hχ₀ (Q.hNorm k)).2
  letI hFinite : ∀ k, IsFiniteMeasure (law k) := fun k => ⟨(hBudget k).trans_lt ENNReal.ofReal_lt_top⟩
  have hM (k : ℕ) : (law k).real univ≤H := by
    rw [measureReal_def,← ENNReal.toReal_ofReal hH]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hBudget k)
  have hPair (Φ : ℝ → ℝ) (hSmooth : ContDiff ℝ ∞ Φ) (hCompact : HasCompactSupport Φ)
      (hSupport : tsupport Φ ⊆ Ioi 0) (_hNonneg : ∀ x, 0≤Φ x) (hDeriv : ∀ x, |deriv Φ x|≤1) :=
    actual_phase_P23_derivative_pairings Q hZero hj hK hL hC S ha hε χ Φ ζ hχ hSmooth hζ hχc hCompact
      hSupport hχB hχ₀ hDeriv hζB hζ₁ hζ₀ Dset hD hX₀ hX
  have hL₀ := amplitude_band_mass_vanishes_of_derivative_pairings (Ω:=Ω) law amp
    (fun k=>phaseResponseArgument_measurable) hH hLo hHi hM hPair
  have hL₁ : Tendsto (fun k=>law k {z|amp k z∈Icc lo hi}) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL₀)
    simpa only [Function.comp_def,measureReal_def,ENNReal.ofReal_zero,
      ENNReal.ofReal_toReal (measure_ne_top _ _)] using h
  exact hL₁.congr fun k=>phaseDefectEnergyLaw_eq_bracket (S k) ε (hD k) hχ.continuous lo hi

end YauGap.Recovery
