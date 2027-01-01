module
public import Gap.Recovery.ActualPhaseDefectCoefficientEq
public import Gap.Recovery.CommonCoefficientMixedLimitLate

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat Mixed InnerProductSpace Limit
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 8000000
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j : ℕ} {K : ℝ}
  {c T₀ α₀ : ℕ→ℝ} {hc : ∀ j,0<c j}
  {f : ℝ→ℝ} {Pgrad Ptens Pvol V D B₀ E : ℝ}

/-- The actual unmultiplied amplitude-weighted P24 base field inherits
the physical volume/stress budgets through a bounded-range stationary
profile, identically one on both original coefficient ranges. -/
theorem actual_phase_defect_base_budget
    (Q : RecoverySelectedTail I r p L Nmin j K c T₀ α₀ hc f Pgrad Ptens Pvol V D B₀ E)
    (hZero : ∀ k j l,(Q.row k).O.N j≤l → (Q.row k).O.up j l=0 ∧ (Q.row k).O.un j l=0)
    (hj : 2≤j) (hK : 0<K) (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {δ C : ℝ} {hδ : 0<δ} (hC : 0≤C) (S : ∀ k,ActualPhaseP18Data (Q.row k) δ C hδ)
    {a ε : ℝ} (ha : 0<a) (hε : 0<ε)
    (χ : ℝ→ℝ) (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hχB : ∀ y,χ y∈Icc 0 1) (hχ₀ : ∀ y≤a,χ y=0)
    (Dset : ∀ k,ℕ→Set (ℝ×Amb (I (k+Q.offset)).dim)) (hD : ∀ k i,MeasurableSet (Dset k i))
    {X₀ : ℝ} (hX₀ : 0≤X₀)
    (hX : ∀ k,recoveryBracket (Q.row k).indices (Q.row k).list.weight (T₀ (k+Q.offset))
      (fun i t=>ENNReal.ofReal (phaseCenterAreaCost (r.s (k+Q.offset)) (Dset k) i t))≤ENNReal.ofReal X₀) :
    ∃ C₁≥0,∀ k,
      let n := (I (k+Q.offset)).dim
      let T := T₀ (k+Q.offset)
      let ν := dyadicLogTime (Q.row k).indices T
      let Y := phaseDefectBase (S k) ε (Dset k) χ
      MemLp Y 2 ((round n).prod ν) ∧
      r.s (k+Q.offset)*(∫ z,‖Y z‖^2 ∂(round n).prod ν)≤C₁*T ∧
      (∫ z,⟪(I (k+Q.offset)).A z.1 (Y z),Y z⟫_ℝ ∂(weighted (I (k+Q.offset)).ρ).prod ν)≤C₁ := by
  let B := CommonOrderObstacleFamily.coefficientFixedBound 2
  have hB : 0<B := zero_lt_one.trans_le (CommonOrderObstacleFamily.coefficientFixedBound_pos 2)
  let b := fullBoundBump hB
  obtain ⟨Kp,hKp,hProf⟩ := exists_phase_defect_profile_bound χ b b hχ
    b.contDiff b.contDiff hχc b.hasCompactSupport b.hasCompactSupport
  obtain ⟨C₁,hC₁,hF⟩ := actual_phase_defect_exterior_tail Q hZero hj hK hL hC S ha hε hKp
    χ b b hχ b.contDiff b.contDiff hχc b.hasCompactSupport b.hasCompactSupport hχB hχ₀ hProf
    (by norm_num : 0<(2:ℕ)) Dset hD hX₀ hX
  refine ⟨C₁,hC₁,?_⟩
  intro k n T ν Y
  obtain ⟨F,hFF,_,hVol,_,hA⟩ := hF k
  have he : F.form=ᵐ[(round n).prod ν] Y := by
    filter_upwards [phaseCoefficientValue_fullBump_eq_one (Q.row k) (by norm_num : 0<(2:ℕ)) (hZero k 2)] with z hz
    rw [hFF]
    unfold phaseDefectForm
    change phaseCoefficientValue (Q.row k) 2 b b z=1 at hz
    rw [hz,one_smul]
  have heτ : F.form=ᵐ[(weighted (I (k+Q.offset)).ρ).prod ν] Y :=
    ((withDensity_absolutelyContinuous _ _).prod Measure.AbsolutelyContinuous.rfl).ae_le he
  exact ⟨MemLp.ae_eq he F.formLp,
    by rwa [integral_congr_ae (he.mono fun z hz=>congrArg (fun x=>‖x‖^2) hz)] at hVol,
    by rwa [integral_congr_ae (heτ.mono fun z hz=>congrArg
      (fun x=>⟪(I (k+Q.offset)).A z.1 x,x⟫_ℝ) hz)] at hA⟩

/-- Original actual P24 mixed pairings: both vanish, not merely their
difference. On the SAME selected recovery tail and original coefficient
orders, fixed δ and ε are taken before all k limits. -/
theorem actual_phase_P24_selected_tail
    (Q : RecoverySelectedTail I r p L Nmin j K c T₀ α₀ hc f Pgrad Ptens Pvol V D B₀ E)
    (hZero : ∀ k j l,(Q.row k).O.N j≤l → (Q.row k).O.up j l=0 ∧ (Q.row k).O.un j l=0)
    (hj : 2≤j) (hK : 0<K) (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {δ C : ℝ} {hδ : 0<δ} (hC : 0≤C) (S : ∀ k,ActualPhaseP18Data (Q.row k) δ C hδ)
    {a ε : ℝ} (ha : 0<a) (hε : 0<ε)
    (χ Φ ζ : ℝ→ℝ) (hχ : ContDiff ℝ 2 χ) (hΦ : ContDiff ℝ 2 Φ) (hζ : ContDiff ℝ 2 ζ)
    (hχc : HasCompactSupport χ) (hΦc : HasCompactSupport Φ)
    (hχB : ∀ y,χ y∈Icc 0 1) (hχ₀ : ∀ y≤a,χ y=0)
    {lo hi : ℝ} (hLo : 0<lo) (hHi : 0≤hi)
    (hSupport : ∀ x,Φ x≠0 → lo≤x ∧ x≤hi)
    (hζB : ∀ y,|ζ y|≤1) (hζ₁ : ∀ y≤1/4,ζ y=1) (hζ₀ : ∀ y≥1/2,ζ y=0)
    (Dset : ∀ k,ℕ→Set (ℝ×Amb (I (k+Q.offset)).dim)) (hD : ∀ k i,MeasurableSet (Dset k i))
    {X₀ : ℝ} (hX₀ : 0≤X₀)
    (hX : ∀ k,recoveryBracket (Q.row k).indices (Q.row k).list.weight (T₀ (k+Q.offset))
      (fun i t=>ENNReal.ofReal (phaseCenterAreaCost (r.s (k+Q.offset)) (Dset k) i t))≤ENNReal.ofReal X₀) :
    let Y k := phaseDefectBase (S k) ε (Dset k) χ
    let G k (z : PhaseProduct (I (k+Q.offset)).dim) := Φ (r.a (k+Q.offset) z.1/amplitudeLevel z.2.1) • Y k z
    Tendsto (fun k=>∫ z,⟪(I (k+Q.offset)).A z.1 (gradS (r.a (k+Q.offset)) z.1),G k z⟫_ℝ
      ∂(weighted (I (k+Q.offset)).ρ).prod (dyadicLogTime (Q.row k).indices (T₀ (k+Q.offset)))) atTop (𝓝 0) ∧
    Tendsto (fun k=>r.s (k+Q.offset)*(∫ z,⟪gradS (r.a (k+Q.offset)) z.1,G k z⟫_ℝ
      ∂(round (I (k+Q.offset)).dim).prod (dyadicLogTime (Q.row k).indices (T₀ (k+Q.offset))))) atTop (𝓝 0) := by
  intro Y G
  let σ := fun k : ℕ=>k+Q.offset
  have hσ : StrictMono σ := fun _ _ h=>Nat.add_lt_add_right h _
  let I' := I∘σ
  let r' := restrictCommonResponses r hσ
  let p' := fun k=>p (σ k)
  let N' := Nmin∘σ
  let O k := (Q.row k).O
  let R k := (Q.row k).indices
  let T k := T₀ (σ k)
  let S₀ k : Set (PhaseProduct (I' k).dim) := {z|a<phaseProductValue (S k) z}
  let ν k := dyadicLogTime (R k) (T k)
  have hOrd k j' (hj' : j'∈Finset.Icc 2 k) : (O k).hasCoefficientBudget (N' k) j' :=
    (Q.row k).hCoeff j' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj').1,by
      have := (Finset.mem_Icc.mp hj').2
      omega⟩)
  have hS₀ k : MeasurableSet (S₀ k) := measurableSet_lt measurable_const (phaseProductValue_measurable (S k))
  let C₀ := phaseExteriorOverlapBound/a
  have hC₀ : 0≤C₀ := by unfold C₀ phaseExteriorOverlapBound; positivity
  have hOver k : ∀ᵐ x ∂round (I' k).dim,ν k {t|(x,t)∈S₀ k}≤ENNReal.ofReal C₀ :=
    phaseProduct_threshold_overlap (S k) ha
  have hYS k : ∀ᵐ z ∂(round (I' k).dim).prod (ν k),z∉S₀ k → Y k z=0 :=
    ae_of_all _ fun z hz=>phaseDefectBase_zero (S k) ε (Dset k) (fun y=>(hχB y).1) hχ₀ z
      (le_of_not_gt hz)
  obtain ⟨Cb,hCb,hBase⟩ := actual_phase_defect_base_budget Q hZero hj hK hL hC S ha hε
    χ hχ hχc hχB hχ₀ Dset hD hX₀ hX
  let ζloc := localTailCutoff ζ
  have hζloc : ContDiff ℝ 2 ζloc := localTailCutoff_smooth hζ
  have hζlocc : HasCompactSupport ζloc := localTailCutoff_compact hζ₀
  obtain ⟨Kp,hKp,hProf⟩ := exists_phase_defect_profile_bound χ Φ ζloc hχ hΦ hζloc hχc hΦc hζlocc
  have hFamilies (ℓ : ℕ) (hℓ : 2≤ℓ) :=
    actual_phase_defect_exterior_tail Q hZero hj hK hL hC S ha hε hKp
      χ Φ ζloc hχ hΦ hζloc hχc hΦc hζlocc hχB hχ₀ hProf (by omega : 0<ℓ) Dset hD hX₀ hX
  choose Cj hCj hF using hFamilies
  choose F hFF hFD hVol hExt hA using hF
  have hForm ℓ (hℓ : 2≤ℓ) k :
      ∀ᵐ z ∂(round (I' k).dim).prod (ν k), (F ℓ hℓ k).form z=
        (ζ ((O k).coefficientTail ℓ z.2.1 z.1)*Φ ((O k).coefficientValue ℓ z.2.1 z.1)) • Y k z := by
    filter_upwards [phaseCoefficientValue_eq_original (Q.row k) (by omega : 0<ℓ) (hZero k ℓ) hΦ.continuous hζ] with z hz
    rw [hFF ℓ hℓ k]
    unfold phaseDefectForm
    rw [hz]
  have hFS ℓ (hℓ : 2≤ℓ) k : ∀ᵐ z ∂(round (I' k).dim).prod (ν k),z∉S₀ k → (F ℓ hℓ k).form z=0 := by
    filter_upwards [hForm ℓ hℓ k,hYS k] with z hz hy hs
    rw [hz,hy hs,smul_zero]
  have hDS ℓ (hℓ : 2≤ℓ) k : ∀ᵐ z ∂(round (I' k).dim).prod (ν k),z∉S₀ k → (F ℓ hℓ k).derivative z=0 := by
    apply ae_of_all
    intro z hz
    rw [hFD ℓ hℓ k]
    exact phaseDefectExterior_zero (S k) ℓ ε (Dset k) (fun y=>(hχB y).1) hχ₀ z (le_of_not_gt hz)
  have hB ℓ (hℓ : 2≤ℓ) : ∃ C'≥0,
      (∀ k,r'.s k*(∫ z,‖(F ℓ hℓ k).form z‖^2 ∂(round (I' k).dim).prod (ν k))≤C'*T k) ∧
      (∀ k,r'.s k*(∫ z,‖(F ℓ hℓ k).derivative z‖^2 ∂(round (I' k).dim).prod (ν k))≤C') ∧
      (∀ k,(∫ z,⟪(I' k).A z.1 ((F ℓ hℓ k).form z),(F ℓ hℓ k).form z⟫_ℝ
        ∂(weighted (I' k).ρ).prod (ν k))≤C') :=
    ⟨Cj ℓ hℓ,hCj ℓ hℓ,hVol ℓ hℓ,hExt ℓ hℓ,hA ℓ hℓ⟩
  have hLip : LipschitzWith (⟨Kp,zero_le_one.trans hKp⟩:NNReal) Φ := by
    apply lipschitzWith_of_nnNorm_deriv_le (hΦ.differentiable (by norm_num))
    intro x
    exact_mod_cast (by simpa only [Real.norm_eq_abs] using (hProf x).2.2.2.1 : ‖deriv Φ x‖≤Kp)
  have hTL : Tendsto T atTop (𝓝 0) := Q.hTL.comp (tendsto_add_atTop_nat _)
  have hT₁ k : T k≤1 := (Q.hT k).2.trans (by norm_num)
  have hYR k : r'.s k*(∫ z,‖Y k z‖^2 ∂(round (I' k).dim).prod (ν k))≤Cb :=
    (hBase k).2.1.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hT₁ k) hCb)
  exact common_coefficient_mixed_limit_late I' r' p' L N' O hOrd R
    (fun k i hi=>(Q.row k).hNmin i hi) T hTL hT₁ S₀ hS₀
    hLip hLo hHi hC₀ hSupport hζ.continuous.measurable hζB hζ₁ hζ₀ hOver
    Y (fun k=>(hBase k).1) hYS hCb (fun k=>(hBase k).2.2) hYR F hForm hFS hDS hB

end YauGap.Recovery
