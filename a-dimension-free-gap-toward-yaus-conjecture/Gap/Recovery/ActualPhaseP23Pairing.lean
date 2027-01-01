module
public import Gap.Recovery.ActualPhaseScalarTail
public import Gap.Recovery.ActualPhaseIntegratedPair
public import Gap.Recovery.ActualPhaseEnergyLaw

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat Mixed InnerProductSpace Limit
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 7000000
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j : ℕ} {K : ℝ}
  {c T₀ α₀ : ℕ→ℝ} {hc : ∀ j,0<c j}
  {f : ℝ→ℝ} {Pgrad Ptens Pvol V D B₀ E : ℝ}

theorem compact_positive_profile_interval {Φ : ℝ→ℝ} (hC : HasCompactSupport Φ)
    (hS : tsupport Φ⊆Ioi 0) :
    ∃ lo hi : ℝ,0<lo ∧ 0≤hi ∧ ∀ x,Φ x≠0→lo≤x ∧ x≤hi := by
  by_cases hN : (tsupport Φ).Nonempty
  · obtain ⟨lo,hlo,hMin⟩ := hC.exists_isMinOn hN continuous_id.continuousOn
    obtain ⟨hi,hhi,hMax⟩ := hC.exists_isMaxOn hN continuous_id.continuousOn
    refine ⟨lo,hi,hS hlo,(hS hhi).le,?_⟩
    intro x hx
    have h : x∈tsupport Φ := subset_closure hx
    exact ⟨hMin h,hMax h⟩
  · refine ⟨1,1,by norm_num,by norm_num,?_⟩
    intro x hx
    exact (hN ⟨x,subset_closure hx⟩).elim

/-- All actual differentiated amplitude test pairings vanish. The
common-test half-defect and P24 each use the same true scalar test,
rather than any compatible proxy chosen after differentiation. -/
theorem actual_phase_P23_derivative_pairings
    (Q : RecoverySelectedTail I r p L Nmin j K c T₀ α₀ hc f Pgrad Ptens Pvol V D B₀ E)
    (hZero : ∀ k j l,(Q.row k).O.N j≤l → (Q.row k).O.up j l=0 ∧ (Q.row k).O.un j l=0)
    (hj : 2≤j) (hK : 0<K) (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {δ C : ℝ} {hδ : 0<δ} (hC : 0≤C) (S : ∀ k,ActualPhaseP18Data (Q.row k) δ C hδ)
    {a ε : ℝ} (ha : 0<a) (hε : 0<ε)
    (χ Φ ζ : ℝ→ℝ) (hχ : ContDiff ℝ 2 χ) (hΦ : ContDiff ℝ ∞ Φ) (hζ : ContDiff ℝ 2 ζ)
    (hχc : HasCompactSupport χ) (hΦc : HasCompactSupport Φ) (hΦS : tsupport Φ⊆Ioi 0)
    (hχB : ∀ y,χ y∈Icc 0 1) (hχ₀ : ∀ y≤a,χ y=0) (hΦd : ∀ x,|deriv Φ x|≤1)
    (hζB : ∀ y,|ζ y|≤1) (hζ₁ : ∀ y≤1/4,ζ y=1) (hζ₀ : ∀ y≥1/2,ζ y=0)
    (Dset : ∀ k,ℕ→Set (ℝ×Amb (I (k+Q.offset)).dim)) (hD : ∀ k i,MeasurableSet (Dset k i))
    {X₀ : ℝ} (hX₀ : 0≤X₀)
    (hX : ∀ k,recoveryBracket (Q.row k).indices (Q.row k).list.weight (T₀ (k+Q.offset))
      (fun i t=>ENNReal.ofReal (phaseCenterAreaCost (r.s (k+Q.offset)) (Dset k) i t))≤ENNReal.ofReal X₀) :
    Tendsto (fun k=>∫ z,deriv Φ (phaseResponseArgument (r:=r) (k:=k+Q.offset) z)
      ∂phaseDefectEnergyLaw (S k) ε (Dset k) χ) atTop (𝓝 0) := by
  let σ := fun k : ℕ=>k+Q.offset
  have hσ : StrictMono σ := fun _ _ h=>Nat.add_lt_add_right h _
  let I' := I∘σ
  let r' := restrictCommonResponses r hσ
  let T k := T₀ (σ k)
  let ν k := dyadicLogTime (Q.row k).indices (T k)
  let μ k := round (I' k).dim
  let τ k := weighted (I' k).ρ
  let A k := (I' k).A
  let F k := phaseDefectScalar (S k) ε (Dset k) χ Φ
  let W k := phaseDefectScalarDerivative (S k) ε (Dset k) χ Φ
  let U k (x : Amb (I' k).dim) := ∫ t,F k (x,t) ∂ν k
  let dU k (x : Amb (I' k).dim) := ∫ t,W k (x,t) ∂ν k
  let Y k := phaseDefectBase (S k) ε (Dset k) χ
  let amp k := phaseResponseArgument (r:=r) (k:=σ k)
  let G k (z : PhaseProduct (I' k).dim) := Φ (amp k z) • Y k z
  let e k := phaseDefectEnergyDensity (S k) ε (Dset k) χ
  obtain ⟨Cf,hCf,hTest⟩ := actual_phase_scalar_test_tail Q hZero hj hK hL hC S ha hε
    χ Φ hχ hΦ hχc hΦc hχB hχ₀ Dset hD hX₀ hX
  have hTL : Tendsto T atTop (𝓝 0) := Q.hTL.comp (tendsto_add_atTop_nat _)
  have hMass : Tendsto (fun k=>massSq (τ k) (U k)) atTop (𝓝 0) := by
    apply squeeze_zero (fun k=>integral_nonneg fun _=>sq_nonneg _) (fun k=>(hTest k).2.2.1)
    simpa only [mul_zero] using hTL.const_mul Cf
  have hWeak := selected_weak_defect_pair_vanishes I' r' U dU (fun k=>(hTest k).2.1)
    (fun k=>(hTest k).2.2.2) hMass
  obtain ⟨lo,hi,hLo,hHi,hSupport⟩ := compact_positive_profile_interval hΦc hΦS
  have hΦ₂ : ContDiff ℝ 2 Φ := hΦ.of_le (by simp)
  have hP24 := (actual_phase_P24_selected_tail Q hZero hj hK hL hC S ha hε
    χ Φ ζ hχ hΦ₂ hζ hχc hΦc hχB hχ₀ hLo hHi hSupport hζB hζ₁ hζ₀ Dset hD hX₀ hX).1
  have hEq k :
      (∫ z,deriv Φ (amp k z) ∂phaseDefectEnergyLaw (S k) ε (Dset k) χ)=
        (∫ x,⟪A k x (gradS (r'.a k) x),dU k x⟫_ℝ ∂τ k)-
        (∫ z,⟪A k z.1 (gradS (r'.a k) z.1),G k z⟫_ℝ ∂(τ k).prod (ν k)) := by
    let _ : IsProbabilityMeasure (τ k) := (I' k).pair.2.2.1.1
    let H := phaseExteriorOverlapBound/a
    let S₀ : Set (PhaseProduct (I' k).dim) := {z|a<phaseProductValue (S k) z}
    have hS₀ : MeasurableSet S₀ := measurableSet_lt measurable_const (phaseProductValue_measurable (S k))
    have hO := phaseProduct_threshold_overlap (S k) ha
    have hWS : ∀ᵐ z ∂(μ k).prod (ν k),z∉S₀→W k z=0 := ae_of_all _ fun z hz=>
      phaseDefectScalarDerivative_zero (S k) ε (Dset k) (fun x=>(hχB x).1) hχ₀ z (le_of_not_gt hz)
    have hAC : τ k≪μ k := withDensity_absolutelyContinuous _ _
    have hAC' : (τ k).prod (ν k)≪(μ k).prod (ν k) := hAC.prod Measure.AbsolutelyContinuous.rfl
    have hWτ : MemLp (W k) 2 ((τ k).prod (ν k)) := by
      apply ((hTest k).1.smul_measure ENNReal.ofReal_ne_top).mono_measure
      rw [← Measure.prod_smul_left]
      exact Measure.prod_mono (p (σ k)).weighted_le le_rfl
    have hg : MemLp (fun x=>A k x (gradS (r'.a k) x)) 2 (τ k) :=
      memLp_roundSupport (I' k).pair.2.2.1.2.1
        ((I' k).pair.2.1.continuous.clm_apply (contDiff_gradS (r'.smooth k).2.1).continuous)
    obtain ⟨hI,hPair⟩ := overlap_integrated_gradient_pair (τ k) (ν k) hWτ S₀ hS₀
      (hAC.ae_le hO) (hAC'.ae_le hWS) hg
    have heI := (phaseDefectEnergyLaw_budget (S k) hε ha (hD k) hχ.continuous hχB hχ₀ (Q.hNorm k)).1
    have hDΦ : Measurable (fun z=>deriv Φ (amp k z)) :=
      (hΦ.continuous_deriv (by simp)).measurable.comp phaseResponseArgument_measurable
    have hIder : Integrable (fun z=>deriv Φ (amp k z)*e k z) ((τ k).prod (ν k)) :=
      heI.bdd_mul hDΦ.aestronglyMeasurable (c:=1)
        (ae_of_all _ fun z=>by simpa only [Real.norm_eq_abs] using hΦd (amp k z))
    have hId z : ⟪A k z.1 (gradS (r'.a k) z.1),W k z⟫_ℝ=
        ⟪A k z.1 (gradS (r'.a k) z.1),G k z⟫_ℝ+deriv Φ (amp k z)*e k z := by
      unfold W G e phaseDefectScalarDerivative phaseDefectScalarCoefficient phaseDefectEnergyDensity
      simp only [inner_add_right,real_inner_smul_right]
      change Φ (amp k z)*⟪A k z.1 (gradS (r'.a k) z.1),Y k z⟫_ℝ+
        (deriv Φ (amp k z)*χ (phaseProductValue (S k) z)*phaseExceptionalValue ε (Dset k) z)*
        ⟪A k z.1 (gradS (r'.a k) z.1),gradS (r'.a k) z.1⟫_ℝ=_
      ring_nf <;> rfl
    have hIM : Integrable (fun z=>⟪A k z.1 (gradS (r'.a k) z.1),G k z⟫_ℝ) ((τ k).prod (ν k)) :=
      (hI.sub hIder).congr (ae_of_all _ fun z=>by
        change ⟪A k z.1 (gradS (r'.a k) z.1),W k z⟫_ℝ-deriv Φ (amp k z)*e k z=_
        rw [hId,add_sub_cancel_right])
    rw [phaseDefectEnergyLaw_integral (S k) hε (hD k) hχ.continuous (fun x=>(hχB x).1)]
    change (∫ z,deriv Φ (amp k z)*e k z ∂(τ k).prod (ν k))=_
    change (∫ x,⟪A k x (gradS (r'.a k) x),dU k x⟫_ℝ ∂τ k)=_ at hPair
    have hProdEq : (∫ z,⟪A k z.1 (gradS (r'.a k) z.1),W k z⟫_ℝ ∂(τ k).prod (ν k))=
        (∫ z,⟪A k z.1 (gradS (r'.a k) z.1),G k z⟫_ℝ ∂(τ k).prod (ν k))+
        (∫ z,deriv Φ (amp k z)*e k z ∂(τ k).prod (ν k)) :=
      (integral_congr_ae (ae_of_all _ hId)).trans (integral_add hIM hIder)
    rw [hPair,hProdEq]
    ring
  have hWeak' : Tendsto (fun k=>∫ x,⟪A k x (gradS (r'.a k) x),dU k x⟫_ℝ ∂τ k) atTop (𝓝 0) := hWeak
  have hP24' : Tendsto (fun k=>∫ z,⟪A k z.1 (gradS (r'.a k) z.1),G k z⟫_ℝ ∂(τ k).prod (ν k)) atTop (𝓝 0) := hP24
  have hDiff : Tendsto (fun k=>
      (∫ x,⟪A k x (gradS (r'.a k) x),dU k x⟫_ℝ ∂τ k)-
      (∫ z,⟪A k z.1 (gradS (r'.a k) z.1),G k z⟫_ℝ ∂(τ k).prod (ν k))) atTop (𝓝 0) := by
    simpa only [sub_zero] using hWeak'.sub hP24'
  exact hDiff.congr (fun k=>(hEq k).symm)

end YauGap.Recovery
