module
public import Gap.Recovery.ActualPhaseWindowEnergy
public import Gap.Endpoint.CommonSecondMarkerEnergySum

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit RecoveryGradientList
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}

structure ActualPhaseSecondMarkerData
    (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc) (δ C : ℝ) (hδ : 0<δ) where
  F : ℕ→ℝ×Amb (I k).dim→ℝ
  G : ℕ→ℝ×Amb (I k).dim→Amb (I k).dim
  H : ℕ→ℝ×Amb (I k).dim→End (I k).dim
  D : ℕ→ℝ×Amb (I k).dim→ℝ
  W : ℕ→ℝ→Lp ℝ 2 (weighted (I k).ρ)
  fields : ∀ i∈P.indices,Measurable (F i) ∧ Measurable (G i) ∧ Measurable (H i) ∧ Measurable (D i) ∧
    (∀ z,F i z∈Icc 0 1) ∧ StronglyMeasurable (W i) ∧
    (∀ t,⇑(W i t)=ᵐ[weighted (I k).ρ] P.phaseWeight i t) ∧
    ∀ t,let U := (weightedGraphShift (zero_lt_two.trans_le (I k).dim_ge) (p k) (I k).pair.1.continuous
        (mul_pos hδ (r.scale_pos k))).symm (W i t)
      (roundH2Value U=ᵐ[round (I k).dim] fun x=>F i (t,x)) ∧
      (roundH2Gradient U=ᵐ[round (I k).dim] fun x=>G i (t,x)) ∧
      (roundH2Hess U=ᵐ[round (I k).dim] fun x=>H i (t,x)) ∧
      (roundH2D (I k).dim U=ᵐ[round (I k).dim] fun x=>D i (t,x))
  overlap : ∀ᵐ x ∂round (I k).dim,
    (∑ i∈P.indices,∫⁻ t,ENNReal.ofReal (P.phaseWeight i t x+F i (t,x)) ∂logTime T)≤
      2*ENNReal.ofReal (3*(8*Real.log 8+Real.log ((2^52:ℝ)*8)/48))
  formBudget :
    let U i t := (weightedGraphShift (zero_lt_two.trans_le (I k).dim_ge) (p k) (I k).pair.1.continuous
        (mul_pos hδ (r.scale_pos k))).symm (W i t)
    let V := weightedH2Value (p k)
    let G₀ := roundH2Gradient
    let E := physicalJetEnergy (I k).ρ (I k).A (I k).pair.1.continuous (I k).pair.2.1.continuous
    recoveryBracket P.indices P.list.weight T
      (fun i t=>ENNReal.ofReal (‖V (U i t)‖^2+r.s k*‖G₀ (U i t)‖^2+E (G₀ (U i t))))≤ENNReal.ofReal C
  residualBudget :
    let U i t := (weightedGraphShift (zero_lt_two.trans_le (I k).dim_ge) (p k) (I k).pair.1.continuous
        (mul_pos hδ (r.scale_pos k))).symm (W i t)
    let V := weightedH2Value (p k)
    let Z := roundGraphCorrectedTensor (I k).A (I k).pair.2.1.continuous (r.s k)
    let N := roundGraphNormalDefect (I k).A (I k).pair.2.1.continuous (r.s k)
    recoveryBracket P.indices P.list.weight T
      (fun i t=>ENNReal.ofReal (‖V (U i t)-W i t‖^2+(r.s k)⁻¹*
        (‖Z ((-δ) • U i t)‖^2+‖N ((-δ) • U i t)‖^2)))≤ENNReal.ofReal δ*ENNReal.ofReal C

set_option maxHeartbeats 3500000 in
/-- Literal P18 second marker F=Pδw from the same retained rows and
the actual integrated physical w costs. Every Borel representative
is matched at each time to its original weak resolvent, not reselected
as a smooth phase-dependent proxy. -/
theorem phase_second_marker_from_window
    (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    {Cm Cv Ce Cr δ : ℝ} (hδ : 0<δ) (hK : 0<K)
    (hw : ActualPhaseWindowJets P (recoveryWWindow K) Cm Cv Ce Cr)
    (hCm : 0≤Cm) (hCv : 0≤Cv) (hCe : 0≤Ce)
    (hTU : ∀ i∈P.indices,2*T≤(P.Q i).U) :
    Nonempty (ActualPhaseSecondMarkerData P δ (Cm+Cv+Ce) hδ) := by
  let ρ := (I k).ρ
  let n := (I k).dim
  let A := (I k).A
  let τ := weighted ρ
  let pair := (I k).pair
  let _ : IsProbabilityMeasure τ := pair.2.2.1.1
  let s := r.s k
  let hn : 0<n := zero_lt_two.trans_le (I k).dim_ge
  let M := weightedH2Value (p k) (recoverySelectedMajorant I r p k)
  obtain ⟨F,G,H,D,W,hFields,hOverlap⟩ :=
    P.O.retained_second_marker j P.indices M P.Q hK hδ hTU
  have hW (i : ℕ) (hi : i∈P.indices) (t : ℝ) : W i t=ᵐ[τ] P.phaseWeight i t := (hFields i hi).2.2.2.2.2.2.1 t
  have hwJ (i : ℕ) (hi : i∈P.indices) (t : ℝ) (ht : t∈Ioc 0 T) :
      VolumeHOne (P.phaseWeight i t) (hw.d i t) := by
    have h := hw.hJet i hi t ht
    change VolumeHOne (fun x=>activationWeight K (P.ctx i t x)) (hw.d i t)
    simpa only [recoveryWWindow_eq] using h
  let X i t := ∫⁻ x,ENNReal.ofReal (P.phaseWeight i t x) ∂τ
  let Y i t := ∫⁻ x,ENNReal.ofReal (s*‖hw.d i t x‖^2) ∂round n
  let Z i t := ∫⁻ x,ENNReal.ofReal ⟪A x (hw.d i t x),hw.d i t x⟫_ℝ ∂τ
  have hXm (i : ℕ) (_hi : i∈P.indices) : Measurable (X i) :=
    (((activationWeight_smooth K).continuous.measurable.comp (P.ctx_measurable i)).ennreal_ofReal).lintegral_prod_right'
  have hYm (i : ℕ) (hi : i∈P.indices) : Measurable (Y i) :=
    (((hw.hdm i hi).norm.pow_const (2:ℕ)).const_mul s).ennreal_ofReal.lintegral_prod_right'
  have hZm (i : ℕ) (hi : i∈P.indices) : Measurable (Z i) := by
    have hAm : Measurable (fun v : ℝ×Amb n=>A v.2) := pair.2.1.continuous.measurable.comp measurable_snd
    have hApp : Measurable (fun v : ℝ×Amb n=>A v.2 (hw.d i v.1 v.2)) :=
      (continuous_fst.clm_apply continuous_snd).measurable.comp (hAm.prodMk (hw.hdm i hi))
    exact ((hApp.inner (hw.hdm i hi)).ennreal_ofReal).lintegral_prod_right'
  have hMass (i : ℕ) (hi : i∈P.indices) (t : ℝ) : ENNReal.ofReal (‖W i t‖^2)≤X i t := by
    rw [hilbert_Lp_normSq,ofReal_integral_eq_lintegral_ofReal ((Lp.memLp (W i t)).integrable_norm_pow (p:=2) (by norm_num))
      (ae_of_all _ fun _=>sq_nonneg _)]
    apply lintegral_mono_ae
    filter_upwards [hW i hi t] with x hx
    rw [hx]
    change ENNReal.ofReal (‖activationWeight K (P.ctx i t x)‖^2)≤ENNReal.ofReal (activationWeight K (P.ctx i t x))
    rw [Real.norm_of_nonneg (activationWeight_le_one K (P.ctx i t x)).1]
    apply ENNReal.ofReal_le_ofReal
    have h := activationWeight_le_one K (P.ctx i t x)
    nlinarith only [mul_nonneg h.1 (sub_nonneg.mpr h.2)]
  have hInput (i : ℕ) (hi : i∈P.indices) (t : ℝ) (ht : t∈Ioc 0 T) :
      ENNReal.ofReal (‖W i t‖^2+s*(∫ x,‖hw.d i t x‖^2 ∂round n)+
          ∫ x,⟪A x (hw.d i t x),hw.d i t x⟫_ℝ ∂τ)≤X i t+Y i t+Z i t := by
    have hVol : 0≤s*(∫ x,‖hw.d i t x‖^2 ∂round n) := mul_nonneg (r.scale_pos k).le
      (integral_nonneg fun _=>sq_nonneg _)
    have hInt₀ : ∀ᵐ x ∂τ,0≤⟪A x (hw.d i t x),hw.d i t x⟫_ℝ :=
      pair.2.2.1.2.2.2.1.mono fun x hx=>hx.2.2.1 _
    have hInt : Integrable (fun x=>⟪A x (hw.d i t x),hw.d i t x⟫_ℝ) τ :=
      weak_stress_energy_integrable pair (((hwJ i hi t ht).2.1.smul_measure ENNReal.coe_lt_top.ne).mono_measure (p k).weighted_le)
    have hY : ENNReal.ofReal (s*(∫ x,‖hw.d i t x‖^2 ∂round n))=Y i t := by
      rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal
        (((hwJ i hi t ht).2.1.integrable_norm_pow (p:=2) (by norm_num)).const_mul s)
        (ae_of_all _ fun _=>mul_nonneg (r.scale_pos k).le (sq_nonneg _))]
    have hZ : ENNReal.ofReal (∫ x,⟪A x (hw.d i t x),hw.d i t x⟫_ℝ ∂τ)=Z i t :=
      ofReal_integral_eq_lintegral_ofReal hInt hInt₀
    rw [ENNReal.ofReal_add (add_nonneg (sq_nonneg _) hVol) (integral_nonneg_of_ae hInt₀),
      ENNReal.ofReal_add (sq_nonneg _) hVol,hY,hZ]
    exact add_le_add (add_le_add (hMass i hi t) le_rfl) le_rfl
  have hCost : recoveryBracket P.indices P.list.weight T
      (fun i t=>ENNReal.ofReal (‖W i t‖^2+s*(∫ x,‖hw.d i t x‖^2 ∂round n)+
        ∫ x,⟪A x (hw.d i t x),hw.d i t x⟫_ℝ ∂τ))≤ENNReal.ofReal (Cm+Cv+Ce) := by
    refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=fun i t=>X i t+Y i t+Z i t) ?_).trans ?_
    · intro i hi
      filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) T)))] with t ht
      exact hInput i hi t ht
    · rw [recoveryBracket_add _ _ _ (F:=fun i t=>X i t+Y i t) (G:=Z) (fun i hi=> (hXm i hi).add (hYm i hi)),recoveryBracket_add _ _ _ (F:=X) (G:=Y) hXm,
        ENNReal.ofReal_add (add_nonneg hCm hCv) hCe,ENNReal.ofReal_add hCm hCv]
      have hX : recoveryBracket P.indices P.list.weight T X≤ENNReal.ofReal Cm := by
        change recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻ x,ENNReal.ofReal (activationWeight K (P.ctx i t x)) ∂τ)≤_
        simpa only [recoveryWWindow_eq] using hw.mass
      exact add_le_add (add_le_add hX hw.volume) hw.energy
  obtain ⟨hForm,hResidual⟩ := common_second_marker_energy_sum hn (p k) pair (r.scale_pos k) hδ P.indices
    P.phaseWeight hw.d W (fun i hi t _=>hW i hi t) hwJ hCost
  exact ⟨⟨F,G,H,D,W,hFields,hOverlap,hForm,hResidual⟩⟩

end YauGap.Recovery
