module
public import Gap.Recovery.ActualPhaseSecondMarker
public import Gap.Endpoint.WeakEnlargedFisher

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit RecoveryGradientList
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  {P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

namespace ActualPhaseSecondMarkerData

variable {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseSecondMarkerData P δ C hδ)

def enlargedValue (i : ℕ) (t : ℝ) (x : Amb (I k).dim) : ℝ := P.phasePsi i t x+(S.F i (t,x))^2

def enlargedGradient {Cm Cv Ce Cr : ℝ} (Jψ : ActualPhaseWindowJets P (phasePsiWindow K) Cm Cv Ce Cr)
    (i : ℕ) (t : ℝ) (x : Amb (I k).dim) :
    Amb (I k).dim := (2*P.phasePsiRoot i t x) • Jψ.droot i t x+(2*S.F i (t,x)) • S.G i (t,x)

def domain (i : ℕ) (t : ℝ) : RoundDomain (I k).dim :=
    (weightedGraphShift (zero_lt_two.trans_le (I k).dim_ge) (p k) (I k).pair.1.continuous
      (mul_pos hδ (r.scale_pos k))).symm (S.W i t)

theorem domain_value_ae (i : ℕ) (hi : i∈P.indices) (t : ℝ) :
    weightedH2Value (p k) (S.domain i t)=ᵐ[weighted (I k).ρ] (fun x=>S.F i (t,x)) := by
  have h := (S.fields i hi).2.2.2.2.2.2.2 t
  exact ((p k).volumeToWeighted_ae (roundH2Value (S.domain i t))).trans
    ((Measure.absolutelyContinuous_of_le_smul (p k).weighted_le).ae_le h.1)

theorem domain_firstJet (i : ℕ) (hi : i∈P.indices) (t : ℝ) :
    VolumeHOne (fun x=>S.F i (t,x)) (fun x=>S.G i (t,x)) := by
  have h := (S.fields i hi).2.2.2.2.2.2.2 t
  exact volumeHOne_congr_ae (roundDomain_volumeHOne (S.domain i t)) h.1 h.2.1

theorem domain_mass_eq (i : ℕ) (hi : i∈P.indices) (t : ℝ) :
    ENNReal.ofReal (‖weightedH2Value (p k) (S.domain i t)‖^2)=
      ∫⁻ x,ENNReal.ofReal ((S.F i (t,x))^2) ∂weighted (I k).ρ := by
  let U := weightedH2Value (p k) (S.domain i t)
  have hu := S.domain_value_ae i hi t
  change ENNReal.ofReal (‖U‖^2)=_
  rw [hilbert_Lp_normSq,ofReal_integral_eq_lintegral_ofReal ((Lp.memLp U).integrable_norm_pow (p:=2) (by norm_num))
    (ae_of_all _ fun _=>sq_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [hu] with x hx
  change ENNReal.ofReal (‖U x‖^2)=_
  rw [show U x=S.F i (t,x) from hx,Real.norm_of_nonneg ((S.fields i hi).2.2.2.2.1 _).1]

theorem domain_stress_eq (i : ℕ) (hi : i∈P.indices) (t : ℝ) :
    physicalJetEnergy (I k).ρ (I k).A (I k).pair.1.continuous (I k).pair.2.1.continuous
      (roundH2Gradient (S.domain i t))=
      ∫ x,⟪(I k).A x (S.G i (t,x)),S.G i (t,x)⟫_ℝ ∂weighted (I k).ρ := by
  rw [physicalJetEnergy_eq_integral,weighted_integral_eq_mul (I k).pair]
  apply integral_congr_ae
  filter_upwards [((S.fields i hi).2.2.2.2.2.2.2 t).2.1] with x hx
  rw [show roundH2Gradient (S.domain i t) x=S.G i (t,x) from hx]

theorem domain_stress_nonneg (i : ℕ) (hi : i∈P.indices) (t : ℝ) :
    0≤physicalJetEnergy (I k).ρ (I k).A (I k).pair.1.continuous (I k).pair.2.1.continuous
      (roundH2Gradient (S.domain i t)) := by
  rw [S.domain_stress_eq i hi t]
  exact integral_nonneg_of_ae ((I k).pair.2.2.1.2.2.2.1.mono fun x hx=>hx.2.2.1 _)

theorem domain_stress_lintegral (i : ℕ) (hi : i∈P.indices) (t : ℝ) :
    ENNReal.ofReal (physicalJetEnergy (I k).ρ (I k).A (I k).pair.1.continuous (I k).pair.2.1.continuous
      (roundH2Gradient (S.domain i t))) =
      ∫⁻ x,ENNReal.ofReal ⟪(I k).A x (S.G i (t,x)),S.G i (t,x)⟫_ℝ ∂weighted (I k).ρ := by
  rw [S.domain_stress_eq i hi t]
  have hE := weak_stress_energy_integrable (I k).pair (((S.domain_firstJet i hi t).2.1.smul_measure
    ENNReal.coe_lt_top.ne).mono_measure (p k).weighted_le)
  exact ofReal_integral_eq_lintegral_ofReal hE
    ((I k).pair.2.2.1.2.2.2.1.mono fun x hx=>hx.2.2.1 _)

theorem phaseRoot_bound i t x : |P.phasePsiRoot i t x|≤1 := by
  have h₀ : 0≤P.phasePsiRoot i t x := (phasePsiWindow K).rootValue_nonneg (P.ctx i t x)
  have h₁ := (activationEnlargement_between K (P.ctx i t x)).2
  change P.phasePsi i t x≤1 at h₁
  rw [← P.phasePsiRoot_sq] at h₁
  rw [abs_of_nonneg h₀]
  nlinarith only [h₀,h₁]

theorem enlarged_value_measurable (i : ℕ) (hi : i∈P.indices) :
    Measurable (Function.uncurry (S.enlargedValue i)) :=
  ((activationEnlargement_smooth K).continuous.measurable.comp (P.ctx_measurable i)).add ((S.fields i hi).1.pow_const 2)

theorem enlarged_gradient_measurable {Cm Cv Ce Cr : ℝ}
    (Jψ : ActualPhaseWindowJets P (phasePsiWindow K) Cm Cv Ce Cr) (i : ℕ) (hi : i∈P.indices) :
    Measurable (Function.uncurry (S.enlargedGradient Jψ i)) := by
  have hR : Measurable (Function.uncurry (P.phasePsiRoot i)) :=
    (phasePsiWindow K).rootValue_smooth.continuous.measurable.comp (P.ctx_measurable i)
  exact ((hR.const_mul 2).smul (Jψ.hdrm i hi)).add
    ((((S.fields i hi).1).const_mul 2).smul (S.fields i hi).2.1)

theorem enlarged_weak_fisher_slice {Cm Cv Ce Cr : ℝ}
    (Jψ : ActualPhaseWindowJets P (phasePsiWindow K) Cm Cv Ce Cr) (i : ℕ) (hi : i∈P.indices)
    (t : ℝ) (ht : t∈Ioc 0 T) :
    VolumeHOne (S.enlargedValue i t) (S.enlargedGradient Jψ i t) ∧
    Integrable (weakFisherDensity (I k).A (S.enlargedValue i t) (S.enlargedGradient Jψ i t)) (weighted (I k).ρ) ∧
    (∫⁻ x,ENNReal.ofReal (weakFisherDensity (I k).A (S.enlargedValue i t) (S.enlargedGradient Jψ i t) x)
      ∂weighted (I k).ρ)≤ENNReal.ofReal 4*
      ((∫⁻ x,ENNReal.ofReal ⟪(I k).A x (Jψ.droot i t x),Jψ.droot i t x⟫_ℝ ∂weighted (I k).ρ)+
        ENNReal.ofReal (physicalJetEnergy (I k).ρ (I k).A (I k).pair.1.continuous (I k).pair.2.1.continuous
          (roundH2Gradient (S.domain i t)))) := by
  let A := (I k).A
  let τ := weighted (I k).ρ
  let pair := (I k).pair
  have hLocal := weak_enlarged_marker_fisher pair (p k) (Jψ.hRoot i hi t ht) (S.domain_firstJet i hi t)
    (ae_of_all _ fun x=>phaseRoot_bound (P:=P) i t x)
    (ae_of_all _ fun x=>by rw [abs_of_nonneg ((S.fields i hi).2.2.2.2.1 (t,x)).1];exact ((S.fields i hi).2.2.2.2.1 (t,x)).2)
  have hEq : (fun x=>((phasePsiWindow K).rootValue (P.ctx i t x))^2+(S.F i (t,x))^2)=S.enlargedValue i t := by
    funext x
    change P.phasePsiRoot i t x^2+(S.F i (t,x))^2=_
    rw [P.phasePsiRoot_sq]
    rfl
  rw [hEq,← S.domain_stress_eq i hi t] at hLocal
  change VolumeHOne (S.enlargedValue i t) (S.enlargedGradient Jψ i t) ∧
    Integrable (weakFisherDensity A (S.enlargedValue i t) (S.enlargedGradient Jψ i t)) τ ∧
    (∫ x,weakFisherDensity A (S.enlargedValue i t) (S.enlargedGradient Jψ i t) x ∂τ)≤
      4*((∫ x,⟪A x (Jψ.droot i t x),Jψ.droot i t x⟫_ℝ ∂τ)+
        physicalJetEnergy (I k).ρ A pair.1.continuous pair.2.1.continuous (roundH2Gradient (S.domain i t))) at hLocal
  refine ⟨hLocal.1,hLocal.2.1,?_⟩
  have hF₀ : ∀ᵐ x ∂τ,0≤weakFisherDensity A (S.enlargedValue i t) (S.enlargedGradient Jψ i t) x := by
    filter_upwards [pair.2.2.1.2.2.2.1] with x hx
    unfold weakFisherDensity ActualPhaseSecondMarkerData.enlargedValue
    exact div_nonneg (hx.2.2.1 _) (add_nonneg (activationEnlargement_between K _).1 (sq_nonneg _))
  have hE₀ : ∀ᵐ x ∂τ,0≤⟪A x (Jψ.droot i t x),Jψ.droot i t x⟫_ℝ :=
    pair.2.2.1.2.2.2.1.mono fun x hx=>hx.2.2.1 _
  have hEI := weak_stress_energy_integrable pair (((Jψ.hRoot i hi t ht).2.1.smul_measure ENNReal.coe_lt_top.ne).mono_measure (p k).weighted_le)
  rw [← ofReal_integral_eq_lintegral_ofReal hLocal.2.1 hF₀,
    ← ofReal_integral_eq_lintegral_ofReal hEI hE₀,
    ← ENNReal.ofReal_add (integral_nonneg_of_ae hE₀) (S.domain_stress_nonneg i hi t),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
  exact ENNReal.ofReal_le_ofReal hLocal.2.2

end ActualPhaseSecondMarkerData
end YauGap.Recovery
