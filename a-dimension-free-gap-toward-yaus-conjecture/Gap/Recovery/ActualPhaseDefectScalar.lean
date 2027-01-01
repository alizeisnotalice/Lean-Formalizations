module
public import Gap.Recovery.ActualPhaseDefectFields
public import Gap.Endpoint.DefectScalarJet
public import Gap.Angular.WeakFirstJetLinear
public import Gap.Recovery.ActualPhaseScalarMassTrace

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat Mixed InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 3000000
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  {P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

/-- The exact normalized response argument in the original scalar test. -/
def phaseResponseArgument (z : PhaseProduct (I k).dim) : ℝ := r.a k z.1/amplitudeLevel z.2.1

theorem phaseResponseArgument_measurable :
    Measurable (phaseResponseArgument (r:=r) (k:=k)) :=
  ((r.smooth k).2.1.continuous.measurable.comp measurable_fst).div
    ((measurable_of_countable amplitudeLevel).comp measurable_snd.fst)

def phaseDefectScalar {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (ε : ℝ) (D : ℕ→Set (ℝ×Amb (I k).dim)) (χ Φ : ℝ→ℝ)
    (z : PhaseProduct (I k).dim) : ℝ :=
  amplitudeLevel z.2.1*Φ (phaseResponseArgument (r:=r) (k:=k) z)*
    χ (phaseProductValue S z)*phaseExceptionalValue ε D z

def phaseDefectScalarCoefficient {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (ε : ℝ) (D : ℕ→Set (ℝ×Amb (I k).dim)) (χ Φ : ℝ→ℝ)
    (z : PhaseProduct (I k).dim) : ℝ :=
  deriv Φ (phaseResponseArgument (r:=r) (k:=k) z)*χ (phaseProductValue S z)*phaseExceptionalValue ε D z

def phaseDefectScalarDerivative {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (ε : ℝ) (D : ℕ→Set (ℝ×Amb (I k).dim)) (χ Φ : ℝ→ℝ)
    (z : PhaseProduct (I k).dim) : Amb (I k).dim :=
  Φ (phaseResponseArgument (r:=r) (k:=k) z) • phaseDefectBase S ε D χ z+
    phaseDefectScalarCoefficient S ε D χ Φ z • gradS (r.a k) z.1

theorem phaseDefectScalar_measurable {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (ε : ℝ) {D : ℕ→Set (ℝ×Amb (I k).dim)} (hD : ∀ i,MeasurableSet (D i))
    {χ Φ : ℝ→ℝ} (hχ : Continuous χ) (hΦ : Continuous Φ) :
    Measurable (phaseDefectScalar S ε D χ Φ) := by
  have hA : Measurable (fun z : PhaseProduct (I k).dim=>amplitudeLevel z.2.1) :=
    (measurable_of_countable amplitudeLevel).comp measurable_snd.fst
  exact ((hA.mul (hΦ.measurable.comp phaseResponseArgument_measurable)).mul
    (hχ.measurable.comp (phaseProductValue_measurable S))).mul (phaseExceptionalValue_measurable hD)

theorem phaseDefectScalarCoefficient_measurable {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (ε : ℝ) {D : ℕ→Set (ℝ×Amb (I k).dim)} (hD : ∀ i,MeasurableSet (D i))
    {χ Φ : ℝ→ℝ} (hχ : Continuous χ) (hΦ : ContDiff ℝ ∞ Φ) :
    Measurable (phaseDefectScalarCoefficient S ε D χ Φ) :=
  (((hΦ.continuous_deriv (by simp)).measurable.comp phaseResponseArgument_measurable).mul
    (hχ.measurable.comp (phaseProductValue_measurable S))).mul (phaseExceptionalValue_measurable hD)

theorem phaseDefectScalarDerivative_measurable {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    {ε : ℝ} (hε : 0<ε) {D : ℕ→Set (ℝ×Amb (I k).dim)} (hD : ∀ i,MeasurableSet (D i))
    {χ Φ : ℝ→ℝ} (hχ : ContDiff ℝ 2 χ) (hΦ : ContDiff ℝ ∞ Φ) :
    Measurable (phaseDefectScalarDerivative S ε D χ Φ) :=
  ((hΦ.continuous.measurable.comp phaseResponseArgument_measurable).smul
    (phaseDefectBase_measurable S hε hD hχ)).add
    ((phaseDefectScalarCoefficient_measurable S ε hD hχ.continuous hΦ).smul
      ((contDiff_gradS (r.smooth k).2.1).continuous.measurable.comp measurable_fst))

theorem phaseDefectScalar_zero {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (ε : ℝ) (D : ℕ→Set (ℝ×Amb (I k).dim)) {χ Φ : ℝ→ℝ} {a : ℝ}
    (hχ₀ : ∀ x≤a,χ x=0) (z : PhaseProduct (I k).dim) (hz : phaseProductValue S z≤a) :
    phaseDefectScalar S ε D χ Φ z=0 := by
  unfold phaseDefectScalar
  rw [hχ₀ _ hz,mul_zero,zero_mul]

theorem phaseDefectScalarDerivative_zero {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (ε : ℝ) (D : ℕ→Set (ℝ×Amb (I k).dim)) {χ Φ : ℝ→ℝ} {a : ℝ}
    (hχ : ∀ x,0≤χ x) (hχ₀ : ∀ x≤a,χ x=0) (z : PhaseProduct (I k).dim)
    (hz : phaseProductValue S z≤a) : phaseDefectScalarDerivative S ε D χ Φ z=0 := by
  unfold phaseDefectScalarDerivative phaseDefectScalarCoefficient
  rw [phaseDefectBase_zero S ε D hχ hχ₀ z hz,hχ₀ _ hz,mul_zero,zero_mul,zero_smul,smul_zero,add_zero]

/-- The original phase test and its derivative on every actual slice.
The stationary amplitude Mᵢ cancels the normalization of precisely
the differentiated response a/Mᵢ. -/
theorem phaseDefectScalar_slice {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    {ε : ℝ} (hε : 0<ε) {D : ℕ→Set (ℝ×Amb (I k).dim)} (hD : ∀ i,MeasurableSet (D i))
    {χ Φ : ℝ→ℝ} (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ) (hΦ : ContDiff ℝ ∞ Φ)
    (i : ℕ) (hi : i∈P.indices) (t : ℝ) :
    VolumeHOne (fun x=>phaseDefectScalar S ε D χ Φ (x,i,t))
      (fun x=>phaseDefectScalarDerivative S ε D χ Φ (x,i,t)) := by
  let f := (amplitudeLevel i)⁻¹ • r.a k
  have hf : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (fun x=>(amplitudeLevel i)⁻¹ • r.a k x)
    exact (r.smooth k).2.1.const_smul _
  have hp := exceptionalHeat_smooth (zero_lt_two.trans_le (I k).dim_ge) hε (hD i) t
  have hJet := actual_defect_scalar_jet (S.second.domain i t) hf hp hχ hχc hΦ
  apply volumeHOne_congr_ae (volumeHOne_smul (amplitudeLevel i) hJet)
  · filter_upwards [(phaseProduct_slice S i hi t).1] with x hx
    have hfx : f x=r.a k x/amplitudeLevel i := by unfold f;simp only [Pi.smul_apply,smul_eq_mul];ring
    unfold phaseDefectScalar phaseResponseArgument phaseExceptionalValue weakProfile
    change amplitudeLevel i*(Φ (f x)*χ (roundH2Value (S.second.domain i t) x)*exceptionalHeat ε (D i) t x)=
      amplitudeLevel i*Φ (r.a k x/amplitudeLevel i)*χ (phaseProductValue S (x,i,t))*exceptionalHeat ε (D i) t x
    rw [hx,hfx]
    ring
  · filter_upwards [(phaseProduct_slice S i hi t).1,(phaseProduct_slice S i hi t).2] with x hx hdx
    unfold phaseDefectScalarDerivative phaseDefectScalarCoefficient phaseDefectBase phaseResponseArgument phaseExceptionalValue phaseExceptionalGradient
    unfold defectCutoffGradient weakProfileGradient weakProfile
    simp only [Pi.smul_apply,Prod.fst,Prod.snd]
    rw [hx,hdx]
    have hfx : f x=r.a k x/amplitudeLevel i := by unfold f; simp only [Pi.smul_apply,smul_eq_mul];ring
    have hd : gradS f x=(amplitudeLevel i)⁻¹ • gradS (r.a k) x := gradS_const_smul _ _ _
    rw [hfx,hd]
    simp only [smul_add,smul_smul]
    have hM := (amplitudeLevel_pos i).ne'
    congr 1
    · congr 1 <;> congr 1 <;> ring
    · congr 1
      field_simp [hM]
end YauGap.Recovery
