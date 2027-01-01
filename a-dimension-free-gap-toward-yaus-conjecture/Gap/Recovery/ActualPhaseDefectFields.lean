module
public import Gap.Recovery.ActualExceptionalHeat
public import Gap.Recovery.ActualPhaseCoefficientBounds
public import Gap.Endpoint.DefectThresholdOverlap
public import Gap.Endpoint.DyadicExteriorFromSlices
public import Gap.Endpoint.ActualDefectHeatSlice

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat Mixed InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  {P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

abbrev PhaseProduct (n : ℕ) := Amb n×(ℕ×ℝ)

/-- Exact Borel representative of a selected phase field on the original
unweighted dyadic label/time product. Inactive labels are set to zero. -/
def phaseProductValue {δ C : ℝ} {hδ : 0<δ}
    (S : ActualPhaseP18Data P δ C hδ) (z : PhaseProduct (I k).dim) : ℝ :=
  if z.2.1∈P.indices then S.second.F z.2.1 (z.2.2,z.1) else 0

def phaseProductGradient {δ C : ℝ} {hδ : 0<δ}
    (S : ActualPhaseP18Data P δ C hδ) (z : PhaseProduct (I k).dim) : Amb (I k).dim :=
  if z.2.1∈P.indices then S.second.G z.2.1 (z.2.2,z.1) else 0

theorem phaseProduct_of_rows_measurable {n : ℕ} {X : Type*} [MeasurableSpace X]
    (f : ℕ→ℝ×Amb n→X) (hf : ∀ i,Measurable (f i)) :
    Measurable (fun z : PhaseProduct n=>f z.2.1 (z.2.2,z.1)) :=
  (measurable_from_prod_countable_right (fun i=>hf i) :
    Measurable (fun z : ℕ×(ℝ×Amb n)=>f z.1 z.2)).comp
    (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst))

theorem phaseProductValue_measurable {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ) :
    Measurable (phaseProductValue S) := by
  apply phaseProduct_of_rows_measurable (f:=fun i z=>if i∈P.indices then S.second.F i z else 0)
  intro i
  by_cases hi : i∈P.indices
  · simpa only [if_pos hi] using (S.second.fields i hi).1
  · simpa only [if_neg hi] using (measurable_const (a:=(0:ℝ)))

theorem phaseProductGradient_measurable {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ) :
    Measurable (phaseProductGradient S) := by
  apply phaseProduct_of_rows_measurable (f:=fun i z=>if i∈P.indices then S.second.G i z else 0)
  intro i
  by_cases hi : i∈P.indices
  · simpa only [if_pos hi] using (S.second.fields i hi).2.1
  · simpa only [if_neg hi] using (measurable_const (a:=(0:Amb (I k).dim)))

theorem phaseProduct_slice {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (i : ℕ) (hi : i∈P.indices) (t : ℝ) :
    (⇑(roundH2Value (S.second.domain i t)) =ᵐ[round (I k).dim] fun x=>phaseProductValue S (x,i,t)) ∧
    (⇑(roundH2Gradient (S.second.domain i t)) =ᵐ[round (I k).dim] fun x=>phaseProductGradient S (x,i,t)) := by
  obtain ⟨hV,hG,_,_⟩ := (S.second.fields i hi).2.2.2.2.2.2.2 t
  exact ⟨by simpa only [phaseProductValue,if_pos hi,ActualPhaseSecondMarkerData.domain] using hV,
    by simpa only [phaseProductGradient,if_pos hi,ActualPhaseSecondMarkerData.domain] using hG⟩

theorem phaseProduct_threshold_overlap {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    {a : ℝ} (ha : 0<a) :
    ∀ᵐ x ∂round (I k).dim,dyadicLogTime P.indices T {t|a<phaseProductValue S (x,t)}≤
      ENNReal.ofReal (phaseExteriorOverlapBound/a) := by
  apply dyadic_threshold_overlap (round (I k).dim) P.indices T (phaseProductValue S)
    (phaseProductValue_measurable S) ha (by unfold phaseExteriorOverlapBound; positivity)
  filter_upwards [S.second.overlap] with x hx
  refine (Finset.sum_le_sum (fun i hi=>lintegral_mono fun t=>?_)).trans (hx.trans ?_)
  · simp only [phaseProductValue,if_pos hi,ActualPhaseSecondMarkerData.domain]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (activationWeight_le_one K (P.ctx i t x)).1)
  · unfold phaseExteriorOverlapBound
    rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))

/-- True exceptional heat and spatial first jet on the exact product. -/
def phaseExceptionalValue {n : ℕ} (ε : ℝ) (D : ℕ→Set (ℝ×Amb n))
    (z : PhaseProduct n) : ℝ := exceptionalHeat ε (D z.2.1) z.2.2 z.1

def phaseExceptionalGradient {n : ℕ} (ε : ℝ) (D : ℕ→Set (ℝ×Amb n))
    (z : PhaseProduct n) : Amb n := gradS (exceptionalHeat ε (D z.2.1) z.2.2) z.1

theorem phaseExceptionalValue_measurable {n : ℕ} {ε : ℝ} {D : ℕ→Set (ℝ×Amb n)}
    (hD : ∀ i,MeasurableSet (D i)) : Measurable (phaseExceptionalValue ε D) :=
  phaseProduct_of_rows_measurable _ (fun i=>exceptionalHeat_measurable (hD i))

theorem phaseExceptionalGradient_measurable {n : ℕ} (hn : 0<n) {ε : ℝ} (hε : 0<ε)
    {D : ℕ→Set (ℝ×Amb n)} (hD : ∀ i,MeasurableSet (D i)) : Measurable (phaseExceptionalGradient ε D) :=
  phaseProduct_of_rows_measurable _ (fun i=>exceptionalHeat_gradient_measurable hn hε (hD i))

/-- Literal amplitude-weighted gradient of χ(F)p, not of an independently
selected scalar proxy. -/
def phaseDefectBase {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (ε : ℝ) (D : ℕ→Set (ℝ×Amb (I k).dim)) (χ : ℝ→ℝ)
    (z : PhaseProduct (I k).dim) : Amb (I k).dim :=
  amplitudeLevel z.2.1 •
    (phaseExceptionalValue ε D z • (deriv χ (phaseProductValue S z) • phaseProductGradient S z)+
      χ (phaseProductValue S z) • phaseExceptionalGradient ε D z)

theorem phaseDefectBase_measurable {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    {ε : ℝ} (hε : 0<ε) {D : ℕ→Set (ℝ×Amb (I k).dim)} (hD : ∀ i,MeasurableSet (D i))
    {χ : ℝ→ℝ} (hχ : ContDiff ℝ 2 χ) :
    Measurable (phaseDefectBase S ε D χ) := by
  have hA : Measurable (fun z : PhaseProduct (I k).dim=>amplitudeLevel z.2.1) :=
    (measurable_of_countable amplitudeLevel).comp measurable_snd.fst
  have hχd : Continuous (deriv χ) := (show ContDiff ℝ (1+1) χ from hχ).deriv'.continuous
  unfold phaseDefectBase
  exact hA.smul (((phaseExceptionalValue_measurable hD).smul
    ((hχd.measurable.comp (phaseProductValue_measurable S)).smul (phaseProductGradient_measurable S))).add
      ((hχ.continuous.measurable.comp (phaseProductValue_measurable S)).smul
        (phaseExceptionalGradient_measurable (zero_lt_two.trans_le (I k).dim_ge) hε hD)))

theorem phaseDefectBase_zero {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (ε : ℝ) (D : ℕ→Set (ℝ×Amb (I k).dim)) {χ : ℝ→ℝ} {a : ℝ}
    (hχ : ∀ x,0≤χ x) (hχ₀ : ∀ x≤a,χ x=0) (z : PhaseProduct (I k).dim)
    (hz : phaseProductValue S z≤a) : phaseDefectBase S ε D χ z=0 := by
  have h₀ := hχ₀ _ hz
  have h₁ := nonnegative_cutoff_deriv_zero hχ h₀
  simp [phaseDefectBase,h₀,h₁]

/-- Genuine fixed-order coefficient scalar and its stationary first jet
on the product; the values are the exact round domain representatives. -/
def phaseCoefficientValue (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    (ℓ : ℕ) (Φ ζ : ℝ→ℝ) (z : PhaseProduct (I k).dim) : ℝ :=
  weakProfile (P.O.signedDomain ℓ z.2.1) Φ z.1*weakProfile (P.O.tailDomain ℓ z.2.1) ζ z.1

def phaseCoefficientGradient (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    (ℓ : ℕ) (Φ ζ : ℝ→ℝ) (z : PhaseProduct (I k).dim) : Amb (I k).dim :=
  defectCoefficientGradient Φ ζ (P.O.signedDomain ℓ z.2.1) (P.O.tailDomain ℓ z.2.1) z.1

theorem phaseCoefficientValue_measurable (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    (ℓ : ℕ) {Φ ζ : ℝ→ℝ} (hΦ : Continuous Φ) (hζ : Continuous ζ) :
    Measurable (phaseCoefficientValue P ℓ Φ ζ) := by
  apply phaseProduct_of_rows_measurable (f:=fun i z=>weakProfile (P.O.signedDomain ℓ i) Φ z.2*weakProfile (P.O.tailDomain ℓ i) ζ z.2)
  intro i
  exact ((hΦ.measurable.comp (Lp.stronglyMeasurable (roundH2Value (P.O.signedDomain ℓ i))).measurable).comp measurable_snd).mul
    ((hζ.measurable.comp (Lp.stronglyMeasurable (roundH2Value (P.O.tailDomain ℓ i))).measurable).comp measurable_snd)

theorem phaseCoefficientGradient_measurable (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    (ℓ : ℕ) {Φ ζ : ℝ→ℝ} (hΦ : ContDiff ℝ 2 Φ) (hζ : ContDiff ℝ 2 ζ) :
    Measurable (phaseCoefficientGradient P ℓ Φ ζ) := by
  apply phaseProduct_of_rows_measurable (f:=fun i z=>defectCoefficientGradient Φ ζ (P.O.signedDomain ℓ i) (P.O.tailDomain ℓ i) z.2)
  intro i
  have hΦd := (show ContDiff ℝ (1+1) Φ from hΦ).deriv'.continuous
  have hζd := (show ContDiff ℝ (1+1) ζ from hζ).deriv'.continuous
  let J := P.O.signedDomain ℓ i
  let H := P.O.tailDomain ℓ i
  have h := (((hζ.continuous.measurable.comp (Lp.stronglyMeasurable (roundH2Value H)).measurable).smul
    ((hΦd.measurable.comp (Lp.stronglyMeasurable (roundH2Value J)).measurable).smul (Lp.stronglyMeasurable (roundH2Gradient J)).measurable)).add
    ((hΦ.continuous.measurable.comp (Lp.stronglyMeasurable (roundH2Value J)).measurable).smul
    ((hζd.measurable.comp (Lp.stronglyMeasurable (roundH2Value H)).measurable).smul (Lp.stronglyMeasurable (roundH2Gradient H)).measurable))).comp
      (measurable_snd : Measurable (Prod.snd : ℝ×Amb (I k).dim→Amb (I k).dim))
  exact h

end YauGap.Recovery
