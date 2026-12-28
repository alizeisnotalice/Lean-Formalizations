module
public import R564R566.ProbabilityFaces
@[expose] public section
noncomputable section
open scoped ENNReal
open MeasureTheory Set Filter
namespace PTZ.R564R566

variable {X:Type*} [MeasurableSpace X]

def probRestrict (μ:ProbabilityMeasure X) (A:Set X) (hn:(μ:Measure X) A≠0) :
    ProbabilityMeasure X :=
  ⟨((μ:Measure X) A)⁻¹ • (μ:Measure X).restrict A, by
    constructor
    rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hn (measure_ne_top _ _)⟩

theorem probRestrict_smul (μ:ProbabilityMeasure X) (A:Set X) (hn:(μ:Measure X) A≠0) :
    (μ:Measure X) A • (probRestrict μ A hn:Measure X) = (μ:Measure X).restrict A := by
  change (μ:Measure X) A • (((μ:Measure X) A)⁻¹ • (μ:Measure X).restrict A)=_
  rw [smul_smul,ENNReal.mul_inv_cancel hn (measure_ne_top _ _),one_smul]

theorem probRestrict_null (μ:ProbabilityMeasure X) (A C:Set X) (hn:(μ:Measure X) A≠0)
    (hC:(μ:Measure X) C=0) : (probRestrict μ A hn:Measure X) C=0 := by
  change (((μ:Measure X) A)⁻¹ • (μ:Measure X).restrict A) C=0
  rw [Measure.smul_apply]
  have hz : (μ:Measure X).restrict A C=0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hC) bot_le
  rw [hz,smul_zero]

theorem probRestrict_map (μ:ProbabilityMeasure X) (A:Set X) (hn:(μ:Measure X) A≠0)
    (hA:MeasurableSet A) (σ:X→X) (hσ:MeasurePreserving σ (μ:Measure X) μ)
    (hInv:σ ⁻¹' A =ᵐ[(μ:Measure X)] A) :
    MeasurePreserving σ (probRestrict μ A hn:Measure X) (probRestrict μ A hn) := by
  refine ⟨hσ.measurable,?_⟩
  change Measure.map σ (((μ:Measure X) A)⁻¹ • (μ:Measure X).restrict A) = _
  rw [Measure.map_smul _ hσ.measurable.aemeasurable]
  have hm : ((μ:Measure X).restrict A).map σ = (μ:Measure X).restrict A := by
    calc
      _ = ((μ:Measure X).restrict (σ ⁻¹' A)).map σ := congrArg (Measure.map σ) (Measure.restrict_congr_set hInv.symm)
      _ = _ := by rw [←Measure.restrict_map hσ.measurable hA,hσ.map_eq]
  rw [hm]; rfl

theorem probRestrict_full (μ:ProbabilityMeasure X) (A:Set X) (hn:(μ:Measure X) A≠0)
    (hA:MeasurableSet A) :
    (probRestrict μ A hn:Measure X) A=1 := by
  change (((μ:Measure X) A)⁻¹ • (μ:Measure X).restrict A) A=1
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hA,inter_self]
  exact ENNReal.inv_mul_cancel hn (measure_ne_top _ _)

theorem probRestrict_mixture (μ:ProbabilityMeasure X) (A:Set X) (hA:MeasurableSet A)
    (hn:(μ:Measure X) A≠0) (hn1:(μ:Measure X) A≠1) :
    ∃ hn':(μ:Measure X) Aᶜ≠0,
    0 < (μ:Measure X).real A ∧ (μ:Measure X).real A < 1 ∧
      probMixture ((μ:Measure X).real A)
        μ (probRestrict μ A hn) (probRestrict μ Aᶜ hn') := by
  have hpos : 0 < (μ:Measure X).real A := ENNReal.toReal_pos hn (measure_ne_top _ _)
  have hle : (μ:Measure X).real A≤1 := measureReal_le_one
  have hlt : (μ:Measure X).real A < 1 := by
    apply lt_of_le_of_ne hle
    intro he
    apply hn1
    have H := congrArg ENNReal.ofReal he
    simpa [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using H
  have hcompl : (μ:Measure X).real Aᶜ=1-(μ:Measure X).real A := by
    rw [measureReal_compl hA,probReal_univ]
  have hn' : (μ:Measure X) Aᶜ≠0 := by
    intro h
    have he : (μ:Measure X).real Aᶜ=0 := by simp [Measure.real,h]
    linarith
  refine ⟨hn',hpos,hlt,?_⟩
  change (μ:Measure X)=ENNReal.ofReal ((μ:Measure X).real A) • _+
    ENNReal.ofReal (1-(μ:Measure X).real A) • _
  rw [←hcompl,Measure.real,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _),probRestrict_smul,probRestrict_smul]
  exact (Measure.restrict_add_restrict_compl hA).symm

end PTZ.R564R566
