module
public import R564R566.GridAverage
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal BoundedContinuousFunction
open Finset Set MeasureTheory
namespace PTZ.R564R566

abbrev CirclePair := UnitAddCircle×UnitAddCircle

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
local instance : IsProbabilityMeasure (volume : Measure CirclePair) := by
  change IsProbabilityMeasure ((volume:Measure UnitAddCircle).prod volume)
  infer_instance

theorem circlePair_add_preserving (z:CirclePair) : MeasurePreserving (fun c:CirclePair=>z+c) volume volume :=
    (measurePreserving_add_left volume z.1).prod (measurePreserving_add_left volume z.2)

def centeredHexagon (w:ℝ) : Set CirclePair := circlePairSet (centeredArc (w/2)) (centeredArc (w/2)) (centeredArc (w/2))

theorem centeredHexagon_measurable (w:ℝ) : MeasurableSet (centeredHexagon w) :=
  circlePairSet_measurable (centeredArc_measurable _) (centeredArc_measurable _) (centeredArc_measurable _)

theorem centeredHexagon_volume {w:ℝ} (hw:0<w) (hw':w<1/3) : volume (centeredHexagon w)=ENNReal.ofReal (3*w^2/4) := by
  unfold centeredHexagon
  rw [circleHexagon_area (by positivity) (by linarith)]
  congr 1; ring

theorem centeredHexagon_membership (w:ℝ) (a b:CirclePair) :
    a-b∈centeredHexagon w ↔ ‖a.1-b.1‖<w/2 ∧ ‖a.2-b.2‖<w/2 ∧ ‖(a.1+a.2)-(b.1+b.2)‖<w/2 := by
  unfold centeredHexagon circlePairSet centeredArc
  change ‖a.1-b.1‖<w/2 ∧ ‖a.2-b.2‖<w/2 ∧ ‖-((a.1-b.1)+(a.2-b.2))‖<w/2 ↔ _
  rw [norm_neg,show (a.1-b.1)+(a.2-b.2)=(a.1+a.2)-(b.1+b.2) by abel]

def translatedGoodSet {I:Type*} [Fintype I] (G:Finset I) (z:I→CirclePair) (w:ℝ) (c:CirclePair) : Finset I := by
  classical
  exact G.filter (fun i=>z i-c∈centeredHexagon w)

theorem translatedGoodSet_integral {I:Type*} [Fintype I] (G:Finset I) (z:I→CirclePair) {w:ℝ} (hw:0<w) (hw':w<1/3) :
    (∫c:CirclePair,((translatedGoodSet G z w (-c)).card:ℝ))=(G.card:ℝ)*(3*w^2/4) := by
  classical
  have hMeas : ∀ i:I,MeasurableSet ((fun c:CirclePair=>z i+c) ⁻¹' centeredHexagon w) := fun i=>
    (circlePair_add_preserving (z i)).measurable (centeredHexagon_measurable w)
  have hCount : ∀c:CirclePair,((translatedGoodSet G z w (-c)).card:ℝ)=∑i∈G,eventIndicator ((fun c:CirclePair=>z i+c) ⁻¹' centeredHexagon w) c := by
    intro c; unfold translatedGoodSet eventIndicator
    rw [card_filter]; push_cast
    apply sum_congr rfl; intro i hi
    by_cases h:z i+c∈centeredHexagon w <;> simp [h,sub_neg_eq_add]
  simp_rw [hCount]
  rw [integral_finsetSum _ (fun i hi=>eventIndicator_integrable (hMeas i))]
  simp_rw [eventIndicator_integral (hMeas _)]
  have hM : ∀i:I,volume.real ((fun c:CirclePair=>z i+c) ⁻¹' centeredHexagon w)=3*w^2/4 := by
    intro i
    rw [(circlePair_add_preserving (z i)).measureReal_preimage (centeredHexagon_measurable w).nullMeasurableSet,
      Measure.real,centeredHexagon_volume hw hw',ENNReal.toReal_ofReal (by positivity)]
  simp_rw [hM,sum_const,nsmul_eq_mul]

theorem translatedGoodSet_exists {I:Type*} [Fintype I] [Nonempty I] (G:Finset I) (z:I→CirclePair)
    {w ε:ℝ} (hw:0<w) (hw':w<1/3) (hε:0<ε) (hGood:1-ε/2≤(G.card:ℝ)/Fintype.card I) :
    ∃ c:CirclePair,(1-ε)*(3*w^2/4)≤((translatedGoodSet G z w c).card:ℝ)/Fintype.card I := by
  classical
  have hN:0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have hw0 : 0<3*w^2/4 := by positivity
  by_contra! hn
  have hI : Integrable (fun c:CirclePair=>((translatedGoodSet G z w (-c)).card:ℝ)) volume := by
    have hM : ∀ i:I,MeasurableSet ((fun c:CirclePair=>z i+c) ⁻¹' centeredHexagon w) := fun i=>
      (circlePair_add_preserving (z i)).measurable (centeredHexagon_measurable w)
    have hCount : ∀c:CirclePair,((translatedGoodSet G z w (-c)).card:ℝ)=∑i∈G,eventIndicator ((fun c:CirclePair=>z i+c) ⁻¹' centeredHexagon w) c := by
      intro c; unfold translatedGoodSet eventIndicator; rw [card_filter]; push_cast
      apply sum_congr rfl; intro i hi; by_cases h:z i+c∈centeredHexagon w <;> simp [h,sub_neg_eq_add]
    simp_rw [hCount]
    exact integrable_finsetSum _ (fun i hi=>eventIndicator_integrable (hM i))
  have hUpper : (∫c:CirclePair,((translatedGoodSet G z w (-c)).card:ℝ))≤(1-ε)*(3*w^2/4)*(Fintype.card I:ℝ) := by
    have hm := integral_mono hI (integrable_const ((1-ε)*(3*w^2/4)*(Fintype.card I:ℝ))) (fun c=>((div_lt_iff₀ hN).mp (hn (-c))).le)
    simpa [Measure.real,measure_univ] using hm
  rw [translatedGoodSet_integral G z hw hw'] at hUpper
  have hg := mul_le_mul_of_nonneg_right ((le_div_iff₀ hN).mp hGood) hw0.le
  nlinarith [mul_pos hε (mul_pos hw0 hN)]

end PTZ.R564R566
