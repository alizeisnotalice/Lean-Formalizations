module
public import R587.PublicPaperVocabulary
public import R587.ActualCodingConditional
public import Mathlib.MeasureTheory.Measure.Sum
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open MeasureTheory Set Filter
open scoped ENNReal Topology

-- R587.PaperGenerator.<anonymous>:instance (n:ℕ):MeasurableSpace (CodingSkeleton n):=⊤ is defined in the literal public mathematical vocabulary.

-- R587.PaperGenerator.<anonymous>:instance (n:ℕ):MeasurableSingletonClass (CodingSkeleton n):=⟨fun _=>trivial⟩ is defined in the literal public mathematical vocabulary.

-- R587.PaperGenerator.CodingSample is defined in the literal public mathematical vocabulary.

-- R587.PaperGenerator.<anonymous>:instance (n:ℕ):MeasurableSpace (CodingSample n):=⊤ is defined in the literal public mathematical vocabulary.

-- R587.PaperGenerator.<anonymous>:instance (n:ℕ):MeasurableSingletonClass (CodingSample n):=⟨fun _=>trivial⟩ is defined in the literal public mathematical vocabulary.

/-- The actual law: first sample the arbitrary skeleton, then the
conditionally independent genuine gap random variables. -/
def codingMixture {n k:ℕ}(D:SmallRadialProjection k)(wLaw:PMF (CodingSkeleton n)):
    Measure (CodingSample n):=
  Measure.sum (fun s=>wLaw s • Measure.map (fun g=>CodingSample.mk s g)
    (gapProduct D s.d s.letters))

theorem codingMixture_apply {n k:ℕ}(D:SmallRadialProjection k)(wLaw:PMF (CodingSkeleton n))
    (A:Set (CodingSample n)):
    codingMixture D wLaw A =
      ∑' s, wLaw s * (gapProduct D s.d s.letters) {g|CodingSample.mk s g∈A}:=by
  unfold codingMixture
  rw [Measure.sum_apply _ (show MeasurableSet A from trivial)]
  congr 1
  funext s
  rw [Measure.smul_apply,Measure.map_apply (measurable_of_countable _) (show MeasurableSet A from trivial)]
  rfl

instance codingMixture_probability {n k:ℕ}(D:SmallRadialProjection k)(wLaw:PMF (CodingSkeleton n)):
    IsProbabilityMeasure (codingMixture D wLaw):=by
  constructor
  rw [codingMixture_apply]
  simpa using wLaw.tsum_coe

/-- The conditional tail bound is integrated over the original
arbitrary skeleton law, not a uniform or independent skeleton. -/
theorem codingMixture_bad_bound {n k:ℕ}(D:SmallRadialProjection k)(wLaw:PMF (CodingSkeleton n))
    {η:ℝ}(hη:0<η)(A:Set (CodingSample n))(B:Set (CodingSkeleton n))
    (hB:wLaw.toMeasure.real B≤η/2)
    (hgood:∀s∉B,(gapProduct D s.d s.letters).real {g|CodingSample.mk s g∈A}≤η/2):
    (codingMixture D wLaw).real A≤η:=by
  have hB':wLaw.toMeasure B≤ENNReal.ofReal (η/2):= by
    rw [←ofReal_measureReal (μ:=wLaw.toMeasure) (s:=B) (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hB
  have hgood':∀s∉B,(gapProduct D s.d s.letters) {g|CodingSample.mk s g∈A}≤ENNReal.ofReal (η/2):=by
    intro s hs
    rw [←ofReal_measureReal (μ:=gapProduct D s.d s.letters) (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hgood s hs)
  have H:codingMixture D wLaw A≤wLaw.toMeasure B+ENNReal.ofReal (η/2):=by
    rw [codingMixture_apply,wLaw.toMeasure_apply_eq_tsum]
    calc
      _≤∑' s, (B.indicator (fun q=>wLaw q) s+wLaw s*ENNReal.ofReal (η/2)):=by
        apply ENNReal.tsum_le_tsum
        intro s
        by_cases hs:s∈B
        · rw [indicator_of_mem hs]
          have hm:(gapProduct D s.d s.letters) {g|CodingSample.mk s g∈A}≤1:=by
            rw [←measure_univ (μ:=gapProduct D s.d s.letters)]
            exact measure_mono (subset_univ _)
          calc
            _≤wLaw s*1:=by gcongr
            _=wLaw s:=mul_one _
            _≤_:=le_self_add
        · rw [indicator_of_notMem hs,zero_add]
          gcongr
          exact hgood' s hs
      _=_:=by rw [ENNReal.tsum_add,ENNReal.tsum_mul_right,wLaw.tsum_coe,one_mul]
  have ht:wLaw.toMeasure B+ENNReal.ofReal (η/2)≤ENNReal.ofReal η:=by
    calc
      _≤ENNReal.ofReal (η/2)+ENNReal.ofReal (η/2):=add_le_add hB' le_rfl
      _=ENNReal.ofReal η:=by rw [←ENNReal.ofReal_add (by positivity) (by positivity),show η/2+η/2=η by ring]
  have hh:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (H.trans ht)
  change ((codingMixture D wLaw) A).toReal≤η
  simpa only [ENNReal.toReal_ofReal hη.le] using hh

/-- Every sampled skeleton satisfies the inverse-gap rule almost surely
under the actual mixture. -/
theorem codingMixture_valid_ae {n k:ℕ}(D:SmallRadialProjection k)(wLaw:PMF (CodingSkeleton n)):
    ∀ᵐ z ∂codingMixture D wLaw,skeletonValid z.skeleton.d z.skeleton.letters z.gaps:=by
  rw [ae_iff,codingMixture_apply]
  have hAll:∀s:CodingSkeleton n,
      (gapProduct D s.d s.letters) {g|¬skeletonValid s.d s.letters g}=0:=
    fun s=>ae_iff.mp (gapProduct_valid_ae D s.d s.letters)
  change (∑' s, wLaw s * (gapProduct D s.d s.letters) {g|¬skeletonValid s.d s.letters g})=0
  simp only [hAll,mul_zero,tsum_zero]

end PaperGenerator
end R587
