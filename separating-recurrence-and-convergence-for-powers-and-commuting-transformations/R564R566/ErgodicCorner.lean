module
public import R564R566.InvariantRestriction
public import R564R566.BlockEventLimit
@[expose] public section
noncomputable section
open scoped ENNReal BoundedContinuousFunction
open MeasureTheory Set Filter
namespace PTZ.R564R566

def JointErgodic {K:Type*} [MeasurableSpace K] (ν:ProbabilityMeasure (PlaneShiftSpace K)) : Prop :=
  ∀ E:Set (PlaneShiftSpace K),MeasurableSet E→
    (∀ h:ℤ×ℤ,planeShift h ⁻¹' E=ᵐ[(ν:Measure (PlaneShiftSpace K))] E)→
    (ν:Measure (PlaneShiftSpace K)) E=0 ∨ (ν:Measure (PlaneShiftSpace K)) E=1

def cornerInvariantFamily (R:Set ℤ) : Set (ProbabilityMeasure EventSymbolSpace) :=
  {μ | (∀ h:ℤ×ℤ,MeasurePreserving (planeShift h) (μ:Measure EventSymbolSpace) μ) ∧
    ∀ n∈R,(μ:Measure EventSymbolSpace) (cornerEvent n)=0}

theorem cornerInvariantFamily_closed (R:Set ℤ) :
    IsClosed (cornerInvariantFamily R) := by
  have he : cornerInvariantFamily R =
      (⋂ h:ℤ×ℤ,{μ:ProbabilityMeasure EventSymbolSpace | μ.map (planeShift h)=μ}) ∩
      (⋂ n∈R,{μ:ProbabilityMeasure EventSymbolSpace | probe (cornerTestBCF n) μ=0}) := by
    ext μ
    simp only [cornerInvariantFamily,mem_setOf_eq,mem_inter_iff,mem_iInter]
    constructor <;> rintro ⟨hInv,hZero⟩
    · refine ⟨?_,?_⟩
      · intro h
        apply Subtype.ext
        exact (hInv h).map_eq
      · intro n hn
        change (∫ω,cornerTest n ω ∂(μ:Measure EventSymbolSpace))=0
        rw [cornerTest_integral_eq_measure,measureReal_eq_zero_iff]; exact hZero n hn
    · refine ⟨?_,?_⟩
      · intro h
        exact ⟨(planeShift_continuous h).measurable,congrArg ProbabilityMeasure.toMeasure (hInv h)⟩
      · intro n hn
        have hh := hZero n hn
        change (∫ω,cornerTest n ω ∂(μ:Measure EventSymbolSpace))=0 at hh
        rw [cornerTest_integral_eq_measure,measureReal_eq_zero_iff] at hh
        exact hh
  rw [he]
  apply IsClosed.inter
  · apply isClosed_iInter
    intro h
    exact isClosed_eq (ProbabilityMeasure.continuous_map (planeShift_continuous h)) continuous_id
  · apply isClosed_iInter
    intro n
    apply isClosed_iInter
    intro hn
    exact isClosed_eq (probe_continuous (cornerTestBCF n)) continuous_const

theorem cornerInvariantFamily_restrict (R:Set ℤ) {μ:ProbabilityMeasure EventSymbolSpace}
    (hμ:μ∈cornerInvariantFamily R) {A:Set EventSymbolSpace} (hA:MeasurableSet A)
    (hn:(μ:Measure EventSymbolSpace) A≠0)
    (hInv:∀ h:ℤ×ℤ,planeShift h ⁻¹' A=ᵐ[(μ:Measure EventSymbolSpace)] A) :
    probRestrict μ A hn∈cornerInvariantFamily R := by
  exact ⟨fun h=>probRestrict_map μ A hn hA _ (hμ.1 h) (hInv h),
    fun n hn'=>probRestrict_null μ A _ hn (hμ.2 n hn')⟩

theorem origin_probe (μ:ProbabilityMeasure EventSymbolSpace) :
    probe (cornerTestBCF 0) μ=(μ:Measure EventSymbolSpace).real originEvent := by
  change (∫ ω,cornerTest 0 ω ∂(μ:Measure EventSymbolSpace))=_
  rw [cornerTest_integral_eq_measure,←originEvent_eq]

/-- The same actual forbidden corner events have zero probability in a jointly
ergodic shift system whose origin mass is no smaller than the supplied law. -/
theorem ergodic_corner_receiver (R:Set ℤ) (ν:ProbabilityMeasure EventSymbolSpace)
    (hInv:∀ h:ℤ×ℤ,MeasurePreserving (planeShift h) (ν:Measure EventSymbolSpace) ν)
    (hZero:∀n∈R,(ν:Measure EventSymbolSpace) (cornerEvent n)=0) :
    ∃ μ:ProbabilityMeasure EventSymbolSpace,
      (∀ h:ℤ×ℤ,MeasurePreserving (planeShift h) (μ:Measure EventSymbolSpace) μ) ∧
      JointErgodic μ ∧ (ν:Measure EventSymbolSpace).real originEvent≤(μ:Measure EventSymbolSpace).real originEvent ∧
      ∀n∈R,(μ:Measure EventSymbolSpace) (cornerEvent n)=0 := by
  let S := cornerInvariantFamily R
  have hS : IsClosed S := cornerInvariantFamily_closed R
  have hν : ν∈S := ⟨hInv,hZero⟩
  let f := cornerTestBCF 0
  obtain ⟨z,hz,hMax⟩ := hS.isCompact.exists_isMaxOn ⟨ν,hν⟩ (probe_continuous f).continuousOn
  let T := probMaximizers S f (probe f z)
  obtain ⟨μ,hμ,hExt⟩ := probFace_extreme hS (probMaximizers_closed hS f _) ⟨z,hz,rfl⟩
     (probMaximizers_face fun y hy=>hMax hy)
  have hμS : μ∈S := hμ.1
  refine ⟨μ,hμS.1,?_,?_,hμS.2⟩
  · intro A hA hInvA
    by_contra! hn
    obtain ⟨hn',ht,ht1,hm⟩ := probRestrict_mixture μ A hA hn.1 hn.2
    have hν' := cornerInvariantFamily_restrict R hμS hA hn.1 hInvA
    have hInvAc : ∀h:ℤ×ℤ,planeShift h ⁻¹' Aᶜ=ᵐ[(μ:Measure EventSymbolSpace)] Aᶜ := by
      intro h
      filter_upwards [hInvA h] with x hx
      change (planeShift h x∉A) ↔ (x∉A)
      exact not_congr hx
    have hη' := cornerInvariantFamily_restrict R hμS hA.compl hn' hInvAc
    have he:= (hExt _ hν' _ hη' _ ht ht1 hm).1
    have hFull:=probRestrict_full μ A hn.1 hA
    rw [he] at hFull
    exact hn.2 hFull
  · rw [←origin_probe,←origin_probe]
    have h := hMax hν
    have he : probe f μ=probe f z := hμ.2
    simpa [f, he] using h

end PTZ.R564R566
