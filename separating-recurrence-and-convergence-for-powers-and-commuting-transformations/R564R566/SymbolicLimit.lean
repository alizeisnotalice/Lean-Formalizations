module
public import Mathlib
@[expose] public section
noncomputable section
open scoped ENNReal BoundedContinuousFunction
open Set MeasureTheory Filter Topology TopologicalSpace

namespace PTZ.R564R566

/-- An actual sequence of compact-space invariant probability measures has an
invariant weak subsequential limit, simultaneously for any number of shifts. -/
theorem probability_invariant_subseq {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    (σ : I→X→X) (hσ : ∀ i,Continuous (σ i)) (μ : ℕ→ProbabilityMeasure X)
    (hInv : ∀ n i,(μ n).map (σ i)=μ n) :
    ∃ ν : ProbabilityMeasure X, ∃ φ : ℕ→ℕ,
      StrictMono φ ∧ Tendsto (μ∘φ) atTop (𝓝 ν) ∧
      (∀ i,MeasurePreserving (σ i) (ν : Measure X) ν) := by
  obtain ⟨ν,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq μ
  refine ⟨ν,φ,hφ,hlim,?_⟩
  intro i
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim (hσ i)
  simp_rw [Function.comp_apply,hInv] at hm
  have he : ν.map (σ i)=ν := tendsto_nhds_unique hm hlim
  exact ⟨(hσ i).measurable,congrArg ProbabilityMeasure.toMeasure he⟩

/-- Continuous tests of a weak limit retain a bound that holds from some stage on. -/
theorem probability_limit_bound {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : ℕ→ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hlim : Tendsto μ atTop (𝓝 ν)) (f : X→ᵇℝ) (c : ℝ)
    (h : ∀ᶠ n in atTop, c≤∫ x,f x ∂(μ n : Measure X)) :
    c≤∫ x,f x ∂(ν : Measure X) := by
  have hh := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hh h

theorem probability_limit_complex_bound {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : ℕ→ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hlim : Tendsto μ atTop (𝓝 ν)) (f : X→ᵇℂ) (c : ℂ) (ε : ℝ)
    (h : ∀ᶠ n in atTop, ‖(∫ x,f x ∂(μ n : Measure X))-c‖≤ε) :
    ‖(∫ x,f x ∂(ν : Measure X))-c‖≤ε := by
  have hh := ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ |>.mp hlim f
  have hm := (hh.sub (tendsto_const_nhds (x:=c))).norm
  exact le_of_tendsto hm h

/-- Literal bilateral symbolic Z² shifts, not periodic substitutes. -/
abbrev PlaneShiftSpace (K : Type*) := (ℤ×ℤ)→K

def planeShift {K : Type*} (h : ℤ×ℤ) (ω : PlaneShiftSpace K) : PlaneShiftSpace K :=
  fun z=>ω (z+h)

theorem planeShift_zero {K : Type*} (ω : PlaneShiftSpace K) : planeShift 0 ω=ω := by
  funext z; simp [planeShift]

theorem planeShift_add {K : Type*} (h k : ℤ×ℤ) (ω : PlaneShiftSpace K) :
    planeShift (h+k) ω=planeShift h (planeShift k ω) := by
  funext z; simp [planeShift,add_assoc]

theorem planeShift_continuous {K : Type*} [TopologicalSpace K] (h : ℤ×ℤ) :
    Continuous (planeShift (K:=K) h) := by
  apply continuous_pi
  intro z
  exact continuous_apply (z+h)

def planeShiftHomeomorph {K : Type*} [TopologicalSpace K] (h : ℤ×ℤ) :
    PlaneShiftSpace K ≃ₜ PlaneShiftSpace K where
  toFun := planeShift h
  invFun := planeShift (-h)
  left_inv ω := by rw [←planeShift_add,neg_add_cancel,planeShift_zero]
  right_inv ω := by rw [←planeShift_add,add_neg_cancel,planeShift_zero]
  continuous_toFun := planeShift_continuous h
  continuous_invFun := planeShift_continuous (-h)

def periodicConfiguration {K : Type*} {m : ℕ} (α : ZMod m×ZMod m→K)
    (x : ZMod m×ZMod m) : PlaneShiftSpace K :=
  fun z=>α (x+((z.1:ZMod m),(z.2:ZMod m)))

theorem periodicConfiguration_shift {K : Type*} {m : ℕ} (α : ZMod m×ZMod m→K)
    (x : ZMod m×ZMod m) (h : ℤ×ℤ) :
    planeShift h (periodicConfiguration α x)=periodicConfiguration α (x+((h.1:ZMod m),(h.2:ZMod m))) := by
  funext z
  unfold planeShift periodicConfiguration
  congr 1
  ext <;> simp <;> abel

end PTZ.R564R566
