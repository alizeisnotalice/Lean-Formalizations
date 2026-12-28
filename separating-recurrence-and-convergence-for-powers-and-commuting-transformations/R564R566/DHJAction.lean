module
public import DensityHalesJewett.Corollaries
public import Mathlib

@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset MeasureTheory Set
namespace PTZ.R564R566

structure ProbabilityAction (G Ω : Type*) [AddCommGroup G] [MeasurableSpace Ω]
    (μ : Measure Ω) where
  shift : G→Ω→Ω
  shift_zero : ∀ x,shift 0 x=x
  shift_add : ∀ h k x,shift (h+k) x=shift h (shift k x)
  preserving : ∀ h,MeasurePreserving (shift h) μ μ

variable {G Ω : Type*} [AddCommGroup G] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {α : Type*} [Fintype α] [Nonempty α]

def actionRecEvent (V : ProbabilityAction G Ω μ) (A : Set Ω) (a : α→ℤ) (h : G) : Set Ω :=
  ⋂ i : α, V.shift (a i • h) ⁻¹' A

def actionRec (V : ProbabilityAction G Ω μ) (A : Set Ω) (a : α→ℤ) (h : G) : ℝ :=
  μ.real (actionRecEvent V A a h)

theorem actionRec_measurable (V : ProbabilityAction G Ω μ) {A : Set Ω} (hA:MeasurableSet A)
    (a : α→ℤ) (h : G) : MeasurableSet (actionRecEvent V A a h) := by
  exact MeasurableSet.iInter (fun i=>(V.preserving _).measurable hA)

theorem actionRec_nonneg (V : ProbabilityAction G Ω μ) (A : Set Ω) (a : α→ℤ) (h : G) :
    0≤actionRec V A a h := ENNReal.toReal_nonneg

theorem actionRec_le_one (V : ProbabilityAction G Ω μ) (A : Set Ω) (a : α→ℤ) (h : G) :
    actionRec V A a h≤1 := by
  unfold actionRec
  exact measureReal_le_one

def wordShift {M : ℕ} (a : α→ℤ) (H : Fin M→G) (w : Fin M→α) : G := ∑j,a (w j) • H j

def wordEvent {M : ℕ} (V : ProbabilityAction G Ω μ) (A : Set Ω) (a : α→ℤ) (H : Fin M→G)
    (w : Fin M→α) : Set Ω := V.shift (wordShift a H w) ⁻¹' A

def lineCodes (α : Type*) [Fintype α] (M : ℕ) : Finset (Fin M→Option α) :=
  Finset.univ.filter fun w=>∃ j,w j=none

def lineWord {M : ℕ} (w : Fin M→Option α) (x : α) : Fin M→α := fun j=>(w j).getD x

def lineWild {M : ℕ} (w : Fin M→Option α) : Finset (Fin M) := Finset.univ.filter fun j=>w j=none

def lineStep {M : ℕ} (H : Fin M→G) (w : Fin M→Option α) : G := ∑j∈lineWild w,H j

def lineFixed {M : ℕ} (a : α→ℤ) (H : Fin M→G) (w : Fin M→Option α) : G :=
  ∑j,(w j).elim 0 (fun c=>a c • H j)

theorem lineShift_decomp {M : ℕ} (a : α→ℤ) (H : Fin M→G) (w : Fin M→Option α) (x : α) :
    wordShift a H (lineWord w x)=a x • lineStep H w+lineFixed a H w := by
  classical
  rw [wordShift,lineStep,lineWild,lineFixed,smul_sum,Finset.sum_filter,←sum_add_distrib]
  apply sum_congr rfl; intro j hj
  cases h : w j <;> simp [lineWord,h]

def lineEvent {M : ℕ} (V : ProbabilityAction G Ω μ) (A : Set Ω) (a : α→ℤ) (H : Fin M→G)
    (w : Fin M→Option α) : Set Ω := ⋂ x : α,wordEvent V A a H (lineWord w x)

theorem lineEvent_eq {M : ℕ} (V : ProbabilityAction G Ω μ) (A : Set Ω) (a : α→ℤ) (H : Fin M→G)
    (w : Fin M→Option α) : lineEvent V A a H w =
      V.shift (lineFixed a H w) ⁻¹' actionRecEvent V A a (lineStep H w) := by
  ext x; simp only [lineEvent,wordEvent,mem_iInter,Set.mem_preimage,actionRecEvent]
  simp_rw [lineShift_decomp,V.shift_add]

theorem lineEvent_measure {M : ℕ} (V : ProbabilityAction G Ω μ) {A : Set Ω} (hA:MeasurableSet A)
    (a : α→ℤ) (H : Fin M→G) (w : Fin M→Option α) :
    μ.real (lineEvent V A a H w)=actionRec V A a (lineStep H w) := by
  rw [lineEvent_eq,(V.preserving _).measureReal_preimage (actionRec_measurable V hA a _).nullMeasurableSet]
  rfl

theorem lineCodes_card (α : Type*) [Fintype α] (M : ℕ) :
    (lineCodes α M).card≤(Fintype.card α+1)^M := by
  unfold lineCodes
  exact (card_filter_le _ _).trans_eq (by simp [Fintype.card_fun])

theorem lineWild_nonempty {M : ℕ} {w : Fin M→Option α} (hw:w∈lineCodes α M) : (lineWild w).Nonempty := by
  obtain ⟨j,hj⟩:=(mem_filter.mp hw).2
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩

def eventIndicator (A : Set Ω) (x : Ω) : ℝ := A.indicator (fun _=>1) x

theorem eventIndicator_nonneg (A : Set Ω) (x : Ω) : 0≤eventIndicator A x := by
  classical
  by_cases h : x∈A <;> simp [eventIndicator,h]

theorem eventIndicator_le_one (A : Set Ω) (x : Ω) : eventIndicator A x≤1 := by
  classical
  by_cases h : x∈A <;> simp [eventIndicator,h]

theorem eventIndicator_integrable {A : Set Ω} (hA:MeasurableSet A) : Integrable (eventIndicator A) μ := by
  exact (integrable_const (1:ℝ)).indicator hA

theorem eventIndicator_integral {A : Set Ω} (hA:MeasurableSet A) :
    (∫ x,eventIndicator A x ∂μ)=μ.real A := integral_indicator_one hA

end PTZ.R564R566
