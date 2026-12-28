module
public import R564R566.ConvergenceDigits
@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators ENNReal Topology
namespace PTZ.R564R566

universe convU

def ExtractionValid (k:ℕ) (C:ℝ) (M₀:ℕ) : Prop :=
    ∀ M≥M₀,
      ∀ {Y:Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] (yVal:Y→ℤ),
      (Fintype.card Y:ℝ) ≤ (M:ℝ)^extractionExponent k →
      ∀ (π:Y×Fin (extractionK k M)→ℝ),
        (∀i,0 ≤ π i) → (∑i,π i=1) →
        (∀s,∑y,π (y,s) ≤ 1/(M:ℝ)) →
        ∃ B:Finset (Y×Fin (extractionK k M)),B.Nonempty ∧
          (∀i∈B,π i≠0) ∧ (∀i∈B,∀j∈B,i.2=j.2 → i=j) ∧
          |(B.card:ℝ)/extractionL k M-1| ≤ C*(M:ℝ)^(-extractionExponent k) ∧
          (∀ {Ω:Type convU} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
            (V:ProbabilityAction ℤ Ω μ) (P z:ℤ) (f:Fin (k+1)→Ω→ℂ)
            (hf:∀i,Measurable (f i)) (hb:∀i x,‖f i x‖ ≤ 1),
            ‖(∑i,(uniformSetWeight B i:ℂ)*powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) f
               (z+yVal i.1+P*(i.2.val+1:ℕ)))-
              (∑i,(π i:ℂ)*powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) f
               (z+yVal i.1+P*(i.2.val+1:ℕ)))‖ ≤ 2*C*(M:ℝ)^(-extractionExponent k)) ∧
          (∀ {Ω:Type convU} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
            (V:ProbabilityAction ℤ Ω μ) (P z:ℤ) {α:Type} [Fintype α]
            (a:α→ℤ) (d:ℤ) (ha:∀i:Option α,d ≤ withZeroPosition a i ∧ withZeroPosition a i ≤ d+(k:ℤ))
            (f:α→Ω→ℂ) (hf:∀i,Measurable (f i)) (hb:∀i x,‖f i x‖ ≤ 1),
            lpNorm (fun x=>weightedPowerAverage (uniformSetWeight B)
                 (fun i=>z+yVal i.1+P*(i.2.val+1:ℕ)) V a f x-
               weightedPowerAverage π (fun i=>z+yVal i.1+P*(i.2.val+1:ℕ)) V a f x) 2 μ
                 ≤ Real.sqrt (4*C)*(M:ℝ)^(-extractionExponent k/2))

theorem extraction_valid_exists (k:ℕ) (hk:2 ≤ k) :
    ∃ C:ℝ,0 < C ∧ ∃ M₀:ℕ,ExtractionValid.{convU} k C M₀ :=
  lemma_equal_weight_extraction k hk

structure ExtractionChoice (k:ℕ) where
  C : ℝ
  C_pos : 0 < C
  M₀ : ℕ
  valid : ExtractionValid.{convU} k C M₀

def extractionChoice (k:ℕ) (hk:2 ≤ k) : ExtractionChoice.{convU} k := by
  classical
  let h := extraction_valid_exists.{convU} k hk
  exact ⟨Classical.choose h,(Classical.choose_spec h).1,
    Classical.choose (Classical.choose_spec h).2,Classical.choose_spec (Classical.choose_spec h).2⟩

end PTZ.R564R566
