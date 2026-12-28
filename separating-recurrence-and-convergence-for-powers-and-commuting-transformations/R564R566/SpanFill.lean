module
public import R564R566.MultiplierCorrelation
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset MeasureTheory
namespace PTZ.R564R566

variable {Ω β:Type*} [MeasurableSpace Ω] [Fintype β] {μ:Measure Ω} [IsProbabilityMeasure μ]

def withZeroPosition (a:β→ℤ) : Option β→ℤ := fun i=>i.elim 0 a

def withTest (f:β→Ω→ℂ) (g:Ω→ℂ) : Option β→Ω→ℂ := fun i=>i.elim g f

def spanIndex (a:β→ℤ) (d:ℤ) (k:ℕ) (ha:∀i:Option β,d≤withZeroPosition a i ∧ withZeroPosition a i≤d+(k:ℤ)) :
    Option β→Fin (k+1) := fun i=>⟨(withZeroPosition a i-d).toNat,by have h:=ha i; omega⟩

theorem spanIndex_value (a:β→ℤ) (d:ℤ) (k:ℕ) (ha:∀i:Option β,d≤withZeroPosition a i ∧ withZeroPosition a i≤d+(k:ℤ))
    (i:Option β) : ((spanIndex a d k ha i).val:ℤ)+d=withZeroPosition a i := by
  have h:=ha i
  change (((withZeroPosition a i-d).toNat:ℕ):ℤ)+d=withZeroPosition a i
  rw [Int.toNat_of_nonneg (by omega)]
  omega

def filledInputs (a:β→ℤ) (d:ℤ) (k:ℕ) (ha:∀i:Option β,d≤withZeroPosition a i ∧ withZeroPosition a i≤d+(k:ℤ))
    (f:β→Ω→ℂ) (g:Ω→ℂ) (j:Fin (k+1)) (x:Ω) : ℂ :=
  ∏i∈(univ : Finset (Option β)).filter (fun i=>spanIndex a d k ha i=j),withTest f g i x

theorem filledInputs_measurable (a:β→ℤ) (d:ℤ) (k:ℕ) (ha:∀i:Option β,d≤withZeroPosition a i ∧ withZeroPosition a i≤d+(k:ℤ))
    (f:β→Ω→ℂ) (g:Ω→ℂ) (hf:∀i,Measurable (f i)) (hg:Measurable g) (j:Fin (k+1)) :
    Measurable (filledInputs a d k ha f g j) := by
  unfold filledInputs
  exact Finset.measurable_prod _ (fun i hi=>by cases i with | none=>exact hg | some i=>exact hf i)

theorem filledInputs_norm (a:β→ℤ) (d:ℤ) (k:ℕ) (ha:∀i:Option β,d≤withZeroPosition a i ∧ withZeroPosition a i≤d+(k:ℤ))
    (f:β→Ω→ℂ) (g:Ω→ℂ) (hf:∀i x,‖f i x‖≤1) (hg:∀x,‖g x‖≤1) (j:Fin (k+1)) (x:Ω) :
    ‖filledInputs a d k ha f g j x‖≤1 := by
  rw [filledInputs,norm_prod]
  apply Finset.prod_le_one₀ (fun i hi=>norm_nonneg _)
  intro i hi; cases i <;> simp only [withTest,Option.elim_none,Option.elim_some]
  · exact hg _
  · exact hf _ _

theorem filled_powerPoint (V:ProbabilityAction ℤ Ω μ) (a:β→ℤ) (d:ℤ) (k:ℕ)
    (ha:∀i:Option β,d≤withZeroPosition a i ∧ withZeroPosition a i≤d+(k:ℤ))
    (f:β→Ω→ℂ) (g:Ω→ℂ) (n:ℤ) (x:Ω) :
    powerPoint V (fun j:Fin (k+1)=>(j.val:ℤ)) (filledInputs a d k ha f g) n (V.shift (d*n) x) =
      g x * powerPoint V a f n x := by
  classical
  unfold powerPoint filledInputs
  simp_rw [←V.shift_add,←add_mul]
  calc
    _ = ∏j:Fin (k+1),∏i∈(univ : Finset (Option β)).filter (fun i=>spanIndex a d k ha i=j),
          withTest f g i (V.shift (withZeroPosition a i*n) x) := by
      apply prod_congr rfl; intro j hj
      apply prod_congr rfl; intro i hi
      have he := (mem_filter.mp hi).2
      have hpos := spanIndex_value a d k ha i
      rw [he] at hpos
      rw [hpos]
    _ = ∏i:Option β,withTest f g i (V.shift (withZeroPosition a i*n) x) := Finset.prod_fiberwise _ _ _
    _ = _ := by simp [Fintype.prod_option,withTest,withZeroPosition,V.shift_zero]

theorem filled_scalar_correlation (V:ProbabilityAction ℤ Ω μ) (a:β→ℤ) (d:ℤ) (k:ℕ)
    (ha:∀i:Option β,d≤withZeroPosition a i ∧ withZeroPosition a i≤d+(k:ℤ))
    (f:β→Ω→ℂ) (g:Ω→ℂ) (n:ℤ) :
    powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) (filledInputs a d k ha f g) n =
      ∫ x,g x*powerPoint V a f n x ∂μ := by
  unfold powerCorrelation
  rw [←action_integral_shift V (d*n)]
  simp only [filled_powerPoint]

end PTZ.R564R566
