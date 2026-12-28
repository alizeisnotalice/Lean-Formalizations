module
public import R564R566.DHJAction
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset MeasureTheory Set
namespace PTZ.R564R566

variable {G Ω : Type*} [AddCommGroup G] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {α : Type*} [Fintype α] [Nonempty α]

def goodWords {M : ℕ} (V : ProbabilityAction G Ω μ) (A : Set Ω) (a : α→ℤ) (H : Fin M→G)
    (x : Ω) : Finset (Fin M→α) := by
  classical
  exact Finset.univ.filter fun w=>x∈wordEvent V A a H w

theorem goodWords_count {M : ℕ} (V : ProbabilityAction G Ω μ) (A : Set Ω) (a : α→ℤ) (H : Fin M→G) (x : Ω) :
    ((goodWords V A a H x).card:ℝ)=∑ w,eventIndicator (wordEvent V A a H w) x := by
  classical
  unfold goodWords eventIndicator
  rw [card_filter]
  push_cast
  apply sum_congr rfl; intro w hw
  by_cases h : x∈wordEvent V A a H w <;> simp [h]

theorem goodWords_le {M : ℕ} (V : ProbabilityAction G Ω μ) (A : Set Ω) (a : α→ℤ) (H : Fin M→G) (x : Ω) :
    (goodWords V A a H x).card≤Fintype.card (Fin M→α) := by
  exact Finset.card_le_univ _

theorem density_line_pointwise {M : ℕ} (δ : ℝ) (hδ : 0<δ)
    (hDHJ : ∀ A' : Finset (Fin M→α), δ/2≤(A'.card:ℝ)/Fintype.card (Fin M→α) →
      ∃ L : Combinatorics.Line α (Fin M),∀ a,L a∈A')
    (V : ProbabilityAction G Ω μ) (A : Set Ω) (a : α→ℤ) (H : Fin M→G) (x : Ω) :
    (∑ w,eventIndicator (wordEvent V A a H w) x) ≤
      ((Fintype.card (Fin M→α):ℝ)*(δ/2)) + (Fintype.card (Fin M→α):ℝ)*
        ∑ l∈lineCodes α M,eventIndicator (lineEvent V A a H l) x := by
  classical
  let C : ℝ := Fintype.card (Fin M→α)
  have hC : 0<C := by dsimp [C]; exact_mod_cast (Fintype.card_pos (α:=Fin M→α))
  rw [←goodWords_count]
  change ((goodWords V A a H x).card:ℝ) ≤ C*(δ/2)+C*_
  have hnon : 0≤∑l∈lineCodes α M,eventIndicator (lineEvent V A a H l) x :=
    sum_nonneg (fun l hl=>eventIndicator_nonneg _ _)
  by_cases h : δ/2≤((goodWords V A a H x).card:ℝ)/C
  · obtain ⟨L,hL⟩:=hDHJ _ h
    have hl : L.idxFun∈lineCodes α M := mem_filter.mpr ⟨mem_univ _,L.proper⟩
    have he : x∈lineEvent V A a H L.idxFun := by
      rw [lineEvent,mem_iInter]
      intro v
      have hv := hL v
      rw [goodWords] at hv
      have hv' := (mem_filter.mp hv).2
      exact hv'
    have h1 : 1≤∑l∈lineCodes α M,eventIndicator (lineEvent V A a H l) x := by
      have h1 := single_le_sum (f:=fun l=>eventIndicator (lineEvent V A a H l) x)
        (fun l hl=>eventIndicator_nonneg _ _) hl
      simpa [eventIndicator,he] using h1
    have hh : ((goodWords V A a H x).card:ℝ)≤C := by dsimp [C]; exact_mod_cast goodWords_le V A a H x
    have hmul := mul_le_mul_of_nonneg_left h1 hC.le
    nlinarith
  · have hh := (div_lt_iff₀ hC).mp (lt_of_not_ge h)
    have hmul := mul_nonneg hC.le hnon
    linarith

theorem density_line_sum {M : ℕ} (δ : ℝ) (hδ : 0<δ)
    (hDHJ : ∀ A' : Finset (Fin M→α), δ/2≤(A'.card:ℝ)/Fintype.card (Fin M→α) →
      ∃ L : Combinatorics.Line α (Fin M),∀ a,L a∈A')
    (V : ProbabilityAction G Ω μ) {A : Set Ω} (hA:MeasurableSet A) (hAM:δ≤μ.real A)
    (a : α→ℤ) (H : Fin M→G) :
    δ/2≤∑l∈lineCodes α M,actionRec V A a (lineStep H l) := by
  classical
  let C : ℝ := Fintype.card (Fin M→α)
  have hC : 0<C := by dsimp [C]; exact_mod_cast (Fintype.card_pos (α:=Fin M→α))
  have hW : ∀ w : Fin M→α,MeasurableSet (wordEvent V A a H w) := fun w=>(V.preserving _).measurable hA
  have hL : ∀ l : Fin M→Option α,MeasurableSet (lineEvent V A a H l) := fun l=>MeasurableSet.iInter (fun a=>hW _)
  have hWi : ∀ w : Fin M→α,Integrable (eventIndicator (wordEvent V A a H w)) μ := fun w=>eventIndicator_integrable (hW w)
  have hLi : ∀ l : Fin M→Option α,Integrable (eventIndicator (lineEvent V A a H l)) μ := fun l=>eventIndicator_integrable (hL l)
  have hsumW : Integrable (fun x=>∑ w,eventIndicator (wordEvent V A a H w) x) μ := integrable_finsetSum _ (fun w hw=>hWi w)
  have hsumL : Integrable (fun x=>∑ l∈lineCodes α M,eventIndicator (lineEvent V A a H l) x) μ := integrable_finsetSum _ (fun l hl=>hLi l)
  have hInt := integral_mono hsumW ((integrable_const (C*(δ/2))).add (hsumL.const_mul C)) (density_line_pointwise δ hδ hDHJ V A a H)
  change (∫ x, ∑ w,eventIndicator (wordEvent V A a H w) x ∂μ) ≤ (∫ x,C*(δ/2)+C*(∑l∈lineCodes α M,eventIndicator (lineEvent V A a H l) x) ∂μ) at hInt
  rw [integral_finsetSum _ (fun w hw=>hWi w),integral_add (integrable_const _) (hsumL.const_mul C),
    integral_const,integral_const_mul,integral_finsetSum _ (fun l hl=>hLi l)] at hInt
  simp_rw [eventIndicator_integral (hW _),eventIndicator_integral (hL _),lineEvent_measure V hA] at hInt
  have he : ∀ w : Fin M→α, μ.real (wordEvent V A a H w) = μ.real A := fun w =>(V.preserving _).measureReal_preimage hA.nullMeasurableSet
  simp_rw [he] at hInt
  rw [sum_const,card_univ,nsmul_eq_mul] at hInt
  have hμ : μ.real univ=1 := by simp [Measure.real,measure_univ]
  rw [hμ,one_smul] at hInt
  have hc : C*δ≤C*μ.real A := mul_le_mul_of_nonneg_left hAM hC.le
  change C*μ.real A≤C*(δ/2)+C*(∑l∈lineCodes α M,actionRec V A a (lineStep H l)) at hInt
  apply (mul_le_mul_iff_of_pos_left hC).mp
  linarith

theorem density_HJ_uniform_action (δ : ℝ) (hδ:0<δ) (α : Type*) [Fintype α] [Nonempty α] :
    ∃ M : ℕ,0<M ∧ ∀ {G Ω : Type*} [AddCommGroup G] [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (V : ProbabilityAction G Ω μ) (A : Set Ω),
      MeasurableSet A → δ≤μ.real A → ∀ (a : α→ℤ) (H : Fin M→G),
      δ/2≤∑l∈lineCodes α M,actionRec V A a (lineStep H l) := by
  obtain ⟨N,hN⟩:=DensityHalesJewett.densityHalesJewett_finset α (δ/2) (by positivity)
  refine ⟨N+1,by omega,?_⟩
  intro G Ω _ _ μ _ V A hA hAM a H
  exact density_line_sum δ hδ (hN _ (by omega)) V hA hAM a H

end PTZ.R564R566
