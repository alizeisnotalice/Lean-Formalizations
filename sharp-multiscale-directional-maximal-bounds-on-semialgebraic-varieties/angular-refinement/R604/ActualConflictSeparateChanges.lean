module
public import R604.ActualConflictLemma81
public import R604.ActualConflictPriorityBudget

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
universe u

/-- Actual Lemma 8.1 for Borel marked columns with genuine finite
per-mark and pairwise height-order-change bounds. This includes
permanent sentinels, independently sampled continuous priorities,
exact maximal strings, the first conflict moment, and the second
moment with the actual new-string count within the old gap.
No geometric moment input is assumed. -/
theorem actual_conflict_lemma81_separate_changes (b:ℝ)(hb:0<b):
    ∃C:ℝ≥0∞,C≠⊤∧∀{Ω:Type u}[MeasurableSpace Ω]{r B L P:ℕ}
      (D:BorelHeightMarkFamily Ω B)(μ:Measure Ω)[IsProbabilityMeasure μ]
      (hr:0<r)
      (hOld:∀H:Finset (Fin r),∀x:H→Ω×ℝ,D.heightChangeBudget H x L P)
      (hFull:∀x:Fin r→Ω×ℝ,∀y:Fin r→Ω×ℝ,
        D.heightChangeBudget (Finset.univ:Finset (Fin r⊕Fin r)) (fun i=>fullMarkSample x y i.val) L P),
      let D':=D.priorityFamily
      let ρ:=μ.prod conflictUniformPriority
      let ν:=Measure.pi (fun _:Fin r=>ρ)
      let p:=fun (x:Fin r→Ω×ℝ) (c:MarkSegmentName (Fin r) L B)=>ρ (D'.conflictSet (Finset.univ:Finset (Fin r)) (fun i=>x i.val) c)
      (∫⁻x:Fin r→Ω×ℝ,∑c∈D'.segmentFamily (L:=L) (Finset.univ:Finset (Fin r)) (fun i=>x i.val),
        p x c^b∂ν)≤(conflictSegmentCountBound B P 1:ℝ≥0∞)*C*(r:ℝ≥0∞)^(2-b)∧
      (∫⁻z:(Fin r→Ω×ℝ)×(Fin r→Ω×ℝ),∑c∈D'.segmentFamily (L:=L) (Finset.univ:Finset (Fin r)) (fun i=>z.1 i.val),
        (D'.newSegmentCount z.1 z.2 c:ℝ≥0∞)*p z.1 c^b ∂ν.prod ν)≤
        (conflictSegmentCountBound B (3*P) 1:ℝ≥0∞)*(conflictSegmentCountBound B P 1:ℝ≥0∞)*C*(r:ℝ≥0∞)^(2-b):=by
  obtain ⟨C₁,hC₁,H₁⟩:=actual_finite_mark_conflict_moment_power.{0,u,0} b hb
  obtain ⟨C₂,hC₂,H₂⟩:=actual_finite_mark_second_moment_power.{u,0} b hb
  refine ⟨C₁+C₂,by finiteness,?_⟩
  intro Ω _ r B L P D μ _ hr hOld hFull
  dsimp only
  have h1:∀H:Finset (Fin r),∀x:H→Ω×ℝ,D.priorityFamily.ChangeBudget H x L P:=
    fun H x=>D.changeBudget_of_height H x (hOld H x)
  have h2:∀x y:Fin r→Ω×ℝ,
      D.priorityFamily.ChangeBudget (Finset.univ:Finset (Fin r⊕Fin r)) (fun i=>fullMarkSample x y i.val) L P:=
    fun x y=>D.changeBudget_of_height Finset.univ _ (hFull x y)
  constructor
  · apply (H₁ D.priorityFamily (μ.prod conflictUniformPriority) D.priorityFamily_exists
      D.priorityFamily_key conflictPriorityKey_lt_measurable conflictPriorityKey_eq_measurable
      (by simpa only [Fintype.card_fin] using Nat.succ_le_of_lt hr) h1).trans
    simp only [Fintype.card_fin]
    gcongr
    exact le_self_add
  · apply (H₂ D.priorityFamily (μ.prod conflictUniformPriority) D.priorityFamily_exists
      D.priorityFamily_key conflictPriorityKey_lt_measurable conflictPriorityKey_eq_measurable
      (D.priorityFamily_atomless μ) hr h1 h2).trans
    gcongr
    exact le_add_self

end
end R604
