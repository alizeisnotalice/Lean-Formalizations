module

public import Gap.Angular.MarkovPartitionPairings

open MeasureTheory Filter InnerProductSpace Set
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public section

namespace YauGap

open Selection

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem partitionArrayLp_compLp {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {f : X → ι} (hf : Measurable f) (a : ι → ℝ)
    {g : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L g) (h0 : g 0 = 0) :
    hL.compLp h0 (partitionArrayLp (μ := μ) hf a) = partitionArrayLp hf (g ∘ a) := by
  apply Lp.ext
  filter_upwards [hL.coeFn_compLp h0 (partitionArrayLp (μ := μ) hf a),
    partitionArrayLp_ae (μ := μ) hf a,partitionArrayLp_ae (μ := μ) hf (g ∘ a)] with x h₁ h₂ h₃
  rw [h₁,h₃,Function.comp_apply,h₂]
  rfl

/-- The bound for a true Markov pairing extends from its finite partition
tables to the entire physical L² space. The dyadic maps act by Lipschitz
composition, with the same finite-list-independent constant after closure. -/
theorem lp_amplitudeMask_markov_error (P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hPos : ∀ q : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ q x) → ∀ᵐ x ∂μ, 0 ≤ P q x)
    (hSym : P.IsSymmetric) (hOne : P (lpOne μ) = lpOne μ)
    {χ : ℝ → ℝ} {L : NNReal} (hχ : ContDiff ℝ ∞ χ) (hL : LipschitzWith L χ)
    (hsupp : ∀ u, 2 < |u| → χ u = 0) {j : ℕ} (hj : 0 < j) (S : Finset ℤ)
    (a : Lp ℝ 2 μ) :
    ∃ z : ℤ → Lp ℝ 2 μ, ∃ aS : Lp ℝ 2 μ,
      (∀ l, z l =ᵐ[μ] fun x ↦ amplitudeMask χ j l (a x)) ∧
      (aS =ᵐ[μ] fun x ↦ amplitudeMaskAggregate χ j S (a x)) ∧
      |(∑ l ∈ S, ⟪z l,P (z l)⟫_ℝ) - ⟪aS,P a⟫_ℝ| ≤
        (80 * (L : ℝ)^2 / (j * (Real.log 2)^2)) * ‖a‖^2 := by
  classical
  choose Lz hz using fun l ↦ amplitudeMask_lipschitz hχ hsupp hj l
  obtain ⟨LS,hS⟩ := amplitudeMaskAggregate_lipschitz hχ hsupp hj S
  let I := Lp ℝ 2 μ
  let z (l : ℤ) : I → I := (hz l).compLp (amplitudeMask_zero χ j l)
  let aS : I → I := hS.compLp (amplitudeMaskAggregate_zero χ j S)
  let C := (80 * (L : ℝ)^2 / (j * (Real.log 2)^2))
  refine ⟨fun l ↦ z l a,aS a,fun l ↦ (hz l).coeFn_compLp _ _,hS.coeFn_compLp _ _,?_⟩
  change |(∑ l ∈ S, ⟪z l a,P (z l a)⟫_ℝ) - ⟪aS a,P a⟫_ℝ| ≤ C*‖a‖^2
  let E : Set I := {u | |(∑ l ∈ S, ⟪z l u,P (z l u)⟫_ℝ)-⟪aS u,P u⟫_ℝ| ≤ C*‖u‖^2}
  change a ∈ E
  have hzC (l : ℤ) : Continuous (z l) := (hz l).continuous_compLp _
  have haC : Continuous aS := hS.continuous_compLp _
  have hEC : IsClosed E :=
    isClosed_le (((continuous_finsetSum _ (fun l _ ↦ (hzC l).inner (P.continuous.comp (hzC l)))).sub
      (haC.inner P.continuous)).abs) ((continuous_norm.pow 2).const_mul C)
  refine (Lp.simpleFunc.denseRange (E := ℝ) (p := 2) (μ := μ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).induction_on a hEC ?_
  intro q
  let e := Lp.simpleFunc.toSimpleFunc q
  let d (x : X) : e.range := ⟨e x, e.mem_range_self x⟩
  have hd : Measurable d := (Lp.simpleFunc.measurable q).subtype_mk
  let val (i : e.range) := (i : ℝ)
  have hRep : partitionArrayLp (μ := μ) hd val = (q : I) := by
    apply Lp.ext
    exact (partitionArrayLp_ae (μ := μ) hd val).trans (Lp.simpleFunc.toSimpleFunc_eq_toFun q)
  have hZ (l : ℤ) : z l (q : I) = partitionArrayLp (μ := μ) hd (amplitudeMask χ j l ∘ val) := by
    rw [← hRep]
    exact partitionArrayLp_compLp hd val (hz l) _
  have hA : aS (q : I) = partitionArrayLp (μ := μ) hd (amplitudeMaskAggregate χ j S ∘ val) := by
    rw [← hRep]
    exact partitionArrayLp_compLp hd val hS _
  have hi := lp_amplitude_mask_partition_pair_error hd P hPos hSym hOne val hL hsupp hj S
  dsimp only at hi
  change |(∑ l ∈ S, ⟪z l (q : I),P (z l (q : I))⟫_ℝ)-⟪aS (q : I),P (q : I)⟫_ℝ| ≤ C*‖(q : I)‖^2
  simp only [hZ,hA]
  rw [← hRep]
  exact hi

end YauGap
