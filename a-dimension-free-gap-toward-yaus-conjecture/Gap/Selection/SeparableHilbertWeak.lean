module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.InnerProductSpace.Continuous

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace Metric TopologicalSpace
open scoped Topology InnerProductSpace ENNReal

namespace YauGap.Selection

theorem lp_two_secondCountable_of_compactSupport {X E : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] {μ : Measure X} [IsFiniteMeasure μ]
    {K : Set X} (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) :
    SecondCountableTopology (Lp E 2 μ) := by
  let μK : Measure K := μ.comap Subtype.val
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hm : MeasurePreserving (Subtype.val : K → X) μK μ := by
    refine ⟨measurable_subtypeVal,?_⟩
    exact (map_comap_subtypeVal hK.measurableSet μ).trans (Measure.restrict_eq_self_of_ae_mem hμ)
  let T : C(K,E) →L[ℝ] Lp E 2 μK := ContinuousMap.toLp 2 μK ℝ
  have hTd : DenseRange T := ContinuousMap.toLp_denseRange (𝕜 := ℝ) (E := E) (p := 2) μK (by norm_num)
  letI : SeparableSpace (Lp E 2 μK) := hTd.separableSpace T.continuous
  have hI : Isometry (Lp.compMeasurePreserving (E := E) (p := 2) Subtype.val hm) :=
    Lp.isometry_compMeasurePreserving hm
  exact hI.isEmbedding.secondCountableTopology

theorem measurable_of_dist_all {X H : Type*} [MeasurableSpace X] [MetricSpace H]
    [SecondCountableTopology H] [Nonempty H] [MeasurableSpace H] [BorelSpace H]
    {F : X → H} (hd : ∀ y, Measurable (fun x => dist (F x) y)) : Measurable F := by
  classical
  apply measurable_of_isOpen
  intro U hU
  let a := denseSeq H
  have hA := denseRange_denseSeq H
  let B (i : ℕ) (q : ℚ) := if ball (a i) (q : ℝ) ⊆ U then ball (a i) (q : ℝ) else ∅
  have hUnion : U = ⋃ i : ℕ, ⋃ q : ℚ, B i q := by
    ext y
    constructor
    · intro hy
      obtain ⟨ε,hε,hBall⟩ := isOpen_iff.mp hU y hy
      have hyT : y ∈ closure (range a) := hA y
      obtain ⟨z,hza,hzy⟩ := Metric.mem_closure_iff.mp hyT (ε/4) (by positivity)
      obtain ⟨i,rfl⟩ := hza
      obtain ⟨q,hsmall,hlarge⟩ := exists_rat_btwn (show dist y (a i) < ε/2 by linarith only [hzy,hε])
      have hSub : ball (a i) (q : ℝ) ⊆ U := by
        intro z hz
        apply hBall
        change dist z y < ε
        have htri := dist_triangle z (a i) y
        rw [mem_ball] at hz
        rw [dist_comm (a i) y] at htri
        linarith only [htri,hzy,hz,hlarge,hε]
      exact mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨q,by
        rw [show B i q = ball (a i) (q : ℝ) from if_pos hSub]
        exact hsmall⟩⟩
    · intro hy
      obtain ⟨i,hi⟩ := mem_iUnion.1 hy
      obtain ⟨q,hq⟩ := mem_iUnion.1 hi
      by_cases hh : ball (a i) (q : ℝ) ⊆ U
      · exact hh (by simpa only [B,if_pos hh] using hq)
      · simpa only [B,if_neg hh,mem_empty_iff_false] using hq
  rw [hUnion,preimage_iUnion]
  apply MeasurableSet.iUnion
  intro i
  rw [preimage_iUnion]
  apply MeasurableSet.iUnion
  intro q
  by_cases hh : ball (a i) (q : ℝ) ⊆ U
  · rw [show B i q = ball (a i) (q : ℝ) from if_pos hh]
    exact measurableSet_lt (hd (a i)) measurable_const
  · simp only [B,if_neg hh,preimage_empty,MeasurableSet.empty]

theorem measurable_of_inner_dense {X D H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (probe : D → H) (hp : DenseRange probe) {F : X → H}
    (hF : ∀ v, Measurable (fun x => ⟪F x,probe v⟫_ℝ)) : Measurable F := by
  have hAll (w : H) : Measurable (fun x => ⟪F x,w⟫_ℝ) := by
    obtain ⟨a,ha,hLim⟩ := mem_closure_iff_seq_limit.1 (hp w)
    obtain ⟨g,hg⟩ := Classical.axiomOfChoice ha
    apply measurable_of_tendsto_metrizable (f := fun k x => ⟪F x,a k⟫_ℝ)
      (fun k => by rw [← hg k]; exact hF (g k))
    apply tendsto_pi_nhds.mpr
    intro x
    exact ((continuous_const.inner continuous_id).tendsto w).comp hLim
  apply measurable_of_dist_all
  intro y
  simp only [dist_eq_norm]
  apply measurable_of_Iic
  intro R
  by_cases hR : 0 ≤ R
  · let a := denseSeq H
    have hA := denseRange_denseSeq H
    have he : (fun x => ‖F x-y‖) ⁻¹' Iic R =
        ⋂ k : ℕ, {x | |⟪F x-y,a k⟫_ℝ| ≤ R*‖a k‖} := by
      ext x
      constructor
      · intro hx
        refine mem_iInter.mpr (fun k => ?_)
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      · intro hx
        have hK : IsClosed {z : H | |⟪F x-y,z⟫_ℝ| ≤ R*‖z‖} :=
          isClosed_le (continuous_const.inner continuous_id).abs (continuous_const.mul continuous_norm)
        have hAt : F x-y ∈ {z : H | |⟪F x-y,z⟫_ℝ| ≤ R*‖z‖} :=
          hA.induction_on (p := fun z : H => |⟪F x-y,z⟫_ℝ| ≤ R*‖z‖) (F x-y) hK
            (fun k => mem_iInter.mp hx k)
        change |⟪F x-y,F x-y⟫_ℝ| ≤ _ at hAt
        rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at hAt
        change ‖F x-y‖ ≤ R
        by_cases hNorm : ‖F x-y‖ = 0
        · rw [hNorm]
          exact hR
        · exact le_of_mul_le_mul_right ((pow_two _).symm.trans_le hAt)
            (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hNorm))
    rw [he]
    apply MeasurableSet.iInter
    intro k
    have h : Measurable (fun x => |⟪F x,a k⟫_ℝ-⟪y,a k⟫_ℝ|) :=
      continuous_abs.measurable.comp ((hAll (a k)).sub measurable_const)
    simp_rw [inner_sub_left]
    exact measurableSet_le h measurable_const
  · have he : (fun x => ‖F x-y‖) ⁻¹' Iic R = ∅ := by
      ext x
      exact ⟨fun hx => hR ((norm_nonneg _).trans hx),False.elim⟩
    rw [he]
    exact MeasurableSet.empty

end YauGap.Selection
