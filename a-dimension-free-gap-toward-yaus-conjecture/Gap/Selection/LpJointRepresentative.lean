module

public import Gap.Selection.SeparableHilbertWeak
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public noncomputable section

open Filter MeasureTheory Set Function Metric TopologicalSpace
open scoped Topology ENNReal

namespace YauGap.Selection

variable {R X H : Type*} [MeasurableSpace R] [MeasurableSpace X]
variable [NormedAddCommGroup H] [CompleteSpace H]
variable {μ : Measure X}

theorem measurable_first_near {Q : Type*} [MetricSpace Q] [SecondCountableTopology Q] [MeasurableSpace Q] [BorelSpace Q]
    (a : ℕ → Q) (ha : DenseRange a) {F : R → Q} (hF : Measurable F) {e : ℝ} (he : 0 < e) :
    ∃ k : R → ℕ, Measurable k ∧ ∀ r, dist (F r) (a (k r)) < e := by
  classical
  have hx (r : R) : ∃ i, dist (F r) (a i) < e := by
    obtain ⟨z,⟨i,rfl⟩,hz⟩ := Metric.mem_closure_iff.1 (ha (F r)) e he
    exact ⟨i,hz⟩
  let k r := Nat.find (hx r)
  refine ⟨k,measurable_to_countable' ?_,fun r => Nat.find_spec (hx r)⟩
  intro i
  let G (j : ℕ) := {r : R | dist (F r) (a j) < e}
  have hG (j : ℕ) : MeasurableSet (G j) := measurableSet_lt (hF.dist measurable_const) measurable_const
  have hEq : k ⁻¹' {i} = G i ∩ ⋂ j : ℕ, ⋂ (_ : j < i), (G j)ᶜ := by
    ext r
    change k r = i ↔ r ∈ G i ∩ ⋂ j : ℕ, ⋂ (_ : j < i), (G j)ᶜ
    rw [Nat.find_eq_iff (hx r)]
    simp only [G,mem_inter_iff,mem_setOf_eq,mem_iInter,mem_compl_iff]
  rw [hEq]
  exact (hG i).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hG j).compl)

/-- A Borel family of square-integrable functions has a jointly strongly
measurable representative, agreeing with each slice almost everywhere. -/
theorem lp_two_jointRepresentative [SecondCountableTopology (Lp H 2 μ)]
    [MeasurableSpace (Lp H 2 μ)] [BorelSpace (Lp H 2 μ)]
    {F : R → Lp H 2 μ} (hF : Measurable F) :
    ∃ Z : R → X → H, StronglyMeasurable (Function.uncurry Z) ∧ ∀ r, Z r =ᵐ[μ] F r := by
  let a := denseSeq (Lp H 2 μ)
  let e (m : ℕ) : ℝ := (1/2)^m
  have he (m : ℕ) : 0 < e m := by unfold e; positivity
  have heS : Summable e := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  choose k hk hclose using fun m => measurable_first_near a (denseRange_denseSeq _) hF (he m)
  let g (j : ℕ) := (Lp.aestronglyMeasurable (a j)).mk (a j)
  have hg (j : ℕ) : StronglyMeasurable (g j) := (Lp.aestronglyMeasurable (a j)).stronglyMeasurable_mk
  have heq (j : ℕ) : (fun x => a j x) =ᵐ[μ] g j :=
    (Lp.aestronglyMeasurable (a j)).ae_eq_mk
  let B (m : ℕ) (r : R) (x : X) := g (k m r) x
  have hB (m : ℕ) : StronglyMeasurable (Function.uncurry (B m)) :=
    (stronglyMeasurable_uncurry_of_countable hg).comp_measurable
      (((hk m).comp measurable_fst).prodMk measurable_snd)
  let Z (r : R) (x : X) := limUnder atTop (fun m => B m r x)
  refine ⟨Z,StronglyMeasurable.limUnder hB,?_⟩
  intro r
  let d (m : ℕ) := a (k m r) - F r
  have hd (m : ℕ) : ‖d m‖ ≤ e m := by
    have h := (hclose m r).le
    rw [dist_comm,dist_eq_norm] at h
    exact h
  have hdS : Summable (fun m => ‖d m‖) := heS.of_nonneg_of_le (fun _ => norm_nonneg _) hd
  have hdE : ∑' m, ‖d m‖ₑ ≠ ∞ :=
    ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hdS)
  have hAE := Lp.hasSum_coeFn_tsum hdE
  have hBsub : ∀ᵐ x ∂μ, ∀ m, d m x = B m r x-F r x := by
    apply ae_all_iff.2
    intro m
    filter_upwards [Lp.coeFn_sub (a (k m r)) (F r),heq (k m r)] with x hx hxa
    change d m x = B m r x-F r x
    rw [show d m x = a (k m r) x-F r x from hx,hxa]
  filter_upwards [hAE,hBsub] with x hx hsub
  have ht := hx.summable.tendsto_atTop_zero
  simp_rw [hsub] at ht
  have ht' : Tendsto (fun m => B m r x) atTop (𝓝 (F r x)) := by
    simpa only [sub_add_cancel,zero_add] using ht.add_const (F r x)
  exact ht'.limUnder_eq

end YauGap.Selection
