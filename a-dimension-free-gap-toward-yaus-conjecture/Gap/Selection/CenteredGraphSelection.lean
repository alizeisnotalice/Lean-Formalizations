module

public import Gap.Selection.ActualGraphSelection
public import Gap.Selection.GraphCentering

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace YauGap.Selection

open YauGap.Moving

/-- The full centered four-response conclusion on the actual closed graph,
with the scale and global mean fixed at each input. In particular, all three
operator relations use the ordinary weighted values of the next response. -/
structure CenteredGraphResponses (input : ℕ → Input) (p : ∀ i, RoundDensityBounds (input i).ρ)
    [∀ i, IsProbabilityMeasure (weighted (input i).ρ)] where
  t : ℕ → ℝ
  y : ∀ i, RoundDomain (input i).dim
  a : ∀ i, RoundDomain (input i).dim
  b : ∀ i, RoundDomain (input i).dim
  c₂ : ∀ i, RoundDomain (input i).dim
  centered : ∀ i,
    weightedH2Value (p i) (y i) ∈ centeredWeighted (input i).ρ ∧
    weightedH2Value (p i) (a i) ∈ centeredWeighted (input i).ρ ∧
    weightedH2Value (p i) (b i) ∈ centeredWeighted (input i).ρ ∧
    weightedH2Value (p i) (c₂ i) ∈ centeredWeighted (input i).ρ
  chain : ∀ i,
    weightedH2X (p i) (input i).pair.1.continuous (Real.exp (-(t i))) (y i) = weightedH2Value (p i) (a i) ∧
    weightedH2X (p i) (input i).pair.1.continuous (Real.exp (-(t i))) (a i) = weightedH2Value (p i) (b i) ∧
    weightedH2X (p i) (input i).pair.1.continuous (Real.exp (-(t i))) (b i) = weightedH2Value (p i) (c₂ i)
  unit_mass : ∀ i, ‖weightedH2Value (p i) (a i)‖ = 1
  mass_bound : ∀ i, ‖weightedH2Value (p i) (y i)‖^2 + ‖weightedH2Value (p i) (a i)‖^2 +
    ‖weightedH2Value (p i) (b i)‖^2 + ‖weightedH2Value (p i) (c₂ i)‖^2 ≤ 648
  defects : Tendsto (fun i =>
    physicalGraphDefect (p i) (input i).pair (y i) (y i) +
    physicalGraphDefect (p i) (input i).pair (a i) (a i) +
    physicalGraphDefect (p i) (input i).pair (b i) (b i) +
    physicalGraphDefect (p i) (input i).pair (c₂ i) (c₂ i)) atTop (𝓝 0)
  difference : Tendsto (fun i => ‖weightedH2Value (p i) (a i) - weightedH2Value (p i) (b i)‖^2 +
    physicalGraphEnergy (p i) (input i).pair (a i-b i)) atTop (𝓝 0)

theorem centered_actual_graph_response_selection_mem (input : ℕ → Input)
    (p : ∀ i, RoundDensityBounds (input i).ρ)
    (hLimit : Tendsto (fun i => (input i).cost) atTop (𝓝 (1/2)))
    (M : ∀ i, Submodule ℝ (RoundDomain (input i).dim))
    (hPM : ∀ i t u, u ∈ M i → logScaleGraphP (p i) (input i).pair.1.continuous t u ∈ M i)
    (hRM : ∀ i t u, u ∈ M i → logScaleGraphR (p i) (input i).pair.1.continuous t u ∈ M i)
    (hM : ∀ i, inputGraph (input i) ∈ M i)
    (hOne : ∀ i, oneGraph (input i).dim ∈ M i) :
    letI : ∀ i, IsProbabilityMeasure (weighted (input i).ρ) := fun i => (input i).pair.2.2.1.1
    ∃ r : CenteredGraphResponses input p,
      ∀ i, r.y i ∈ M i ∧ r.a i ∈ M i ∧ r.b i ∈ M i ∧ r.c₂ i ∈ M i := by
  letI : ∀ i, IsProbabilityMeasure (weighted (input i).ρ) := fun i => (input i).pair.2.2.1.1
  obtain ⟨t,y,a,b,c₂,hChain,hMass,hDef,hDiff,hMem⟩ :=
    actual_graph_response_selection_mem input p hLimit M hPM hRM hM
  let C (i : ℕ) := centerRoundGraph (p i)
  let V (i : ℕ) := weightedH2Value (p i)
  let E (i : ℕ) := centeredGraphValue (p i)
  let d (i : ℕ) : 0 < (input i).dim := by have := (input i).dim_ge; omega
  have hValue (i : ℕ) (u : RoundDomain (input i).dim) : V i (C i u) = (E i u).val :=
    weightedValue_centerRoundGraph (p i) u
  have hCenter (i : ℕ) (u : RoundDomain (input i).dim) : V i (C i u) ∈ centeredWeighted (input i).ρ := by
    rw [hValue]
    exact (E i u).property
  refine ⟨⟨t, fun i => C i (y i), fun i => C i (a i), fun i => C i (b i), fun i => C i (c₂ i),
    fun i => ⟨hCenter i _, hCenter i _, hCenter i _, hCenter i _⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    obtain ⟨hy,ha,hb,_⟩ := hChain i
    let W := weightedH2X (p i) (input i).pair.1.continuous (Real.exp (-(t i)))
    have hChain' (u v : RoundDomain (input i).dim) (h : W u = (E i v).val) :
        W (C i u) = V i (C i v) := by
      rw [hValue]
      unfold W C
      rw [weightedX_centerRoundGraph]
      exact h
    exact ⟨hChain' _ _ (congrArg Subtype.val hy), hChain' _ _ (congrArg Subtype.val ha),
      hChain' _ _ (congrArg Subtype.val hb)⟩
  · intro i
    rw [weightedValue_centerRoundGraph]
    exact (hChain i).2.2.2
  · intro i
    change ‖V i (C i (y i))‖^2 + ‖V i (C i (a i))‖^2 + ‖V i (C i (b i))‖^2 +
      ‖V i (C i (c₂ i))‖^2 ≤ 648
    rw [hValue, hValue, hValue, hValue]
    exact hMass i
  · simpa only [C,physicalGraphDefect_centerRoundGraph (d _) (input _).pair] using hDef
  · have hEq (i : ℕ) : ‖V i (C i (a i))-V i (C i (b i))‖^2 +
        physicalGraphEnergy (p i) (input i).pair (C i (a i)-C i (b i)) =
        ‖E i (a i)-E i (b i)‖^2 + physicalGraphEnergy (p i) (input i).pair (a i-b i) := by
      rw [hValue,hValue, ← map_sub]
      unfold C
      rw [physicalGraphEnergy_centerRoundGraph (d i) (input i).pair]
      rfl
    simpa only [hEq, V, C, E] using hDiff

  · intro i
    have hC (u : RoundDomain (input i).dim) (hu : u ∈ M i) : C i u ∈ M i := by
      unfold C
      rw [centerRoundGraph_apply]
      exact (M i).sub_mem hu ((M i).smul_mem _ (hOne i))
    obtain ⟨hy,ha,hb,hc⟩ := hMem i
    exact ⟨hC _ hy,hC _ ha,hC _ hb,hC _ hc⟩

theorem centered_actual_graph_response_selection (input : ℕ → Input)
    (p : ∀ i, RoundDensityBounds (input i).ρ)
    (hLimit : Tendsto (fun i => (input i).cost) atTop (𝓝 (1/2))) :
    letI : ∀ i, IsProbabilityMeasure (weighted (input i).ρ) := fun i => (input i).pair.2.2.1.1
    Nonempty (CenteredGraphResponses input p) := by
  obtain ⟨r,_⟩ := centered_actual_graph_response_selection_mem input p hLimit
    (fun _ => ⊤) (fun _ _ _ _ => Submodule.mem_top) (fun _ _ _ _ => Submodule.mem_top)
    (fun _ => Submodule.mem_top) (fun _ => Submodule.mem_top)
  exact ⟨r⟩

end YauGap.Selection
