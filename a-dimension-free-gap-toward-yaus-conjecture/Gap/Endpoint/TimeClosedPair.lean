module

public import Gap.Endpoint.OverlapIntegralLimit
public import Gap.Endpoint.FiniteTimeClosedPair

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Geometry Mixed
open scoped ENNReal Topology InnerProductSpace

variable {Ω T V U : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- The physical graph is preserved by integration over the original
sigma-finite time measure, with two independent overlap budgets
for the function and derivative. -/
theorem overlap_time_closed_pair (μ : Measure Ω) (ν : Measure T) [SFinite μ]
    [SigmaFinite ν] (G : Submodule ℝ (Lp V 2 μ × Lp U 2 μ))
    (hG : IsClosed (G : Set (Lp V 2 μ × Lp U 2 μ)))
    {F : Ω × T → V} {D : Ω × T → U} (hF : MemLp F 2 (μ.prod ν)) (hD : MemLp D 2 (μ.prod ν))
    (q : T → Lp V 2 μ) (d : T → Lp U 2 μ)
    (hq : ∀ᵐ t ∂ν, ⇑(q t) =ᵐ[μ] fun x => F (x,t))
    (hd : ∀ᵐ t ∂ν, ⇑(d t) =ᵐ[μ] fun x => D (x,t))
    (hSlices : ∀ᵐ t ∂ν, (q t,d t) ∈ G)
    (S₁ S₂ : Set (Ω × T)) (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hO₁ : ∀ᵐ x ∂μ, ν {t : T | (x,t) ∈ S₁} ≤ ENNReal.ofReal L₁)
    (hO₂ : ∀ᵐ x ∂μ, ν {t : T | (x,t) ∈ S₂} ≤ ENNReal.ofReal L₂)
    (hSupp₁ : ∀ᵐ z ∂μ.prod ν, z ∉ S₁ → F z=0)
    (hSupp₂ : ∀ᵐ z ∂μ.prod ν, z ∉ S₂ → D z=0) :
    ∃ (hQ : MemLp (fun x => ∫ t,F (x,t) ∂ν) 2 μ)
      (hB : MemLp (fun x => ∫ t,D (x,t) ∂ν) 2 μ),
      (hQ.toLp _,hB.toLp _) ∈ G ∧
      (∫ x,‖∫ t,F (x,t) ∂ν‖^2 ∂μ) ≤ L₁*(∫ z,‖F z‖^2 ∂μ.prod ν) ∧
      (∫ x,‖∫ t,D (x,t) ∂ν‖^2 ∂μ) ≤ L₂*(∫ z,‖D z‖^2 ∂μ.prod ν) := by
  let νj j := ν.restrict (spanningSets ν j)
  have hle j : νj j ≤ ν := Measure.restrict_le_self
  have hp j : μ.prod (νj j) ≤ μ.prod ν := Measure.prod_mono le_rfl (hle j)
  have hQj j := (overlap_integral_memLp μ (νj j) F (hF.mono_measure (hp j))
    S₁ hS₁ hL₁ (hO₁.mono fun x hx => (hle j _).trans hx) (hSupp₁.filter_mono (ae_mono (hp j)))).1
  have hBj j := (overlap_integral_memLp μ (νj j) D (hD.mono_measure (hp j))
    S₂ hS₂ hL₂ (hO₂.mono fun x hx => (hle j _).trans hx) (hSupp₂.filter_mono (ae_mono (hp j)))).1
  obtain ⟨hQ,hQcost⟩ := overlap_integral_memLp μ ν F hF S₁ hS₁ hL₁ hO₁ hSupp₁
  obtain ⟨hB,hBcost⟩ := overlap_integral_memLp μ ν D hD S₂ hS₂ hL₂ hO₂ hSupp₂
  refine ⟨hQ,hB,?_,hQcost,hBcost⟩
  have hLimQ := overlap_integral_lp_tendsto μ ν hF S₁ hS₁ hL₁ hO₁ hSupp₁ hQ hQj
  have hLimB := overlap_integral_lp_tendsto μ ν hD S₂ hS₂ hL₂ hO₂ hSupp₂ hB hBj
  apply hG.mem_of_tendsto (hLimQ.prodMk_nhds hLimB)
  apply Eventually.of_forall
  intro j
  let : IsFiniteMeasure (νj j) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_spanningSets_lt_top ν j⟩
  exact finite_time_closed_pair μ (νj j) G hG (hF.mono_measure (hp j)) (hD.mono_measure (hp j))
    q d (hq.filter_mono (ae_mono (hle j))) (hd.filter_mono (ae_mono (hle j)))
    (hSlices.filter_mono (ae_mono (hle j))) (hQj j) (hBj j)

variable {n : ℕ}

/-- The real exterior graph of the entire logarithmic form, with the
same volume measure and the same exterior differential as the individual
time slices. -/
theorem exterior_overlap_time (ν : Measure T) [SigmaFinite ν]
    {F : Amb n × T → Amb n} {D : Amb n × T → TensorCoordinates n}
    (hF : MemLp F 2 ((round n).prod ν)) (hD : MemLp D 2 ((round n).prod ν))
    (q : T → Form n) (d : T → Two n)
    (hq : ∀ᵐ t ∂ν, ⇑(q t) =ᵐ[round n] fun x => F (x,t))
    (hd : ∀ᵐ t ∂ν, ⇑(d t) =ᵐ[round n] fun x => D (x,t))
    (hSlices : ∀ᵐ t ∂ν, Exterior (q t) (d t))
    (S₁ S₂ : Set (Amb n × T)) (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hO₁ : ∀ᵐ x ∂round n, ν {t : T | (x,t) ∈ S₁} ≤ ENNReal.ofReal L₁)
    (hO₂ : ∀ᵐ x ∂round n, ν {t : T | (x,t) ∈ S₂} ≤ ENNReal.ofReal L₂)
    (hSupp₁ : ∀ᵐ z ∂(round n).prod ν, z ∉ S₁ → F z=0)
    (hSupp₂ : ∀ᵐ z ∂(round n).prod ν, z ∉ S₂ → D z=0) :
    ∃ (hQ : MemLp (fun x => ∫ t,F (x,t) ∂ν) 2 (round n))
      (hB : MemLp (fun x => ∫ t,D (x,t) ∂ν) 2 (round n)),
      Exterior (hQ.toLp _) (hB.toLp _) ∧
      (∫ x,‖∫ t,F (x,t) ∂ν‖^2 ∂round n) ≤ L₁*(∫ z,‖F z‖^2 ∂(round n).prod ν) ∧
      (∫ x,‖∫ t,D (x,t) ∂ν‖^2 ∂round n) ≤ L₂*(∫ z,‖D z‖^2 ∂(round n).prod ν) := by
  obtain ⟨hQ,hB,hG,hQcost,hBcost⟩ := overlap_time_closed_pair (round n) ν
    (smoothExteriorGraph n).topologicalClosure isClosed_closure hF hD q d hq hd
    (hSlices.mono fun _ ht => exterior_iff_mem_closedGraph.mp ht)
    S₁ S₂ hS₁ hS₂ hL₁ hL₂ hO₁ hO₂ hSupp₁ hSupp₂
  exact ⟨hQ,hB,exterior_iff_mem_closedGraph.mpr hG,hQcost,hBcost⟩

end YauGap.Endpoint
