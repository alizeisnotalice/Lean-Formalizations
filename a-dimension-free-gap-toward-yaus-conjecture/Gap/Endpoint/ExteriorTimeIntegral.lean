module

public import Gap.Core.Mixed.Limit
public import Mathlib.Analysis.Convex.Integral

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Mixed Geometry InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ} {α β : Amb n → Amb n}

private theorem dClass_ae (hα : ContDiff ℝ ∞ α) :
    dClass hα =ᵐ[round n] fun x => alternation (covD α x) :=
  MemLp.coeFn_toLp _

private theorem covD_const_smul (c : ℝ) (α : Amb n → Amb n) (x : Amb n) :
    covD (c • α) x = c • covD α x := by
  unfold covD
  rw [fderiv_const_smul_field]
  ext1 z
  change proj x (c • (fderiv ℝ α x (proj x z))) = c • proj x (fderiv ℝ α x (proj x z))
  exact map_smul _ _ _

private theorem classOf_add (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) :
    classOf (hα.add hβ) = classOf hα + classOf hβ := by
  apply Lp.ext
  filter_upwards [classOf_ae (hα.add hβ),classOf_ae hα,classOf_ae hβ,
    Lp.coeFn_add (classOf hα) (classOf hβ)] with x hh h₁ h₂ hs
  exact hh.trans (by rw [hs,Pi.add_apply,h₁,h₂])

private theorem dClass_add (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) :
    dClass (hα.add hβ) = dClass hα + dClass hβ := by
  apply Lp.ext
  filter_upwards [dClass_ae (hα.add hβ),dClass_ae hα,dClass_ae hβ,
    Lp.coeFn_add (dClass hα) (dClass hβ)] with x hh h₁ h₂ hs
  refine hh.trans ?_
  change alternation (covD (α+β) x) = _
  rw [hs,Pi.add_apply,h₁,h₂,covD_add hα hβ,map_add]

private theorem classOf_smul (c : ℝ) (hα : ContDiff ℝ ∞ α) :
    classOf (hα.const_smul c) = c • classOf hα := by
  apply Lp.ext
  filter_upwards [classOf_ae (hα.const_smul c),classOf_ae hα,Lp.coeFn_smul c (classOf hα)] with x hh h₁ hs
  exact hh.trans (by rw [hs,Pi.smul_apply,h₁])

private theorem dClass_smul (c : ℝ) (hα : ContDiff ℝ ∞ α) :
    dClass (hα.const_smul c) = c • dClass hα := by
  apply Lp.ext
  filter_upwards [dClass_ae (hα.const_smul c),dClass_ae hα,Lp.coeFn_smul c (dClass hα)] with x hh h₁ hs
  refine hh.trans ?_
  change alternation (covD (c • α) x) = _
  rw [hs,Pi.smul_apply,h₁,covD_const_smul,map_smul]

/-- The graph pairs of globally smooth tangent fields before taking the two L²
closures. -/
def smoothExteriorGraph (n : ℕ) : Submodule ℝ (Form n × Two n) where
  carrier := {p | ∃ α : Amb n → Amb n, ∃ hα : ContDiff ℝ ∞ α,
    Tangent α ∧ p = (classOf hα,dClass hα)}
  zero_mem' := by
    let h0 : ContDiff ℝ ∞ (0 : Amb n → Amb n) := contDiff_const
    refine ⟨0,h0,(fun _ _ => inner_zero_left _),?_⟩
    have h₁ : classOf h0 = 0 := by
      apply Lp.ext
      filter_upwards [classOf_ae h0,Lp.coeFn_zero (Amb n) 2 (round n)] with x hx hzero
      exact hx.trans hzero.symm
    have h₂ : dClass h0 = 0 := by
      have hh := dClass_smul (0 : ℝ) h0
      simpa only [zero_smul] using hh
    exact Prod.ext h₁.symm h₂.symm
  add_mem' := by
    rintro p q ⟨α,hα,ht,rfl⟩ ⟨β,hβ,hu,rfl⟩
    refine ⟨α+β,hα.add hβ,?_,Prod.ext (classOf_add hα hβ).symm (dClass_add hα hβ).symm⟩
    intro x hx
    simp only [Pi.add_apply,inner_add_left,ht x hx,hu x hx,zero_add]
  smul_mem' := by
    rintro c p ⟨α,hα,ht,rfl⟩
    refine ⟨c • α,hα.const_smul c,?_,Prod.ext (classOf_smul c hα).symm (dClass_smul c hα).symm⟩
    intro x hx
    simp only [Pi.smul_apply,real_inner_smul_left,ht x hx,mul_zero]

/-- The weak exterior differential in (5.5) is the closure of the smooth
graph in the product of the physical function and derivative spaces. -/
theorem exterior_iff_mem_closedGraph {q : Form n} {d : Two n} :
    Exterior q d ↔ (q,d) ∈ (smoothExteriorGraph n).topologicalClosure := by
  change Exterior q d ↔ (q,d) ∈ closure (smoothExteriorGraph n : Set (Form n × Two n))
  rw [mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨β,hs,ht,hq,hd⟩
    exact ⟨fun k => (classOf (hs k),dClass (hs k)),
      (fun k => ⟨β k,hs k,ht k,rfl⟩),hq.prodMk_nhds hd⟩
  · rintro ⟨p,hp,hlim⟩
    have h (k : ℕ) : ∃ α : Amb n → Amb n, ∃ hα : ContDiff ℝ ∞ α,
        Tangent α ∧ p k = (classOf hα,dClass hα) := hp k
    choose β hs ht he using h
    have hEq : p = fun k => (classOf (hs k),dClass (hs k)) := funext he
    rw [hEq] at hlim
    exact ⟨β,hs,ht,continuous_fst.continuousAt.tendsto.comp hlim,
      continuous_snd.continuousAt.tendsto.comp hlim⟩

/-- Bochner integration over every finite truncation of logarithmic time
preserves the closed exterior graph of physical tangent one-forms. -/
theorem exterior_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {q : X → Form n} {d : X → Two n}
    (hq : Integrable q μ) (hd : Integrable d μ) (hE : ∀ᵐ t ∂μ, Exterior (q t) (d t)) :
    Exterior (∫ t, q t ∂μ) (∫ t, d t ∂μ) := by
  let G := (smoothExteriorGraph n).topologicalClosure
  have hG : IsClosed (G : Set (Form n × Two n)) := isClosed_closure
  by_cases hμ : μ = 0
  · rw [hμ, integral_zero_measure,integral_zero_measure,exterior_iff_mem_closedGraph]
    exact G.zero_mem
  let : NeZero μ := ⟨hμ⟩
  have hz : ∀ᵐ t ∂μ, (q t,d t) ∈ (G : Set (Form n × Two n)) :=
    hE.mono fun _ ht => exterior_iff_mem_closedGraph.mp ht
  have ha := G.convex.average_mem hG hz (hq.prodMk hd)
  have hμpos : 0 < μ.real univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (by simpa [Measure.measure_univ_eq_zero] using hμ) (measure_ne_top _ _)
  have hev : (∫ t, (q t,d t) ∂μ) = μ.real univ • ⨍ t, (q t,d t) ∂μ := by
    rw [MeasureTheory.average_eq,smul_smul,mul_inv_cancel₀ hμpos.ne',one_smul]
  rw [exterior_iff_mem_closedGraph,← integral_pair hq hd,hev]
  exact G.smul_mem _ ha

/-- Removing a finite time truncation in the two physical Hilbert spaces
preserves the exterior derivative. -/
theorem exterior_tendsto {X : Type*} {l : Filter X} [l.NeBot]
    {q : X → Form n} {d : X → Two n} {q₀ : Form n} {d₀ : Two n}
    (hq : Tendsto q l (𝓝 q₀)) (hd : Tendsto d l (𝓝 d₀))
    (hE : ∀ᶠ t in l, Exterior (q t) (d t)) : Exterior q₀ d₀ := by
  apply exterior_iff_mem_closedGraph.mpr
  let G := (smoothExteriorGraph n).topologicalClosure
  exact (show IsClosed (G : Set (Form n × Two n)) from isClosed_closure).mem_of_tendsto
    (hq.prodMk_nhds hd) (hE.mono fun _ h => exterior_iff_mem_closedGraph.mp h)

/-- The exterior graph is preserved by the finite dyadic sum. -/
theorem exterior_finset_sum {ι : Type*} (I : Finset ι) (q : ι → Form n) (d : ι → Two n)
    (hE : ∀ i ∈ I, Exterior (q i) (d i)) :
    Exterior (∑ i ∈ I, q i) (∑ i ∈ I, d i) := by
  let G := (smoothExteriorGraph n).topologicalClosure
  have hg : (∑ i ∈ I, (q i,d i)) ∈ G :=
    G.sum_mem fun i hi => exterior_iff_mem_closedGraph.mp (hE i hi)
  rw [exterior_iff_mem_closedGraph]
  have he : (∑ i ∈ I, (q i,d i)) = (∑ i ∈ I, q i, ∑ i ∈ I, d i) := by
    apply Prod.ext
    · exact map_sum (LinearMap.fst ℝ (Form n) (Two n)) _ _
    · exact map_sum (LinearMap.snd ℝ (Form n) (Two n)) _ _
  rwa [← he]

end YauGap.Endpoint
