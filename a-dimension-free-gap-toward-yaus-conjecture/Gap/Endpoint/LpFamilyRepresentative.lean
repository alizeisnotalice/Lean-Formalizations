module

public import Gap.Endpoint.MarkerRepresentative
public import Mathlib.Topology.MetricSpace.Cauchy

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Topology

/-- A strongly measurable family of physical L² classes has a joint
Borel representative agreeing with the genuine class at every time.
No pointwise bound on the values is needed. -/
theorem measurable_L2_family_representative {Ω T V : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (μ : Measure Ω) [SecondCountableTopology (Lp V 2 μ)]
    (G : T → Lp V 2 μ) (hG : StronglyMeasurable G) :
    ∃ g : T × Ω → V, Measurable g ∧ ∀ t, ⇑(G t) =ᵐ[μ] fun x => g (t,x) := by
  classical
  let : MeasurableSpace (Lp V 2 μ) := borel _
  let : BorelSpace (Lp V 2 μ) := ⟨rfl⟩
  let d := denseSeq (Lp V 2 μ)
  let ε := fun j : ℕ => (1/2 : ℝ)^j
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hd : DenseRange d := denseRange_denseSeq (Lp V 2 μ)
  have hNear (j : ℕ) (t : T) : ∃ k : ℕ, dist (d k) (G t) < ε j := by
    obtain ⟨k,hk⟩ := Metric.denseRange_iff.mp hd (G t) (ε j) (hε j)
    exact ⟨k,by rw [dist_comm]; exact hk⟩
  let K j t := Nat.find (hNear j t)
  let H j t := d (K j t)
  let h j (z : T × Ω) := H j z.1 z.2
  have hK (j : ℕ) : Measurable (K j) := measurable_find (hNear j) (fun k =>
    measurableSet_lt (measurable_const.dist hG.measurable) measurable_const)
  have hH (j : ℕ) : Measurable (h j) := by
    intro B hB
    have hSet : h j ⁻¹' B = ⋃ k : ℕ, ((K j) ⁻¹' {k}) ×ˢ (⇑(d k) ⁻¹' B) := by
      ext z
      simp only [mem_preimage,mem_iUnion,mem_prod,mem_singleton_iff]
      constructor
      · intro hz
        exact ⟨K j z.1,rfl,hz⟩
      · rintro ⟨k,hk,hy⟩
        change d (K j z.1) z.2 ∈ B
        rw [hk]
        exact hy
    rw [hSet]
    exact MeasurableSet.iUnion fun k =>
      ((hK j) (measurableSet_singleton k)).prod ((Lp.stronglyMeasurable (d k)).measurable hB)

  let S : Set (T × Ω) := {z | CauchySeq (fun j => h j z)}
  let A (k N : ℕ) := ⋂ m ∈ Ici N, ⋂ j ∈ Ici N, {z : T × Ω | dist (h m z) (h j z) < ε k}
  have hA (k N : ℕ) : MeasurableSet (A k N) := by
    exact MeasurableSet.biInter (Set.to_countable _) fun m _ =>
      MeasurableSet.biInter (Set.to_countable _) fun j _ =>
        measurableSet_lt ((hH m).dist (hH j)) measurable_const
  have hS_eq : S = ⋂ k, ⋃ N, A k N := by
    ext z
    simp only [S,A,mem_ofPred_eq,mem_iInter,mem_iUnion,mem_Ici,Metric.cauchySeq_iff]
    constructor
    · intro hz k
      exact hz (ε k) (hε k)
    · intro hz a ha
      have hLim : Tendsto ε atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨k,hk⟩ := (hLim.eventually_lt_const ha).exists
      obtain ⟨N,hN⟩ := hz k
      exact ⟨N,fun m hm j hj => (hN m hm j hj).trans hk⟩
  have hS : MeasurableSet S := by
    rw [hS_eq]
    exact .iInter fun k : ℕ => .iUnion fun N : ℕ => hA k N
  let g z := S.indicator (fun z => limUnder atTop (fun j => h j z)) z
  have hg : Measurable g := by
    apply measurable_of_tendsto_metrizable (f := fun j => S.indicator (h j))
      (fun j => (hH j).indicator hS)
    apply tendsto_pi_nhds.mpr
    intro z
    by_cases hz : z ∈ S
    · simpa only [g,indicator_of_mem hz] using (show CauchySeq (fun j => h j z) from hz).tendsto_limUnder
    · simp only [g,indicator_of_notMem hz]
      exact tendsto_const_nhds
  refine ⟨g,hg,?_⟩
  intro t
  let D := fun j : ℕ => H (j+1) t-H j t
  have hDNear (j : ℕ) : dist (H j t) (G t) ≤ ε j := (Nat.find_spec (hNear j t)).le
  have hεSum : Summable ε := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hD : Summable (fun j => ‖D j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by
      have hds := dist_triangle_right (H (j+1) t) (H j t) (G t)
      rw [dist_eq_norm] at hds
      exact hds.trans (add_le_add (hDNear (j+1)) (hDNear j)))
      ((hεSum.comp_injective Nat.succ_injective).add hεSum)
  have hHlim : Tendsto (fun j => H j t) atTop (𝓝 (G t)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) hDNear
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hSum : HasSum D (G t-H 0 t) := by
    apply (hasSum_iff_tendsto_nat_of_summable_norm hD).2
    have hTel (j : ℕ) : (∑ k ∈ Finset.range j, D k) = H j t-H 0 t :=
      Finset.sum_range_sub (fun k => H k t) j
    simpa only [hTel] using hHlim.sub (tendsto_const_nhds (x := H 0 t))
  have haeS := Lp.hasSum_coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr hD)
  have haeD := ae_all_iff.2 (fun j : ℕ => Lp.coeFn_sub (H (j+1) t) (H j t))
  filter_upwards [haeS,haeD,Lp.coeFn_sub (G t) (H 0 t)] with x hx hDx hDiff
  have hx' : HasSum (fun j : ℕ => H (j+1) t x-H j t x) (G t x-H 0 t x) := by
    change HasSum (fun j => D j x) ((∑' j, D j) x) at hx
    rw [hSum.tsum_eq] at hx
    have hDx' (j : ℕ) : D j x = H (j+1) t x-H j t x := hDx j
    simpa only [hDx',hDiff,Pi.sub_apply] using hx
  have hLim := hx'.tendsto_sum_nat
  have hTel (j : ℕ) : (∑ k ∈ Finset.range j, (H (k+1) t x-H k t x)) = H j t x-H 0 t x :=
    Finset.sum_range_sub (fun k => H k t x) j
  simp only [hTel] at hLim
  have hL : Tendsto (fun j => h j (t,x)) atTop (𝓝 (G t x)) := by
    simpa [h,sub_add_cancel] using hLim.add (tendsto_const_nhds (x := H 0 t x))
  have hxS : (t,x) ∈ S := hL.cauchySeq
  change G t x = S.indicator (fun z => limUnder atTop (fun j => h j z)) (t,x)
  rw [indicator_of_mem hxS,hL.limUnder_eq]

end YauGap.Endpoint
