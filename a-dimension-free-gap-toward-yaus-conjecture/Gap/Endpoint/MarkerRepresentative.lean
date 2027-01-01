module

public import Gap.Endpoint.LogMarkerOverlap
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter TopologicalSpace Moving Selection
open scoped ENNReal Topology

/-- A bounded jointly measurable real field gives a strongly measurable
family of its actual L² classes. -/
theorem stronglyMeasurable_L2_slices {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    (τ : Measure Ω) [IsFiniteMeasure τ] [SecondCountableTopology (Lp ℝ 2 τ)]
    (w : U × Ω → ℝ) (hw : Measurable w)
    (W : U → Lp ℝ 2 τ) (hW : ∀ t, ⇑(W t) =ᵐ[τ] fun x => w (t,x)) :
    StronglyMeasurable W := by
  let : MeasurableSpace (Lp ℝ 2 τ) := borel _
  let : BorelSpace (Lp ℝ 2 τ) := ⟨rfl⟩
  apply Measurable.stronglyMeasurable
  apply measurable_of_isOpen
  intro S hS
  let J := {b : Lp ℝ 2 τ × ℝ // Metric.ball b.1 b.2 ⊆ S}
  let V := fun b : J => Metric.ball b.1.1 b.1.2
  have hUnion : (⋃ b : J, V b) = S := by
    refine (iUnion_subset fun b : J => b.2).antisymm ?_
    intro y hy
    obtain ⟨ε,hε,hSub⟩ := Metric.isOpen_iff.mp hS y hy
    exact mem_iUnion.mpr ⟨⟨(y,ε),hSub⟩,Metric.mem_ball_self hε⟩
  obtain ⟨Z,hZ,hU⟩ := isOpen_iUnion_countable V (fun _ => Metric.isOpen_ball)
  rw [← hUnion, ← hU]
  simp only [preimage_iUnion]
  apply MeasurableSet.biUnion hZ
  intro b hb
  let z : Lp ℝ 2 τ := b.1.1
  let r : ℝ := b.1.2
  by_cases hr : 0 < r
  · let U₀ := fun y : U × Ω => (w y-z y.2)^2
    have hU₀ : Measurable U₀ := (hw.sub ((Lp.stronglyMeasurable z).measurable.comp measurable_snd)).pow_const 2
    have hDist : ∀ t, dist (W t) z ^ 2 = ∫ x, U₀ (t,x) ∂τ := by
      intro t
      rw [dist_eq_norm]
      have hEq : ⇑(W t-z) =ᵐ[τ] fun x => w (t,x)-z x := by
        filter_upwards [Lp.coeFn_sub (W t) z,hW t] with x hx hy
        rw [hx, Pi.sub_apply]
        exact congrArg (fun y => y-z x) hy
      simpa only [Real.norm_eq_abs,sq_abs,U₀] using lp_norm_sq_eq_of_ae _ _ hEq
    have hSet : W ⁻¹' V b = (fun t => ∫ x, U₀ (t,x) ∂τ) ⁻¹' Iio (r^2) := by
      ext t
      change dist (W t) z < r ↔ (∫ x, U₀ (t,x) ∂τ) < r^2
      rw [← hDist t, sq_lt_sq₀ dist_nonneg hr.le]
    rw [hSet]
    exact measurableSet_Iio.preimage hU₀.stronglyMeasurable.integral_prod_right'.measurable
  · have hSet : V b = ∅ := Metric.ball_eq_empty.mpr (le_of_not_gt hr)
    rw [hSet,preimage_empty]
    exact MeasurableSet.empty

/-- A strongly measurable L² family has a jointly measurable representative
with the same range constraints, valid almost everywhere in space at each
individual time. -/
theorem measurable_bounded_L2_family_representative {Ω U : Type*} [MeasurableSpace Ω]
    [MeasurableSpace U] (τ : Measure Ω) [SecondCountableTopology (Lp ℝ 2 τ)]
    (G : U → Lp ℝ 2 τ) (hG : StronglyMeasurable G)
    (hBounds : ∀ t, ∀ᵐ x ∂τ, G t x ∈ Icc 0 1) :
    ∃ g : U × Ω → ℝ, Measurable g ∧ (∀ z, g z ∈ Icc 0 1) ∧
      ∀ t, ⇑(G t) =ᵐ[τ] fun x => g (t,x) := by
  classical
  let : MeasurableSpace (Lp ℝ 2 τ) := borel _
  let : BorelSpace (Lp ℝ 2 τ) := ⟨rfl⟩
  let d := denseSeq (Lp ℝ 2 τ)
  let ε := fun j : ℕ => (1/2 : ℝ)^j
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hd : DenseRange d := denseRange_denseSeq (Lp ℝ 2 τ)
  have hNear (j : ℕ) (t : U) : ∃ k : ℕ, dist (d k) (G t) < ε j := by
    obtain ⟨k,hk⟩ := Metric.denseRange_iff.mp hd (G t) (ε j) (hε j)
    exact ⟨k,by rw [dist_comm]; exact hk⟩
  let K j t := Nat.find (hNear j t)
  let H j t := d (K j t)
  let h j (z : U × Ω) := H j z.1 z.2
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
  let r := fun z : U × Ω => limsup (fun j => h j z) atTop
  let clip := fun x : ℝ => min 1 (max 0 x)
  have hClip : Continuous clip := continuous_const.min (continuous_const.max continuous_id)
  refine ⟨clip ∘ r,hClip.measurable.comp (Measurable.limsup hH),fun z => ⟨?_,min_le_left _ _⟩,?_⟩
  · exact le_min zero_le_one (le_max_left _ _)
  · intro t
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
    filter_upwards [haeS,haeD,Lp.coeFn_sub (G t) (H 0 t),hBounds t] with x hx hDx hDiff hBound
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
    change G t x = clip (limsup (fun j => h j (t,x)) atTop)
    rw [hL.limsup_eq]
    change G t x = min 1 (max 0 (G t x))
    rw [max_eq_right hBound.1,min_eq_right hBound.2]

/-- The second marker has a measurable physical representative and the
first-line estimate of (P:18), taken from the first-marker overlap. -/
theorem exists_logTime_second_marker {n : ℕ} {ι : Type*} (hn : 0 < n)
    {ρ : Amb n → ℝ} {A : Amb n → End n} (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    [IsFiniteMeasure (weighted ρ)] {s δ T C : ℝ} (hs : 0 < s) (hδ : 0 < δ) (hC : 0 ≤ C)
    (indices : Finset ι) (w : ι → ℝ × Amb n → ℝ)
    (hw : ∀ i ∈ indices, Measurable (w i)) (hwB : ∀ i ∈ indices, ∀ y, w i y ∈ Icc 0 1)
    (hOverlap : ∀ᵐ x ∂weighted ρ,
      (∑ i ∈ indices, ∫⁻ t, ENNReal.ofReal (w i (t,x)) ∂logTime T) ≤ ENNReal.ofReal C) :
    ∃ F : ι → ℝ × Amb n → ℝ, ∃ W : ι → ℝ → Lp ℝ 2 (weighted ρ),
      (∀ i ∈ indices, Measurable (F i) ∧ (∀ y, F i y ∈ Icc 0 1) ∧
        (∀ t, ⇑(W i t) =ᵐ[weighted ρ] fun x => w i (t,x)) ∧
        (∀ t, ⇑(obstacleValueResolvent hn p h hs hδ (W i t)) =ᵐ[weighted ρ] fun x => F i (t,x))) ∧
      (∀ᵐ x ∂weighted ρ,
        (∑ i ∈ indices, ∫⁻ t, ENNReal.ofReal (w i (t,x)+F i (t,x)) ∂logTime T) ≤
          2*ENNReal.ofReal C) := by
  classical
  let τ := weighted ρ
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  let P := weightedPhysicalResolvent hn p h.1.continuous (mul_pos hδ hs)
  have H (i : ι) (hi : i ∈ indices) : ∃ W : ℝ → Lp ℝ 2 τ, ∃ F : ℝ × Amb n → ℝ,
      StronglyMeasurable W ∧ Measurable F ∧ (∀ y, F y ∈ Icc 0 1) ∧
      (∀ t, ⇑(W t) =ᵐ[τ] fun x => w i (t,x)) ∧
      (∀ t, ⇑(obstacleValueResolvent hn p h hs hδ (W t)) =ᵐ[τ] fun x => F (t,x)) := by
    have hLp (t : ℝ) : MemLp (fun x => w i (t,x)) 2 τ := MemLp.of_bound
      ((hw i hi).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hwB i hi (t,x)).1]; exact (hwB i hi (t,x)).2)
    let W := fun t => (hLp t).toLp _
    have hW : StronglyMeasurable W := stronglyMeasurable_L2_slices τ (w i) (hw i hi) W
      (fun t => (hLp t).coeFn_toLp)
    let G := fun t => P (W t)
    have hB (t : ℝ) : ∀ᵐ x ∂τ, G t x ∈ Icc 0 1 := by
      have hW0 : ∀ᵐ x ∂τ, Lp.const 2 τ 0 x ≤ W t x := by
        filter_upwards [Lp.coeFn_const 2 τ (0 : ℝ),(hLp t).coeFn_toLp] with x hx hy
        rw [hx,hy]
        exact (hwB i hi (t,x)).1
      have hW1 : ∀ᵐ x ∂τ, W t x ≤ Lp.const 2 τ 1 x := by
        filter_upwards [Lp.coeFn_const 2 τ (1 : ℝ),(hLp t).coeFn_toLp] with x hx hy
        rw [hx,hy]
        exact (hwB i hi (t,x)).2
      have hG0 := obstacleValueResolvent_mono hn p h hs hδ hW0
      have hG1 := obstacleValueResolvent_mono hn p h hs hδ hW1
      rw [obstacleValueResolvent_const hn p h hs hδ,
        obstacleValueResolvent_eq_physical hn p h hs hδ] at hG0
      rw [obstacleValueResolvent_const hn p h hs hδ,
        obstacleValueResolvent_eq_physical hn p h hs hδ] at hG1
      filter_upwards [hG0,hG1,Lp.coeFn_const 2 τ (0 : ℝ),Lp.coeFn_const 2 τ (1 : ℝ)] with x h0 h1 hzero hone
      rw [hzero] at h0
      rw [hone] at h1
      exact ⟨h0,h1⟩
    obtain ⟨F,hF,hF0,hRep⟩ := measurable_bounded_L2_family_representative τ G
      (P.continuous.comp_stronglyMeasurable hW) hB
    exact ⟨W,F,hW,hF,hF0,fun t => (hLp t).coeFn_toLp,fun t =>
      (obstacleValueResolvent_eq_physical hn p h hs hδ (W t)).symm ▸ hRep t⟩
  choose W₀ F₀ hW₀ hF₀ hFB₀ hwRep₀ hFRep₀ using H
  let W i := if hi : i ∈ indices then W₀ i hi else fun _ => 0
  let F i := if hi : i ∈ indices then F₀ i hi else fun _ => 0
  have hWF (i : ι) (hi : i ∈ indices) : StronglyMeasurable (W i) ∧ Measurable (F i) ∧
      (∀ y, F i y ∈ Icc 0 1) ∧ (∀ t, ⇑(W i t) =ᵐ[τ] fun x => w i (t,x)) ∧
      (∀ t, ⇑(obstacleValueResolvent hn p h hs hδ (W i t)) =ᵐ[τ] fun x => F i (t,x)) := by
    simpa only [W,F,dite_eq_left hi] using ⟨hW₀ i hi,hF₀ i hi,hFB₀ i hi,hwRep₀ i hi,hFRep₀ i hi⟩
  refine ⟨F,W,fun i hi => (hWF i hi).2,?_⟩
  exact actual_logTime_resolvent_overlap hn p h hs hδ hC indices w F W hw
    (fun i hi => (hWF i hi).2.1) hwB (fun i hi => (hWF i hi).2.2.1)
    (fun i hi => (hWF i hi).1.aestronglyMeasurable)
    (fun i hi => Eventually.of_forall (hWF i hi).2.2.2.1)
    (fun i hi => Eventually.of_forall (hWF i hi).2.2.2.2) hOverlap

end YauGap.Endpoint
