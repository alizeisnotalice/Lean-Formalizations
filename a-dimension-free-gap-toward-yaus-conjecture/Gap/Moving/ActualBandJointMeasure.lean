module

public import Gap.Moving.ActualBandHeatMeasurable

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric Function
open scoped ENNReal Topology

namespace YauGap.Moving

open YauGap.Heat

/-- Use the genuine scalar heat on positive times and zero elsewhere. -/
def positiveKernel (n : ℕ) (r : ℝ × (Amb n × Amb n)) : ℝ≥0∞ :=
  if 0 < r.1 then ENNReal.ofReal (kernel n r.1 r.2.1 r.2.2) else 0

theorem positiveKernel_measurable {n : ℕ} (hn : 0 < n) : Measurable (positiveKernel n) := by
  let D := Ioi (0:ℝ) ×ˢ (univ : Set (Amb n × Amb n))
  let F := fun r : ℝ × (Amb n × Amb n) => kernel n r.1 r.2.1 r.2.2
  have hD : MeasurableSet D := measurableSet_Ioi.prod MeasurableSet.univ
  have hF : ContinuousOn F D := (kernel_joint_smooth hn).continuousOn.comp
    ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd).continuousOn
    (fun r hr => ⟨⟨hr.1,mem_univ _⟩,mem_univ _⟩)
  have hM := ENNReal.measurable_ofReal.comp (hF.measurable_piecewise (continuous_const (y := (0:ℝ))).continuousOn hD)
  convert hM using 1
  funext r
  by_cases hr : 0 < r.1
  · exact (ite_eq_left hr).trans (congrArg ENNReal.ofReal (piecewise_eq_of_mem D F (fun _ => 0) ⟨hr,mem_univ _⟩)).symm
  · have hr' : r ∉ D := fun p => hr p.1
    rw [positiveKernel,ite_eq_right hr,Function.comp_apply,piecewise_eq_of_notMem D F (fun _ => 0) hr',ENNReal.ofReal_zero]

theorem positiveKernel_symm {n : ℕ} (l : ℝ) (x y : Amb n) :
    positiveKernel n (l,x,y) = positiveKernel n (l,y,x) := by
  unfold positiveKernel
  simp only [kernel_symm l x y]

theorem lintegral_positiveKernel_eq {n : ℕ} (hn : 0 < n) {ν : Measure (Amb n)}
    [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n)
    {l : ℝ} (hl : 0 < l) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (∫⁻ y, positiveKernel n (l,x,y) ∂ν) = ENNReal.ofReal (measureHeat ν l x) := by
  let S := sphere (0 : Amb n) (Real.sqrt n)
  have hν' : ∀ᵐ x ∂ν, x ∈ S := hν.mono (fun y hy => by
    simpa only [S,Metric.mem_sphere,dist_zero_right] using hy)
  have hI := (kernel_slice hn hl x).continuous.continuousOn.integrableOn_compact
    (μ := ν) (isCompact_sphere (0 : Amb n) (Real.sqrt n))
  change Integrable (kernel n l x) (ν.restrict S) at hI
  rw [Measure.restrict_eq_self_of_ae_mem hν'] at hI
  unfold measureHeat
  rw [ofReal_integral_eq_lintegral_ofReal hI (hν.mono fun y hy => (kernel_positive hn hl hx hy).le)]
  exact lintegral_congr fun y => ite_eq_left hl

/-- A measurable version of the evolving obstacle band in time and space. -/
theorem exists_measurable_actual_band {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    (c₀ C₀ T : ℝ) (hTU : 2*T ≤ ε^2/32)
    :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    ∃ B : Set (ℝ × Amb n), MeasurableSet B ∧
      ∀ t ∈ Ioc 0 T, ∀ y : Amb n, ‖y‖ = Real.sqrt n →
        ((t,y) ∈ B ↔ y ∈ centralBand c₀ C₀ s v t) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let I := Ioc (0:ℝ) T
  let P := {y : Amb n | ‖y‖ = Real.sqrt n}
  let j : I × P → ℝ × Amb n := Prod.map Subtype.val Subtype.val
  have hP : MeasurableSet P := (isClosed_eq continuous_norm continuous_const).measurableSet
  have hj : MeasurableEmbedding j := (MeasurableEmbedding.subtypeVal measurableSet_Ioc).prodMap
    (MeasurableEmbedding.subtypeVal hP)
  have hU (t : ℝ) (ht : t ∈ I) : 2*t ≤ ε^2/32 := by linarith only [ht.2,hTU]
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
  rw [Metric.mem_sphere,dist_zero_right] at hx
  have hV : Measurable (fun r : I × P => v r.1 r.2) := by
    apply measurable_uncurry_of_continuous_of_measurable (u := fun (t : I) (y : P) => v t y)
    · intro y
      apply continuous_iff_continuousAt.mpr
      intro t
      have hLt : (t:ℝ) < ε^2/32 := by linarith only [hU t t.2,t.2.1]
      have h := actual_moving_scale_hasDerivAt hn p pair hs hε hb hM u q hq hu t.2.1 hLt y.2
      change HasDerivAt (fun r => v r y) _ t at h
      exact h.continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
    · intro t
      exact (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu t.2.1
        (by linarith only [hU t t.2,t.2.1]) hx).2.2.1.continuous.measurable.comp measurable_subtypeVal
  obtain ⟨V,hV,heV⟩ := hj.exists_measurable_extend hV (fun _ => ⟨(0:ℝ)⟩)
  have hVeq (t : ℝ) (ht : t ∈ I) (y : Amb n) (hy : y ∈ P) : V (t,y) = v t y :=
    congrFun heV (⟨t,ht⟩,⟨y,hy⟩)
  refine ⟨{r | c₀*s ≤ V r ∧ V r ≤ C₀*s},
    (measurableSet_le measurable_const hV).inter (measurableSet_le hV measurable_const),?_⟩
  intro t ht y hy
  change (c₀*s ≤ V (t,y) ∧ V (t,y) ≤ C₀*s) ↔ (c₀*s ≤ v t y ∧ v t y ≤ C₀*s)
  rw [hVeq t ht y hy]

end YauGap.Moving
