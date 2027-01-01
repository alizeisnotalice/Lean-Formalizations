module

public import Gap.Moving.ActualBandHeatGlobal
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric Function
open scoped ENNReal Topology

namespace YauGap.Moving

open YauGap.Heat

/-- A jointly measurable extension of the moving-level restricted heat
density in the two time variables. -/
theorem exists_measurable_actual_band_heat {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    (c₀ C₀ T : ℝ) (hTU : 2*T ≤ ε^2/32)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ₀ := obstacleMeasure (weighted ρ) b (weightedH2Value p u)
    ∃ f : ℝ × ℝ → ℝ≥0∞, Measurable f ∧ ∀ t ∈ Ioc 0 T, ∀ l > 0,
      f (t,l) = ENNReal.ofReal (measureHeat (σ₀.restrict (centralBand c₀ C₀ s v t)) l x) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ₀ := obstacleMeasure (weighted ρ) b (weightedH2Value p u)
  let I := Ioc (0:ℝ) T
  let P := {y : Amb n | ‖y‖ = Real.sqrt n}
  let J := Ioi (0:ℝ) ×ˢ (univ : Set (Amb n))
  let j : I × P → ℝ × Amb n := Prod.map Subtype.val Subtype.val
  have hP : MeasurableSet P := (isClosed_eq continuous_norm continuous_const).measurableSet
  have hj : MeasurableEmbedding j := (MeasurableEmbedding.subtypeVal measurableSet_Ioc).prodMap
    (MeasurableEmbedding.subtypeVal hP)
  have hU (t : ℝ) (ht : t ∈ I) : 2*t ≤ ε^2/32 := by linarith only [ht.2,hTU]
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
  let k := fun r : ℝ × Amb n => kernel n r.1 x r.2
  let k₀ := J.piecewise k (fun _ => 0)
  have hk : ContinuousOn k J := (kernel_joint_smooth hn).continuousOn.comp
    ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
    (fun y hy => ⟨⟨hy.1,mem_univ _⟩,mem_univ _⟩)
  have hk₀ : Measurable k₀ := hk.measurable_piecewise continuous_const.continuousOn
    (measurableSet_Ioi.prod MeasurableSet.univ)
  let S := {r : (ℝ × ℝ) × Amb n | c₀*s ≤ V (r.1.1,r.2) ∧ V (r.1.1,r.2) ≤ C₀*s}
  let f₀ := fun r : (ℝ × ℝ) × Amb n => ENNReal.ofReal (k₀ (r.1.2,r.2))
  let f := fun r : ℝ × ℝ => ∫⁻ y, S.indicator f₀ (r,y) ∂σ₀
  have hM₀ : Measurable (fun r : (ℝ × ℝ) × Amb n => V (r.1.1,r.2)) :=
    hV.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hS : MeasurableSet S := (measurableSet_le measurable_const hM₀).inter (measurableSet_le hM₀ measurable_const)
  have hf₀ : Measurable f₀ := ENNReal.measurable_ofReal.comp
    (hk₀.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hbound := obstacleMeasure_bound hn p pair hs.le hε.le hb u q hq hu
  let : IsFiniteMeasure (ENNReal.ofReal (M^4*p.upper) • round n) := ⟨by
    rw [smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]; exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure σ₀ := isFiniteMeasure_of_le _ hbound
  refine ⟨f,(hf₀.indicator hS).lintegral_prod_right',?_⟩
  intro t ht l hl
  let B := centralBand c₀ C₀ s v t
  have hB : MeasurableSet B := by
    have h := (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht.1
      (by linarith only [hU t ht,ht.1]) hx).2.2.1.continuous.measurable
    exact (measurableSet_le measurable_const h).inter (measurableSet_le h measurable_const)
  have hσ : ∀ᵐ y ∂σ₀.restrict B, ‖y‖ = Real.sqrt n :=
    ae_restrict_of_ae (obstacleMeasure_support p pair u b)
  have hI := (kernel_slice hn hl x).continuous.continuousOn.integrableOn_compact
    (μ := σ₀.restrict B) (isCompact_sphere (0 : Amb n) (Real.sqrt n))
  have hSupport : ∀ᵐ y ∂σ₀.restrict B, y ∈ sphere (0 : Amb n) (Real.sqrt n) :=
    hσ.mono (fun y hy => by simpa only [Metric.mem_sphere,dist_zero_right] using hy)
  change Integrable (kernel n l x) ((σ₀.restrict B).restrict (sphere 0 (Real.sqrt n))) at hI
  rw [Measure.restrict_eq_self_of_ae_mem hSupport] at hI
  change f (t,l) = ENNReal.ofReal (∫ y, kernel n l x y ∂σ₀.restrict B)
  rw [ofReal_integral_eq_lintegral_ofReal hI (hσ.mono fun y hy => (kernel_positive hn hl hx hy).le),
    ← lintegral_indicator hB]
  apply lintegral_congr_ae
  filter_upwards [obstacleMeasure_support p pair u b] with y hy
  have he : V (t,y) = v t y := hVeq t ht y hy
  have hMEM : ((t,l),y) ∈ S ↔ y ∈ B := by
    change (c₀*s ≤ V (t,y) ∧ V (t,y) ≤ C₀*s) ↔ (c₀*s ≤ v t y ∧ v t y ≤ C₀*s)
    rw [he]
  have hkEq : k₀ (l,y) = kernel n l x y := piecewise_eq_of_mem J k (fun _ => 0) ⟨hl,mem_univ _⟩
  change S.indicator f₀ ((t,l),y) = B.indicator (fun y => ENNReal.ofReal (kernel n l x y)) y
  by_cases hY : y ∈ B
  · rw [indicator_of_mem (hMEM.mpr hY) _,indicator_of_mem hY _]
    exact congrArg ENNReal.ofReal hkEq
  · rw [indicator_of_notMem (fun hh => hY (hMEM.mp hh)) _,indicator_of_notMem hY _]

end YauGap.Moving
