module

public import Gap.Angular.DyadicMasks
public import Gap.Geometry.HeatTraceComposition

open MeasureTheory Filter Set
open scoped ContDiff Topology

@[expose] public section

namespace YauGap.Selection

open YauGap.Moving YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem graphPhysicalP_mem_smooth (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) {Z : RoundDomain n}
    (hZ : Z ∈ smoothGraphSubspace n) :
    graphPhysicalP hn p h.1.continuous hs Z ∈ smoothGraphSubspace n := by
  obtain ⟨f,rfl⟩ := hZ
  exact weightedGraphShift_preserves_smooth hn h p hs f

/-- The original dyadic responses have smooth representatives. Their
absolute sum and the absolute sum of their second responses are bounded
at every point of the physical sphere. -/
theorem actualAmplitudeResponse_smooth_pointwise (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsupp : ∀ x, 2 < |x| → χ x = 0) (hc : ∀ x, |χ x| ≤ 1) {j : ℕ} (hj : 0 < j)
    {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) :
    let Z l := amplitudeMaskGraph hχ hsupp hj l ha
    let q l := actualAmplitudeResponse hn p h.1.continuous hs (Z l) l
    let C := (4*(j:ℝ)+1)*(2:ℝ)^(2*(j:ℝ))
    ∃ Q : ℤ → Amb n → ℝ, ∃ hQ : ∀ l, ContDiff ℝ ∞ (Q l),
      (∀ l, smoothRoundH2 (round n) (round_support n) (Q l) (hQ l) = q l) ∧
      ∀ x, ‖x‖ = Real.sqrt n →
        Summable (fun l ↦ |Q l x|) ∧ Summable (fun l ↦ |Xop s ρ (Q l) x|) ∧
        (∑' l, |Q l x|) ≤ 16*C ∧ (∑' l, |Xop s ρ (Q l) x|) ≤ 32*C := by
  let Z l := amplitudeMaskGraph hχ hsupp hj l ha
  let q l := actualAmplitudeResponse hn p h.1.continuous hs (Z l) l
  let P := graphPhysicalP hn p h.1.continuous hs
  have hZ (l : ℤ) : Z l ∈ smoothGraphSubspace n :=
    smoothGraphSubspace_intro ((amplitudeMask_smooth hχ hsupp hj l).comp ha)
  have hP {z} (hz : z ∈ smoothGraphSubspace n) : P z ∈ smoothGraphSubspace n :=
    graphPhysicalP_mem_smooth hn p h hs hz
  have hq (l : ℤ) : q l ∈ smoothGraphSubspace n := by
    change (8/amplitudeScale l) • (P (P (Z l))-P (P (P (Z l)))) ∈ smoothGraphSubspace n
    exact (smoothGraphSubspace n).smul_mem _
      ((smoothGraphSubspace n).sub_mem (hP (hP (hZ l))) (hP (hP (hP (hZ l)))))
  choose Q hQ using hq
  have hQ₀ (l : ℤ) : ContDiff ℝ ∞ (Q l).val := (Q l).property
  refine ⟨fun l ↦ (Q l).val,hQ₀,hQ,?_⟩
  intro x hx
  let C := (4*(j:ℝ)+1)*(2:ℝ)^(2*(j:ℝ))
  have hV (l : ℤ) : weightedH2Value p (q l) =ᵐ[weighted ρ] (Q l).val := by
    rw [← hQ l]
    exact weightedH2Value_smooth_ae p (hQ₀ l)
  have hX (l : ℤ) : weightedH2X p h.1.continuous s (q l) =ᵐ[weighted ρ] Xop s ρ (Q l).val := by
    rw [← hQ l]
    exact weightedH2X_smooth_ae p h.1.continuous s (hQ₀ l)
  let E l := Xop s p.positiveExtension (Q l).val
  have hEc (l : ℤ) : Continuous (E l) := by
    unfold E Xop
    exact ((Geometry.contDiff_lapS (hQ₀ l)).continuous.const_mul s).neg.div
      (p.continuous_positiveExtension h.1.continuous) (fun y ↦ (p.positiveExtension_pos y).ne')
  have hE (l : ℤ) (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : E l y = Xop s ρ (Q l).val y := by
    unfold E Xop
    rw [RoundDensityBounds.positiveExtension,max_eq_left (p.lower_le y hy)]
  have transfer {f : Amb n → ℝ} {c : ℝ}
      (hf : Continuous f) (he : ∀ᵐ y ∂weighted ρ, f y ≤ c) : f x ≤ c := by
    have hg : Continuous (fun y ↦ max (f y) c) := hf.max continuous_const
    have he' : ∀ᵐ y ∂round n, f y ≤ c := (Measure.absolutelyContinuous_of_le_smul p.le_weighted) he
    have ha : (fun y ↦ max (f y) c) =ᵐ[round n] fun _ ↦ c :=
      he'.mono fun _ hy ↦ max_eq_right hy
    exact (le_max_left _ _).trans_eq (round_eq_on_sphere_of_ae hn hg continuous_const ha hx)
  have hb (S : Finset ℤ) : (∑ l ∈ S, |(Q l).val x|) ≤ 16*C ∧
      (∑ l ∈ S, |Xop s ρ (Q l).val x|) ≤ 32*C := by
    have he := actualAmplitudeResponse_pointwise hn p h hs hχ hsupp hc hj ha S
    have hVF : ∀ᵐ y ∂weighted ρ, ∀ l ∈ S, weightedH2Value p (q l) y = (Q l).val y :=
      (ae_ball_iff S.finite_toSet.countable).mpr fun l _ ↦ hV l
    have hXF : ∀ᵐ y ∂weighted ρ, ∀ l ∈ S, weightedH2X p h.1.continuous s (q l) y = Xop s ρ (Q l).val y :=
      (ae_ball_iff S.finite_toSet.countable).mpr fun l _ ↦ hX l
    have he' : ∀ᵐ y ∂weighted ρ, (∑ l ∈ S, |(Q l).val y|) ≤ 16*C ∧
        (∑ l ∈ S, |Xop s ρ (Q l).val y|) ≤ 32*C := by
      filter_upwards [he,hVF,hXF] with y hy hv hXy
      exact ⟨(le_of_eq (Finset.sum_congr rfl fun l hl ↦ congrArg abs (hv l hl).symm)).trans hy.1,
        (le_of_eq (Finset.sum_congr rfl fun l hl ↦ congrArg abs (hXy l hl).symm)).trans hy.2⟩
    refine ⟨transfer (continuous_finsetSum S fun l _ ↦ (hQ₀ l).continuous.abs)
      (he'.mono fun _ hy ↦ hy.1), ?_⟩
    have hω : ∀ᵐ y ∂weighted ρ, (∑ l ∈ S, |E l y|) ≤ 32*C := by
      filter_upwards [he',h.2.2.1.2.1] with y hy hsphere
      simpa only [hE _ _ hsphere] using hy.2
    simpa only [hE _ _ hx] using transfer (continuous_finsetSum S fun l _ ↦ (hEc l).abs) hω
  exact ⟨summable_of_sum_le (fun _ ↦ abs_nonneg _) (fun S ↦ (hb S).1),
    summable_of_sum_le (fun _ ↦ abs_nonneg _) (fun S ↦ (hb S).2),
    Real.tsum_le_of_sum_le (fun _ ↦ abs_nonneg _) (fun S ↦ (hb S).1),
    Real.tsum_le_of_sum_le (fun _ ↦ abs_nonneg _) (fun S ↦ (hb S).2)⟩

end YauGap.Selection
