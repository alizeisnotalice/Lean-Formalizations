module

public import Gap.Angular.WeakCurlUniformCutoff
public import Gap.Geometry.WeakCurlCostMeasurable

open MeasureTheory Filter Set InnerProductSpace Metric
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Fixed physical weak loads paired against jointly Borel bounded cutoffs
have Borel scalar time pairings. The original weak derivatives may use their
usual almost-everywhere representatives. -/
theorem weighted_normalCurl_pairing_borel {X : Type*} [MeasurableSpace X]
    (h : SmoothPair ρ A) {g : Amb n → ℝ} {d : Amb n → Amb n} (hg : VolumeHOne g d)
    {χ : X → Amb n → ℝ} (hχm : Measurable (Function.uncurry χ)) (F : SmoothRankThreeFields n) :
    Measurable (fun t ↦ ∫ x,χ t x*normalTensorSobolevPair ρ g A d F.val x ∂round n) := by
  let W := normalTensorSobolevPair ρ g A d F.val
  have hWi : Integrable W (round n) := normalTensorSobolevPair_integrable h hg F
  let W₀ := hWi.aestronglyMeasurable.mk W
  have hW₀ := hWi.aestronglyMeasurable.stronglyMeasurable_mk
  have hWm : Measurable (fun z : X × Amb n ↦ W₀ z.2) := hW₀.measurable.comp measurable_snd
  have hP : StronglyMeasurable (fun z : X × Amb n ↦ χ z.1 z.2*W₀ z.2) :=
    (hχm.mul hWm).stronglyMeasurable
  have ht := hP.integral_prod_right' (ν := round n)
  have he (t : X) : (∫ x,χ t x*W x ∂round n) = ∫ x,χ t x*W₀ x ∂round n :=
    integral_congr_ae (hWi.aestronglyMeasurable.ae_eq_mk.mono fun x hx ↦ congrArg (fun z ↦ χ t x*z) hx)
  change Measurable (fun t ↦ ∫ x,χ t x*W x ∂round n)
  simp_rw [he]
  exact ht.measurable

/-- The supported localizations of an actual weak curl form a measurable
family of squared physical dual norms, with the exact cutoff pairing and
the same time-dependent estimates. -/
theorem weighted_normalCurl_trajectory {X : Type*} [MeasurableSpace X]
    (hn : 0 < n) (h : SmoothPair ρ A) {g : Amb n → ℝ} {d : Amb n → Amb n} (hg : VolumeHOne g d)
    {χ : X → Amb n → ℝ} (hχm : Measurable (Function.uncurry χ))
    (hχB : ∀ t x, ‖χ t x‖ ≤ 1) {l : X → ℝ} (hlm : Measurable l) (hl : ∀ t, 0 < l t)
    {U : Set X} (hU : MeasurableSet U) {S : X → Set (Amb n)}
    (hSupport : ∀ t ∈ U, ∀ x, ‖x‖ = Real.sqrt n → x ∉ S t → χ t x = 0)
    (N : X → ℝ) (hN : ∀ t ∈ U, 0 ≤ N t)
    (hBound : ∀ t ∈ U, ∀ F : SmoothRankThreeFields n,
      |∫ x,χ t x*normalTensorSobolevPair ρ g A d F.val x ∂round n| ≤ N t*‖rankThreeSobolevJet n (l t) F‖) :
    ∃ Y : (t : X) → rankThreeSobolevSpace n (l t),
      Measurable (fun t ↦ ‖Y t‖^2) ∧
      (∀ t ∈ U, ‖Y t‖ ≤ N t ∧ RankThreeDistributionSupported (Y t) (S t)) ∧
      (∀ t ∈ U, ∀ F : SmoothRankThreeFields n, ⟪rankThreeSobolevJet n (l t) F,Y t⟫_ℝ =
        ∫ x,χ t x*normalTensorSobolevPair ρ g A d F.val x ∂round n) ∧ ∀ t ∉ U, Y t = 0 := by
  classical
  have hχM (t : X) : AEStronglyMeasurable (χ t) (round n) :=
    (hχm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hExists (t : X) (ht : t ∈ U) :
      ∃ Y : rankThreeSobolevSpace n (l t), ‖Y‖ ≤ N t ∧
        ∀ F : SmoothRankThreeFields n, ⟪rankThreeSobolevJet n (l t) F,Y⟫_ℝ =
          ∫ x,χ t x*normalTensorSobolevPair ρ g A d F.val x ∂round n := by
    let L := weakNormalCurlWithWeightOnTests ρ g A d (χ t) hn h hg (hχM t)
      (ae_of_all _ fun x ↦ hχB t x)
    exact exists_hilbert_test_of_linear_bound (rankThreeSobolevJet n (l t)) L (hN t ht) (hBound t ht)
  let Y (t : X) := if ht : t ∈ U then (hExists t ht).choose else 0
  have hPair (t : X) (F : SmoothRankThreeFields n) : ⟪rankThreeSobolevJet n (l t) F,Y t⟫_ℝ =
      if t ∈ U then ∫ x,χ t x*normalTensorSobolevPair ρ g A d F.val x ∂round n else 0 := by
    by_cases ht : t ∈ U
    · dsimp only [Y]
      rw [dite_eq_left ht,ite_eq_left ht]
      exact (hExists t ht).choose_spec.2 F
    · simp only [Y,dite_eq_right ht,ite_eq_right ht,inner_zero_right]
  have hBorel (F : SmoothRankThreeFields n) :
      Measurable (fun t ↦ ⟪Y t,rankThreeSobolevJet n (l t) F⟫_ℝ) := by
    have he : (fun t ↦ ⟪Y t,rankThreeSobolevJet n (l t) F⟫_ℝ) =
        fun t ↦ if t ∈ U then ∫ x,χ t x*normalTensorSobolevPair ρ g A d F.val x ∂round n else 0 :=
      funext fun t ↦ (real_inner_comm (rankThreeSobolevJet n (l t) F) (Y t)).trans (hPair t F)
    rw [he]
    exact (weighted_normalCurl_pairing_borel h hg hχm F).ite hU measurable_const
  refine ⟨Y,(rankThree_variable_norm_measurable hlm hl Y hBorel).pow_const 2,?_,
    (fun t ht F ↦ (hPair t F).trans (ite_eq_left ht)),fun t ht ↦ by simp only [Y,dite_eq_right ht]⟩
  intro t ht
  constructor
  · dsimp only [Y]
    rw [dite_eq_left ht]
    exact (hExists t ht).choose_spec.1
  · intro F hF
    rw [real_inner_comm,hPair,ite_eq_left ht]
    rw [← integral_zero (μ := round n) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    by_cases hxS : x ∈ S t
    · have hx' : x ∈ sphere (0 : Amb n) (Real.sqrt n) := by rwa [Metric.mem_sphere,dist_zero_right]
      have hZ : F.val x = 0 := (hF x hxS).eq_of_nhdsWithin hx'
      unfold normalTensorSobolevPair
      simp [hZ,wedgeTestVector_pair]
    · change χ t x*normalTensorSobolevPair ρ g A d F.val x = 0
      rw [hSupport t ht x hx hxS,zero_mul]

end YauGap.Geometry
