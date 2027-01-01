module

public import Gap.Angular.BorelLocalizedCurl
public import Gap.Selection.RankOneWeakSource

open MeasureTheory Filter Set InnerProductSpace Metric
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

variable {n : ℕ}

/-- A localized time-dependent actual L² vector source yields a measurable rank-one dual
trajectory through the exact rotation-equivariant embedding. -/
theorem variable_weighted_vector_trajectory {X : Type*} [MeasurableSpace X]
    (hn : 0 < n) {R : X → Amb n → Amb n} (hRm : Measurable (Function.uncurry R))
    {χ : X → Amb n → ℝ} (hχm : Measurable (Function.uncurry χ))
    (hχB : ∀ t x, ‖χ t x‖ ≤ 1) {l : X → ℝ} (hlm : Measurable l) (hl : ∀ t, 0 < l t)
    {U : Set X} (hU : MeasurableSet U) {S : X → Set (Amb n)}
    (hR : ∀ t, MemLp (R t) 2 (round n))
    (hSupport : ∀ t ∈ U, ∀ᵐ x ∂round n, x ∉ S t → χ t x = 0 ∨ R t x = 0)
    (N : X → ℝ) (hN : ∀ t ∈ U, 0 ≤ N t)
    (hBound : ∀ t ∈ U, RankOne.DualBound (l t) (fun x ↦ χ t x • R t x) (N t)) :
    ∃ Y : (t : X) → rankThreeSobolevSpace n (l t),
      Measurable (fun t ↦ ‖Y t‖^2) ∧
      (∀ F : SmoothRankThreeFields n, Measurable (fun t ↦ ⟪Y t,rankThreeSobolevJet n (l t) F⟫_ℝ)) ∧
      (∀ t ∈ U, ‖Y t‖ ≤ N t*Real.sqrt 2 ∧ RankOne.IsWeakVector hn (Y t) ∧
        RankOne.WeakVectorSupported (Y t) (S t)) ∧
      (∀ t ∈ U, ∀ V : RankOne.SmoothTangent n,
        ⟪Y t,rankThreeSobolevJet n (l t) (RankOne.smoothEmbed n V)⟫_ℝ =
          ∫ x,χ t x*⟪R t x,V.val x⟫_ℝ ∂round n) ∧ ∀ t ∉ U, Y t = 0 := by
  classical
  let μ := round n
  have hVi (t : X) (V : RankOne.SmoothTangent n) : Integrable (fun x ↦ ⟪R t x,V.val x⟫_ℝ) μ := by
    have hV := memLp_roundSupport (round_support n) (RankOne.smoothTangent V).1.continuous
    have hI : Integrable (fun x ↦ ⟪((hR t).toLp (R t)) x,(hV.toLp V.val) x⟫_ℝ) μ :=
      L2.integrable_inner ((hR t).toLp (R t)) (hV.toLp V.val)
    refine hI.congr ?_
    filter_upwards [(hR t).coeFn_toLp,hV.coeFn_toLp] with x hx hy
    rw [hx,hy]
  have hχa (t : X) : AEStronglyMeasurable (χ t) μ :=
    (hχm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hWi (t : X) (V : RankOne.SmoothTangent n) :
      Integrable (fun x ↦ χ t x*⟪R t x,V.val x⟫_ℝ) μ :=
    (hVi t V).bdd_mul (hχa t) (ae_of_all _ (hχB t))
  let F (t : X) : RankOne.SmoothTangent n →ₗ[ℝ] ℝ :=
    { toFun := fun V ↦ ∫ x,χ t x*⟪R t x,V.val x⟫_ℝ ∂μ
      map_add' := by
        intro V W
        change (∫ x,χ t x*⟪R t x,V.val x+W.val x⟫_ℝ ∂μ) = _
        simp_rw [inner_add_right,mul_add]
        exact integral_add (hWi t V) (hWi t W)
      map_smul' := by
        intro a V
        change (∫ x,χ t x*⟪R t x,a • V.val x⟫_ℝ ∂μ) = a*(∫ x,χ t x*⟪R t x,V.val x⟫_ℝ ∂μ)
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [real_inner_smul_right]; ring) }
  have hEx (t : X) (ht : t ∈ U) :=
    RankOne.exists_weakVector_supported hn (hl t) (F t) (hN t ht)
      (fun V ↦ by
        have hv := hBound t ht V.val (RankOne.smoothTangent V).1 (RankOne.smoothTangent V).2
        change |∫ x,⟪χ t x • R t x,V.val x⟫_ℝ ∂μ| ≤ _ at hv
        change |∫ x,χ t x*⟪R t x,V.val x⟫_ℝ ∂μ| ≤ _
        simpa only [real_inner_smul_left] using hv) (S := S t)
      (fun V hz ↦ by
        change (∫ x,χ t x*⟪R t x,V.val x⟫_ℝ ∂μ) = 0
        rw [← integral_zero (μ := μ) (G := ℝ)]
        apply integral_congr_ae
        filter_upwards [round_support n,hSupport t ht] with x hx hOut
        by_cases hs : x ∈ S t
        · have hxR : x ∈ sphere (0 : Amb n) (Real.sqrt n) := by rwa [Metric.mem_sphere,dist_zero_right]
          have hv : V.val x = 0 := (hz x hs).eq_of_nhdsWithin hxR
          change χ t x*⟪R t x,V.val x⟫_ℝ = 0
          rw [hv,inner_zero_right,mul_zero]
        · change χ t x*⟪R t x,V.val x⟫_ℝ = 0
          rcases hOut hs with hχ | hR
          · rw [hχ,zero_mul]
          · rw [hR,inner_zero_left,mul_zero])
  let Y (t : X) := if ht : t ∈ U then (hEx t ht).choose else 0
  have hPair (t : X) (V : RankOne.SmoothTangent n) :
      ⟪Y t,rankThreeSobolevJet n (l t) (RankOne.smoothEmbed n V)⟫_ℝ =
        if t ∈ U then F t V else 0 := by
    by_cases ht : t ∈ U
    · dsimp only [Y]
      rw [dite_eq_left ht,ite_eq_left ht]
      exact (hEx t ht).choose_spec.2.2.2 V
    · simp only [Y,dite_eq_right ht,ite_eq_right ht,inner_zero_left]
  have hPairT (t : X) (W : SmoothRankThreeFields n) :
      ⟪Y t,rankThreeSobolevJet n (l t) W⟫_ℝ =
        if t ∈ U then F t (RankOne.tangentReduce hn W) else 0 := by
    by_cases ht : t ∈ U
    · have hV : RankOne.IsWeakVector hn (Y t) := by
        dsimp only [Y]
        rw [dite_eq_left ht]
        exact (hEx t ht).choose_spec.2.1
      rw [hV W]
      exact hPair t (RankOne.tangentReduce hn W)
    · simp only [Y,dite_eq_right ht,ite_eq_right ht,inner_zero_left]
  have hIntMeas (V : RankOne.SmoothTangent n) : Measurable (fun t ↦ F t V) := by
    have hVm : Measurable (fun z : X × Amb n ↦ V.val z.2) :=
      (RankOne.smoothTangent V).1.continuous.measurable.comp measurable_snd
    exact (hχm.mul (hRm.inner hVm)).stronglyMeasurable.integral_prod_right'.measurable
  have hBorel (W : SmoothRankThreeFields n) : Measurable (fun t ↦ ⟪Y t,rankThreeSobolevJet n (l t) W⟫_ℝ) := by
    simp_rw [hPairT]
    exact (hIntMeas (RankOne.tangentReduce hn W)).ite hU measurable_const
  refine ⟨Y,(rankThree_variable_norm_measurable hlm hl Y hBorel).pow_const 2,hBorel,?_,
    (fun t ht V ↦ (hPair t V).trans (ite_eq_left ht)),fun t ht ↦ by simp only [Y,dite_eq_right ht]⟩
  intro t ht
  dsimp only [Y]
  rw [dite_eq_left ht]
  exact ⟨(hEx t ht).choose_spec.1,(hEx t ht).choose_spec.2.1,(hEx t ht).choose_spec.2.2.1⟩

end YauGap.Geometry
