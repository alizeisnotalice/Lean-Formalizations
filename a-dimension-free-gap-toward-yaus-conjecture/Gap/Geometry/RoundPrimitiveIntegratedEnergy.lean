module

public import Gap.Geometry.RoundFinitePrimitiveGreen

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint YauGap.Transport YauGap.Heat YauGap.Limit
open scoped ContDiff Topology InnerProductSpace ENNReal Interval

namespace YauGap.Geometry

variable {n : ℕ}

theorem round_heat_borel_positive_bound (hn : 0 < n) {g : Amb n → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, ‖x‖ = Real.sqrt n → g x ∈ Icc 0 C) {l : ℝ} (hl : 0 < l)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    heatApply (kernel n) l g x ∈ Icc 0 C := by
  have hm := bounded_round_measurable_toLp hg (fun y hy => (abs_of_nonneg (hC y hy).1).le.trans (hC y hy).2)
  have hL := hm.coeFn_toLp
  have hK := actual_heat_kernel hn
  refine ⟨?_,?_⟩
  · rw [heatApply,ite_eq_right hl.ne']
    exact integral_nonneg_of_ae ((round_support n).mono fun y hy =>
      mul_nonneg (kernel_positive hn hl hx hy).le (hC y hy).1)
  · refine (le_abs_self _).trans ?_
    rw [← round_heat_borel_congr hL hl x]
    apply round_heatKernel_apply_abs_le_ae hK (hm.toLp g) C _ hl hx
    filter_upwards [round_support n,hL] with y hy he
    rw [he,abs_of_nonneg (hC y hy).1]
    exact (hC y hy).2

set_option maxHeartbeats 3500000 in
/-- On a finite time window a positive Borel source gives an actual
round H² primitive. Testing its weak heat identity by its own value
bounds its Dirichlet energy by the supremum times the total source mass. -/
theorem round_primitive_integrated_energy (hn : 0 < n)
    (ν : Measure ℝ) [IsFiniteMeasure ν] {g : ℝ → Amb n → ℝ} (hg : Measurable (uncurry g))
    {L : ℝ → ℝ} (hL : Measurable L) (hL₀ : ∀ᵐ t ∂ν, 0 < L t)
    {C : ℝ} (hC : 0 ≤ C) (hC₀ : ∀ᵐ t ∂ν, ∀ x, ‖x‖ = Real.sqrt n → g t x ∈ Icc 0 C)
    (hUp : ∃ B ≥ 0, ∀ᵐ t ∂ν,L t ≤ B)
    {M : ℝ} (hM : 0 ≤ M) :
    let J t x := Transport.integrateHeat (L t) (round n) (g t) x
    let U x := ∫ t,J t x ∂ν
    (∀ x, ‖x‖ = Real.sqrt n → U x ≤ M) →
    ∃ z : RoundDomain n, roundH2Value z =ᵐ[round n] U ∧
      ‖roundH2Gradient z‖^2 ≤ M*(∫ t,∫ x,g t x ∂round n ∂ν) := by
  intro J U hSup
  let μ := round n
  let P t x := heatApply (kernel n) (L t) (g t) x
  let E x := ∫ t,g t x-P t x ∂ν
  obtain ⟨B,hB,hB'⟩ := hUp
  have hP : Measurable (uncurry P) := round_heat_borel_trajectory hg hL
  have hP₀ : ∀ᵐ t ∂ν, ∀ x, ‖x‖ = Real.sqrt n → P t x ∈ Icc 0 C := by
    filter_upwards [hL₀,hC₀] with t ht hg₀
    exact fun x hx => round_heat_borel_positive_bound hn (hg.comp (measurable_const.prodMk measurable_id)) hg₀ ht hx
  have hJ : Measurable (uncurry J) := by
    let K (q : (ℝ×Amb n)×ℝ) :=
      heatApply (kernel n) q.2 (g q.1.1) q.1.2
    have hK : Measurable K := by
      have hm : Measurable (fun q : ((ℝ×Amb n)×ℝ) × Amb n =>
          kernel n q.1.2 q.1.1.2 q.2*g q.1.1.1 q.2) :=
        (Transfer.kernel_measurable measurable_fst.snd measurable_fst.fst.snd measurable_snd).mul
          (hg.comp (measurable_fst.fst.fst.prodMk measurable_snd))
      let S : Set ((ℝ×Amb n)×ℝ) := {q | q.2 = 0}
      have hS : MeasurableSet S := measurable_snd (measurableSet_singleton 0)
      have hK' : Measurable (fun q : (ℝ×Amb n)×ℝ => ∫ y,kernel n q.2 q.1.2 y*g q.1.1 y ∂μ) :=
        ((hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable)
      simpa only [K,μ,heatApply,Function.uncurry,Function.comp_apply,show ∀ q : (ℝ×Amb n)×ℝ, q ∈ S ↔ q.2 = 0 from fun _ => Iff.rfl] using
        (hg.comp (measurable_fst.fst.prodMk measurable_fst.snd)).ite hS hK'
    let I := {q : (ℝ×Amb n)×ℝ | q.2 ∈ Ioo 0 (L q.1.1)}
    have hI : MeasurableSet I := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hL.comp measurable_fst.fst))
    have h := ((hK.indicator hI).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
    convert h using 1
    funext q
    change Transport.integrateHeat (L q.1) μ (g q.1) q.2 = _
    rw [Transport.integrateHeat,← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    exact ae_of_all _ fun l => by
      change (Ioo 0 (L q.1)).indicator _ l = I.indicator K (q,l)
      by_cases hl : l ∈ Ioo 0 (L q.1)
      · rw [indicator_of_mem hl,indicator_of_mem (show (q,l) ∈ I from hl)]
        simp only [K,μ,heatApply,ite_eq_right hl.1.ne',smul_eq_mul]
      · rw [indicator_of_notMem hl,indicator_of_notMem (show (q,l) ∉ I from hl)]
  have hJP : ∀ᵐ t ∂ν, ∀ x, ‖x‖ = Real.sqrt n → J t x ∈ Icc 0 (C*B) := by
    filter_upwards [hC₀,hL₀,hB'] with t hg₀ hl hlt
    intro x hx
    let α := (volume : Measure ℝ).restrict (Ioo 0 (L t))
    let F l := heatApply (kernel n) l (g t) x
    have hF : Measurable F := by
      have hs : Measurable (g t) := hg.comp (measurable_const.prodMk measurable_id)
      exact (round_heat_borel_trajectory (g := fun _ => g t) (hs.comp measurable_snd)
        (v := id) measurable_id).comp (measurable_id.prodMk measurable_const)
    have hFb : ∀ᵐ l ∂α, F l ∈ Icc 0 C := (ae_restrict_mem measurableSet_Ioo).mono
      fun l hr => round_heat_borel_positive_bound hn (hg.comp (measurable_const.prodMk measurable_id)) hg₀ hr.1 hx
    have he : J t x = ∫ l,F l ∂α := by
      unfold J Transport.integrateHeat
      exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun l hr => by
        simp only [F,heatApply,ite_eq_right hr.1.ne',smul_eq_mul])
    let : IsFiniteMeasure α := ⟨by unfold α; rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    have hi : Integrable F α := Integrable.of_bound hF.aestronglyMeasurable C
      (hFb.mono fun l hfl => (Real.norm_of_nonneg hfl.1).le.trans hfl.2)
    rw [he]
    refine ⟨integral_nonneg_of_ae (hFb.mono fun _ h => h.1),?_⟩
    have hV : α.real univ = L t := by
      unfold α Measure.real
      rw [Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hl.le]
    have hInt := integral_mono_ae hi (integrable_const C) (hFb.mono fun _ h => h.2)
    rw [integral_const,hV,smul_eq_mul] at hInt
    exact hInt.trans ((mul_le_mul_of_nonneg_right hlt hC).trans_eq (mul_comm _ _))
  have hUm : Measurable U := ((hJ.comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hEm : Measurable E := (((hg.sub hP).comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hU₀ (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ U x :=
    integral_nonneg_of_ae (hJP.mono fun t ht => (ht x hx).1)
  have hUb (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |U x| ≤ M := (abs_of_nonneg (hU₀ x hx)).le.trans (hSup x hx)
  have hEb (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |E x| ≤ 2*C*ν.real univ := by
    have hAE : ∀ᵐ t ∂ν, ‖g t x-P t x‖ ≤ 2*C := by
      filter_upwards [hC₀,hP₀] with t ht hp
      have h := norm_sub_le (g t x) (P t x)
      rw [Real.norm_of_nonneg (ht x hx).1,Real.norm_of_nonneg (hp x hx).1] at h
      exact h.trans (by linarith only [(ht x hx).2,(hp x hx).2])
    have h := (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (Integrable.of_bound
        ((hg.sub hP).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (2*C) hAE).norm
        (integrable_const _) hAE)
    rw [integral_const,smul_eq_mul,mul_comm] at h
    exact h
  let hUl := bounded_round_measurable_toLp hUm hUb
  let hEl := bounded_round_measurable_toLp hEm hEb
  have hEq (f : SmoothSphereTests n) :
      (∫ x,U x*(-lapS f.val x) ∂μ) = ∫ x,E x*f.val x ∂μ := by
    let G (q : ℝ×Amb n) := J q.1 q.2*(-lapS f.val q.2)
    let H (q : ℝ×Amb n) := (g q.1 q.2-P q.1 q.2)*f.val q.2
    have hD := (contDiff_lapS (SmoothSphereTests.smooth f)).continuous
    obtain ⟨R,hR⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn hD.continuousOn
    obtain ⟨S,hS⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
      (SmoothSphereTests.smooth f).continuous.continuousOn
    have hG₀ : Measurable G := hJ.mul (hD.measurable.neg.comp measurable_snd)
    have hG : Integrable G (ν.prod μ) := by
      apply Integrable.of_bound hG₀.aestronglyMeasurable (C*B*R)
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hG₀.norm measurable_const)).mpr
      filter_upwards [hJP] with t ht
      filter_upwards [round_support n] with x hx
      change ‖J t x*(-lapS f.val x)‖ ≤ _
      rw [norm_mul,Real.norm_of_nonneg (ht x hx).1,norm_neg]
      exact mul_le_mul (ht x hx).2 (hR _ (mem_sphere_zero_iff_norm.mpr hx)) (norm_nonneg _) (mul_nonneg hC hB)
    have hH : Integrable H (ν.prod μ) := by
      apply Integrable.of_bound ((hg.sub hP).mul ((SmoothSphereTests.smooth f).continuous.measurable.comp measurable_snd)).aestronglyMeasurable (2*C*S)
      apply (Measure.ae_prod_iff_ae_ae ((show Measurable (fun q => ‖H q‖) from
        ((hg.sub hP).mul ((SmoothSphereTests.smooth f).continuous.measurable.comp measurable_snd)).norm)
          |> fun h => measurableSet_le h measurable_const)).mpr
      filter_upwards [hC₀,hP₀] with t ht hp
      filter_upwards [round_support n] with x hx
      change ‖(g t x-P t x)*f.val x‖ ≤ _
      rw [norm_mul]
      refine mul_le_mul ((norm_sub_le _ _).trans ?_) (hS _ (mem_sphere_zero_iff_norm.mpr hx))
        (norm_nonneg _) (by positivity)
      rw [Real.norm_of_nonneg (ht x hx).1,Real.norm_of_nonneg (hp x hx).1]
      linarith only [(ht x hx).2,(hp x hx).2]
    unfold U E
    simp_rw [← integral_mul_const]
    have hG' : Integrable (uncurry (fun x t => J t x*(-lapS f.val x))) (μ.prod ν) := hG.swap
    have hH' : Integrable (uncurry (fun x t => (g t x-P t x)*f.val x)) (μ.prod ν) := hH.swap
    rw [integral_integral_swap hG',integral_integral_swap hH']
    apply integral_congr_ae
    filter_upwards [hL₀,hC₀] with t hl ht
    exact round_primitive_borel_green hn (hg.comp (measurable_const.prodMk measurable_id)) hC
      (fun x hx => (abs_of_nonneg (ht x hx).1).le.trans (ht x hx).2) f hl
  obtain ⟨z,hz,hzD⟩ := round_l2_laplacian hn (hUl.toLp U) (hEl.toLp E) (fun f => by
    let v := smoothRoundH2 μ (round_support n) f.val f.property
    change ⟪hUl.toLp U,roundH2D n v⟫_ℝ = ⟪hEl.toLp E,roundH2Value v⟫_ℝ
    rw [L2.inner_def,L2.inner_def]
    have he := hEq f
    refine (integral_congr_ae ?_).trans (he.trans (integral_congr_ae ?_))
    · filter_upwards [hUl.coeFn_toLp,roundH2D_smooth_ae f.property] with x hx hy
      rw [hx,hy]
      exact mul_comm _ _
    · filter_upwards [hEl.coeFn_toLp,(memLp_roundSupport (round_support n)
        (SmoothSphereTests.smooth f).continuous).coeFn_toLp] with x hx hy
      change roundH2Value v x = f.val x at hy
      rw [hx,hy]
      exact mul_comm _ _)
  have hz' : roundH2Value z =ᵐ[μ] U := hz ▸ hUl.coeFn_toLp
  refine ⟨z,hz',?_⟩
  rw [round_graph_gradient_energy hn,hz,hzD,L2.inner_def]
  have hIE : (∫ x,⟪(hEl.toLp E) x,(hUl.toLp U) x⟫_ℝ ∂μ) = ∫ x,U x*E x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hEl.coeFn_toLp,hUl.coeFn_toLp] with x hx hy
    change ⟪(hEl.toLp E) x,(hUl.toLp U) x⟫_ℝ = U x*E x
    rw [hx,hy]
    rfl
  rw [hIE]
  have hE' : (∫ x,U x*E x ∂μ) ≤ (∫ x,M*(∫ t,g t x ∂ν) ∂μ) := by
    apply integral_mono_ae
    · exact hUl.integrable_mul hEl
    · have hi : Integrable (fun x => ∫ t,g t x ∂ν) μ := by
        apply Integrable.of_bound ((hg.comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν := ν)).aestronglyMeasurable (C*ν.real univ)
        filter_upwards [round_support n] with x hx
        exact norm_integral_le_of_norm_le_const (hC₀.mono fun t ht =>
          (Real.norm_of_nonneg (ht x hx).1).le.trans (ht x hx).2)
      exact hi.const_mul M
    · filter_upwards [round_support n] with x hx
      have hB₀ : Integrable (fun t => g t x) ν := Integrable.of_bound
        (hg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable C
        (hC₀.mono fun t ht => (Real.norm_of_nonneg (ht x hx).1).le.trans (ht x hx).2)
      have hE₀ : E x ≤ ∫ t,g t x ∂ν := by
        have hP₁ : Integrable (fun t => P t x) ν := Integrable.of_bound
          (hP.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable C
          (hP₀.mono fun t ht => (Real.norm_of_nonneg (ht x hx).1).le.trans (ht x hx).2)
        exact integral_mono_ae (hB₀.sub hP₁) hB₀ (hP₀.mono fun t ht => sub_le_self _ (ht x hx).1)
      exact (mul_le_mul_of_nonneg_left hE₀ (hU₀ x hx)).trans
        (mul_le_mul_of_nonneg_right (hSup x hx) (integral_nonneg_of_ae (hC₀.mono fun t ht => (ht x hx).1)))
  refine hE'.trans_eq ?_
  have hi : Integrable (uncurry g) (ν.prod μ) := by
    apply Integrable.of_bound hg.aestronglyMeasurable C
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hg.norm measurable_const)).mpr ?_
    filter_upwards [hC₀] with t ht
    exact (round_support n).mono fun x hx => (Real.norm_of_nonneg (ht x hx).1).le.trans (ht x hx).2
  rw [integral_const_mul,← integral_integral_swap hi]

end YauGap.Geometry
