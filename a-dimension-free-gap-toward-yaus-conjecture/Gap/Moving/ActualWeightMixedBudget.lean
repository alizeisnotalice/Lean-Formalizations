module

public import Gap.Moving.ActualRetainedPrimitiveBorel
public import Gap.Moving.ActualObstacleRelativeTimeBudget
public import Gap.Moving.ActualPrimitiveMeasurable
public import Gap.Moving.ActualCentralProfileBand
public import Gap.Moving.MovingMixedEnergyCosts
public import Gap.Moving.LogTimeScoreProduct

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Selection YauGap.Comparison

set_option maxHeartbeats 5200000 in
/-- The first mixed term, when the derivative hits the original
obstacle, is controlled by its W5 energy, the time-identity energy and
the original W18a gradient error on the same receiving law. -/
theorem actual_weight_mixed_log_budget {n : ℕ} {ρ W : Amb n → ℝ}
    {A : Amb n → End n} {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M (c/768) (768*C) T) (hc : 0 < c) (hcc : c ≤ C)
    (hW : Charge W) (hWL : W =ᵐ[weighted ρ] obstacleWeight b (weightedH2Value B.p B.u))
    {K : ℝ} (hqK : ‖weightedH2Value B.p B.q‖^2 ≤ K)
    (hE : (∫ x,⟪A x (roundH2Gradient B.u x),roundH2Gradient B.u x⟫_ℝ ∂weighted ρ) ≤ 9*K) :
    let τ := weighted ρ
    let W₀ := obstacleWeight b (weightedH2Value B.p B.u)
    let dW := obstacleWeightedGrad b B.p B.u
    let H t := W₀-sharpHighObstacleWeight s t b B.p B.u (B.scale t)
    let J t x := stressHeatPrimitiveGradient τ (H t) t (cutoffTime t) x
    let h := actualCentralProfile c C
    let E t x := h (scalePrimitive B.scale t x/s)*
      ⟪A x (scalePrimitiveGradient B.scale t x),scalePrimitiveGradient B.scale t x⟫_ℝ/B.scale t x
    let U := (∫⁻ w in Iic (Real.log T), ∫⁻ x, ENNReal.ofReal (E (Real.exp w) x) ∂B.law)
    let V := (∫⁻ w in Iic (Real.log T), ∫⁻ x, ENNReal.ofReal
      (‖scalePrimitiveGradient B.scale (Real.exp w) x-J (Real.exp w) x‖^2)
      ∂B.law.restrict (B.central (Real.exp w)))
    (∫⁻ w in Iic (Real.log T), ∫⁻ x, ENNReal.ofReal
      |h (scalePrimitive B.scale (Real.exp w) x/s)*⟪A x (dW x),J (Real.exp w) x⟫_ℝ| ∂τ) ≤
      (ENNReal.ofReal (commonBandLength (c/768) (768*C)*(144*M^2*K)))^(1/2:ℝ)*
        ((ENNReal.ofReal (2*(768*C)*s))*U+2*V)^(1/2:ℝ) := by
  let τ := weighted ρ
  let W₀ := obstacleWeight b (weightedH2Value B.p B.u)
  let dW := obstacleWeightedGrad b B.p B.u
  let D := fun x => (W₀ x)⁻¹ • dW x
  let H t := W₀-sharpHighObstacleWeight s t b B.p B.u (B.scale t)
  let J t x := stressHeatPrimitiveGradient τ (H t) t (cutoffTime t) x
  let h := actualCentralProfile c C
  let E t x := h (scalePrimitive B.scale t x/s)*
      ⟪A x (scalePrimitiveGradient B.scale t x),scalePrimitiveGradient B.scale t x⟫_ℝ/B.scale t x
  let : IsFiniteMeasure B.law := B.finite
  have hσ := obstacleMeasure_support B.p pair B.u b
  have hτ := pair.2.2.1.2.1
  have hBτ : B.law = τ.withDensity (fun x => ENNReal.ofReal (W₀ x)) := rfl
  have hBτ' : B.law = τ.withDensity (fun x => ENNReal.ofReal (W x)) := by
    rw [hBτ]
    exact withDensity_congr_ae (hWL.symm.mono fun x hx => congrArg ENNReal.ofReal hx)
  have hac : B.law ≪ τ := hBτ ▸ withDensity_absolutelyContinuous _ _
  have huM : ∀ᵐ y ∂τ, weightedH2Value B.p B.u y ≤ M := by
    filter_upwards [obstacle_solution_below hn B.p pair B.hs.le B.hε.le B.hu,B.hq] with y hy hq
    exact hy.trans ((le_abs_self _).trans hq)
  have hdW := (obstacleWeightedGrad_integrable B.p pair B.u (b := b) huM).aestronglyMeasurable.aemeasurable
  let dW₀ := hdW.mk dW
  let D₀ := fun x => (W x)⁻¹ • dW₀ x
  have hD₀ : Measurable D₀ := hW.meas.inv.smul hdW.measurable_mk
  have hDE : D₀ =ᵐ[τ] D := by
    filter_upwards [hdW.ae_eq_mk,hWL] with x h₁ h₂
    change (W x)⁻¹ • dW₀ x = (W₀ x)⁻¹ • dW x
    change (W x)⁻¹ • dW₀ x = (W₀ x)⁻¹ • dW x
    change dW x = dW₀ x at h₁
    change W x = W₀ x at h₂
    rw [h₂,← h₁]
  have hD₁ : ∀ x, W₀ x • D x = dW x := by
    intro x
    by_cases hz : W₀ x = 0
    · have hpow : (max (weightedH2Value B.p B.u x-b) 0)^4 = 0 := hz
      have hzero := (pow_eq_zero_iff (by norm_num : (4:ℕ) ≠ 0)).mp hpow
      simp [D,hz,dW,obstacleWeightedGrad,hzero]
    · unfold D
      rw [smul_smul,mul_inv_cancel₀ hz,one_smul]
  obtain ⟨P,hP,hPE⟩ := actual_primitive_value_gradient_measurable hn B.p pair B.hs B.hε B.hb
    B.hM B.u B.q B.hq B.hq₀ B.hu T B.hTU
  obtain ⟨Q,hQ,hQE⟩ := actual_retained_primitive_borel B hW hWL
  obtain ⟨S,hS,hSE⟩ := exists_measurable_actual_band hn B.p pair B.hs B.hε B.hb B.hM B.u B.q
    B.hq B.hq₀ B.hu (c/768) (768*C) T B.hTU
  let v₀ : ℝ → Amb n → ℝ := fun t x => if t ∈ Ioo 0 (ε^2/32) then B.scale t x else 0
  have hv₀ : Measurable (uncurry v₀) := actual_single_scale_strip_borel hn B.p pair (b := b) B.hs
    B.hε B.hM B.u B.q B.hq B.hu
  let f := fun z : ℝ × Amb n => h ((P z).1/s)
  let Dv := fun z : ℝ × Amb n => (P z).2
  let A₀ := fun z : ℝ × Amb n => A z.2 (D₀ z.2)
  let Av := fun z : ℝ × Amb n => A z.2 (Dv z)
  have hF : Measurable f :=
    (movingCentralProfile_smooth (c/192) (c/96) (4*C) (8*C)).continuous.measurable.comp (hP.fst.div_const _)
  have hdV : Measurable Dv := hP.snd
  have hAct : Continuous (fun q : End n × Amb n => q.1 q.2) := continuous_fst.clm_apply continuous_snd
  have haA : Measurable (fun z : ℝ × Amb n => A z.2) := pair.2.1.continuous.measurable.comp measurable_snd
  have ha₀ : Measurable A₀ := hAct.measurable.comp (haA.prodMk (hD₀.comp measurable_snd))
  have hav : Measurable Av := hAct.measurable.comp (haA.prodMk hdV)
  let U₀ := S.indicator (fun z => ENNReal.ofReal ⟪A₀ z,D₀ z.2⟫_ℝ)
  let V₁ := fun z : ℝ × Amb n => ENNReal.ofReal (f z*⟪Av z,Dv z⟫_ℝ/v₀ z.1 z.2)
  let V₂ := S.indicator (fun z : ℝ × Amb n => ENNReal.ofReal (‖Dv z-Q z‖^2))
  let K₀ := fun z : ℝ × Amb n => ENNReal.ofReal |f z*⟪A₀ z,Q z⟫_ℝ|
  let U := fun w x => U₀ (Real.exp w,x)
  let V := fun w x => ENNReal.ofReal (2*(768*C)*s)*V₁ (Real.exp w,x)+2*V₂ (Real.exp w,x)
  let Z := fun w x => K₀ (Real.exp w,x)
  have hU₀ : Measurable U₀ := (ha₀.inner (hD₀.comp measurable_snd)).ennreal_ofReal.indicator hS
  have hV₁ : Measurable V₁ := ((hF.mul (hav.inner hdV)).div hv₀).ennreal_ofReal
  have hV₂ : Measurable V₂ := ((hdV.sub hQ).norm.pow_const 2).ennreal_ofReal.indicator hS
  have hK₀ : Measurable K₀ := (continuous_abs.measurable.comp (hF.mul (ha₀.inner hQ))).ennreal_ofReal
  have hExp : Measurable (fun z : ℝ × Amb n => (Real.exp z.1,z.2)) :=
    (Real.continuous_exp.measurable.comp measurable_fst).prodMk measurable_snd
  have hUm : Measurable (uncurry U) := hU₀.comp hExp
  have hVm : Measurable (uncurry V) := ((measurable_const.mul hV₁).add
    (measurable_const.mul hV₂)).comp hExp
  have hZm : Measurable (uncurry Z) := hK₀.comp hExp
  have ht (w : ℝ) (hw : w ≤ Real.log T) : Real.exp w ∈ Ioc 0 T :=
    ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
  have hμ := hσ.and (hac.ae_le hDE)
  have hEq (w : ℝ) (hw : w ≤ Real.log T) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (hDx : D₀ x = D x) :
      Z w x = ENNReal.ofReal |h (scalePrimitive B.scale (Real.exp w) x/s)*
        ⟪A x (D x),J (Real.exp w) x⟫_ℝ| ∧
      V₁ (Real.exp w,x) = ENNReal.ofReal (E (Real.exp w) x) := by
    have hvE : v₀ (Real.exp w) x = B.scale (Real.exp w) x :=
      ite_eq_left ⟨(ht w hw).1,by linarith only [(B.small (ht w hw)).1,(ht w hw).1]⟩
    unfold Z K₀ V₁ f A₀ Av Dv E
    rw [hPE _ (ht w hw) x hx,hQE _ (ht w hw) x,hDx,hvE]
    exact ⟨rfl,rfl⟩
  have hUE (w : ℝ) (hw : w ≤ Real.log T) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (hDx : D₀ x = D x) :
      U w x = (B.central (Real.exp w)).indicator (fun x => ENNReal.ofReal ⟪A x (D x),D x⟫_ℝ) x := by
    unfold U U₀ A₀
    have he := hSE _ (ht w hw) x hx
    by_cases hX : x ∈ B.central (Real.exp w)
    · rw [indicator_of_mem (he.mpr hX),indicator_of_mem hX]
      change ENNReal.ofReal ⟪A x (D₀ x),D₀ x⟫_ℝ = _
      rw [hDx]
    · rw [indicator_of_notMem (fun hh => hX (he.mp hh)),indicator_of_notMem hX]
  have hVE (w : ℝ) (hw : w ≤ Real.log T) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      V₂ (Real.exp w,x) = (B.central (Real.exp w)).indicator
        (fun x => ENNReal.ofReal (‖scalePrimitiveGradient B.scale (Real.exp w) x-J (Real.exp w) x‖^2)) x := by
    unfold V₂ Dv
    have he := hSE _ (ht w hw) x hx
    by_cases hX : x ∈ B.central (Real.exp w)
    · rw [indicator_of_mem (he.mpr hX),indicator_of_mem hX,hPE _ (ht w hw) x hx,hQE _ (ht w hw) x]
      rfl
    · rw [indicator_of_notMem (fun hh => hX (he.mp hh)),indicator_of_notMem hX]
  have hC₀ := hc.trans_le hcc
  have hL : 0 ≤ 2*(768*C)*s := by have := B.hs; positivity
  have hPoint : ∀ᵐ w ∂volume.restrict (Iic (Real.log T)), ∀ᵐ x ∂B.law,
      Z w x ^ 2 ≤ U w x*V w x := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
    filter_upwards [hμ] with x ⟨hx,hDx⟩
    let t := Real.exp w
    let z := scalePrimitive B.scale t x/s
    have hSmall : (768*C)*(2^52:ℝ)*t^48 ≤ 1 := by
      calc
        _ ≤ Real.exp 1920000*((768*C)*(2^52:ℝ)*t^48) :=
          le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by norm_num))
        _ = _ := by ring
        _ ≤ _ := (B.small (ht w hw)).2
    have hBand := actual_central_profile_band hn B.p pair B.hs B.hε B.hb B.hM B.u B.q
      B.hq B.hq₀ B.hu (ht w hw).1 (B.small (ht w hw)).1 hc hcc hSmall hx
    have hh : h z ∈ Icc (0:ℝ) 1 := movingCentralProfile_bounds _ _ _ _ _
    obtain ⟨hZ,hE'⟩ := hEq w hw x hx hDx
    rw [hZ]
    by_cases hz : h z = 0
    · change (ENNReal.ofReal (abs (h z * (_ : ℝ)))) ^ 2 ≤ _
      rw [hz,zero_mul,abs_zero,ENNReal.ofReal_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
      exact bot_le
    · have hxB : x ∈ B.central t := hBand.2 (lt_of_le_of_ne hh.1 (Ne.symm hz))
      have hA := (pair.2.2.2 x hx).2.1
      have hv : 0 < B.scale t x := (actual_temporal_moving_scale hn B.p pair B.hs B.hε B.hb B.hM B.u B.q
        B.hq B.hq₀ B.hu (ht w hw).1 (B.small (ht w hw)).1 hx).1
      have hE₀ : 0 ≤ E t x := div_nonneg (mul_nonneg hh.1 (hA.2.2.1 _)) hv.le
      rw [hUE w hw x hx hDx,indicator_of_mem hxB]
      unfold V
      let u := ‖scalePrimitiveGradient B.scale t x-J t x‖^2
      have hu : 0 ≤ u := sq_nonneg _
      have hTwo : (2:ℝ≥0∞)*ENNReal.ofReal u = ENNReal.ofReal (2*u) := by
        calc
          _ = ENNReal.ofReal (2:ℝ)*ENNReal.ofReal u := congrArg (· * ENNReal.ofReal u) (by norm_num)
          _ = _ := (ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)).symm
      rw [hE',hVE w hw x hx,indicator_of_mem hxB,
        ← ENNReal.ofReal_mul hL,hTwo,
        ← ENNReal.ofReal_add (mul_nonneg hL hE₀) (mul_nonneg (by norm_num) (sq_nonneg _)),
        ← ENNReal.ofReal_mul (hA.2.2.1 _),← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
      apply ENNReal.ofReal_le_ofReal
      have he := moving_normalized_weight_mixed_sq (w := D x) (u := scalePrimitiveGradient B.scale t x)
        (j := J t x) hA hh hv hxB.2
      exact he
  have hCS := logTime_score_product (σ := B.law) (Real.log T) hZm hUm hVm hPoint
  have hUE' : (∫⁻ w in Iic (Real.log T), ∫⁻ x, U w x ∂B.law) ≤
      ENNReal.ofReal (commonBandLength (c/768) (768*C)*(144*M^2*K)) := by
    have hO := actual_obstacle_relative_time_budget B hqK hE
    refine le_trans (le_of_eq ?_) hO
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
    rw [← lintegral_indicator (B.measurable_central (ht w hw))]
    exact lintegral_congr_ae (hμ.mono fun x hx => hUE w hw x hx.1 hx.2)
  have hZE : (∫⁻ w in Iic (Real.log T), ∫⁻ x, Z w x ∂B.law) =
      ∫⁻ w in Iic (Real.log T), ∫⁻ x, ENNReal.ofReal
      |h (scalePrimitive B.scale (Real.exp w) x/s)*⟪A x (dW x),J (Real.exp w) x⟫_ℝ| ∂τ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
    have hz₀ : Measurable (fun x => Z w x) := by
      let f : Amb n → ℝ × Amb n := fun x => (Real.exp w,x)
      have hf : Measurable f := measurable_const.prodMk measurable_id
      change Measurable (K₀ ∘ f)
      exact hK₀.comp hf
    have hwEq : (∫⁻ x, Z w x ∂B.law) = ∫⁻ x, ENNReal.ofReal (W x)*Z w x ∂τ := by
      exact (congrArg (fun μ => ∫⁻ x,Z w x ∂μ) hBτ').trans
        (lintegral_withDensity_eq_lintegral_mul τ hW.meas.ennreal_ofReal hz₀)
    rw [hwEq]
    apply lintegral_congr_ae
    filter_upwards [hτ,hDE,hWL] with x hx hdX hWX
    have hW₁ : 0 ≤ W x := hW.pos _ hx
    change ENNReal.ofReal (W x)*Z w x = _
    have hz := (hEq w hw x hx hdX).1
    let f := h (scalePrimitive B.scale (Real.exp w) x/s)
    let j := J (Real.exp w) x
    have hT : W x*(f*⟪A x (D x),j⟫_ℝ) = f*⟪A x (dW x),j⟫_ℝ := by
      rw [mul_left_comm,hWX]
      change f*(W₀ x*⟪A x (D x),j⟫_ℝ) = _
      rw [← real_inner_smul_left,← map_smul,hD₁]
    change ENNReal.ofReal (W x)*Z w x = ENNReal.ofReal |f*⟪A x (dW x),j⟫_ℝ|
    rw [hz,← ENNReal.ofReal_mul hW₁]
    change ENNReal.ofReal (W x*|f*⟪A x (D x),j⟫_ℝ|) = _
    apply congrArg ENNReal.ofReal
    calc
      _ = |W x*(f*⟪A x (D x),j⟫_ℝ)| := by rw [abs_mul (W x),abs_of_nonneg hW₁]
      _ = _ := congrArg abs hT
  have hVE' : (∫⁻ w in Iic (Real.log T), ∫⁻ x, V w x ∂B.law) =
      ENNReal.ofReal (2*(768*C)*s)*(∫⁻ w in Iic (Real.log T), ∫⁻ x, ENNReal.ofReal
        (E (Real.exp w) x) ∂B.law)+2*(∫⁻ w in Iic (Real.log T), ∫⁻ x,
        ENNReal.ofReal (‖scalePrimitiveGradient B.scale (Real.exp w) x-J (Real.exp w) x‖^2)
        ∂B.law.restrict (B.central (Real.exp w))) := by
    let F₁ := fun w => ∫⁻ x, ENNReal.ofReal (2*(768*C)*s)*V₁ (Real.exp w,x) ∂B.law
    let F₂ := fun w => ∫⁻ x, 2*V₂ (Real.exp w,x) ∂B.law
    have hF₁ : Measurable F₁ :=
      ((measurable_const.mul hV₁).comp hExp).lintegral_prod_right'
    have hEq' : (∫⁻ w in Iic (Real.log T), ∫⁻ x, V w x ∂B.law) =
        ∫⁻ w in Iic (Real.log T), F₁ w+F₂ w := by
      apply lintegral_congr
      intro w
      have hw₀ : Measurable (fun x => ENNReal.ofReal (2*(768*C)*s)*V₁ (Real.exp w,x)) :=
        (measurable_const.mul hV₁).comp (measurable_const.prodMk measurable_id)
      exact lintegral_add_left (μ := B.law) hw₀ _
    rw [hEq',lintegral_add_left hF₁]
    congr 1
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr_ae (hμ.mono fun x hx =>
        congrArg (ENNReal.ofReal (2*(768*C)*s) * ·) (hEq w hw x hx.1 hx.2).2)
    · rw [← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
      rw [← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤),
        ← lintegral_indicator (B.measurable_central (ht w hw))]
      apply lintegral_congr_ae
      filter_upwards [hσ] with x hx
      change 2*V₂ (Real.exp w,x) = _
      rw [hVE w hw x hx]
      by_cases hB : x ∈ B.central (Real.exp w)
      · rw [indicator_of_mem hB,indicator_of_mem hB]
      · rw [indicator_of_notMem hB,indicator_of_notMem hB,mul_zero]
  rw [hZE,hVE'] at hCS
  exact hCS.trans (mul_le_mul_left (ENNReal.rpow_le_rpow hUE' (by norm_num : (0:ℝ) ≤ 1/2)) _)

end YauGap.Moving
