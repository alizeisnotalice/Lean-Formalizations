module

public import Gap.Moving.ActualRetainedPrimitiveBorel
public import Gap.Moving.ActualPrimitiveErrorBudget
public import Gap.Moving.ActualPrimitiveMeasurable
public import Gap.Moving.LogTimeScoreProduct
public import Gap.Moving.MovingPrimitivePairError
public import Gap.Moving.ActualCentralProfileBand

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Topology ContDiff

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Selection YauGap.Comparison

/-- Difference between the central derivative pairing with the true
truncated heat primitive and the time-identity square. -/
def movingProfilePrimitiveError {n : ℕ} (A : Amb n → End n) (v : ℝ → Amb n → ℝ)
    (h : ℝ → ℝ) (s : ℝ) (J : ℝ → Amb n → Amb n) (t : ℝ) (x : Amb n) : ℝ :=
  let V := scalePrimitive v t x/s
  let dV := scalePrimitiveGradient v t x
  (deriv h V/s)*(⟪A x dV,J t x⟫_ℝ-⟪A x dV,dV⟫_ℝ)

set_option maxHeartbeats 2200000 in
/-- The true weak central-profile error is bounded by the square root
of the product of the actual time-identity energy and the W18a error.
The constant and the factor (1/s) match the single moving scale. -/
theorem actual_profile_mixed_error_log_bound {n : ℕ} {ρ W : Amb n → ℝ}
    {A : Amb n → End n} {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M (c/768) (768*C) T) (hc : 0 < c) (hcc : c ≤ C)
    (hW : Charge W) (hWL : W =ᵐ[weighted ρ] obstacleWeight b (weightedH2Value B.p B.u))
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition) :
    let τ := weighted ρ
    let W₀ := obstacleWeight b (weightedH2Value B.p B.u)
    let H t := W₀-sharpHighObstacleWeight s t b B.p B.u (B.scale t)
    let J t x := stressHeatPrimitiveGradient τ (H t) t (cutoffTime t) x
    let h := actualCentralProfile c C
    let L := (2*((D:ℝ)/(c/96-c/192)+(D:ℝ)/(8*C-4*C)))^2*(768*C)/s
    let E := fun t x => h (scalePrimitive B.scale t x/s)*
      ⟪A x (scalePrimitiveGradient B.scale t x),scalePrimitiveGradient B.scale t x⟫_ℝ / B.scale t x
    (∫⁻ w in Iic (Real.log T), ∫⁻ x, ENNReal.ofReal
      |movingProfilePrimitiveError A B.scale h s J (Real.exp w) x| ∂B.law) ≤
      (ENNReal.ofReal L*(∫⁻ w in Iic (Real.log T), ∫⁻ x, ENNReal.ofReal (E (Real.exp w) x) ∂B.law))^(1/2:ℝ)*
      (∫⁻ w in Iic (Real.log T), ∫⁻ x, ENNReal.ofReal
        (‖scalePrimitiveGradient B.scale (Real.exp w) x-J (Real.exp w) x‖^2)
        ∂B.law.restrict (B.central (Real.exp w)))^(1/2:ℝ) := by
  let τ := weighted ρ
  let W₀ := obstacleWeight b (weightedH2Value B.p B.u)
  let H t := W₀-sharpHighObstacleWeight s t b B.p B.u (B.scale t)
  let J t x := stressHeatPrimitiveGradient τ (H t) t (cutoffTime t) x
  let h := actualCentralProfile c C
  let L₀ := (2*((D:ℝ)/(c/96-c/192)+(D:ℝ)/(8*C-4*C)))^2
  let L := L₀*(768*C)/s
  let E := fun t x => h (scalePrimitive B.scale t x/s)*
      ⟪A x (scalePrimitiveGradient B.scale t x),scalePrimitiveGradient B.scale t x⟫_ℝ / B.scale t x
  let : IsFiniteMeasure B.law := B.finite
  have hσ := obstacleMeasure_support B.p pair B.u b
  obtain ⟨P,hP,hPE⟩ := actual_primitive_value_gradient_measurable hn B.p pair B.hs B.hε B.hb B.hM
    B.u B.q B.hq B.hq₀ B.hu T B.hTU
  obtain ⟨Q,hQ,hQE⟩ := actual_retained_primitive_borel B hW hWL
  obtain ⟨S,hS,hSE⟩ := exists_measurable_actual_band hn B.p pair B.hs B.hε B.hb B.hM B.u B.q
    B.hq B.hq₀ B.hu (c/768) (768*C) T B.hTU
  let v₀ : ℝ → Amb n → ℝ := fun t x => if t ∈ Ioo 0 (ε^2/32) then B.scale t x else 0
  have hv₀ : Measurable (Function.uncurry v₀) :=
    actual_single_scale_strip_borel hn B.p pair (b := b) B.hs B.hε B.hM B.u B.q B.hq B.hu
  let pV := fun q : ℝ × Amb n => (P q).1/s
  let dV := fun q : ℝ × Amb n => (P q).2
  let dJ := Q
  let aV := fun q : ℝ × Amb n => A q.2 (dV q)
  have hpV : Measurable pV := hP.fst.div_const _
  have hdV : Measurable dV := hP.snd
  have haV : Measurable aV := by
    let m := fun q : End n × Amb n => q.1 q.2
    have hm : Continuous m := continuous_fst.clm_apply continuous_snd
    exact hm.measurable.comp ((pair.2.1.continuous.measurable.comp measurable_snd).prodMk hdV)
  have hSmooth : ContDiff ℝ ∞ h := movingCentralProfile_smooth _ _ _ _
  have hh : Measurable (fun q : ℝ × Amb n => h (pV q)) := hSmooth.continuous.measurable.comp hpV
  have hd : Measurable (fun q : ℝ × Amb n => deriv h (pV q)) := (measurable_deriv h).comp hpV
  let U₀ := fun q : ℝ × Amb n => ENNReal.ofReal
    (h (pV q)*⟪aV q,dV q⟫_ℝ/v₀ q.1 q.2)
  let V₀ := S.indicator (fun q : ℝ × Amb n => ENNReal.ofReal (‖dV q-dJ q‖^2))
  let K₀ := fun q : ℝ × Amb n => ENNReal.ofReal
    |(deriv h (pV q)/s)*(⟪aV q,dJ q⟫_ℝ-⟪aV q,dV q⟫_ℝ)|
  have hU₀ : Measurable U₀ := ((hh.mul (haV.inner hdV)).div hv₀).ennreal_ofReal
  have hV₀ : Measurable V₀ := ((hdV.sub hQ).norm.pow_const 2).ennreal_ofReal.indicator hS
  have hK₀ : Measurable K₀ :=
    (continuous_abs.measurable.comp ((hd.div_const s).mul ((haV.inner hQ).sub (haV.inner hdV)))).ennreal_ofReal
  let U := fun w x => ENNReal.ofReal L*U₀ (Real.exp w,x)
  let V := fun w x => V₀ (Real.exp w,x)
  let K := fun w x => K₀ (Real.exp w,x)
  have hExp : Measurable (fun q : ℝ × Amb n => (Real.exp q.1,q.2)) :=
    (Real.continuous_exp.measurable.comp measurable_fst).prodMk measurable_snd
  have hUm : Measurable (uncurry U) := measurable_const.mul (hU₀.comp hExp)
  have hVm : Measurable (uncurry V) := hV₀.comp hExp
  have hKm : Measurable (uncurry K) := hK₀.comp hExp
  have ht (w : ℝ) (hw : w ≤ Real.log T) : Real.exp w ∈ Ioc 0 T :=
    ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
  have hEq (w : ℝ) (hw : w ≤ Real.log T) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      K w x = ENNReal.ofReal |movingProfilePrimitiveError A B.scale h s J (Real.exp w) x| ∧
      U w x = ENNReal.ofReal L*ENNReal.ofReal (E (Real.exp w) x) := by
    have hvE : v₀ (Real.exp w) x = B.scale (Real.exp w) x :=
      ite_eq_left ⟨(ht w hw).1,by linarith only [(B.small (ht w hw)).1,(ht w hw).1]⟩
    unfold K K₀ U U₀ movingProfilePrimitiveError pV aV dV dJ E
    rw [hPE _ (ht w hw) x hx,hQE _ (ht w hw) x,hvE]
    exact ⟨rfl,rfl⟩
  have hVE (w : ℝ) (hw : w ≤ Real.log T) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      V w x = (B.central (Real.exp w)).indicator
        (fun x => ENNReal.ofReal (‖scalePrimitiveGradient B.scale (Real.exp w) x-J (Real.exp w) x‖^2)) x := by
    unfold V V₀
    have hB := hSE _ (ht w hw) x hx
    by_cases hX : x ∈ B.central (Real.exp w)
    · rw [indicator_of_mem (hB.mpr hX),indicator_of_mem hX]
      unfold dV dJ
      rw [hPE _ (ht w hw) x hx,hQE _ (ht w hw) x]
      rfl
    · rw [indicator_of_notMem (fun hh => hX (hB.mp hh)),indicator_of_notMem hX]
  have hC₀ := hc.trans_le hcc
  have hL : 0 ≤ L := by
    unfold L
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [hC₀])) B.hs.le
  have hPt : ∀ᵐ w ∂volume.restrict (Iic (Real.log T)), ∀ᵐ x ∂B.law,
      (K w x)^2 ≤ U w x*V w x := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
    filter_upwards [hσ] with x hx
    let t := Real.exp w
    let v := B.scale
    let z := scalePrimitive v t x/s
    have hB := (B.small (ht w hw)).2
    have hsm : (768*C)*(2^52:ℝ)*t^48 ≤ 1 := by
      calc
        _ ≤ Real.exp 1920000*((768*C)*(2^52:ℝ)*t^48) :=
          le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by norm_num))
        _ = _ := by ring
        _ ≤ _ := hB
    have hBand := actual_central_profile_band hn B.p pair B.hs B.hε B.hb B.hM B.u B.q
      B.hq B.hq₀ B.hu (ht w hw).1 (B.small (ht w hw)).1 hc hcc hsm hx
    have hh₀ : 0 ≤ h z := (movingCentralProfile_bounds _ _ _ _ _).1
    obtain ⟨hK,hU⟩ := hEq w hw x hx
    rw [hK,hU,hVE w hw x hx]
    by_cases hZ : h z = 0
    · have hder : deriv h z = 0 := by
        have hmin : IsLocalMin h z := by
          change ∀ᶠ y in 𝓝 z, h z ≤ h y
          exact Eventually.of_forall fun y => hZ.trans_le (movingCentralProfile_bounds _ _ _ _ y).1
        exact hmin.deriv_eq_zero
      change (ENNReal.ofReal (abs ((deriv h z/s)*(_ : ℝ)))) ^ 2 ≤ _
      rw [hder,zero_div,zero_mul,abs_zero,ENNReal.ofReal_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
      exact bot_le
    · have hpos : 0 < h z := lt_of_le_of_ne hh₀ (Ne.symm hZ)
      have hxB : x ∈ B.central t := hBand.2 hpos
      rw [indicator_of_mem hxB]
      have hv : 0 < v t x := (actual_temporal_moving_scale hn B.p pair B.hs B.hε B.hb B.hM
        B.u B.q B.hq B.hq₀ B.hu (ht w hw).1 (B.small (ht w hw)).1 hx).1
      have hder : (deriv h z)^2 ≤ L₀*h z :=
        movingCentralProfile_derivative_sq (by linarith only [hc]) (by linarith only [hC₀]) hD
      have hA := (pair.2.2.2 x hx).2.1
      have hE₀ : 0 ≤ E t x :=
        div_nonneg (mul_nonneg hh₀ (hA.2.2.1 _)) hv.le
      rw [← ENNReal.ofReal_pow (abs_nonneg _),sq_abs,← ENNReal.ofReal_mul hL,
        ← ENNReal.ofReal_mul (mul_nonneg hL hE₀)]
      apply ENNReal.ofReal_le_ofReal
      have hmixed := moving_primitive_pair_error_sq (u := scalePrimitiveGradient B.scale t x)
        (v := J t x) hA B.hs hv (by positivity : 0 ≤ 768*C)
        (sq_nonneg _) hh₀ hxB.2 hder
      change ((deriv h z/s)*_)^2 ≤ L*(E t x)*‖_‖^2
      rw [norm_sub_rev (J t x)] at hmixed
      exact hmixed
  have hCS := logTime_score_product (σ := B.law) (Real.log T) hKm hUm hVm hPt
  have hhK : (∫⁻ w in Iic (Real.log T), (∫⁻ x, K w x ∂B.law)) =
      ∫⁻ w in Iic (Real.log T), (∫⁻ x, ENNReal.ofReal |movingProfilePrimitiveError A B.scale h s J
        (Real.exp w) x| ∂B.law) :=
    lintegral_congr_ae ((ae_restrict_mem measurableSet_Iic).mono fun w hw =>
      lintegral_congr_ae (hσ.mono fun x hx => (hEq w hw x hx).1))
  have hhU : (∫⁻ w in Iic (Real.log T), (∫⁻ x, U w x ∂B.law)) =
      ENNReal.ofReal L*(∫⁻ w in Iic (Real.log T), (∫⁻ x, ENNReal.ofReal (E (Real.exp w) x) ∂B.law)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr_ae (hσ.mono fun x hx => (hEq w hw x hx).2)
  have hhV : (∫⁻ w in Iic (Real.log T), (∫⁻ x, V w x ∂B.law)) =
      ∫⁻ w in Iic (Real.log T), ∫⁻ x,
        ENNReal.ofReal (‖scalePrimitiveGradient B.scale (Real.exp w) x-J (Real.exp w) x‖^2)
        ∂B.law.restrict (B.central (Real.exp w)) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
    rw [← lintegral_indicator (B.measurable_central (ht w hw))]
    exact lintegral_congr_ae (hσ.mono fun x hx => hVE w hw x hx)
  rw [hhK,hhU,hhV] at hCS
  exact hCS

end YauGap.Moving
