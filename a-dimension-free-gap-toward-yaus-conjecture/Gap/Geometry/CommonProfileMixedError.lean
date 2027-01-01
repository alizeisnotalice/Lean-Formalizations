module

public import Gap.Geometry.CommonRetainedPrimitiveBorel
public import Gap.Geometry.CommonTimeEnergySupport
public import Gap.Moving.ActualProfileMixedError

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Heat YauGap.Comparison YauGap.Selection
open scoped ENNReal NNReal InnerProductSpace Topology ContDiff

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1800000 in
/-- The error from replacing the retained charge primitive gradient by
the exact evolving common gradient in the signed W20 profile term. -/
theorem common_profile_mixed_error_log (X : CommonPhysicalSources hn p pair s ι)
    {a b T L₀ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (B : Transport.Range X (a/4) (96*b) T)
    (hSmall : (96*b)*(2^52:ℝ)*T^48 ≤ 1)
    {h : ℝ → ℝ} (hSmooth : ContDiff ℝ ∞ h) (hRange : ∀ z, 0 ≤ h z)
    (hSupp : ∀ z ∉ Icc a b, h z = 0)
    (hL₀ : 0 ≤ L₀) (hDerivative : ∀ z, (deriv h z)^2 ≤ L₀*h z) :
    let σ t := X.law.restrict (centralBand (a/4) (96*b) s X.scale t)
    let J := commonRetainedPrimitiveGradient X
    let L := L₀*(96*b)/s
    let E := fun t x => h (scalePrimitive X.scale t x/s)*
      movingPrimitiveEnergy A X.scale t x / X.scale t x
    (∫⁻ w in Iic (Real.log T), ∫⁻ x, ENNReal.ofReal
      |movingProfilePrimitiveError A X.scale h s J (Real.exp w) x| ∂X.law) ≤
      (ENNReal.ofReal L*(∫⁻ w in Iic (Real.log T), ∫⁻ x, ENNReal.ofReal (E (Real.exp w) x) ∂X.law))^(1/2:ℝ)*
      (∫⁻ w in Iic (Real.log T), ∫⁻ x, ENNReal.ofReal
        (‖scalePrimitiveGradient X.scale (Real.exp w) x-J (Real.exp w) x‖^2)
        ∂σ (Real.exp w))^(1/2:ℝ) := by
  intro σ J L E
  let : IsFiniteMeasure X.law := ⟨(X.law_mass_sq_budget B.hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hσ : ∀ᵐ x ∂X.law, ‖x‖ = Real.sqrt n :=
    (withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1
  let P (q : ℝ × Amb n) := (scalePrimitive X.scale q.1 q.2/s,
    s • (if q.1 ≤ X.U then s⁻¹ • scalePrimitiveGradient X.scale q.1 q.2 else 0))
  have hP : Measurable P := (common_primitive_borel X B.hs).1.prodMk
    ((common_primitive_borel X B.hs).2.const_smul s)
  obtain ⟨Q,hQ,hQE⟩ := common_retained_primitive_borel X B.hs T
  let v₀ := X.scale
  have hv₀ : Measurable (Function.uncurry v₀) := X.scale_joint_measurable B.hs.le
  let S := {q : ℝ × Amb n | (a/4)*s ≤ v₀ q.1 q.2 ∧ v₀ q.1 q.2 ≤ (96*b)*s}
  have hS : MeasurableSet S := (measurableSet_le measurable_const hv₀).inter
    (measurableSet_le hv₀ measurable_const)
  let pV := fun q : ℝ × Amb n => (P q).1
  let dV := fun q : ℝ × Amb n => (P q).2
  let dJ := Q
  let aV := fun q : ℝ × Amb n => A q.2 (dV q)
  have hpV : Measurable pV := hP.fst
  have hdV : Measurable dV := hP.snd
  have haV : Measurable aV := by
    let m := fun q : End n × Amb n => q.1 q.2
    have hm : Continuous m := continuous_fst.clm_apply continuous_snd
    exact hm.measurable.comp ((pair.2.1.continuous.measurable.comp measurable_snd).prodMk hdV)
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
  have hPE (w : ℝ) (hw : w ≤ Real.log T) (x : Amb n) : P (Real.exp w,x) =
      (scalePrimitive X.scale (Real.exp w) x/s,scalePrimitiveGradient X.scale (Real.exp w) x) := by
    have hTime := (B.time (ht w hw)).1
    have hU : Real.exp w ≤ X.U := by linarith only [hTime,(ht w hw).1]
    dsimp only [P]
    rw [ite_eq_left hU,smul_smul,mul_inv_cancel₀ B.hs.ne',one_smul]
  have hEq (w : ℝ) (hw : w ≤ Real.log T) (x : Amb n) :
      K w x = ENNReal.ofReal |movingProfilePrimitiveError A X.scale h s J (Real.exp w) x| ∧
      U w x = ENNReal.ofReal L*ENNReal.ofReal (E (Real.exp w) x) := by
    unfold K K₀ U U₀ movingProfilePrimitiveError pV aV dV dJ E
    rw [hPE w hw x,hQE _ (ht w hw) x]
    exact ⟨rfl,rfl⟩
  have hVE (w : ℝ) (hw : w ≤ Real.log T) (x : Amb n) :
      V w x = (centralBand (a/4) (96*b) s X.scale (Real.exp w)).indicator
        (fun x => ENNReal.ofReal (‖scalePrimitiveGradient X.scale (Real.exp w) x-J (Real.exp w) x‖^2)) x := by
    unfold V V₀
    have hB : (Real.exp w,x) ∈ S ↔ x ∈ centralBand (a/4) (96*b) s X.scale (Real.exp w) := Iff.rfl
    by_cases hX : x ∈ centralBand (a/4) (96*b) s X.scale (Real.exp w)
    · rw [indicator_of_mem (hB.mpr hX),indicator_of_mem hX]
      unfold dV dJ
      rw [hPE w hw x,hQE _ (ht w hw) x]
    · rw [indicator_of_notMem (fun hh => hX (hB.mp hh)),indicator_of_notMem hX]
  have hb := ha.trans_le hab
  have hL : 0 ≤ L := div_nonneg (mul_nonneg hL₀ (by positivity)) B.hs.le
  have hPt : ∀ᵐ w ∂volume.restrict (Iic (Real.log T)), ∀ᵐ x ∂X.law,
      (K w x)^2 ≤ U w x*V w x := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
    filter_upwards [hσ] with x hx
    let t := Real.exp w
    let v := X.scale
    let z := scalePrimitive v t x/s
    have hsm : (96*b)*(2^52:ℝ)*t^48 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ht w hw).1.le (ht w hw).2 48) (by positivity)).trans hSmall
    have hh₀ : 0 ≤ h z := hRange z
    obtain ⟨hK,hU⟩ := hEq w hw x
    rw [hK,hU,hVE w hw x]
    by_cases hZ : h z = 0
    · have hder : deriv h z = 0 := by
        have hmin : IsLocalMin h z := by
          change ∀ᶠ y in 𝓝 z, h z ≤ h y
          exact Eventually.of_forall fun y => hZ.trans_le (hRange y)
        exact hmin.deriv_eq_zero
      change (ENNReal.ofReal (abs ((deriv h z/s)*(_ : ℝ)))) ^ 2 ≤ _
      rw [hder,zero_div,zero_mul,abs_zero,ENNReal.ofReal_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
      exact bot_le
    · have hTime := (B.time (ht w hw)).1
      have hxB : x ∈ centralBand (a/4) (96*b) s X.scale t :=
        common_time_active_band X B.hs (ht w hw).1 hTime hsm hx
          (by by_contra hOut; exact hZ (hSupp z hOut))
      rw [indicator_of_mem hxB]
      have hv : 0 < v t x := (X.temporal B.hs hx (ht w hw).1 hTime).1
      have hder := hDerivative z
      have hA := (pair.2.2.2 x hx).2.1
      have hE₀ : 0 ≤ E t x :=
        div_nonneg (mul_nonneg hh₀ (hA.2.2.1 _)) hv.le
      rw [← ENNReal.ofReal_pow (abs_nonneg _),sq_abs,← ENNReal.ofReal_mul hL,
        ← ENNReal.ofReal_mul (mul_nonneg hL hE₀)]
      apply ENNReal.ofReal_le_ofReal
      have hmixed := moving_primitive_pair_error_sq (u := scalePrimitiveGradient X.scale t x)
        (v := J t x) hA B.hs hv (by positivity : 0 ≤ 96*b)
        hL₀ hh₀ hxB.2 hder
      change ((deriv h z/s)*_)^2 ≤ L*(E t x)*‖_‖^2
      rw [norm_sub_rev (J t x)] at hmixed
      exact hmixed
  have hCS := logTime_score_product (σ := X.law) (Real.log T) hKm hUm hVm hPt
  have hhK : (∫⁻ w in Iic (Real.log T), (∫⁻ x, K w x ∂X.law)) =
      ∫⁻ w in Iic (Real.log T), (∫⁻ x, ENNReal.ofReal |movingProfilePrimitiveError A X.scale h s J
        (Real.exp w) x| ∂X.law) :=
    lintegral_congr_ae ((ae_restrict_mem measurableSet_Iic).mono fun w hw =>
      lintegral_congr_ae (hσ.mono fun x hx => (hEq w hw x).1))
  have hhU : (∫⁻ w in Iic (Real.log T), (∫⁻ x, U w x ∂X.law)) =
      ENNReal.ofReal L*(∫⁻ w in Iic (Real.log T), (∫⁻ x, ENNReal.ofReal (E (Real.exp w) x) ∂X.law)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr_ae (hσ.mono fun x hx => (hEq w hw x).2)
  have hhV : (∫⁻ w in Iic (Real.log T), (∫⁻ x, V w x ∂X.law)) =
      ∫⁻ w in Iic (Real.log T), ∫⁻ x,
        ENNReal.ofReal (‖scalePrimitiveGradient X.scale (Real.exp w) x-J (Real.exp w) x‖^2)
        ∂X.law.restrict (centralBand (a/4) (96*b) s X.scale (Real.exp w)) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
    rw [← lintegral_indicator (Transport.band_measurable X B.hs.le (a/4) (96*b) (Real.exp w))]
    exact lintegral_congr_ae (hσ.mono fun x hx => hVE w hw x)
  rw [hhK,hhU,hhV] at hCS
  exact hCS

end YauGap.Geometry
