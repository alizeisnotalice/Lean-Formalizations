module

public import Gap.Geometry.CommonProfileMixedError
public import Gap.Geometry.CommonLocalTensorTimeBudget
public import Gap.Moving.MovingMixedEnergyCosts

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Heat YauGap.Comparison
open scoped ENNReal InnerProductSpace ContDiff

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 3200000 in
/-- The derivative on the common weight in the first signed W20 pairing.
The cost uses its actual relative strain and the same W18a error. -/
theorem common_weight_mixed_log_budget (X : CommonPhysicalSources hn p pair s ι)
    {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (B : Transport.Range X (a/4) (96*b) T)
    (hSmall : (96*b)*(2^52:ℝ)*T^48 ≤ 1)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hRange : ∀ z, h z ∈ Icc (0:ℝ) 1)
    (hSupp : ∀ z ∉ Icc a b, h z = 0)
    {W : Amb n → ℝ} (hW : Charge W) (hWL : W =ᵐ[weighted ρ] X.weight) :
    let τ := weighted ρ
    let dW := Transport.commonGradient X
    let J := commonRetainedPrimitiveGradient X
    let E t x := h (scalePrimitive X.scale t x/s)*movingPrimitiveEnergy A X.scale t x/X.scale t x
    let U := (∫⁻ w in Iic (Real.log T), ∫⁻ x, ENNReal.ofReal (E (Real.exp w) x) ∂X.law)
    let V := (∫⁻ w in Iic (Real.log T), ∫⁻ x, ENNReal.ofReal
      (‖scalePrimitiveGradient X.scale (Real.exp w) x-J (Real.exp w) x‖^2)
      ∂X.law.restrict (centralBand (a/4) (96*b) s X.scale (Real.exp w)))
    (∫⁻ w in Iic (Real.log T), ∫⁻ x, ENNReal.ofReal
      |h (scalePrimitive X.scale (Real.exp w) x/s)*⟪A x (dW x),J (Real.exp w) x⟫_ℝ| ∂τ) ≤
      (ENNReal.ofReal (commonBandLength (a/4) (96*b)*(∫ x,commonRelativeStrain X x ∂τ)))^(1/2:ℝ)*
        ((ENNReal.ofReal (2*(96*b)*s))*U+2*V)^(1/2:ℝ) := by
  let τ := weighted ρ
  let W₀ := X.weight
  let dW := Transport.commonGradient X
  let D := fun x => (W₀ x)⁻¹ • dW x
  let J := commonRetainedPrimitiveGradient X
  let E t x := h (scalePrimitive X.scale t x/s)*movingPrimitiveEnergy A X.scale t x/X.scale t x
  let : IsFiniteMeasure X.law := ⟨(X.law_mass_sq_budget B.hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hσ : ∀ᵐ x ∂X.law, ‖x‖ = Real.sqrt n :=
    (withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1
  have hτ := pair.2.2.1.2.1
  have hBτ : X.law = τ.withDensity (fun x => ENNReal.ofReal (W₀ x)) := rfl
  have hBτ' : X.law = τ.withDensity (fun x => ENNReal.ofReal (W x)) := by
    rw [hBτ]
    exact withDensity_congr_ae (hWL.symm.mono fun x hx => congrArg ENNReal.ofReal hx)
  have hac : X.law ≪ τ := hBτ ▸ withDensity_absolutelyContinuous _ _
  have hdW : AEMeasurable dW τ := (commonGradient_integrable X B.hs.le).aemeasurable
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
    · simp [D,hz,show dW x = 0 from Transport.commonGradient_zero X hz]
    · unfold D
      rw [smul_smul,mul_inv_cancel₀ hz,one_smul]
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
  let f := fun z : ℝ × Amb n => h (P z).1
  let Dv := fun z : ℝ × Amb n => (P z).2
  let A₀ := fun z : ℝ × Amb n => A z.2 (D₀ z.2)
  let Av := fun z : ℝ × Amb n => A z.2 (Dv z)
  have hF : Measurable f :=
    hh.continuous.measurable.comp hP.fst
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
  let V := fun w x => ENNReal.ofReal (2*(96*b)*s)*V₁ (Real.exp w,x)+2*V₂ (Real.exp w,x)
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
  have hPE (w : ℝ) (hw : w ≤ Real.log T) (x : Amb n) : P (Real.exp w,x) =
      (scalePrimitive X.scale (Real.exp w) x/s,scalePrimitiveGradient X.scale (Real.exp w) x) := by
    have hTime := (B.time (ht w hw)).1
    have hU : Real.exp w ≤ X.U := by linarith only [hTime,(ht w hw).1]
    dsimp only [P]
    rw [ite_eq_left hU,smul_smul,mul_inv_cancel₀ B.hs.ne',one_smul]
  have hμ := hσ.and (hac.ae_le hDE)
  have hEq (w : ℝ) (hw : w ≤ Real.log T) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (hDx : D₀ x = D x) :
      Z w x = ENNReal.ofReal |h (scalePrimitive X.scale (Real.exp w) x/s)*
        ⟪A x (D x),J (Real.exp w) x⟫_ℝ| ∧
      V₁ (Real.exp w,x) = ENNReal.ofReal (E (Real.exp w) x) := by
    unfold Z K₀ V₁ f A₀ Av Dv E
    rw [hPE w hw x,hQE _ (ht w hw) x,hDx]
    exact ⟨rfl,rfl⟩
  have hUE (w : ℝ) (hw : w ≤ Real.log T) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (hDx : D₀ x = D x) :
      U w x = (centralBand (a/4) (96*b) s X.scale (Real.exp w)).indicator (fun x => ENNReal.ofReal ⟪A x (D x),D x⟫_ℝ) x := by
    unfold U U₀ A₀
    have he : (Real.exp w,x) ∈ S ↔ x ∈ centralBand (a/4) (96*b) s X.scale (Real.exp w) := Iff.rfl
    by_cases hX : x ∈ centralBand (a/4) (96*b) s X.scale (Real.exp w)
    · rw [indicator_of_mem (he.mpr hX),indicator_of_mem hX]
      change ENNReal.ofReal ⟪A x (D₀ x),D₀ x⟫_ℝ = _
      rw [hDx]
    · rw [indicator_of_notMem (fun hh => hX (he.mp hh)),indicator_of_notMem hX]
  have hVE (w : ℝ) (hw : w ≤ Real.log T) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      V₂ (Real.exp w,x) = (centralBand (a/4) (96*b) s X.scale (Real.exp w)).indicator
        (fun x => ENNReal.ofReal (‖scalePrimitiveGradient X.scale (Real.exp w) x-J (Real.exp w) x‖^2)) x := by
    unfold V₂ Dv
    have he : (Real.exp w,x) ∈ S ↔ x ∈ centralBand (a/4) (96*b) s X.scale (Real.exp w) := Iff.rfl
    by_cases hX : x ∈ centralBand (a/4) (96*b) s X.scale (Real.exp w)
    · rw [indicator_of_mem (he.mpr hX),indicator_of_mem hX,hPE w hw x,hQE _ (ht w hw) x]
    · rw [indicator_of_notMem (fun hh => hX (he.mp hh)),indicator_of_notMem hX]
  have hb := ha.trans_le hab
  have hL : 0 ≤ 2*(96*b)*s := by have := B.hs; positivity
  have hPoint : ∀ᵐ w ∂volume.restrict (Iic (Real.log T)), ∀ᵐ x ∂X.law,
      Z w x ^ 2 ≤ U w x*V w x := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
    filter_upwards [hμ] with x ⟨hx,hDx⟩
    let t := Real.exp w
    let z := scalePrimitive X.scale t x/s
    have hSmall' : (96*b)*(2^52:ℝ)*t^48 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ht w hw).1.le (ht w hw).2 48) (by positivity)).trans hSmall
    have hhZ : h z ∈ Icc (0:ℝ) 1 := hRange z
    obtain ⟨hZ,hE'⟩ := hEq w hw x hx hDx
    rw [hZ]
    by_cases hz : h z = 0
    · change (ENNReal.ofReal (abs (h z * (_ : ℝ)))) ^ 2 ≤ _
      rw [hz,zero_mul,abs_zero,ENNReal.ofReal_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
      exact bot_le
    · have hTime := (B.time (ht w hw)).1
      have hxB : x ∈ centralBand (a/4) (96*b) s X.scale t :=
        common_time_active_band X B.hs (ht w hw).1 hTime hSmall' hx
          (by by_contra hOut; exact hz (hSupp z hOut))
      have hA := (pair.2.2.2 x hx).2.1
      have hv : 0 < X.scale t x := (X.temporal B.hs hx (ht w hw).1 hTime).1
      have hE₀ : 0 ≤ E t x := div_nonneg (mul_nonneg hhZ.1 (hA.2.2.1 _)) hv.le
      rw [hUE w hw x hx hDx,indicator_of_mem hxB]
      unfold V
      let u := ‖scalePrimitiveGradient X.scale t x-J t x‖^2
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
      have he := moving_normalized_weight_mixed_sq (w := D x) (u := scalePrimitiveGradient X.scale t x)
        (j := J t x) hA hhZ hv hxB.2
      exact he
  have hCS := logTime_score_product (σ := X.law) (Real.log T) hZm hUm hVm hPoint
  have hUE' : (∫⁻ w in Iic (Real.log T), ∫⁻ x, U w x ∂X.law) ≤
      ENNReal.ofReal (commonBandLength (a/4) (96*b)*∫ x,commonRelativeStrain X x ∂τ) := by
    obtain ⟨hI,hN,_⟩ := common_relative_strain X B.hs
    let f₀ := fun x => ENNReal.ofReal ⟪A x (D x),D x⟫_ℝ
    have hfm : AEMeasurable f₀ X.law := by
      have hm : AEMeasurable D X.law := hD₀.aemeasurable.congr (hac.ae_le hDE)
      have hAct : Continuous (fun z : End n × Amb n => z.1 z.2) := continuous_fst.clm_apply continuous_snd
      have hApp := hAct.measurable.aemeasurable.comp_aemeasurable
        (pair.2.1.continuous.measurable.aemeasurable.prodMk hm)
      exact (hApp.inner hm).ennreal_ofReal
    have htB := common_fixed_band_time_lintegral B hσ hfm
    rw [Components.time_map B.hT,Real.isOpenEmbedding_exp.measurableEmbedding.lintegral_map] at htB
    have hTimeSet : {w : ℝ | Real.exp w ≤ T} = Iic (Real.log T) := by
      ext w
      exact (Real.le_log_iff_exp_le B.hT).symm
    rw [hTimeSet] at htB
    have hNorm : (∫⁻ x,f₀ x ∂X.law) = ENNReal.ofReal (∫ x,commonRelativeStrain X x ∂τ) := by
      let f₁ := fun x => ENNReal.ofReal ⟪A x (D₀ x),D₀ x⟫_ℝ
      have hAct : Continuous (fun z : End n × Amb n => z.1 z.2) := continuous_fst.clm_apply continuous_snd
      have hApp := hAct.measurable.comp (pair.2.1.continuous.measurable.prodMk hD₀)
      have hf₁ : Measurable f₁ := (hApp.inner hD₀).ennreal_ofReal
      have hDE' : D₀ =ᵐ[X.law] D := hac.ae_le hDE
      have hEq₁ : f₀ =ᵐ[X.law] f₁ := hDE'.mono fun x hx => by
        change ENNReal.ofReal ⟪A x (D x),D x⟫_ℝ = ENNReal.ofReal ⟪A x (D₀ x),D₀ x⟫_ℝ
        rw [hx]
      rw [lintegral_congr_ae hEq₁,hBτ',lintegral_withDensity_eq_lintegral_mul τ hW.meas.ennreal_ofReal hf₁,
        ofReal_integral_eq_lintegral_ofReal hI hN]
      apply lintegral_congr_ae
      filter_upwards [hτ,hDE,hWL] with x hx hdx hw
      have hWn := hW.pos x hx
      change ENNReal.ofReal (W x)*ENNReal.ofReal ⟪A x (D₀ x),D₀ x⟫_ℝ =
        ENNReal.ofReal (commonRelativeStrain X x)
      rw [← ENNReal.ofReal_mul hWn,hdx,hw]
      apply congrArg ENNReal.ofReal
      change W₀ x*⟪A x ((W₀ x)⁻¹ • dW x),(W₀ x)⁻¹ • dW x⟫_ℝ = ⟪A x (dW x),dW x⟫_ℝ/W₀ x
      by_cases hz : W₀ x = 0
      · simp [hz]
      · rw [map_smul,real_inner_smul_left,real_inner_smul_right]
        field_simp [hz]
    rw [hNorm,← ENNReal.ofReal_mul (commonBandLength_nonneg B.hc B.hcc)] at htB
    refine le_trans (le_of_eq ?_) htB
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
    rw [← lintegral_indicator (Transport.band_measurable X B.hs.le (a/4) (96*b) (Real.exp w))]
    exact lintegral_congr_ae (hμ.mono fun x hx => hUE w hw x hx.1 hx.2)
  have hZE : (∫⁻ w in Iic (Real.log T), ∫⁻ x, Z w x ∂X.law) =
      ∫⁻ w in Iic (Real.log T), ∫⁻ x, ENNReal.ofReal
      |h (scalePrimitive X.scale (Real.exp w) x/s)*⟪A x (dW x),J (Real.exp w) x⟫_ℝ| ∂τ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
    have hz₀ : Measurable (fun x => Z w x) := by
      let f : Amb n → ℝ × Amb n := fun x => (Real.exp w,x)
      have hf : Measurable f := measurable_const.prodMk measurable_id
      change Measurable (K₀ ∘ f)
      exact hK₀.comp hf
    have hwEq : (∫⁻ x, Z w x ∂X.law) = ∫⁻ x, ENNReal.ofReal (W x)*Z w x ∂τ := by
      exact (congrArg (fun μ => ∫⁻ x,Z w x ∂μ) hBτ').trans
        (lintegral_withDensity_eq_lintegral_mul τ hW.meas.ennreal_ofReal hz₀)
    rw [hwEq]
    apply lintegral_congr_ae
    filter_upwards [hτ,hDE,hWL] with x hx hdX hWX
    have hW₁ : 0 ≤ W x := hW.pos _ hx
    change ENNReal.ofReal (W x)*Z w x = _
    have hz := (hEq w hw x hx hdX).1
    let f := h (scalePrimitive X.scale (Real.exp w) x/s)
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
  have hVE' : (∫⁻ w in Iic (Real.log T), ∫⁻ x, V w x ∂X.law) =
      ENNReal.ofReal (2*(96*b)*s)*(∫⁻ w in Iic (Real.log T), ∫⁻ x, ENNReal.ofReal
        (E (Real.exp w) x) ∂X.law)+2*(∫⁻ w in Iic (Real.log T), ∫⁻ x,
        ENNReal.ofReal (‖scalePrimitiveGradient X.scale (Real.exp w) x-J (Real.exp w) x‖^2)
        ∂X.law.restrict (centralBand (a/4) (96*b) s X.scale (Real.exp w))) := by
    let F₁ := fun w => ∫⁻ x, ENNReal.ofReal (2*(96*b)*s)*V₁ (Real.exp w,x) ∂X.law
    let F₂ := fun w => ∫⁻ x, 2*V₂ (Real.exp w,x) ∂X.law
    have hF₁ : Measurable F₁ :=
      ((measurable_const.mul hV₁).comp hExp).lintegral_prod_right'
    have hEq' : (∫⁻ w in Iic (Real.log T), ∫⁻ x, V w x ∂X.law) =
        ∫⁻ w in Iic (Real.log T), F₁ w+F₂ w := by
      apply lintegral_congr
      intro w
      have hw₀ : Measurable (fun x => ENNReal.ofReal (2*(96*b)*s)*V₁ (Real.exp w,x)) :=
        (measurable_const.mul hV₁).comp (measurable_const.prodMk measurable_id)
      exact lintegral_add_left (μ := X.law) hw₀ _
    rw [hEq',lintegral_add_left hF₁]
    congr 1
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr_ae (hμ.mono fun x hx =>
        congrArg (ENNReal.ofReal (2*(96*b)*s) * ·) (hEq w hw x hx.1 hx.2).2)
    · rw [← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
      rw [← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤),
        ← lintegral_indicator (Transport.band_measurable X B.hs.le (a/4) (96*b) (Real.exp w))]
      apply lintegral_congr_ae
      filter_upwards [hσ] with x hx
      change 2*V₂ (Real.exp w,x) = _
      rw [hVE w hw x hx]
      by_cases hB : x ∈ centralBand (a/4) (96*b) s X.scale (Real.exp w)
      · rw [indicator_of_mem hB,indicator_of_mem hB]
      · rw [indicator_of_notMem hB,indicator_of_notMem hB,mul_zero]
  rw [hZE,hVE'] at hCS
  exact hCS.trans (mul_le_mul_left (ENNReal.rpow_le_rpow hUE' (by norm_num : (0:ℝ) ≤ 1/2)) _)

end YauGap.Geometry
