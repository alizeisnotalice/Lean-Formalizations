module

public import Gap.Recovery.AnnulusPointwise
public import Gap.Recovery.AnnulusScoreBudgetActual

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint Moving Transfer InnerProductSpace TensorProduct
open scoped ContDiff Topology InnerProductSpace Interval TensorProduct

variable {n : ℕ}

set_option maxHeartbeats 750000 in
theorem fixedSpaceHeat_annulus_integral_continuous (hn : 0 < n)
    {F : Amb n → AnnulusBivector n} (hF : Continuous F) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Continuous (fun x => ∫ t in a..b, fixedSpaceHeat n t F x) := by
  let time := volume.restrict (Ioc a b)
  let _ : IsFiniteMeasure time := Real.isFiniteMeasure_restrict_Ioc _ _
  let c := fun t : ℝ => max a (min b t)
  let K := Icc a b
  let J := fun (x : Amb n) (t : ℝ) => fixedSpaceHeat n (c t) F x
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  let k := fun p : Amb n × ℝ => (p.1,c p.2)
  let F₀ := fun p : Amb n × ℝ => fixedSpaceHeat n p.2 F p.1
  have hk : Continuous k := continuous_fst.prodMk (hc.comp continuous_snd)
  have hkMaps : MapsTo k univ ((univ : Set (Amb n)) ×ˢ Icc a b) :=
    fun p _ => ⟨mem_univ _,le_max_left _ _,max_le hab (min_le_left _ _)⟩
  have hF₀ : ContinuousOn F₀ ((univ : Set (Amb n)) ×ˢ Icc a b) :=
    fixedSpaceHeat_continuousOn_annulus hn hF ha hab
  have hJ : Continuous (Function.uncurry J) := continuousOn_univ.mp <|
    (show ContinuousOn (F₀ ∘ k) univ from hF₀.comp hk.continuousOn hkMaps)
  have hTime : Smoothing.CompactParam time (fun t => t) :=
    ⟨aestronglyMeasurable_id,K,isCompact_Icc,
      (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht⟩
  have hC := hTime.continuous_integral hJ
  refine hC.congr ?_
  intro x
  rw [intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume) (s := Ioc a b)] with t ht
  change fixedSpaceHeat n (c t) F x = fixedSpaceHeat n t F x
  dsimp [c]
  rw [min_eq_right ht.2,max_eq_right ht.1.le]

theorem actual_annulus_unscaled_energy :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 2 ≤ n)
      {ρ V e p : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
      (hV : ContDiff ℝ ∞ V) (he : ContDiff ℝ ∞ e) (hp : ContDiff ℝ ∞ p)
      (hV₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x) {l s d C₀ Dp : ℝ}
      (hl : 0 < l) (hl₁ : l ≤ 1) (hs : 0 < s) (hd : 0 ≤ d) (hC : 0 ≤ C₀) (hDp : 0 ≤ Dp)
      (hVJ : ∀ x : RoundSupport n, Endpoint.roundHeatPrimitive n l (ρ*V) x.1 ≤ C₀*s)
      (heJ : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (fun y => ρ y*e y^2) x ≤ d*s)
      (hpB : ∀ᵐ x ∂weighted ρ, p x^2 ≤ C₀^2*e x^2*V x)
      (hDual : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
        (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
        (roundVectorPair n (chargeCurrent ρ A p) Y)^2 ≤
          Dp*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n)),
      let Z := chargeAnnulusPrimitive n l ρ p
      let M := 2*(∫ t in l/2..l, RoundNormal.angularI n (by omega) ρ A t (V ∘ radial n) (V ∘ radial n)) +
        4096*l*(C₀*s)*(∫ x,V x ∂weighted ρ)
      let D := (5440*C₀/(1-Real.exp (-1))^2)*(d*s^2*energy (weighted ρ) A e/l)
      (∫ x, ⟪gradS Z x,A x (gradS Z x)⟫_ℝ*V x ∂weighted ρ) ≤
        54*C₀*s*Dp/(1-Real.exp (-1)) +
          2*C₀^2*((C*d*s/l)*M+Real.sqrt ((C₀*s)*M*D)) := by
  obtain ⟨C,hC₀,hQ⟩ := actual_annulus_score_product_budget
  refine ⟨C,hC₀,?_⟩
  intro n hn ρ V e p A h hV he hp hV₀ l s d C₀ Dp hl hl₁ hs hd hC hDp hVJ heJ hpB hDual
  let hn₀ : 0 < n := by omega
  let μ := annulusWeightMeasure ρ V
  let X := killingCurrent (chargeCurrent ρ A p)
  let Z := chargeAnnulusPrimitive n l ρ p
  let F := fun x : Amb n => ⟪gradS Z x,A x (gradS Z x)⟫_ℝ
  let T := fun x : Amb n => ∫ t in l/2..l, fixedSpaceHeat n t X x
  let H := annulusExteriorRowMass hn₀ ρ V A l
  let U := weightedAnnulusHeat n (l/4) (2*l) (annulusTimeWeight l) (divS (chargeCurrent ρ A (fun x => e x^2)))
  let S := fun x : UnitRound n => C*d*s/l+|U (radial n x)|
  let _ : IsFiniteMeasure μ := annulusWeightMeasure_finite h.1.continuous hV.continuous
  have ha : (0:ℝ) < l/2 := half_pos hl
  have hab : l/2 ≤ l := by linarith
  have hX : ContDiff ℝ ∞ X := killingCurrent_smooth (chargeCurrent_smooth h hp)
  have hT : Continuous T := fixedSpaceHeat_annulus_integral_continuous hn₀ hX.continuous ha hab
  have hH : Continuous H := annulusExteriorRowMass_continuous hn₀ h hV.continuous hl
  have hZ : ContDiff ℝ ∞ Z := weightedAnnulusHeat_smooth hn₀ ha hab contDiff_const (h.1.mul hp)
  have hF : Continuous F :=
    (contDiff_gradS hZ).continuous.inner (h.2.1.continuous.clm_apply (contDiff_gradS hZ).continuous)
  have hU : ContDiff ℝ ∞ U := weightedAnnulusHeat_smooth hn₀ (by positivity) (by linarith)
    (annulusTimeWeight_smooth l) (contDiff_divS (chargeCurrent_smooth h (he.pow 2)))
  have hS : Continuous S := continuous_const.add ((hU.continuous.comp (continuous_radial n)).abs)
  have hVpos : ∀ᵐ x ∂weighted ρ, 0 ≤ V x := h.2.2.1.2.1.mono hV₀
  obtain ⟨hNormal,hSbd⟩ := hQ n hn₀ h hV he hV₀ hl hs hd hC hVJ heJ
  have hTbd := actual_annulus_transported_derivative hn h hV hV₀ hl hl₁
    (mul_nonneg hC hs.le) hDp ((round_support n).mono fun x hx => hVJ ⟨x,hx⟩)
    (chargeCurrent_smooth h hp) hDual
  have hI₁ : Integrable (fun x : UnitRound n => ‖T (radial n x)‖^2) μ :=
    ((hT.comp (continuous_radial n)).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI₂ : Integrable (fun x => H x*S x) μ :=
    (hH.mul hS).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIF : Integrable (fun x => F (radial n x)) μ :=
    (hF.comp (continuous_radial n)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hUpper : (∫ x,F (radial n x) ∂μ) ≤
      2*(∫ x, ‖T (radial n x)‖^2 ∂μ)+2*C₀^2*(∫ x,H x*S x ∂μ) := by
    have hi := integral_mono_ae hIF ((hI₁.const_mul 2).add (hI₂.const_mul (2*C₀^2))) (by
      filter_upwards [hNormal] with x hx
      have hP := actual_annulus_pointwise_budget hn₀ h hV he hp hl hC hVpos hpB x
      have hH₀ := (annulusExteriorRowMass_bounds hn₀ h hV hV₀ hl hVJ x).1
      change F (radial n x) ≤ 2*‖T (radial n x)‖^2 + 2*C₀^2*(H x*S x)
      refine hP.trans (add_le_add le_rfl ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hH₀) (by positivity))
    change _ ≤ (∫ x,2*‖T (radial n x)‖^2+2*C₀^2*(H x*S x) ∂μ) at hi
    rw [integral_add (hI₁.const_mul 2) (hI₂.const_mul (2*C₀^2)),integral_const_mul,integral_const_mul] at hi
    exact hi
  let G := fun x => ‖T x‖^2
  have hG : Continuous G := hT.norm.pow 2
  have hPullT : (∫ x,‖T (radial n x)‖^2 ∂μ) = ∫ x,‖T x‖^2*V x ∂weighted ρ :=
    annulusWeightMeasure_integral_pullback hn₀ h hV.continuous hV₀ hG
  rw [hPullT,annulusWeightMeasure_integral_pullback hn₀ h hV.continuous hV₀ hF] at hUpper
  change (∫ x,F x*V x ∂weighted ρ) ≤ _
  refine hUpper.trans (add_le_add (mul_le_mul_of_nonneg_left hTbd (by norm_num))
    (mul_le_mul_of_nonneg_left hSbd (by positivity)) |>.trans_eq ?_)
  ring

end YauGap.Recovery
