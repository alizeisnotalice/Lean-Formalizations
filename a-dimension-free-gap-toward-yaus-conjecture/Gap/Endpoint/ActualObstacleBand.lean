module

public import Gap.Endpoint.ActualObstacleHeatBudget
public import Gap.Endpoint.CommonSmoothBandCutoff

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Transport
open scoped ContDiff ENNReal

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

private theorem quartic_jet_budget_below {a w q g L : ℝ}
    (ha : 0 < a) (hw : a ≤ w) (hg : 0 ≤ g) (hL : 0 ≤ L)
    (hq : |q| ≤ L+12*w^2*g) :
    g+|q|/(4*w^3) ≤ (1/(16*a^6)+3/(16*a^7)+1/(8*a^7)) *
      ((4*w^3)^2*g+2*w^4*L) := by
  have hw₀ := ha.trans_le hw
  have h₆ := pow_le_pow_left₀ ha.le hw 6
  have h₇ := pow_le_pow_left₀ ha.le hw 7
  have hgrad : g ≤ (1/(16*a^6))*((4*w^3)^2*g) := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h₆ hg]
  have hC1 : 3/w*g ≤ (3/(16*a^7))*((4*w^3)^2*g) := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ hw₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h₇ hg]
  have hC2 : L/(4*w^3) ≤ (1/(8*a^7))*(2*w^4*L) := by
    rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity : 0 < 4*w^3) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h₇ hL]
  have hqdiv := div_le_div_of_nonneg_right hq (show 0 ≤ 4*w^3 by positivity)
  have heq : (L+12*w^2*g)/(4*w^3) = L/(4*w^3)+3/w*g := by
    field_simp [hw₀.ne']
    ring
  rw [heq] at hqdiv
  have hCG : 0 ≤ (4*w^3)^2*g := mul_nonneg (sq_nonneg _) hg
  have hCL : 0 ≤ 2*w^4*L := by positivity
  have h₁ : 0 ≤ 1/(16*a^6) := by positivity
  have h₂ : 0 ≤ 3/(16*a^7) := by positivity
  have h₃ : 0 ≤ 1/(8*a^7) := by positivity
  have hZ := add_le_add (add_le_add hgrad hC1) hC2
  calc
    g+|q|/(4*w^3) ≤ (1/(16*a^6))*((4*w^3)^2*g)+(3/(16*a^7))*((4*w^3)^2*g)+
        (1/(8*a^7))*(2*w^4*L) := by linarith only [hZ,hqdiv]
    _ ≤ _ := by nlinarith only [mul_nonneg h₁ hCL,mul_nonneg h₂ hCL,mul_nonneg h₃ hCG]

/-- The first localized derivative and Laplacian budget in (P:19),
for the actual weak base obstacle on a genuinely smaller heat band
and a level strictly above its own quartic threshold. -/
theorem exists_common_obstacle_inner_band_budget {c ci Ci C : ℝ}
    (hc : 0 < c) (hci : c < ci) (hii : ci ≤ Ci) (hC : Ci < C) :
    ∃ G ≥ 0, ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (Q : CommonPhysicalSources hn p h s ι)
      {i : ι}, i ∈ Q.indices → (Q.component i).ε ≤ 1 →
      (∀ᵐ y ∂weighted ρ, |weightedH2X p h.1.continuous s (Q.component i).q y| ≤ (Q.component i).M) →
      ∀ {T t a : ℝ}, Transport.Range Q c C T → t ∈ Ioc 0 T → 0 < a →
      ∀ {x : Amb n}, ‖x‖ = Real.sqrt n →
        let O := Q.component i
        let U := roundH2Value O.u
        let S := centralBand ci Ci s Q.scale t ∩ {y | O.b+a ≤ U y}
        positiveHeatPrimitive n t (S.indicator (fun y => ‖roundH2Gradient O.u y‖^2+
          |roundH2D n O.u y|)) x ≤
          ENNReal.ofReal ((1/(16*a^6)+3/(16*a^7)+1/(8*a^7))*
            ((O.M^4)^2+(32*O.M^4/(O.ε*Q.c i))*massConstant C+(O.M^4)^2*G)) := by
  obtain ⟨G,hG,hBand⟩ := exists_common_smooth_band_cutoff hc hci hii hC
  refine ⟨G,hG,?_⟩
  intro n ρ A hn p h s ι Q i hi hε hX T t a B ht ha x hx
  let O := Q.component i
  let U := roundH2Value O.u
  let S := centralBand ci Ci s Q.scale t ∩ {y | O.b+a ≤ U y}
  let Φ := cappedQuartic O.b (O.M+1)
  let z := weakProfile O.u Φ
  let dz := weakProfileGradient O.u Φ
  let L := weakProfileLaplacian O.u Φ
  let k := 1/(16*a^6)+3/(16*a^7)+1/(8*a^7)
  have hk : 0 ≤ k := by unfold k; positivity
  obtain ⟨ζ,hζ,hζB,hζScope⟩ := hBand Q B ht
  have hScope (y : Amb n) (hy : ‖y‖ = Real.sqrt n) := hζScope y hy
  have hIgn : ∀ᵐ y ∂round n, ζ y ≠ 0 → y ∈ centralBand c C s Q.scale t :=
    (round_support n).mono fun y hy => (hScope y hy).2.1
  have hJ : ∀ᵐ y ∂round n, 2*|lapS ζ y|+14*‖gradS ζ y‖^2 ≤ G/t :=
    (round_support n).mono fun y hy => (hScope y hy).2.2
  have hHeat := common_obstacle_heat_budget Q hi hε hX B ht hζ hG
    (Eventually.of_forall hζB) hIgn hJ hx
  let Y y := (ζ y)^2*‖dz y‖^2+2*(ζ y)^2*z y*|L y|
  have hYs : Integrable Y (round n) := by
    have hΦ := cappedQuartic_contDiff O.b (O.M+1)
    have hΦC := cappedQuartic_support O.b (O.M+1)
    have hVol := roundVolumeHOne_capped_comp O.u hΦ hΦC
    have hD : Integrable (fun y => ‖dz y‖^2) (round n) :=
      hVol.2.1.integrable_norm_pow (p := 2) (by norm_num)
    have hL : Integrable L (round n) :=
      (composedWeakLaplacian_integrable O.u hΦ hΦC).neg
    have hZ := commonObstacle_weak_quartic_bounds O B.hs hε hX
    have hZB : ∀ᵐ y ∂round n, ‖z y‖ ≤ O.M^4 := hZ.mono fun y hy => by
      rw [Real.norm_of_nonneg hy.2.1.1]
      exact hy.2.1.2
    have hζbd : ∀ᵐ y ∂round n, ‖(ζ y)^2‖ ≤ 1 := Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (hζB y).1 (hζB y).2
    have hZL : Integrable (fun y => z y*|L y|) (round n) :=
      hL.abs.bdd_mul hVol.1.aestronglyMeasurable hZB
    apply ((hD.bdd_mul (hζ.continuous.pow 2).aestronglyMeasurable hζbd).add
      ((hZL.bdd_mul (hζ.continuous.pow 2).aestronglyMeasurable hζbd).const_mul 2)).congr
    exact Eventually.of_forall fun _ => by simp only [Pi.add_apply,Pi.pow_apply,Y]; ring
  have hY₀ : ∀ᵐ y ∂round n, 0 ≤ Y y :=
    (commonObstacle_weak_quartic_bounds O B.hs hε hX).mono fun y hy =>
      add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by positivity) hy.2.1.1) (abs_nonneg _))
  have hU : ∀ᵐ y ∂round n, U y ≤ O.M := by
    have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
    have hRep : weightedH2Value p O.u =ᵐ[round n] U := hAC.ae_le (p.volumeToWeighted_ae U)
    have hB : ∀ᵐ y ∂round n, weightedH2Value p O.u y ≤ O.M :=
      hAC.ae_le (commonObstacle_weight_bounds O B.hs.le)
    filter_upwards [hRep,hB] with y hy hby
    exact hy ▸ hby
  have hDom : S.indicator (fun y => ‖roundH2Gradient O.u y‖^2+|roundH2D n O.u y|) ≤ᵐ[round n]
      k • Y := by
    filter_upwards [hY₀,hU,round_support n] with y hy₀ hyU hyR
    by_cases hy : y ∈ S
    · have hζ₁ := (hScope y hyR).1 hy.1
      let w := U y-O.b
      let g := ‖roundH2Gradient O.u y‖^2
      let D := roundH2D n O.u y
      have hw : a ≤ w := by have := hy.2; change O.b+a ≤ U y at this; unfold w; linarith
      have hw₀ := ha.trans_le hw
      have hΦjets := cappedQuartic_jet_eq (b := O.b) (x := U y)
        (show U y < O.M+1 by linarith only [hyU])
      have hz : z y = w^4 := by
        rw [show z y = cappedQuartic O.b (O.M+1) (U y) from rfl,hΦjets.1]
        simp only [posPow,show U y-O.b=w from rfl,max_eq_left hw₀.le]
      have hd : ‖dz y‖^2 = (4*w^3)^2*g := by
        rw [show dz y = deriv (cappedQuartic O.b (O.M+1)) (U y) • roundH2Gradient O.u y from rfl,
          hΦjets.2.1,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
        simp only [g,posPow,show U y-O.b=w from rfl,max_eq_left hw₀.le]
      have hL : L y = -(4*w^3*D-12*w^2*g) := by
        change -(deriv (cappedQuartic O.b (O.M+1)) (U y)*D-
          deriv (deriv (cappedQuartic O.b (O.M+1))) (U y)*g) = _
        rw [hΦjets.2.1,hΦjets.2.2]
        simp only [posPow,show U y-O.b=w from rfl,max_eq_left hw₀.le]
      have hq : |4*w^3*D| ≤ |L y|+12*w^2*g := by
        have hh := abs_add_le (-L y) (12*w^2*g)
        rw [abs_neg,abs_of_nonneg (by unfold g; positivity : 0 ≤ 12*w^2*g)] at hh
        convert hh using 1
        rw [hL]
        congr 1
        ring
      have hh := quartic_jet_budget_below ha hw (sq_nonneg ‖roundH2Gradient O.u y‖) (abs_nonneg _) hq
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*w^3),mul_div_cancel_left₀ _ (by positivity : 4*w^3 ≠ 0)] at hh
      rw [indicator_of_mem hy,Pi.smul_apply,smul_eq_mul]
      simpa only [Y,hζ₁,one_pow,one_mul,mul_one,hz,hd,g,D,k] using hh
    · rw [indicator_of_notMem hy,Pi.smul_apply,smul_eq_mul]
      exact mul_nonneg hk hy₀
  have hS : MeasurableSet S := (band_measurable Q B.hs.le ci Ci t).inter
    (measurableSet_le measurable_const (Lp.stronglyMeasurable U).measurable)
  have hZ : Integrable (S.indicator (fun y => ‖roundH2Gradient O.u y‖^2+|roundH2D n O.u y|)) (round n) :=
    (((Lp.memLp (roundH2Gradient O.u)).integrable_norm_pow (p := 2) (by norm_num)).add
      (((Lp.memLp (roundH2D n O.u)).integrable (by norm_num)).abs)).indicator hS
  have hSF : positiveHeatPrimitive n t (k • Y) x =
      ENNReal.ofReal k * positiveHeatPrimitive n t Y x := by
    unfold positiveHeatPrimitive
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc 0 t))] with u hu
    rw [← ENNReal.ofReal_mul hk]
    congr 1
    simp only [heatApply,ite_eq_right hu.1.ne',Pi.smul_apply,smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
  have hStep : positiveHeatPrimitive n t (S.indicator
      (fun y => ‖roundH2Gradient O.u y‖^2+|roundH2D n O.u y|)) x ≤ positiveHeatPrimitive n t (k • Y) x :=
    positiveHeatPrimitive_mono_source hn hx hZ (hYs.const_mul k) hDom
  refine hStep.trans ?_
  rw [hSF,ENNReal.ofReal_mul hk]
  exact mul_le_mul' le_rfl hHeat

end YauGap.Endpoint
